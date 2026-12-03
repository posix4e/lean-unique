# lean-unique

A prototype of uniqueness types for Lean 4. `@* T` in a signature says the value has exactly one
reference. A checker, running as a compiler pass outside the kernel, proves that at compile time
against the code the compiler is about to run.

```lean
import Unique

def bump (xs : @* Array Nat) (i : Nat) : @* Array Nat := xs.set! i 0

def twice (xs : @* Array Nat) : Array Nat × Array Nat := (bump xs 0, bump xs 1)
-- error: `bump` needs `xs` to be unique, but `xs` is used again afterwards, so a second
-- reference to it is kept
```

Lean already updates an array in place when it holds the only reference to it. That is an
optimisation: nothing tells you when it copies instead. `@*` makes it a contract. On a parameter it
is the caller's obligation; on a result it is the function's promise.

This is a prototype, written to learn what the design costs before the Lean FRO builds the real
thing ("uniqueness annotations" are on its
[Sep 2026 – Feb 2027 roadmap](https://lean-lang.org/fro/roadmap/y4-1/)). It handles arrays and
structures in first-order code. What it found along the way is in [NOTES.md](NOTES.md).

Fields can carry the contract too. A `@*` field is held by its structure alone, when the structure
is itself unique, so this update happens in place and the checker can say so:

```lean
structure Counter where
  buf : @* Array Nat
  n : Nat

def Counter.push (c : @* Counter) (v : Nat) : @* Counter :=
  { c with buf := c.buf.push v, n := c.n + 1 }

def Counter.keepBuf (c : @* Counter) : Counter × Array Nat := let b := c.buf; (c.push 1, b)
-- error: `Counter.push` needs `c` to be unique, but `buf` still refers to field `buf` of `c`
```

## How it works

1. **The annotation** ([Unique/Syntax.lean](Unique/Syntax.lean)). `@* T` is metadata on the type, like
   Lean's own `@&`. The kernel sees the plain type, so existing theorems apply unchanged.
2. **Contracts become markers** ([Unique/Instrument.lean](Unique/Instrument.lean)). The compiler
   inlines small functions and rewrites loops into helpers, so "check the contract at the call" has
   no stable place to happen. Before any optimisation, each `@*` binder gets a call to Lean's
   `dbgTraceIfShared` probe, which travels with the code wherever it ends up.
3. **The checker proves no marker can fire** ([Unique/Check.lean](Unique/Check.lean)). It runs after
   the compiler has inserted reference counting and follows every reference: which variables hold
   one, and what `inc`, `dec`, calls and constructors do to that. A marker passes when its argument
   holds the only reference.
4. **Summaries** ([Unique/Summary.lean](Unique/Summary.lean)). The checker never looks inside a callee.
   Every function, annotated or not, gets an inferred summary: which parameters must arrive unique,
   whether the result is unique, which borrowed parameters may come back out. This is how `for`
   loops are checked: they compile to helper functions that have no signature to annotate.
5. **A trusted table** ([Unique/Prims.lean](Unique/Prims.lean)) for operations implemented in C, such as
   `Array.push`.
6. **Fields** ([Unique/Fields.lean](Unique/Fields.lean)). The checker records which object each field
   holds. Releasing a unique structure releases its fields; a structure with one of its `@*` fields
   held on the side is not unique.

The markers also run. If the checker accepts a program and a marker prints `shared RC` at run time,
the checker is wrong. The test suite holds it to that.

### Why after reference counting

Counting uses in the source is not enough. This program uses everything exactly once, and still
hands a shared array to an in-place update:

```lean
@[noinline] def ident (xs : Array Nat) : Array Nat := xs
def caller (a : Array Nat) : Array Nat := (ident a).push 1
```

The compiler keeps `ident`'s parameter borrowed and returns a second reference, and `caller` cannot
release the first. The checker sees that because it reads the reference counting the compiler
actually emitted.

## Testing

```text
$ scripts/test
$ scripts/mutate
```

`scripts/test` builds everything and runs a native test program.

- [UniqueTest/Accept.lean](UniqueTest/Accept.lean): programs that must be accepted. Then all of them run
  and no marker may print.
- [UniqueTest/Reject.lean](UniqueTest/Reject.lean): programs that must be rejected, each with its exact
  error. Then each runs and its marker must print, or the comment says why the rejection is
  conservative.
- [UniqueTest/Structures.lean](UniqueTest/Structures.lean): both kinds, for structures with `@*` fields.
- The same drivers again as native code, compared with
  [UniqueTest/native.expected](UniqueTest/native.expected).

`scripts/mutate` removes one checker rule at a time and confirms the suite fails.

## Limits

- Structure fields can be `@*`; container elements cannot yet. `Array (@* ByteArray)` parses, but
  values read out of an array are treated as shared.
- A run-time marker looks only at the outermost reference. Violations inside a structure show up
  at run time where the field is next used under a contract, not at the structure's own marker.
- Lean's own library was not compiled with the checker, so its functions have no summaries apart
  from the few in the trusted table. Passing a unique value through, say, `Array.reverse` is
  rejected even though it would update in place.
- A function with a `@*` parameter cannot be used as a function value.
- Markers stay in the compiled code: one runtime call per `@*` binder.
- Errors point at the declaration, not the expression, and can name a compiler temporary.
- Two textually identical allocations are one value, because the compiler merges them. The checker
  reports the truth about the compiled code, which can surprise.
- Pinned to Lean 4.36.0 and built on compiler internals that change between releases.

## Prior art

- Marc Huisinga, *Static Uniqueness Analysis for the Lean 4 Theorem Prover* (KIT, 2023),
  [mhuisi/Uniq](https://github.com/mhuisi/Uniq): the type theory this follows in spirit, checked
  there against a model of the compiler's intermediate language.
- Clean's uniqueness types.
