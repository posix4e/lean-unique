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

**There is a second version.** It is a redesign built into a fork of the current compiler:
branch [`uniqueness-v2`](https://github.com/posix4e/lean4/tree/uniqueness-v2) of `posix4e/lean4`,
with its design note in
[`doc/dev/uniqueness.md`](https://github.com/posix4e/lean4/blob/uniqueness-v2/doc/dev/uniqueness.md).
It judges typed code before reference counting is inserted, infers nothing across a declaration,
and has no rule that tells array slots apart. This repository is the first prototype; its test
suite and random-program generators are what the second version is tested against. A follow-up
branch, `secret-v1`, layers `@[secret]` on top of `@*` for constant-time and wiped
cryptographic types, with four defects as published (#1, #2, #7, #9), all fixed in draft pull request
[posix4e/lean4#2](https://github.com/posix4e/lean4/pull/2), which is not merged, and the rest of the known gaps tracked in #1 and #3
([docs/secret.html](docs/secret.html)), paired with a hand-written mock-up of a planned
binary-secrecy and `leancov` workbench ([docs/inspector.html](docs/inspector.html)) and
the cross-project 2027 roadmap ([docs/roadmap.html](docs/roadmap.html)).

This is a prototype, written to learn what the design costs before the Lean FRO builds the real
thing ("uniqueness annotations" are on its
[Sep 2026 – Feb 2027 roadmap](https://lean-lang.org/fro/roadmap/y4-1/)). It handles arrays,
arrays of arrays and structures, in first-order code. What it found along the way is in [NOTES.md](NOTES.md). The plan and its status are at
<https://posix4e.github.io/lean-unique/> (including the interactive
[Inspector](https://posix4e.github.io/lean-unique/inspector.html) and
[Roadmap](https://posix4e.github.io/lean-unique/roadmap.html)).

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

Elements can carry it as well. Each row below is held by the array alone, so `map` takes a row
out, updates it in place and puts it back:

```lean
def bumpAll (xss : @* Array (@* Array Nat)) : @* Array (@* Array Nat) := xss.map (bump · 0)

def sameRows (n : Nat) : @* Array (@* Array Nat) := Array.replicate n (mk n)
-- error: `sameRows` promises a result whose elements are unique, but every slot holds the same value
```

A result can promise what is inside it. `@*` on a type argument says the value there is held by
the result alone, constructor by constructor, so an error branch that is a shared constant does
not spoil the `ok` branch. With no annotation the same promise is inferred:

```lean
def checked (xs : @* Array Nat) (i : Nat) : Except String (@* Array Nat) :=
  if i < xs.size then .ok (xs.set! i 1) else .error "out of range"

def twice (n : Nat) : @* Array Nat × @* Array Nat := let xs := mk n; (xs, xs)
-- error: `twice` promises that a value inside its result is unique, but its field `fst` is not
-- unique: `xs` is used again afterwards, so a second reference to it is kept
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
6. **Fields and elements** ([Unique/Fields.lean](Unique/Fields.lean)). The checker records which
   object each field or array slot holds. Releasing a unique structure releases its fields, and
   overwriting a slot of a unique array releases what it held; a value with one of its `@*` parts
   held on the side is not unique.

Functions with no annotation are not exempt and not rejected: the checker infers what they need.
A helper that pushes its argument through `bump` needs that argument unique, and its callers are
held to that.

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

## Where the proof stops: `claim%`

Some values reach a contract through code the checker does not follow, such as a state kept in a
table next to the function that updates it. `claim% "name" x` says `x` has one reference here. The
checker takes that on trust and carries on from a unique value; the claim is a marker like any
other, so it is tested when the program runs. A false claim prints `shared RC claim:name` on Lean's
runtime. It looks at the outermost reference only.

```lean
def stepClaimed (s : Slot) : Array Nat :=
  let { state, step := _ } := s
  bump (claim% "a slot's state" state) 0
```

## Keeping the checker out of the program

The checker is built on Lean's compiler, and a program that imports it should not have to carry
that. Every file of the checker is a `module` whose code is `meta`: it runs while an importing file
is compiled and is not initialised when that file's program starts. If the program's own files are
`module`s too, its binary links nothing from `Lean`. A program made of ordinary (non-`module`)
files still works, but Lean then initialises everything it imports, the compiler included.

```lean
module
public import Unique

public def bump (xs : @* ByteArray) (i : Nat) : @* ByteArray := xs.set! i 0
```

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
- [UniqueTest/Elements.lean](UniqueTest/Elements.lean): both kinds, for arrays with `@*` elements.
- [UniqueTest/Borrow.lean](UniqueTest/Borrow.lean): lending with `@&`, and borrowers that keep a part.
- [UniqueTest/Closures.lean](UniqueTest/Closures.lean): functions that capture a unique value.
- The same drivers again as native code, compared with
  [UniqueTest/native.expected](UniqueTest/native.expected).
- [UniqueTest/Prims.lean](UniqueTest/Prims.lean): the trusted table against the runtime, on the paths
  where an update hands its argument back untouched.
- [UniqueTest/Paths.lean](UniqueTest/Paths.lean): forty branches in a row, and two paths that must
  not be taken for one.
- [UniqueTest/Stored.lean](UniqueTest/Stored.lean): functions with a contract put into a structure,
  directly and by way of a constant.
- [UniqueTest/Claims.lean](UniqueTest/Claims.lean): a claim that is true, one that is false and is
  caught when it runs, and one used to keep the value as well.
- [UniqueTest/Module.lean](UniqueTest/Module.lean): the checker used from a `module`, and a check
  that the C compiled from it does not start Lean's compiler.

`scripts/mutate` removes one checker rule at a time and confirms the suite fails.

A third check, `scripts/fuzz SEED COUNT`, writes random programs over an array of rows and looks
for one the checker accepts whose marker fires. It found two holes the suite and the proof had not.
`scripts/fuzz-parts` does the same for structures, pairs and `Option`, `scripts/fuzz-rows` for
arrays whose rows are structures with a `@*` field, and `scripts/fuzz-calls` for closures and
lending; none of those three has found one.

## Limits

- Conditions on what is inside a parameter reach four steps in and no further, so that checking
  a function over a list or a tree settles.
- Promises about what is inside a pair, an `Option` or an `Except` are followed four levels in,
  which covers a `for` loop that returns early (its state nests the loop's variables two deep).
  They are written down only one level in: `@* Array Nat × Nat` as a type, not a pair of pairs.
- An error about a loop the compiler generated cannot always be tied back to the function it is
  in, and is then shown on a later command.
- Element contracts go one level deep and only for `Array`: rows of rows are not followed, nor
  are the elements of an array that sits in a structure field.
- Array slots are told apart by the index variable. Two reads under different variables are
  assumed to be possibly the same slot.
- A run-time marker looks only at the outermost reference. Violations inside a structure or an
  array show up at run time where the part is next used under a contract.
- Lean's own library was not compiled with the checker, so its functions have no summaries apart
  from the few in the trusted table. Passing a unique value through, say, `Array.reverse` is
  rejected even though it would update in place. (Library functions that return plain data, such
  as a `Nat`, are known not to keep what they are lent.)
- A closure that needs something unique can be passed to a function that calls it once. It cannot
  be stored, partially applied, or passed to a library function.
- Markers stay in the compiled code by default: one runtime call per `@*` binder.
  `set_option unique.strip true` removes them from functions the checker accepted, and with them
  the run-time second line of defence. Claims are never removed.
- Errors are placed on the call or binder they are about by looking names up in the source
  ([Unique/Locate.lean](Unique/Locate.lean)). When a finding is about a compiler temporary, the
  error falls back to the declaration.
- Two textually identical allocations are one value, because the compiler merges them. The checker
  reports the truth about the compiled code, which can surprise.
- Pinned to Lean 4.36.0 and built on compiler internals that change between releases.

## Prior art

- Marc Huisinga, *Static Uniqueness Analysis for the Lean 4 Theorem Prover* (KIT, 2023),
  [mhuisi/Uniq](https://github.com/mhuisi/Uniq): the type theory this follows in spirit, checked
  there against a model of the compiler's intermediate language.
- Clean's uniqueness types.

## Licence

Apache 2.0, the same as Lean. See [LICENSE](LICENSE).
