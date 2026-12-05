<!--
Draft of an issue for leanprover/lean4, following .github/ISSUE_TEMPLATE/rfc.md.
Title: "RFC: `@*` uniqueness annotations, the static counterpart of `markLinear`"
Not filed. The template asks for a Zulip discussion first; that section is a placeholder.
-->

### Proposal

Add a uniqueness annotation `@* T`, beside the existing `@& T`, that the compiler checks: a value
of type `@* T` has exactly one reference. On a parameter it is the caller's obligation, on a result
the function's promise.

```lean
def bump (xs : @* Array Nat) (i : Nat) : @* Array Nat := xs.set! i 0

def twice (xs : @* Array Nat) : Array Nat × Array Nat := (bump xs 0, bump xs 1)
-- error: `bump` needs `xs` to be unique, but `xs` is used again afterwards
```

Lean already has the run-time half of this. `Array.markLinear` with `LEAN_ABORT_ON_NONLINEAR`
panics when a marked array would have to be copied. `@*` is the same promise checked at compile
time, for any type. Like `@&`, it is metadata on the type: the kernel is unchanged and existing
theorems apply as they are.

The roadmap for September 2026 to February 2027 lists "uniqueness annotations" as a design item.
This RFC offers a working prototype and what it found as input to that design. It does not ask for
the prototype to be merged.

**What exists.** Two things. <https://github.com/posix4e/lean-unique> is an ordinary Lake package
for Lean 4.36 that implements this without modifying Lean: two `@[cpass]` passes. And
<https://github.com/posix4e/lean4/tree/uniqueness> is a fork of 4.36.0 with `@*` in core, the five
changes listed below, and the same checker as built-in passes; it builds itself and passes the test
suite. In both, the checker runs  after
`explicitRc`, following reference counts through the impure LCNF, with an inferred summary per
function. It covers arrays, structure fields, array elements, `for` loops, lending through `@&`, and
closures called once. The findings are written up in
[WRITEUP.md](https://github.com/posix4e/lean-unique/blob/main/WRITEUP.md).

- **User Experience.** In-place update stops being an optimisation one hopes for. A function that
  must not copy says so, and a caller that would make it copy gets a build error naming the call.
  On one real program, a unikernel ([silo-os#3](https://github.com/posix4e/silo-os/pull/3)), marking
  three buffer-handling paths found copies that were happening: a 64 KiB frame arriving in pieces
  went from 38.3 µs to 8.1 µs once they were fixed. (One machine, hosted build.)

- **Beneficiaries.** Programs that update arrays and byte buffers on a hot path, and programs that
  must not duplicate a value: parsers, network stacks, cryptographic code, anything using
  `markLinear` today. The code generator benefits less than one might hope: removing the
  exclusivity checks by hand from compiled C gained about 9% in loops that do nothing but update
  in place, and half of that came from inlining the array write, which needs no proof.

- **Maintainability.** The prototype had to work around five things in the compiler. Each is a
  small change that does nothing when no annotation is present, and I think each is worth
  discussing separately from any particular checker design:

  1. **Annotations do not reach LCNF.** `toLCNFType` keeps only `borrowed` mdata, and only on binder
     domains. A `unique` flag on `Param` and on a declaration's result would let any pass see it.
  2. **Unique values get merged and hoisted.** The `ToLCNF` expression cache and CSE turn two
     separately written allocations into one value; `ExtractClosed` turns literals into persistent
     constants. A checker that tells the truth then rejects programs that look fine. Unique-typed
     values would be exempt, as `never_extract` calls are.
  3. **A parameter that is only returned stays borrowed**, and comes back with a second reference
     (`def ident xs := xs`). A program that uses every value once can still copy. For a unique
     parameter, starting it owned in `InferBorrow` is enough.
  4. **No source positions after lowering.** The prototype recovers them by looking names up in the
     info trees, which works but is a lookup, not a fact.
  5. **Ownership facts are not exported.** Impure bodies stay local, so a package cannot learn
     anything about `Init` or `Std`. A per-declaration summary stored beside the impure signature
     would give every module one, the standard library included.

  What the fork measured, on one machine (Apple M5 Max):

  - items 1 to 3 are about 130 lines, and `@*` on the result type of `Array.mkEmpty`,
    `emptyWithCapacity` and `replicate` builds all of Lean unchanged. The suite differs only in
    tests that pin the old behaviour. `markLinear` arrays are already exempt from CSE and
    closed-term extraction, so item 2 extends an existing rule;
  - running the checker over every function in Lean adds about 12% to the library build (198 s and
    202 s without, 223 s and 225 s with). It needs a work budget: two functions otherwise exhaust
    the compiler's heartbeats, and it gives up on about 0.3% of declarations;
  - with summaries exported, `xs.reverse`, `xs ++ ys` and `qsort` on a unique array are accepted
    with no annotation in the library. `!` functions cannot promise a unique result: their panic
    path returns the shared default. `Array.partition` cannot promise unique halves: it starts
    from one shared empty array;
  - a summary has to describe what is inside a result, constructor by constructor and more than
    one level deep, before `Except`, `Option`, pairs or a `for` loop with an early return give a
    unique value back. That in turn needs two bounds (how far a condition reaches into a
    parameter, and a work budget in the compiler's own units), both found only by building the
    library: a filter over `List Nat` otherwise does not terminate;
  - summaries are derived from bodies, so exporting them makes a module's interface depend on
    bodies. Exported for public declarations only and in a fixed order, as impure signatures are,
    this passes the rebuild tests, but a public function's summary still changes with its body.

  Three things I would flag as design questions the prototype does not settle:

  - whether a function with no annotation that needs a unique argument should be made to say so
    (the prototype infers it silently);
  - what the escape hatch is where the checker cannot follow, such as a function stored in a
    structure (the prototype has `claim%`, tested at run time);
  - how far borrowing should go. Borrows that end with the call needed no lifetimes. Anything more
    is a separate design.

**Limits of the evidence.** The prototype is unproved. Ten soundness holes were found and fixed
while building it, none by the existing tests: five by writing adversarial cases, three by proving
a model of the checker, and two by generating random programs. Five of the ten are in one place,
the rules that tell array slots apart by index variable. I expect there are others. Static verdicts and run-time behaviour agree on about 250 example
functions, and about 25,000 generated programs were run looking for one that is accepted and whose
marker fires. The measurements are from one machine. A machine-checked soundness proof exists for a
model of the checker (a reference-counted core language with fields, array slots, closures, shared
constants and per-constructor results; about 1,345 theorems, no axioms beyond Lean's three). It is
a model: the two are compared on the test suite (they agree on 623 of 670 declarations, and the
model accepts no program whose marker fires), and some of the real rules are not in it. Proving it found
the fourth, fifth and seventh holes.

**Disclosure.** The prototype and this text were written with substantial assistance from an AI
coding assistant (Claude), under my direction and review.

### Community Feedback

*To fill in before filing: link the Zulip thread where this is discussed.* Earlier discussions that
bear on it:

- [Linear types in Lean](https://leanprover-community.github.io/archive/stream/270676-lean4/topic/Linear.20types.20in.20Lean.html)
  (2023): for in-place update Lean would want Clean-style uniqueness types, checked outside the kernel.
- [ownership / borrow-checking](https://leanprover-community.github.io/archive/stream/270676-lean4/topic/ownership.20.2F.20borrow-checking.html)
  (2023), and Marc Huisinga's thesis and [Uniq](https://github.com/mhuisi/Uniq), whose rules for
  fields this follows and whose "further work" list was the starting point.

### Impact

Add :+1: to [issues you consider important](https://github.com/leanprover/lean4/issues?q=is%3Aissue+is%3Aopen+sort%3Areactions-%2B1-desc). If others benefit from the changes in this proposal being added, please ask them to add :+1: to it.
