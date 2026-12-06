<!--
Draft of an issue for leanprover/lean4. Not filed. The "Community Feedback" section is empty on
purpose: it is to be written after the discussion on Zulip that the template asks for.
Title: RFC: uniqueness annotations (`@* T`)
-->

### Proposal

A design for uniqueness annotations on signatures, checked by the compiler, offered as input to
the design work the roadmap schedules for this period:

```lean
def Buf.put (b : @* ByteArray) (x : UInt8) : @* ByteArray := b.push x

def twice (b : @* ByteArray) : ByteArray × ByteArray := (b.put 1, b.put 2)
-- error: `Buf.put` needs `b` unique (`@*`), but in `twice` the value passed may have another reference
```

Lean already updates an array in place when it holds the only reference. That is an
optimisation, and nothing tells the programmer when it copies instead. `@*` makes it a contract.
"Uniqueness annotations" are on the FRO's
[roadmap](https://lean-lang.org/fro/roadmap/y4-1/) for this period as design work, with
implementation to start in 2027. This is one complete design with a working implementation, so
that the discussion has something to measure against. It is not proposed for merging as it is: a
fork at `nightly-2026-12-05`, branch
[`uniqueness-v2`](https://github.com/posix4e/lean4/tree/uniqueness-v2) of `posix4e/lean4`, which
builds the compiler and the library with the array primitives annotated. The same change as
a short series of reviewable commits is branch
[`uniqueness-pr`](https://github.com/posix4e/lean4/tree/uniqueness-pr), and
[`tests/elab/unique_example.lean`](https://github.com/posix4e/lean4/blob/uniqueness-pr/tests/elab/unique_example.lean)
there follows one program from a silent copy to a checked contract. Its design note is
[`doc/dev/uniqueness.md`](https://github.com/posix4e/lean4/blob/uniqueness-v2/doc/dev/uniqueness.md),
and what it found on the way is in the
[write-up](https://github.com/posix4e/lean-unique/blob/v2-docs/WRITEUP.md).

**The annotation**

- `@* T` on a parameter: the caller passes a value with exactly one reference, and gives it up.
- `@* T` on a result: the function returns one.
- `@* T` on a structure field or a type argument (`Array (@* Row)`): what the holder holds is
  unique whenever the holder is. A mark on a part implies the mark on its holder.
- `@*? T`: unique if the caller's `@*?` arguments were. For operations that must go on accepting
  shared values: `Array.push (a : @*? Array α) (v : α) : @*? Array α`.
- `claim% "name" e`: `e` is unique, without proof. The only unchecked escape; it keeps a run-time
  test in every build.
- `@[unique_prim]` on a primitive: its signature is its whole contract, taken on trust as the
  code of an `extern` is. 27 primitives of `Array`, `ByteArray` and `String` carry it in `Init`.

**The rules**

1. Contracts are declared. Nothing is inferred across a declaration the user wrote: an
   unannotated function's result is not unique, and a body that needs a parameter unique must
   mark it. A type the elaborator infers never carries a mark.
2. One fact is inferred and exported per parameter: the function keeps no reference to the
   argument. It is what lets a read such as `b.size` leave `b` unique.
3. `T` may stand where `@* T` is not asked for; `@* T` is asked for only at a `@*` parameter, a
   `@*` result, and a `@*?` position whose promise a caller relies on. Passing a value to a
   `@*` parameter gives it up.
4. A function that is `@[inline]`, `@[specialize]` or has an instance parameter is checked where
   it is used. Every other function is opaque to its callers, whatever its size.
5. A plain `xs[i]` that is kept makes the elements of `xs` shared. An element leaves a unique
   array through a read followed by a store to the same slot, which is what `Array.modify`,
   `mapM` and `swapAt` compile to. Slots are not told apart by index.
6. A captured value has escaped. Recursive types are not tracked.
7. The marks of a definition are recorded beside it. The type the environment holds has none, so
   type checking, unification, tactics and theorem statements never see one.

**Where it is checked.** At the end of the mono phase, on typed code, before reference counting
is inserted and before closed terms are hoisted. The check counts, for each tracked value, how
many live variables hold it. It rests on three properties of the passes that follow, each tested
on compiled code: a value is released where it is first dead; an argument passed to an owned
parameter is not incremented when it is dead after the call; and a parameter the check takes to
be released at its last use is owned, which borrow inference has to be told.

  - **User Experience**: A program that depends on updating in place can say so, and is told at
    compile time when it does not hold. The error is placed at the call. Annotating
    costs nothing on two benchmarks (`qsort` +0.07% instructions, `unionfind` unchanged,
    annotated against plain) and 2.1% on the decoder benchmark of a real program, where checked
    code no longer inlines small functions for their size. It gains nothing in speed: the gain
    is that a copy cannot appear silently. A
    debug option keeps a run-time test for every contract.

  - **Beneficiaries**: Code whose performance rests on arrays and byte arrays being updated in
    place: parsers, encoders, numerical kernels, systems code. Programs that write no annotation
    are compiled to the same C as before: the C of the standard library is identical in every
    module the change does not edit, and that of all 36 files of `tests/compile_bench`.

  - **Maintainability**: The check is about 2,500 lines under `Lean/Compiler/LCNF/Uniqueness/`
    and touches the compiler in these places, each of which exists because a test failed without
    it:
    - `cse` and the `toLCNF` cache do not merge two calls with a `@*` result, in checked code.
    - `extractClosed` does not hoist a value a verdict relied on.
    - `floatLetIn` does not move a read of a reference past a contract marker.
    - `reduceArity` leaves a declaration with marks alone.
    - `inferBorrow` keeps owned the parameters the check took as released at their last use.
    - In checked code the compiler does not inline a function because it is small, and the
      settings that steer inlining and specialisation are at their defaults, so that no option
      changes a verdict.
    - `simp`, `elimDeadBranches` and `JpCases` see through contract markers.
    - `addDecl` records the marked signature and stores the type without marks.

    What it costs to maintain is that these passes now have a property to keep. The fork tests it
    with 10,000 generated programs compiled three ways each, in a debug build and as a normal
    build, with a run-time marker as the oracle; with the first prototype's suite; and by
    comparing the C of the whole library with the unmodified compiler's.

**What it costs**

- Compile time for code that writes no annotation: +0.5% instructions on a module of proofs,
  about +1% on modules of code (+1.3% on `Lean.Meta.SynthInstance`). The largest piece, 0.3, is
  an analysis that runs on every function because a caller in another module may need its
  answer.
- A stage0 update, since `Init` uses the syntax.

**What is open**

- There is no soundness proof of this check. An earlier prototype has a machine-checked proof of
  a model of a different check, over reference-counted code; its checker was run over what this
  one accepts and found one hole, since fixed.
- Diagnostics: the intermediate code has no source positions. The elaborator records where a
  declaration names a function that has a contract, and an error is reported there; where it
  names the function several times the first place is shown and the message says so. Under
  separate compilation the check runs in `leanir` and has no position.
- Closures called once, recursive types, and which polymorphic functions may be instantiated at
  a unique type.
- References and tasks: `IO.Ref.swap` has no contract, so a reference cannot hold a unique value
  and give it back.
- A unique state in a monad cannot be read with `get`.
- Two reads (`Array.get!Internal` and its borrowed twin) and the two halves of taking an element
  out are still named in the checker: no signature can describe them yet.
- Whether an explicit `@[inline]` should be allowed to change a verdict. Here it is, and 521 of
  10,000 generated programs are accepted only with it. A contract written on an `@[inline]`
  function is checked at its definition only where the code kept for it can be judged before any
  use (no function or instance among the parameters, no loop or `map` inside).
- This design does not remove any run-time exclusivity check. The measurement in
  [#13180](https://github.com/leanprover/lean4/pull/13180) suggests the gain would be small.

### Community Feedback

### Impact

Add :+1: to [issues you consider important](https://github.com/leanprover/lean4/issues?q=is%3Aissue+is%3Aopen+sort%3Areactions-%2B1-desc). If others benefit from the changes in this proposal being added, please ask them to add :+1: to it.
