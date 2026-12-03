# Findings

A running log, kept so it can become a write-up for the Lean FRO. Everything here was reproduced on
Lean 4.36.0. Examples named in `code font` are in [UniqueTest/](UniqueTest/).

## What worked without forking Lean

- **Annotations.** `@* T` as type metadata survives in a declaration's kernel type at every
  position: binders, results, nested (`Array (@* ByteArray)`), inside function types.
- **Passes.** `@[cpass]` installs passes from an ordinary package in the base and impure phases.
  It needs no `meta` or `module` setup in a plain package.
- **Reporting.** `logError` from inside a pass lands on the declaration's name and is captured by
  `#guard_msgs`. Throwing instead marks the definition noncomputable and the error can be swallowed
  inside a `noncomputable section`.
- **Per-declaration data across batches and modules.** A persistent, `.sync` environment extension
  with a replay function, copied from the compiler's own `impureSigExt`, works under asynchronous
  elaboration. Imported summaries drive `viaCall`, `viaPlain` and `viaIdent`.

## What the compiler does that a uniqueness design has to face

1. **Custom annotations do not reach the compiler.** Lowering strips all type metadata except
   `borrowed`. This prototype reads contracts from the environment and re-expresses them as marker
   calls. A real implementation wants the annotation to survive into LCNF.

2. **A program that uses everything once can still copy.** `ident xs := xs` keeps `xs` borrowed and
   returns a second reference; a caller whose own parameter is borrowed cannot release the first, so
   the next in-place update copies. Use-counting before reference counting is inserted is therefore
   unsound. This is why the checker runs after `explicitRc`. Marking the caller's parameter `@*`
   makes it owned, and then the same code is fine (`viaIdent`).

3. **Call sites disappear.** Small functions are inlined, any function with an unused parameter
   becomes a wrapper around `f._redArg`, and loops become specialised helpers. A contract has to
   travel with the code (markers here) or be re-established for compiler-made helpers (inferred
   summaries here). Both were needed.

4. **Fresh is not always fresh.**
   - Identical expressions are merged, during lowering and again by CSE. In `twoFresh`, two
     separately written `Array.replicate n 0` are one array, and the marker fires. The first version
     of this repo's own test driver fell into this: thirteen calls to `mk n` became one array.
   - Literals and other closed expressions become persistent constants shared by every call
     (`literal`).
   - A definition with no parameters is one shared value (`constant`).

   The checker reports what the compiled code does, which is right but surprising. A real
   implementation probably wants unique-typed expressions exempt from merging and hoisting.

5. **The library is opaque to an outside checker.** Bodies in the impure phase are not kept across
   modules, so summaries cannot be computed after the fact for Lean's own library. Everything from
   it is "no promise" unless listed in the trusted table (`viaUnknown`). Summaries have to be
   produced when the library itself is compiled.

6. **No source positions after lowering.** Errors can point at the declaration and name a binder,
   nothing finer, and sometimes name a compiler temporary.

7. **The useful internals are private.** `InferBorrow`'s ownership reasoning cannot be called from
   outside; the checker reads its results (the final borrow flags) instead.

## Structures (2026-12-02)

- **Field annotations survive** in the constructor's type, so `buf : @* Array Nat` needs no new
  syntax or storage.
- **The rule that worked:** a `@*` field is held by its structure alone *when the structure is
  unique*. Building a structure from a non-unique value for a `@*` field is allowed; the result
  just cannot count as unique (as in Huisinga's thesis). This keeps existing code compiling.
- **`{ c with buf := c.buf.push v }` compiles to:** read the field, `inc` it, `reset` the
  structure, update, `reuse`. The checker follows that literally: releasing the last reference to
  a structure nobody else holds releases its fields.
- **Uniqueness has to be deep in one direction.** A structure whose `@*` field is also held by a
  local variable has exactly one reference to itself, and the run-time marker passes, but handing
  it to a function that updates the field copies silently (`Counter.keepBuf`). The checker rejects
  it; the marker cannot see it. Deep run-time probes would need a probe that borrows its argument.
- **A one-field structure is its field at run time.** The compiler removes the wrapper, so
  `structure Plain where buf : Array Nat` with `p : @* Plain` makes `p.buf` unique whether or not
  the field is marked. A type-level rule and the run-time truth differ here; the checker follows
  the run time.
- **Types are gone by the time the checker runs** (`obj` everywhere). Field contracts are found
  from constructor names in the code, from `cases`, and from the kernel types of parameters and
  callees. Compiler-made helpers have no kernel type, so structures passing through them lose
  their field contracts.

## Design choices made here, and what they cost

- **Markers are real calls** to `dbgTraceIfShared`. Benefit: the contract has a run-time reading, so
  the checker can be tested against the truth. Cost: one call per `@*` binder in compiled code.
  They could be stripped once proved.
- **`@*` makes a parameter owned.** This follows from the marker consuming it, and it is also what
  makes `viaIdent` work.
- **Unannotated functions are inferred, silently.** `needsUnique`-style requirements propagate
  through functions with no contract and surface at the first caller that cannot meet them, or at
  the first function that has a contract and does not mark the parameter. Open question: should a
  user-written function that needs a unique argument be made to say so?
- **Path by path.** Branches and join points are followed separately instead of merging states.
  Simple and precise; exponential in the worst case.

## Conservative rejections (the checker says no, nothing fires)

- `viaUnknown`: library function with no summary.
- `mapBump` on a unique outer array: `Array.map` takes each element out before calling the
  function, so elements are unique at run time. Expressing that needs contracts on elements.
- After a value is passed to a function while another reference is kept, the checker assumes the
  callee may have kept its reference. For `Array.set!` it did not. Only one error per variable is
  reported, so this shows up as no extra noise, but it is imprecise.

## Compiler churn

- 2026-12-02: the whole suite passes unchanged on 4.37.0-rc1. Written against 4.36.0.

## Not done yet

Contracts on container elements; attribute polymorphism; closures; an
early, source-level pass for better messages; a borrow layer on `@&`; stripping proved markers.
