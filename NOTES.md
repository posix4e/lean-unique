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

## Array elements (2026-12-02)

- **One pattern does the work.** `Array.map`, `Array.modify` and `swapAt` all compile to: read the
  slot, overwrite it with a placeholder, update the value, store it back. On a unique array the
  overwrite is in place and drops the array's reference, so the value read out is the caller's
  alone. The checker follows slots literally and needs no special knowledge of `map`.
- **Slots are identified by the index variable.** That is enough for the pattern above, where the
  same variable is used for the read and both writes. Two reads under different variables might be
  the same slot, so both become shared (`twoSlots`).
- **This is where attribute polymorphism came from.** The specialised `map` helper has no
  signature, so the checker assumes its array parameter has unique elements and records that as a
  dependency; whoever relies on it turns the dependency into a requirement on callers. Summaries
  therefore read "result's elements are unique if the argument's were", and one function serves
  both kinds of array (`put`). The thesis needed two copies of `Array.set!`; here the trusted
  operations are written once.
- **An in-place update's result is unique either way** (updated in place, or a fresh copy). What
  depends on the array having been unique is only what is known about its elements: a copy shares
  them with the original.
- **A real catch on a panic path.** `xss.swapAt! i #[]` returns the placeholder as if it were the
  row when `i` is out of bounds, and the placeholder is a shared constant. The checker rejects
  `bumpAtBang` for that; the bounds-checked `bumpAt` is accepted.
- **The compiler reuses specialisations across modules.** A fold in the test suite was compiled
  to a call to `Array.foldlMUnsafe.fold._at_.Lean.Elab.Structural.Positions.numIndices.spec_0`, a
  helper that already existed in Lean's own code. It has no summary. What saved it: a pure function
  can keep a borrowed argument only inside its result, so one returning plain data keeps nothing.
- **Contracts bind as far as the body relies on them.** Markers check only the outermost
  reference, so a declared `Array (@* T)` parameter that the body never relies on is not enforced
  on callers. Nothing unsound follows, because summaries carry what is actually true, but it is
  not what a type system would do.

## Lending, and a hole it exposed (2026-12-03)

- **With uniqueness in place, borrowing was small.** Lean's
  `@&` already says "lent". The checker only had to confirm the borrower kept nothing, and it was
  already inferring that per function. No lifetimes were needed for borrows that do not outlive
  the call.
- **Keeping a part is the case that matters.** `firstOf (xss : @& Array (Array Nat)) := xss[0]!`
  hands back a row of an array it was only lent. The array returns with one reference, so every
  check on the array passes, and the row has two. The first three commits of this repo accepted
  such programs and their markers fired: a soundness hole, found by writing the lending tests, not
  by the existing suite. The same hole existed with no call at all (`some xss[0]!`).
- **The fix:** when a reference to something held in a field or slot goes anywhere the checker does
  not follow (returned, stored, passed on), its holder is marked, and the mark travels to callers
  through the summary. For an array this costs only what was known about its elements; for a
  structure it costs uniqueness, since a `@*` field is part of that.
- **Lesson for a real design:** agreement between static verdicts and run-time markers is only as
  good as the examples. Each new feature needed its own adversarial cases.

## Closures (2026-12-03)

- **The runtime already has the rule.** Calling a closure that has one reference moves what it
  captured into the call; calling a shared closure copies the references. So a unique value
  survives capture exactly when the closure is called while it is the only reference to itself.
  No change to the runtime was needed (the thesis expected one: two code pointers per closure).
- **What had to be added:** summaries now say what a function does with a function it is given:
  call it at most once while holding the only reference, or anything else. The check then happens
  at the site that built the closure, which is the only place that knows what it captured.
- **A function that captures nothing is a hoisted constant**, shared by every use. That is fine:
  with nothing captured, only its explicit arguments matter.
- **Arguments need the same care as captures.** A function can call its callback once and still
  hand it a value it went on holding (`applyKeeping`). The summary may say "passes its parameter
  on" only when the parameter is still exactly as it arrived.
- **Not covered:** closures passed to library functions (no summaries, so always rejected when the
  closure needs anything unique), partial application of a closure, closures stored in data and
  called later.

## Placing errors, and stripping markers (2026-12-04)

- **Positions can be recovered without the compiler's help.** The checker has no positions, but it
  has names: the function whose contract broke, the user's variable, the binder that should have
  been marked. A linter runs after each command with the source and what every piece of it
  elaborated to. It finds the call of that function with that variable, or the binder, and shows
  the checker's message there (`UniqueTest/Positions.lean`). There is still one checker; this only
  decides where its message appears. It works through loops too, where the compiled code is a
  specialised helper and the user's call is all the source has.
- **What it cost to get right:** a linter cannot change the environment, and compilation can
  finish after the linter has looked. So findings stay where the checker left them and each
  command shows the ones whose declaration lies inside it.
- **It is a lookup, not a proof.** Two calls of the same function with the same variable get the
  first. A finding about a compiler temporary has no name to look up and falls back to the
  declaration. Positions on LCNF let-bindings would make all of this unnecessary.
- **Markers can be removed once proved** (`set_option unique.strip true`): the marker takes one
  reference and hands the same one back, so removing it changes nothing else. A rejected function
  keeps its markers, and claims are never removed. Off by default, because an unproved checker
  wants its run-time second line (`UniqueTest/Strip.lean` shows what goes quiet).

## Holes five to ten, all in the element rules (2026-12-04)

- **`xss[i]!` was taken to return the element.** Out of range it panics, carries on, and returns
  the type's default value, which is a shared constant. `def firstRow (xss : @* Array (@* Array
  Nat)) : @* Array Nat := xss[0]!` was accepted, and was in the accept suite; called on an empty
  array its markers fire. The second hole was this same mistake for `set!`, and the reads were
  not looked at then. Now a `[i]!` read is never known to be the element, and is never identified
  with an earlier read of the same slot.
- **How it was found:** the proof again. The model's read carries on past an out-of-range index
  with a value nothing is claimed about, so a rule that names the element could not be proved
  for it.
- **A value the checker stopped trusting was also no longer counted.** Two rows read under
  different index variables may be the same row, so both are marked shared. Shared values in a
  field or slot were skipped when asking whether their holder still has its parts to itself, so
  with one of those rows still held, the array kept its element promise and `map (bump · 0)`
  updated a row in place that a variable still referred to (`heldTwo`). Found by writing the case
  next to the fifth hole. Now such a row is remembered as one the array promised, and counts as
  held while a variable holds it.
- **What this says about the method:** "less trusted" and "less constrained" are different
  things, and the code had one flag for both.
- **An eighth and a ninth, found by generating random programs.** `scripts/fuzz` writes small
  functions over an array of rows and runs each with its two indices equal, different and out
  of range; accepted and `shared RC` printed is a hole. In 1,600 programs it found one: a row
  stored under `i`, then read under `j` and under `i` again. The guard against two names for
  one slot looked only at rows a variable was holding, not at rows known to be in a slot. After
  that fix, 2,560 programs found another: a row read and kept, then a swap. A swap loses track
  of which row is where, and the code handled that by forgetting the rows, including that one
  was held. Now a read or a store under a new index variable distrusts every row known under
  another, held or not, and after a swap or a pop the rows are remembered as "in the array
  somewhere". A third run of 2,560 is clean, which says only that this family of programs no
  longer finds anything.
- **A tenth, and a second root cause.** `let g := (cs[i]).buf; let cs := bumpCs cs`, with `cs` an
  array of structures that have a `@*` field, was accepted and its marker fires. No second index
  is involved. The checker knows what a parameter or a field is built with from its type, but an
  array element arrives with no type, so it could not tell whether `buf` was under a contract and
  assumed it was not. Now a field of a value whose constructor is unknown is treated as possibly
  under contract: while a variable holds it, its owner does not count as having its parts to
  itself. Found by following an open question in the proof session's audit of the element rules
  (does a distrusted row nobody holds still get searched for held parts: it did not).
- **The audit itself** listed three more holes in `pop`, `swap` and `push`, written against the
  commit before the ninth was fixed. All of its probes are refused now and are in the suite
  (`heldPart`, `popPush`).
- **Closures and lending: nothing.** `scripts/fuzz-calls`: 2,560 programs, about 950 accepted,
  none with a marker firing. Closures that capture arrays, called directly or by a function, once
  or twice; arrays lent to functions that hand them back alone or inside an `Option` or a pair.
  This is the largest part of the checker with no proof behind it.
- **And over arrays of structures, after the tenth was fixed, nothing.** `scripts/fuzz-rows`:
  2,560 programs, 1,216 accepted, none with a marker firing. This is the family the tenth hole
  came from, so it is a check on that fix more than a search of new ground.
- **The same hunt over structures, pairs and `Option` found nothing.** `scripts/fuzz-parts`:
  5,120 programs in two runs, about 1,280 of them accepted, none with a marker firing. The first
  run rejected 86% of what it generated and so tested little; the second generates simpler
  programs and rejects 64%. Fields are told apart by position, which is fixed, where array slots
  are told apart by a variable, which is not. That is the likely reason one family had five
  holes and the other none found.
- **A seventh, the same day and the same family.** A slot set to a shared value is remembered by
  the variable used as its index. A read under another variable that is the same slot was
  trusted (`flawedAlias`). Found by the proof: in the model, a read under another name cannot
  tell it is a different slot. Now any such read is distrusted while the array has a slot like
  that. Five, six and seven are all in the element rules that tell slots apart by index
  variable; every decision made that way is being gone through one by one.

## A fourth hole, found by the proof (2026-12-04)

- **A field given away on one path looked untouched.** `let kept := if flag then stash c.buf else
  #[]; bumpCall c.buf 0`. After the first read went to `stash`, the field's object had no variable
  holding it, only its structure, and the rule that marks a value shared when a reference leaves
  looked only at variables. The second read found the same object, releasing the structure
  released it, and it came out unique while `stash` still held it (`Counter.leak`).
- **How it was found:** while proving soundness for a model of the checker
  (`lean-unique-proof`, not yet public), the model never had this hole, so the corresponding rule
  in the real checker was read against it. No test found it. The branch is what hides it: without
  one, the compiler merges the two reads into a single variable and the old rule was enough.
- **A work budget.** Run as a built-in pass over Lean's own library, the checker spent the
  compiler's whole time allowance on two large functions. It now stops after looking at 50,000
  pieces of code in one function, says nothing about that function, and reports an error only if
  a contract depends on it.

## The same checker inside the compiler (2026-12-04)

A fork, <https://github.com/posix4e/lean4> branch `uniqueness`, carries `@*` in core and this checker
as two built-in passes. What that showed:

- **`@*` on a result type disturbs nothing.** `Array.mkEmpty`, `emptyWithCapacity` and `replicate`
  were given `@* Array α` results and all of Lean built unchanged. Lean's own suite then differs
  only in tests that pin the old behaviour (an unmarked pair of `Array.replicate` calls is no
  longer merged) or a line number.
- **Exempting unique results from merging and hoisting is about twenty lines**, in the `toLCNF`
  cache, CSE and `ExtractClosed`, and Lean already does the same for arrays marked with
  `markLinear`. With it, `twoFresh` is accepted. Cost not yet measured: code that built the same
  array twice now allocates twice.
- **A `@*` parameter starting owned in `InferBorrow` fixes the pass-through problem** for annotated
  code in five lines.
- **The checker survives the whole library.** Building Lean with itself runs it over every
  function. Two functions needed the work budget; 1,226 of 392,182 summaries (compiler-made
  helpers included) are "gave up".
- **Cost: about 12% on the library build.** 198 s and 202 s without the checker, 223 s and 225 s
  with it, each from the same starting state (Apple M5 Max).
- **Summaries derived from bodies leak into what a module exports.** Exporting all of them, in
  hash-map order, made importers rebuild when a private body changed; two of Lean's tests caught
  it. They are now exported in a fixed order and for public declarations only, as impure
  signatures are. A public function's summary still changes with its body.
- **The library gets summaries with no annotation.** `xs.reverse`, `xs ++ ys` and a unique array
  inside `Except.ok` are accepted there; they were rejected by the package. Still rejected, and
  why: `xs.filter` (its empty result is the shared constant `#[]`, which is true), `List.toArray`
  (a constructor implemented in C, not in the table), and `insertIdx!` (not yet understood).
  `qsort` is accepted since summaries say what is inside a result: its partition step returns
  the array in a pair, and the specialised helper that does so has no type to read the pair's
  constructor from, so the summary has to carry it.
- **A function's result needs a verdict per constructor.** `if ok then .ok xs else .error "bad"`
  has one branch that is a fresh object and one that is a hoisted constant. Judged as a whole the
  result is shared, and a caller could never take `xs` back out unique. Summaries now say, for
  each constructor the result can be, whether it is the caller's own and which fields it alone
  holds; a `cases` in the caller settles which applies. This is what almost every function
  returning `Except` needed.
- **Stored summaries have no version, and a stale one crashes the compiler.** Adding a field to
  the summary changed its layout. A compiler built with the new layout then read library files
  written with the old one and died with a segmentation fault, in the package (a stale test
  module) and in the fork (all of stage 2). Nothing asked for a rebuild. Anything stored per
  declaration needs to be covered by whatever invalidates `.olean` files.
- **`Array.partition` and `unzip` cannot promise unique halves, and that is true.** Both start
  from `(#[], #[])`, which the compiler turns into one constant pair holding the same empty array
  twice. A half that is never pushed to comes back as that shared array. With per-constructor
  results the checker follows the pair and still says no, correctly. Two things would have to
  change for a yes: the starting arrays must not be hoisted (they are nested inside a constant
  constructor, which the exemption for unique results does not reach), and a loop that carries a
  pair as its state needs promises about a *parameter's* fields, which do not exist yet.
- **One level in is one level short for a `for` loop that returns early.** Adding a benchmark to
  silo-os, the first loop written over a `@* Decoder` was rejected. It had a `return` inside the
  loop, and with one the loop's state is `Option result × (Decoder × Nat)`: the decoder two
  constructors down, where promises about what is inside a result go one. The same loop with no
  early return carries one pair and is accepted. It was rewritten as a recursion, as the
  test next to it already had been. Nesting the promise is the next precision step with a real
  user waiting for it.
- **Promises and conditions are paths now.** A field, then (constructor, field) steps. The loop
  that silo-os's benchmark could not use is accepted: `for x in xs do if … then return …; c :=
  c.push x`. Three things were needed beyond the paths themselves: values carry their type when
  the compiler's typed form of the code has it, so a field two levels down gets its constructor;
  call results get theirs from the callee's typed form; and a parameter passed straight on hands
  on its caller's word, because the compiler wraps the loop helper in a `_boxed` variant that
  only forwards its arguments.
- **Paths without a bound never settle on a recursive type.** The first version of this change
  was pushed after the suite, 34 mutations and 6,400 random programs all passed, and it hung on
  `def keepSome (p) : List Nat → List Nat`. A condition can reach into a parameter one step per
  round of the fixed point, and a list's tail has a tail. Nothing in the suite or the hunters
  recursed over a list or a tree; what caught it was building Lean's own library with the fork,
  an hour after the push. Conditions now reach at most four steps in (`St.maxPath`), and
  `UniqueTest/Recursive.lean` holds a filter, an append, a fold and a tree insert. The lesson for
  the method: for a change to what summaries contain, the library build is the test, and it
  comes before the commit.
- **The work budget now measures work.** With the depth bound in, the fork's library build got
  to within one function of finishing: a large one in `Lean/Elab/PreDefinition/Main.lean` ran out
  of the compiler's allowance inside the checker. The budget counted pieces of code looked at,
  which had been a fair stand-in for work until each piece began to cost more. Two guesses at
  the expensive part (types written out in the state comparison; looking inside every field of
  a wide structure at every return) changed nothing measurable. The budget now also reads the
  compiler's own count (`IO.getNumHeartbeats`) and gives up on a function after a fortieth of
  the default allowance per pass. Stage 2 builds in 209 s. How many more functions the checker
  now gives up on has not been measured.
- **Knowing types fixed the root of the tenth hole, and hid its test.** With the row's type
  known, `(cs[i]).buf` is read as the `@*` field it is. The conservative rule for an unknown
  constructor then had no test left, which the mutation check reported; one with an array built
  locally (no type to read) was added.
- **Errors about generated loops can land on the wrong command** (see README, Limits). Found by
  the hunters, which count errors by line.
- **What dropping the checks would buy: about 9%, in the best case.** Measured by editing
  compiled C by hand before building anything ([bench/](bench/README.md)). A loop that only
  writes array elements is 9% faster with the write inlined and its exclusivity check gone, and
  5 of the 9 come from the inlining, which needs no proof. A loop that only rebuilds a structure
  is 9% faster without the shared check. The copies that uniqueness contracts prevent were worth
  a factor of four or five on silo-os's decoder; the checks they would let the compiler drop are
  worth a tenth of that at most.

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
- **Path by path.** Branches are followed separately; a join point is followed once for each
  distinct state it is entered in. Precise; exponential only when many joins in a row are each
  entered in different states.

## Conservative rejections (the checker says no, nothing fires)

- `viaUnknown`: library function with no summary.
- After a value is passed to a function while another reference is kept, the checker assumes the
  callee may have kept its reference. For `Array.set!` it did not. Only one error per variable is
  reported, so this shows up as no extra noise, but it is imprecise.

## A second hole, in the trusted table (2026-12-04)

- **"Updates in place or copies, so the result is always unique" has an exception in almost every
  such operation.** Found by reading each table entry against `<lean/lean.h>` before using the
  checker on a unikernel. `Array.swapIfInBounds` and `ByteArray.set!` return their argument
  untouched when an index is out of range; `Array.set!` and `setIfInBounds` do after their panic,
  which Lean's runtime prints and survives; `ByteArray.copySlice` does when the source offset is
  past the end. A shared argument then comes back shared. The checker accepted
  `def f (xs : Array Nat) (i : Nat) : @* Array Nat := xs.swapIfInBounds 0 i` and its marker fired
  (`swapFar`, `byteSetFar` in `UniqueTest/Prims.lean`). Those results are now unique only if the
  argument was. `push`, `pop`, `uset`, `set` with a proof and `swap` with proofs have no such path.
- **`ByteArray.extract` cannot promise a unique result.** It copies into `ByteArray.empty`, a
  shared constant, and past the end it returns that constant. A slice that is always the caller's
  own copies into `ByteArray.emptyWithCapacity n` instead (`slice`).
- **The marker is blind to constants.** `dbgTraceIfShared` reports a count above one, and a
  persistent object's count is zero. So "accepted and nothing prints" is weaker evidence than it
  looks for anything that can turn out to be a constant.
- **Lesson:** the table is where the checker meets code it cannot read, and each entry needs its
  out-of-range and panic paths written down, not only the common one.

## A third hole: functions inside constants (2026-12-04)

- **A closure whose captured values are all constants is itself hoisted into a constant**, and
  the checker took constants for plain shared data unless their code was exactly "this function,
  nothing captured". `{ run := bumpWith #[1, 2], tag := 1 }` put a function that needs a unique
  argument into a structure, where no call of it is followed, and its marker fired
  (`tableHeld`). Found in a unikernel's service table, whose handler captured an empty byte array.
- **The same value from another module had no code to read at all**, so a summary now records, for
  a parameterless definition, which function it is and how many arguments it holds
  (`tableImported`).
- **Lesson:** closed-term extraction moves code into declarations the user never wrote. Every rule
  keyed on "what is this value" has to look through them.

## Claims (2026-12-04)

- **A real program has places the checker cannot follow, and refusing them all makes the
  annotation unusable there.** The unikernel keeps each connection's state in an array next to a
  service's handler, which is a function stored in a structure. A handler that needs its state
  unique is rejected outright, correctly: nothing checks the call.
- **`claim% "name" x` turns that into a run-time obligation.** Statically it yields a unique value
  and treats the claimed reference as given away, so anything else still holding the value is
  shared. At run time it is the same marker as a contract. On Lean's runtime a false claim prints;
  on a runtime where a marker that fires stops the machine, the static proof and the run-time test
  together cover the path.
- **It is shallow**, like every marker: one reference to the outermost object.

## Paths (2026-12-04)

- **Path by path is exponential on ordinary code.** A test program's `main` with forty `unless …
  do` in a row took a minute and then hit the compiler's heartbeat limit: 2^40 paths through the
  join points. Nothing about uniqueness was at stake in it; it only imported a file that used `@*`.
- **Fix: follow a join point once per state.** At a jump, the state is written out in a form that
  depends only on what the code after the join can name (the variables in scope where the join was
  declared, and its parameters) and on what they reach. A join already entered in that state is
  not entered again. `manyBranches` now checks in milliseconds. Two paths that differ in something
  later code can see are still followed separately (`spareWhenBig`, `spareWhenSmall`), and a
  budget of 200,000 jumps turns anything still exponential into an error instead of a hang.
- **For a real design:** this is where merging states at joins, or a type system that never
  enumerates paths, earns its keep.

## The module system (2026-12-04)

- **A plain package drags the compiler into every program that uses it.** A file that imports the
  checker imports `Lean`, and a non-`module` program initialises everything it imports when it
  starts, so the whole compiler is linked in. That ruled it out for a unikernel that links only
  `Init` and `Std`.
- **`meta` fixes that, and the conversion was mechanical.** Each file became a `module` with
  `public meta import Lean…` and one `public meta section` around its contents. The syntax, both
  passes, the option and the environment extension all work unchanged, from `module` and ordinary
  importers alike. The C for an importing `module` then has a run-time initialiser that reaches
  only `Init`, and it calls `lean_initialize_runtime_module`, not `lean_initialize`.
- **One declaration was out of reach until imported by name:** `getCtorLayout`, which is public
  but in a file `Lean.Compiler.LCNF` does not re-export.
- **The importing program has to be all `module`s, down to the file with `main`.** One ordinary
  file in the chain and Lean falls back to initialising every import in full.

## Compiler churn

- 2026-12-02: the whole suite passes unchanged on 4.37.0-rc1. Written against 4.36.0.

**Defects found on `secret-v1` and in the first prototype, now fixed:**

- On `secret-v1` until 2026-12-11: the `@[secret]` checker did not compare a `@pub` result with the
  body (#1); the uniqueness check accepted a program that shares a `@*` value (#7); a `@*` parameter named
  `result` was read as the function's result, so sharing the value passed to it was accepted (#7); a field of a
  secret nested in another secret was read with a double free (#9); an unused `SecretBuffer.wipe`
  was removed and two `CT.barrier64` on one value were merged (#2). All are fixed in pull
  request posix4e/lean4#2, merged 2026-12-11.
- In this package, summaries were published from a fixed point that had not settled (#8); fixed in
  pull request #10, merged 2026-12-11.

## Not done yet

Element contracts deeper than one level or on other containers; borrows that outlive a call
(lifetimes); contracts through generic containers.
