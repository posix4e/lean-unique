# Uniqueness annotations for Lean 4: what a second prototype found

This is a report on a prototype, written for the people who will design the real feature. The
Lean FRO lists "uniqueness annotations" among the compiler items of its
[roadmap for September 2026 to February 2027](https://lean-lang.org/fro/roadmap/y4-1/), as
design work for that period. Nothing here is meant to be merged as it is.

The prototype is a fork of the compiler at `nightly-2026-12-05`: branch
[`uniqueness-v2`](https://github.com/posix4e/lean4/tree/uniqueness-v2) of `posix4e/lean4`. Its
design note, with every number below and how it was obtained, is
[`doc/dev/uniqueness.md`](https://github.com/posix4e/lean4/blob/uniqueness-v2/doc/dev/uniqueness.md)
on that branch. The fork builds itself and the standard library, with the array primitives
annotated in `Init`. The same change as a short series of reviewable commits is branch
[`uniqueness-pr`](https://github.com/posix4e/lean4/tree/uniqueness-pr). The quickest way in is
[`tests/elab/unique_example.lean`](https://github.com/posix4e/lean4/blob/uniqueness-pr/tests/elab/unique_example.lean),
one program followed from a silent copy to a checked contract.

It replaces an earlier prototype, the Lake package in this repository, which checked uniqueness
after reference counting had been inserted. That one is kept as a test oracle. What it taught is
in section 6, and its own notes are in [NOTES.md](NOTES.md).

## 1. What was built

```lean
def Buf.put (b : @* ByteArray) (x : UInt8) : @* ByteArray := b.push x

def twice (b : @* ByteArray) : ByteArray × ByteArray := (b.put 1, b.put 2)
-- error: `Buf.put` needs `b` unique (`@*`), but in `twice` the value passed may have another reference
```

- `@* T` on a parameter is the caller's obligation, on a result the function's promise, on a
  structure field or a type argument a statement about what the holder holds.
- `@*? T` is the conditional form, "unique if the caller's argument was". It is what a library
  operation needs that must go on accepting shared values:
  `Array.push (a : @*? Array α) (v : α) : @*? Array α`.
- `claim% "name" e` asserts uniqueness without proof. It is the only unchecked escape, and it
  keeps a run-time test in every build.
- Contracts are declared. Nothing is inferred across a declaration the user wrote, with one
  exception: one bit per parameter, "this function keeps no reference to this argument", which
  is what lets `b.size` leave `b` unique.
- The check runs at the end of the mono phase, on typed code, before reference counting is
  inserted and before closed terms are hoisted. It counts, for each tracked value, how many live
  variables hold it.
- 27 primitives of `Array`, `ByteArray` and `String` state their contracts in `Init` and are
  marked `@[unique_prim]`: the signature is the contract, taken on trust as the code of an
  `extern` is.

A debug option keeps a run-time marker for every contract, so a value wrongly taken to be unique
prints a line when the program runs. That is the oracle everything was tested against: no
accepted program may print it.

## 2. Findings about the compiler

These are the things a design has to face whatever its rules are. Each was found by a test
failing, not by reading.

**A mark cannot live in the type.** The first build kept `@*` as metadata in the declared type,
as `@&` is kept. With marks on the array primitives, the C of 28 library modules that write no
annotation changed, and marks turned up in the statements of library theorems. The chain is: a
marked function used as a value is no longer syntactically equal to itself unmarked; unification
takes a different path and draws a different number of fresh names; and the order in which the
compiler emits join points (`bindCases` in `ToLCNF`) and reference-count decrements (`explicitRc`)
depends on those names. The instructions were the same and only the order of variables differed,
but "identical output for code that does not use the feature" was gone. Erasing the mark at each
place where a type is inferred reduced the damage and did not end it. The marks are now recorded
beside the declaration and the type the environment holds has none. After that the library's C
is identical to the baseline's in every module the fork does not edit.

**The debug build is not the code that ships.** A run-time marker returns its argument, and that
alone makes the parameter owned. Borrow inference, left to itself, borrows a `@*` parameter that
is only read from, so the caller holds the value for the whole call and an element read out of
it has two references. Every test ran the debug build and none could see this. It was found by
running the first prototype's proved checker over the code of a normal build. The generated
programs are now also run as a normal build with hand-written markers.

**The optimiser moves what the check depends on.** `floatLetIn` pushed the slot overwrite of
`Array.map` below the use of the element, and pushed the last read of an array below a contract
marker. In both the contract held in source order and was broken by the move. Common
subexpression elimination and the `toLCNF` cache merge two identical allocations into one value.
`extractClosed` hoists an allocation into a shared constant. `reduceArity` drops parameters a
contract speaks of by position. Each needed a rule.

**Small functions leak their bodies.** The compiler inlines any function of size at most
`compiler.small`. An unannotated one-line helper was then transparent to its callers, and a
two-line one was not: 121 of 10,000 generated programs changed verdict when the threshold was
raised, and with it at 0 `xss.map (f · 0)` was rejected, because the placeholder `Array.map`
stores in a slot was a constant the compiler no longer expanded. In checked code the compiler now
expands only what the source says to expand, and the settings that steer inlining are pinned.
No verdict changes with the threshold any more.

**"Always inlined" is not always.** A recursive `@[inline]` function is never expanded. Nothing
judged its body, so a caller could pass it a value it still held and the body could hand that
value to a `@*` function: accepted, and the marker fired. 60,000 generated compilations had
passed with this present, because no generator writes that shape.

**Markers hide constructors.** A marker is an opaque call. After inlining it sat between the pair
a monadic action returns and the `cases` that takes it apart, and an annotated benchmark ran 75%
slower than the same source without the mark. Three changes to `simp`, `elimDeadBranches` and
`JpCases` removed that.

**A promise is not a demand.** The record of "declarations that ask for a unique value" first
included any declaration with a mark in its type. With `Array.push` annotated, that made most of
the library checked code. Only a `@*` parameter, or code that asks, makes a caller checked.

**The library has to be compiled by the compiler under test.** Facts the fork stores for library
functions were wrong for functions implemented in C, and nothing showed it until the library
itself was built by the fork.

## 3. Rules that held up

- **Counting holders** among live variables, with one token per tracked value and one child per
  type argument and per `@*` field. No paths into values and no per-constructor verdicts.
- **No slot tracking.** One position stands for everything an array holds. A plain `xs[i]` that
  is kept makes the rows shared. The one idiom recognised is a bounds-proved read followed by a
  store to the same array at the same index variable, which is what `Array.modify`, `mapM` and
  `swapAt` are inlined to.
- **`@*?`** for operations that accept shared and unique values alike.
- **Loops as fixed points** over the entry state of the helper the compiler made for them, with
  no fuel: the limit on how deep a loop may nest tracked values is read from its types.
- **Checked where it is used** for `@[inline]`, `@[specialize]` and functions with an instance
  parameter, with the body followed wherever a call stays a call.
- **Contracts through definitions**: one mark on the state type of a `StateM` gives every
  function in the monad a checked contract.

## 4. Results

All on the final commit, against a library compiled by the fork itself.

| | |
|---|---|
| Generated programs, debug build: 30,000 compilations | no accepted program prints the marker |
| The same as a normal build | no accepted program prints the marker |
| Verdicts that differ at `compiler.small` 0 or 50 | 0 of 10,000 programs |
| First prototype's suite: 73 runs, the marker fires in 57 | all 57 have a static error |
| Definitions against the first checker | 140 both accept, 84 both reject, 16 now rejected, 18 now accepted |
| Library C against the unmodified compiler | identical in 2,838 of 2,864 modules; of the 26 others, 21 are files the fork edits and 5 read a compiler structure that gained a field |
| `tests/compile_bench`, 36 files | identical C |
| Test suite | 5,136 of 5,138; the two failures also fail on the unmodified compiler |
| Types in the library that hold a mark | none |

Cost, in instructions:

| | unmodified or plain | fork or annotated | |
|---|---|---|---|
| `qsort 400`, annotated against plain | 15,716,326,876 | 15,726,725,353 | +0.07% |
| `unionfind 3000000`, annotated against plain | 24,788,196,284 | 24,788,197,156 | +0.000004% |
| compiling `Init.Data.Array.Lemmas` | 38.76 G | 38.96 G | +0.5% |
| compiling `Lean.Elab.Do.Legacy` | 29.66 G | 29.98 G | +1.1% |
| compiling `Lean.Meta.SynthInstance` | 12.78 G | 12.94 G | +1.3% |

Annotating gains nothing in speed: the gain is that an update in place cannot silently become a
copy. On these two benchmarks it also costs nothing. On silo-os (below) it costs 2.1%: its
decoder benchmark runs 758.2 M instructions annotated and 742.8 M with every mark removed, both
built by this compiler, in part because checked code does not inline small functions for their
size, so that no threshold decides a verdict. Compile time is the one cost to code that writes no annotation,
half a percent on proofs and about one percent on code. Sampled by instruction with call graphs,
the 1.3% of the heaviest module is mostly accounted for: 0.3 is an analysis that runs on every
function because a caller in another module may need its answer, 0.2 is finding out whether a
definition asks for a unique value at all, 0.1 is removing marks from the function types the
elaborator infers, 0.1 is looking for marks in each declared type. An earlier state cost 3.2%
there; most of that was the same work done again for every definition, because each is compiled
on an environment branch of its own and the check's caches did not outlive the branch.

For comparison, the Lean team's own static uniqueness analysis
([leanprover/lean4#13180](https://github.com/leanprover/lean4/pull/13180), closed unmerged)
reports 0.4% and 1.1% fewer instructions on two real programs from removing run-time exclusivity
checks.
This prototype removes none. The first prototype measured single-digit percent on two loops
written to show the effect; that measurement had faults and should not be quoted beyond that.

Nine signatures had to be written in the first prototype's suite of about 250 definitions to
get back what it had inferred. That is the measured price of inferring nothing across
declarations. (Measured before size-based inlining was switched off for checked code, which
turned one more accepted definition into a rejected one.)

### On a real program

[silo-os](https://github.com/posix4e/silo-os) is a unikernel written in Lean whose wire decoder
keeps one growing buffer per connection. With this compiler:

- The decoder path (five files, 290 lines) needed three source changes: one import removed, one
  buffer started from `ByteArray.emptyWithCapacity 4` where it had started from the shared
  constant `ByteArray.empty`, and one result type marked `@*` that the first prototype had
  inferred.
- Its benchmark shows what a contract protects. Appending 64 KiB in 17 pieces to the buffer takes
  4.8 µs when the buffer is held once and 16.1 µs when a second reference exists and each append
  copies what came before.
- The decoder's loop, written as a `for` with an early `return`, is rejected, and rightly: the
  compiled loop takes a second reference to the decoder before each call. It stays a recursion.
- The rest of the package, 18 executables and its proofs, builds with no other change, and its
  tests pass.
- It found a fault in the check that no test had: its service is a constant whose type mentions a
  structure with a single `@*` field, and such a structure, being represented by its field, was
  read as marked wherever its type was written. A declaration with no mark in it had a contract
  nobody had declared.
- Handing a buffer to a device instead of copying it was tried on the same package (branch
  `direct-memory`): one step of its virtqueue driver written four ways. The contract is on an
  `@[extern]` declaration, `Hw.lend (buffer : @* ByteArray)`, and the check followed it with no
  change; reading, writing, keeping or lending a buffer again after the device has it is refused
  at compile time. In cycles per packet, writing the queue's tables properly, which needs no
  annotation, saved 42 to 46%; lending the buffer saved a further 5 to 13% on a send and at most
  6% on a receive. The device was a function in the same process and the buffers were ordinary
  heap objects, so this says what the copies cost the driver and nothing about a real device.

## 5. What is not known

- **No proof.** The first prototype has a machine-checked soundness proof of a model of its
  checker. This one has none. The proved checker was run over what this check accepts, as a
  second opinion: on the test file it refuses 12 declarations this check accepts, each of a kind
  its model cannot express (arrays of structures, a state monad, a type with a `@*` field of its
  own type), and none of them prints the marker when run. It found one real hole, described in
  section 2.
- **`secret-v1` defects.** The five defects above (lean-unique #1, #2, #7, #9) were found on the
  published branch and were fixed in pull request posix4e/lean4#2, merged 2026-12-11.
  In the first prototype, summaries were published from a fixed point that had not settled
  (lean-unique #8); fixed in pull request lean-unique #10, merged 2026-12-11.
- **13 of 10,000 generated programs** are accepted with nothing inlined and rejected with
  `@[inline]` on every helper. All 13 were read and are one pattern: an element is named, the
  array is updated in place, and a field of the element is read afterwards. Without inlining the
  compiler moves that read before the update, and the alias is dead in time. Both verdicts are
  sound.
- **Diagnostics.** The intermediate code has no source positions. The elaborator records where a
  declaration names a function that has a contract, and an error about a call is reported there.
  Where the declaration names the function several times, the first place is shown and the
  message says so and names the variable passed; which call it is cannot be told. Under
  `compiler.postponeCompile` the check runs in `leanir` and the message has no position at all.
- **Contracts on `@[inline]` functions.** Such a function is judged where it is used. Its own
  contract is also checked at its definition, but only where the code the compiler keeps for it
  can be judged before any use: no function or instance among its parameters, and no loop or
  `map` inside. Elsewhere a wrong contract shows only at the uses. Of 10,000 generated programs,
  521 are accepted only with `@[inline]` on their helpers.
- **Closures.** A captured unique value has escaped. A closure called exactly once could keep it.
- **Recursive types.** `List (@* T)` and trees are not tracked.
- **Polymorphism.** Type variables of an ordinary polymorphic function are instantiated without
  marks, and nothing checks that a function uses a value of type `α` once.
- **References and tasks.** A value read or swapped out of an `IO.Ref` is shared, since `swap`
  and `modify` have no contract. A value that comes back from a task is shared, and at run time
  the runtime never updates such an object in place anyway.
- **`get` on a unique state** is rejected, since the monad still holds the state. Every use has
  to become a function applied to the state.
- **A `for` loop with an early `return`** hands back every mutable variable, so a variable given
  to the call the `return` depends on is still held at that call.
- **What a signature cannot say.** A read that may return a default value held elsewhere
  (`Array.get!Internal`) is still named in the checker, and so are the two halves of taking an
  element out.
- **`extern`, `implemented_by`, `unsafe`.** A signature on an `extern` is trusted.
  `implemented_by` requires both functions to have the same marks. `unsafeCast` is a function
  like any other: what it is given has escaped.
- **Stack allocation and recursive join points** were counted, not built: 1.4% of constructor
  allocation sites in the library never leave their function, and 8,996 loop helpers call
  themselves in tail position from one call site.

## 6. What the first prototype taught

- Ten soundness holes, none found by its hand-written suite. Four share one root cause, two
  names for one array slot: rules that told slots apart by index were the fragile part, and no
  other system I know of does that.
- A verdict computed after reference counting depends on borrow inference, reset and reuse, and
  constant hoisting. About twenty of its examples had a verdict that was a property of the
  compiled code and not of the program.
- Summaries inferred from bodies had to be rich, and needed a depth bound and a work budget.

## 7. Relation to earlier work

Marc Huisinga's thesis proposes uniqueness attributes for Lean 4 and checks them on a model
without reference-count instructions; as I read it, elements leave an array through a swap-style
primitive. This prototype agrees on checking before reference counting. It differs in keeping an
element read that is followed by a store to the same slot, in the conditional form `@*?`, in
marks on fields and type arguments, and in being tested against run-time markers on compiled
code. I have not checked these differences against the thesis line by line.

`Array.markLinear` is the run-time counterpart: it aborts when a marked array is copied. It is
not applied automatically here, because its mark stays on the object for good and a value that
was `@*` for part of its life may later be shared legitimately.

## 8. What removing the run-time check *is* for: secrets (`@[secret]` on `@*`)

On ordinary arrays, eliding `!lean_is_exclusive` buys single-digit percent at best. On
cryptographic values (Winnow and Silo's `SecpCt` curve code), reference counting fails in a
different way: `lean_dec_ref` frees only when `m_rc` reaches zero (so an accidental second
reference silently defers wiping), the cold `!lean_is_exclusive(b)` allocation branch spills 2 to
32 secret limbs onto the System V x86-64 stack across `lean_alloc_ctor` and emits 125 `lock`
decrements, and Clang `-O3` dead-store elimination deletes plain `memset` before `free`.

Branch `secret-v1` layers `@[secret]` on top of `uniqueness-v2` without burdening plain `@*`:

```lean
@[secret]
structure Fe where
  a0 : UInt64
  a1 : UInt64
  a2 : UInt64
  a3 : UInt64

@[secret] def feAddInPlace (a : @& Fe) (b : @* Fe) : @* Fe := ...  -- 0 branches, 0 calls, 0 spills
@[secret] def feMul (a b : @& Fe) : @* Fe := ...                   -- alloc hoisted before limb loads
@[secret] def feSqr (a : @& Fe) : @* Fe := feMul a a               -- lends `a` twice: 0 inc, 0 dec

@[secret] def badShared (x : Fe) : UInt64 := x.a0
-- error: parameter `x` of `@[secret]` type `Fe` in `badShared` must be marked `@*` (unique owner)
-- or `@&` (non-escaping borrow); shared reference-counted `@[secret]` values are forbidden
```

The uniqueness checker is meant to reject sharing a secret; until 2026-12-11 it accepted a program
that shares a `@*` value (lean-unique #7). In the cases tested, drops of a whole owned
secret emit `lean_wipe_free_ctor` (`memzero_explicit` + `lean_free_small_object` with zero
refcount checks). Until 2026-12-11 the branch had five known defects: the `@[secret]` checker did not
compare a `@pub` result with the body or check functions without `@[secret]` (lean-unique #1);
the uniqueness check skipped a marker whose name it could not read (#7); a `@*` parameter named
`result` was read as the function's result, so sharing the value passed to it was accepted (#7); reading a field of a
secret nested in another secret was a double free (#9); and an unused `SecretBuffer.wipe` was
removed by the compiler and two `CT.barrier64` on one value were merged (#2). All five were fixed in
pull request posix4e/lean4#2, merged 2026-12-11. Still open after it: four gaps in the
`@[secret]` checker (results of `@[secret]` calls used outside `@[secret]` code, taint through
callees it does not know, type-directed taint of fields, closures), a projection out of a unique
secret still emits a reference-count increment, the uniqueness check has no soundness proof,
and the fork has no CI (#3). Since posix4e/lean4#4 (merged 2026-12-11) a verifier runs after reference counting, and a
false `claim%` is a compile error where the compiler can see it and stops the program where it cannot. In-place `reset`/`reuse`
elides `isShared` and its cold allocation path, and
`LEAN_SECRET_FN_ATTR` sets per-function `no-sse,no-mmx` / `+nofp+nosimd` and
`zero_call_used_regs("used")`. Full examples and x86-64 `-O3` assembly measurements are on the
[secrets page](docs/secret.html), with a hand-written mock-up of a planned lifted-assembly and
`leancov` workbench in [docs/inspector.html](docs/inspector.html) and the cross-project Lean FRO Y4-1 (2027)
plan in [docs/roadmap.html](docs/roadmap.html).

## 9. Reproducing

```sh
git clone -b uniqueness-v2 https://github.com/posix4e/lean4 && cd lean4
cmake --preset release && make -j$(nproc) -C build/release
build/release/stage1/bin/lean tests/elab/unique_check.lean       # the rules, accepted and rejected
python3 script/uniqueness/hunt 1 20 100                          # the generated programs
HUNT_MARKERS=manual python3 script/uniqueness/hunt 1 20 100      # the same as a normal build
```
