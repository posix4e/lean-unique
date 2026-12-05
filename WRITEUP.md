# Uniqueness annotations for Lean 4: what a prototype ran into

*Draft, December 2026. For the Lean FRO compiler team, ahead of the uniqueness-annotations design.*

I built a checker for Clean-style uniqueness annotations as an ordinary Lake package, with no fork
of Lean, to find out what such a design meets in the real compiler. This note is the result. The
code and every example named below are at <https://github.com/posix4e/lean-unique>.

It is a prototype and I am not proposing it as the feature. Nothing in it is proved sound, and
ten soundness holes were found and fixed along the way (section 5). It has been used on one real
program, a unikernel, where it found copies that were happening (section 4). What I think is useful to you is the
list of things the compiler does that any design will have to answer.

## 1. What was built

`@* T` marks a value with exactly one reference. On a parameter it is the caller's obligation, on
a result the function's promise. It is type metadata, like `@&`, so the kernel is untouched.

```lean
def bump (xs : @* Array Nat) (i : Nat) : @* Array Nat := xs.set! i 0

def twice (xs : @* Array Nat) : Array Nat × Array Nat := (bump xs 0, bump xs 1)
-- error: `bump` needs `xs` to be unique, but `xs` is used again afterwards, so a second
-- reference to it is kept
```

It covers arrays, structures with `@*` fields, arrays with `@*` elements, `for` loops, `map` and
`modify`, lending through `@&`, and closures that capture a unique value.

Three mechanisms carry it:

- **Markers.** Before optimisation, each `@*` binder gets a call to `dbgTraceIfShared`. The marker
  travels with the code through inlining and specialisation.
- **A checker after `explicitRc`.** It follows every reference through `inc`, `dec`, calls and
  constructors, and proves each marker's argument holds the only reference.
- **Inferred summaries.** Every function, annotated or not, gets one: what it needs unique, whether
  its result is, what it keeps of what it was lent.

Because the markers are real calls, the checker can be tested against the truth: if it accepts a
program and a marker prints `shared RC`, it is wrong. The suite checks that in the interpreter and
in native code, and a mutation script removes thirty-four rules one at a time to confirm each
is covered.

## 2. What the compiler does that a design has to face

Each item has a reproduction in `UniqueTest/`; the example's name is in brackets.

1. **Using every value once does not prevent a copy.** [`viaIdent`, and the `caller` example in the
   README] `def ident xs := xs` keeps `xs` borrowed and returns a second reference. A caller whose
   own parameter is borrowed cannot release the first, so the next `push` copies. A linear or
   affine check on the source, or on LCNF before reference counting, accepts this program. I had
   that design first and it was unsound. The check has to see the `inc`s and `dec`s, or borrow
   inference has to own a parameter that is returned.

2. **Call sites do not survive.** Small functions are inlined, a function with an unused parameter
   becomes a wrapper around `f._redArg`, and loops become specialised helpers with no signature.
   "Check the contract at the call" has no stable place to happen. I needed both a way for the
   contract to travel with the code and inference for compiler-made helpers.

3. **Fresh is not always fresh.** [`twoFresh`, `literal`, `constant`] Identical expressions are
   merged during lowering and again by CSE, so two separately written `Array.replicate n 0` are one
   array. Literals and closed terms become persistent constants. My own first test driver called
   `mk n` thirteen times and got one array. A checker that tells the truth about compiled code
   rejects programs that look fine. A design probably wants unique-typed expressions exempt from
   merging and hoisting.

4. **Custom annotations do not reach the compiler.** `toLCNFType` strips all metadata except
   `borrowed`. I read contracts from the kernel type and re-expressed them as marker calls.

5. **Types and positions are gone where the truth is.** After `explicitRc` everything is `obj`, and
   LCNF carries no source positions. Errors can name a declaration and a binder, no more. Field
   contracts had to be recovered from constructor names and kernel types, and are lost through
   compiler-made helpers.

6. **The library cannot be summarised from outside.** [`viaUnknown`] Impure bodies are not kept
   across modules, so a package cannot compute summaries for `Init` or `Std` after the fact.
   `xs.reverse` on a unique array is rejected although it updates in place. Summaries need to be
   produced when the library is compiled. Related: the compiler reused a specialisation that
   already existed in Lean's own code for a fold in my test suite, so user code can end up calling
   a library helper nobody annotated.

7. **A one-field structure is its field at run time.** The wrapper is removed, so a field contract
   on it means the same as a contract on the structure, whatever the type-level rule says.

## 3. Rules that worked

These are design points I would carry into a real implementation.

- **Fields.** A `@*` field is held by its structure alone *when the structure is unique*. Building
  a structure from a non-unique value is allowed; the result just cannot count as unique. Existing
  code keeps compiling. `{ c with buf := c.buf.push v }` then checks with no special case, because
  it compiles to read, `inc`, `reset`, update, `reuse`.
- **Uniqueness is deep in one direction.** [`Counter.keepBuf`] A structure whose `@*` field is also
  held by a local variable has one reference to itself, and still must not count as unique.
- **Elements, by following slots.** [`bumpAll`, `bumpLoop`, `bumpAt`] `map`, `modify` and `swapAt`
  all compile to read the slot, overwrite it with a placeholder, update, store back. Following
  slots literally was enough. Slots are told apart by the index variable, and two reads under
  different variables are assumed to possibly alias [`twoSlots`].
- **Polymorphism by inference.** [`put`] Summaries read "the result's elements are unique if the
  argument's were". One function, and one entry per trusted primitive, serves arrays of shared and
  of unique elements.
- **Lending needed no lifetimes.** [`Borrow.lean`] For borrows that end with the call, `@&` plus
  "the borrower kept nothing, not even a part" is the whole rule.
- **Closures needed no runtime change.** [`Closures.lean`] Applying a closure that has one
  reference already moves its captured values into the call. The checker only has to know, per
  function, whether a function it is given is called once while uniquely held. The call is checked
  where the closure was built.

It also found one real bug in passing: `xss.swapAt! i #[]` returns the placeholder as the element
when `i` is out of bounds, and the placeholder is a shared constant [`bumpAtBang`].

## 4. On a real program

I then used it on [silo-os](https://github.com/posix4e/silo-os/pull/3), a Lean unikernel with its
own minimal runtime, by marking the frame decoder and the packet and queue writers `@*`.

- **It found copies that were happening.** The machine handed a service its connection state while
  a table still held it, so every piece of an incoming frame copied the pieces before it. Decoders
  and headers were built from `ByteArray.empty`, a shared constant. `ByteArray.extract` returns that
  same constant past the end. After the fixes a 64 KiB frame arriving in 17 pieces took 8.1 µs
  instead of 38.3 µs and allocated 279 K instead of 1,869 K.
- **The cost was small.** A clean build went from 31.1 s to 32.0 s wall and about 20% more CPU, all
  of it from importing the compiler into the modules that use `@*`; the check itself was not
  measurable. At run time the markers were inside run-to-run noise on four paths.
- **A package that installs a compiler pass has to be `meta` throughout,** or the program that uses
  it links Lean's compiler. On a unikernel that is not a detail.
- **Path-by-path analysis is exponential on ordinary code.** A `main` with forty `unless … do` in a
  row hit the heartbeat limit: 2^40 paths. Join points are now followed once per distinct state.
- **Refusing everything the checker cannot follow makes it unusable.** The unikernel keeps a
  handler, a function, in a structure. I added `claim% "name" x`: statically it yields a unique
  value and treats the claimed reference as given away; at run time it is the same probe as a
  contract. A design will need some such escape, and should decide what it costs.
- **Contracts are not seen through generic containers.** A unique value returned inside `Except`
  or a tuple loses its contract. I worked around it with result types of my own.

Those measurements are from one machine, on the hosted build; the bare-metal path has not been
booted with these changes.

## 4b. Inside the compiler

The same checker also runs as built-in passes in a fork of Lean 4.36.0,
<https://github.com/posix4e/lean4/tree/uniqueness>, which builds itself and passes Lean's suite.

- **The five requests in section 6 are small.** Annotation in core, unique results exempt from
  the lowering cache, CSE and closed-term extraction, and unique parameters owned: about 130
  lines. Arrays marked with `markLinear` are already exempt from the same two optimisations.
- **`@*` on a result type disturbs nothing.** Three array allocators were given `@* Array α`
  results and all of Lean built unchanged. Two separately written allocations then stay two.
- **Cost: about 12% on the library build** (198 s and 202 s without the checker, 223 s and 225 s
  with it). It needs a work budget; it gives up on about 0.3% of declarations.
- **The library gets summaries with no annotation.** `xs.reverse`, `xs ++ ys` and `qsort` on a
  unique array are accepted, as is a `foldl` that carries a pair of fresh arrays. Functions
  ending in `!` cannot promise a unique result, because their panic path returns the shared
  default value. `Array.partition` and `unzip` cannot promise unique halves, and that is true:
  both start from one shared empty array.
- **A summary has to say what is inside a result, constructor by constructor.** A function that
  returns `.ok xs` on one path and a constant `.error "…"` on another has a shared result taken
  whole, and a result that is its caller's own whenever it is `ok`. Without that, nothing comes
  back unique out of `Except`, `Option` or a pair. With it one level deep, a `for` loop over a
  unique structure was followed; with an early `return` in the loop it was not, because the
  loop's state then nests its variables two constructors down. Promises became paths.
- **Paths need two bounds, and only the library showed it.** Reaching step by step into a
  parameter never settles on a list: a four-line filter over `List Nat` hung the compiler.
  The suite, 34 mutations and 6,400 generated programs had all passed first, because none of
  them recursed over a list. Conditions now reach four steps in. Then one large function in the
  elaborator exhausted the compiler's allowance inside the checker, and the work budget had to
  be tied to the compiler's own count of work. The latest full library build with all of this
  took 209 s (one run, not a controlled comparison with the 12% above).
- **Summaries make a module's interface depend on bodies.** Two of Lean's rebuild tests caught the
  naive export. Exported as impure signatures are, they pass; a public function's summary still
  changes when its body does.

## 5. What went wrong, and what the evidence is worth

Ten kinds of program were accepted whose markers fired. Three were found by writing adversarial
cases for a new feature or a new user, three by proving a model of the checker, two by probing
next to one of those, and two by generating random programs. None was found by the existing suite.

- **A borrower keeping a part.** `def firstOf (xss : @& Array (Array Nat)) := xss[0]!` hands back a
  row of an array it was only lent. The array comes back with one reference, so every check on it
  passes, and the row has two.
- **The trusted table.** "Updates in place or copies, so the result is always unique" has an
  exception in almost every such operation: `swapIfInBounds` and `ByteArray.set!` return their
  argument untouched when out of range, `Array.set!` does after its panic, `copySlice` does past
  the end. A shared argument came back "unique". Each entry needs its out-of-range and panic paths
  written down.
- **Functions inside constants.** A closure whose captured values are all constants is itself
  hoisted into a constant, and the checker took constants for plain data. A function needing a
  unique argument could then be stored where no call is followed. Closed-term extraction moves code
  into declarations the user never wrote, and every rule keyed on "what is this value" has to look
  through them.

- **A field given away on one path.** After `stash c.buf` on one branch, the field's object was
  held by no variable, only by its structure, and so looked untouched. Reading it again and
  releasing the structure made it unique while `stash` still held it. This one was found by
  proving a model of the checker sound: the model never had the hole, and the real rule was read
  against it. No test found it.
- **A checked read that is out of range.** `xss[0]!` panics, carries on, and returns the type's
  default value, a constant everyone shares. The checker took it for the row. The function that
  showed it, `firstRow`, had been in the accept suite from the start; the suite never called it on
  an empty array. Found when the model's read rule could not be proved for such a read. The
  second hole was the same mistake for writes, and fixing the writes did not prompt a look at the
  reads.
- **A distrusted value still held.** Two rows read under different indices may be the same row,
  so neither is trusted. But "not trusted" was also treated as "not counted": with one of them
  still held, the array kept its promise that its rows were its alone, and a function updated a
  row in place that a variable still referred to. Found by writing the next case over from the
  previous one.
- **A slot named two ways.** A slot set to a shared value was remembered by the variable used as
  its index, and a read under another variable that was the same slot was trusted. Found by the
  proof.
- **A stored row named two ways, and a row kept across a swap.** Both found by a script that
  writes random programs over an array of rows and runs each with its indices equal, different
  and out of range (`scripts/fuzz`): one hole in the first 1,600 programs, another in the next
  2,560, none in the 2,560 after that.

- **A field of an array element.** `let g := (cs[i]).buf; let cs := bumpCs cs`. The checker reads
  what a value is built with from the type of the parameter or field it came from. An array
  element comes from neither, so the checker did not know `buf` was a `@*` field and let it be
  held while the array was handed on as having its rows to itself. Element types need to reach
  the checker, as the other annotations do (section 3, item 1).

Five of the last six are one family: array slots told apart by index variable. That design choice was
made early for precision, and every one of these is a place where two variables naming one slot
was not thought through. A design that does not try to tell slots apart would have had none of
them, at the cost of rejecting the read-update-store pattern behind `modify` and `map`.

I expect there are others. The last six were found on the day the count stood at four, the
first of them by the proof and the rest once that one showed where to look.

- **So the evidence is this and no more:** static verdicts and run-time behaviour agree on about
  250 example functions, in the interpreter and natively; each of thirty-four rules is shown
  to be load-bearing; four generators of random programs (arrays of rows, structures and pairs,
  arrays of structures, closures and lending) have between them run about 25,000 programs
  looking for one that is accepted and whose marker fires, and found two, both since fixed; and
  one real program got faster. There is a machine-checked soundness proof of a *model* of the
  checker (fields, array slots and the promise about their elements, closures, shared
  constants, per-constructor results, promises more than one field deep, rows that are
  structures with unique fields, a result that is the argument itself; about 1,345 theorems), and seven of the ten holes are
  theorems or refused examples there. On 670 declarations of the suite the model and the
  checker that runs agree on 623; of the rest, in 9 the model is behind and in 17 they blame
  different declarations for the same mistake. No program whose marker fires is accepted by
  the model. Nothing yet connects the model to the checker that runs beyond that comparison,
  and some of the real rules are not in it (rows remembered across a swap, the `[i]!` read,
  most of closures, paths through lists).
- **What the proof can vouch for on its own.** The proved checker can be called directly on
  compiled code. For 346 of the 545 declarations both checkers accept, it accepts the
  declaration and everything it reaches, and the soundness theorem then applies as it stands:
  no in-place write meets a count other than one. What stays trusted in that statement is about
  800 lines: the translation from the compiler's code into the model, models of 22 runtime
  primitives, and that the model's evaluator is what compiled code does.
- **What dropping the run-time checks would buy: about 9%, at best.** Measured by removing them
  by hand from compiled C, in loops that do nothing but update in place (`bench/`). Half of that,
  for an array write, comes from inlining the write and needs no proof. The copies a contract
  rules out were worth a factor of four on the one real program; the checks it would let a
  compiler drop are worth a tenth of that. The value of this feature is in what it guarantees,
  not in what it lets the code generator skip.
- **The probe is blind to constants.** `dbgTraceIfShared` reports a count above one, and a
  persistent object's count is zero. "Accepted and nothing prints" is weaker evidence than it looks
  for anything that can turn out to be a constant.
- **Markers are shallow.** A marker checks the outermost reference only. Violations inside a
  structure or array show at run time only where the part is next used under a contract.
- **Declared contracts bind only as far as the body relies on them.** A declared `Array (@* T)`
  parameter the body never uses that way is not enforced on callers. Nothing unsound follows, but
  it is not what a type system does.
- **Unannotated functions are inferred silently.** A helper that needs a unique argument says
  nothing, and the error appears at the first caller that cannot supply one. Whether user code
  should be made to say so is an open question I did not settle.

## 6. What I would ask of the compiler

In rough order of how much each would have saved:

1. Let annotations other than `borrowed` survive into LCNF, at least on parameters and results.
2. Either own a returned parameter in borrow inference, or expose enough of `InferBorrow` that an
   analysis can ask what it decided and why.
3. Exempt unique-typed expressions from expression merging and closed-term extraction.
4. Keep a source position on LCNF let-bindings.
5. A probe like `dbgTraceIfShared` that borrows its argument, so run-time checks can look inside,
   and that reports persistent objects too.

## 7. Not covered

Element contracts deeper than one level or on containers other than `Array`; closures that are
stored, partially applied or passed to library functions (other than through `claim%`); contracts
through generic containers such as `Except`; borrows that outlive a call; removing the
markers once proved; any change to code generation that would use uniqueness to drop reference
counting.

Two things that were on this list are done, with caveats. Errors are now placed on the call or
binder they are about, by looking up the names the checker knows in the elaborator's record of the
source; that is a lookup and falls back to the declaration when the finding is about a compiler
temporary. And an option removes the markers from functions the checker accepted, which makes a
contract free at run time and gives up the run-time check behind an unproved checker.

## 8. Reproducing

```text
git clone https://github.com/posix4e/lean-unique && cd lean-unique
scripts/test      # static verdicts, interpreted run, native run
scripts/mutate    # remove one checker rule at a time; the suite must fail
```

Pinned to Lean 4.36.0; CI also runs 4.37.0-rc1. Prior art: Marc Huisinga, *Static Uniqueness
Analysis for the Lean 4 Theorem Prover* (KIT, 2023), whose rules for fields and whose list of
further work this follows.
