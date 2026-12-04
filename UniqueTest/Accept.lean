import UniqueTest.Common

/-!
# Programs the checker accepts

Building this file is half the test: any checker error fails the build. The other half is at the
bottom: every function runs on a fresh array and no marker may print `shared RC`.
-/

-- Have the compiler validate its intermediate code after every pass, markers included.
set_option compiler.check true

/-- Handing a unique value straight back keeps it unique. -/
def idU (xs : @* Array Nat) : @* Array Nat := xs

/-- Each branch may consume the value once. -/
def br (c : Bool) (xs : @* Array Nat) : @* Array Nat := if c then xs.push 1 else xs

/-- Reading the size only borrows; the push that follows still has the only reference. -/
def sizeThenPush (xs : @* Array Nat) : @* Array Nat := xs.push xs.size

/--
`ident` returns a second reference to its argument, but because `xs` is `@*` it is owned here,
so the first reference is released before `bump` runs.
-/
def viaIdent (xs : @* Array Nat) : @* Array Nat := bump (ident xs) 0

/-- A function with no annotation gets an inferred summary: `plainPush` returns a fresh array. -/
def viaPlain (xs : @* Array Nat) : @* Array Nat := bump (plainPush xs) 0

/-- Contracts across real calls, using the stored summary of `bumpCall`. -/
def viaCall (xs : @* Array Nat) : @* Array Nat := bumpCall (bumpCall xs 0) 1

def pipeline (xs : @* Array Nat) : @* Array Nat := (bump (xs.push 1) 0).pop

/-- Recursion: the summary of `fill` is found by fixed point. -/
partial def fill (xs : @* Array Nat) (i : Nat) : @* Array Nat :=
  if i < xs.size then fill (xs.set! i i) (i + 1) else xs

/-- Structural recursion with an accumulator. -/
def countdown : Nat → (acc : @* Array Nat) → @* Array Nat
  | 0, acc => acc
  | n + 1, acc => countdown n (acc.push n)

/--
A `for` loop. The compiler turns it into a specialised helper with no signature; the checker
infers that helper's summary.
-/
def loop (xs : @* Array Nat) : @* Array Nat := Id.run do
  let mut ys := xs
  for i in [0:ys.size] do
    ys := ys.set! i (ys[i]! + 1)
  return ys

/-- Lean's own `@&`: `peek` only looks. -/
def peek (xs : @& Array Nat) (i : Nat) : Nat := xs[i]!

def peekThenPush (xs : @* Array Nat) : @* Array Nat := let n := peek xs 0; xs.push n

/-- An allocation that depends on a run-time value is fresh on every call. -/
def fresh8 (n : Nat) : @* Array Nat := (Array.mkEmpty 8).push n

/-- Converting a list builds a new array every time. -/
def ofList (xs : List Nat) : @* Array Nat := xs.toArray

/-- Runs everything above on fresh arrays, feeding each result to another contract. -/
@[noinline] def runAll (n : Nat) : Nat :=
  -- Every array has a different size: identical `mk n` calls would be merged into one value.
  (bumpCall (idU (mk (n + 1))) 0).size
  + (bumpCall (br true (mk (n + 2))) 0).size
  + (bumpCall (br false (mk (n + 3))) 0).size
  + (bumpCall (sizeThenPush (mk (n + 4))) 0).size
  + (bumpCall (viaIdent (mk (n + 5))) 0).size
  + (bumpCall (viaPlain (mk (n + 6))) 0).size
  + (bumpCall (viaCall (mk (n + 7))) 0).size
  + (bumpCall (pipeline (mk (n + 8))) 0).size
  + (bumpCall (fill (mk (n + 9)) 0) 0).size
  + (bumpCall (countdown n (mk (n + 10))) 0).size
  + (bumpCall (loop (mk (n + 11))) 0).size
  + (bumpCall (peekThenPush (mk (n + 12))) 0).size
  + (bumpCall (fresh8 n) 0).size

/-- info: 122 -/
#guard_msgs in
#eval runAll 3
