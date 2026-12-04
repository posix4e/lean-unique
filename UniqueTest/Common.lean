import Unique

/-! Shared by the accept and reject suites. None of these carry `@*` except `bump` and `bumpCall`. -/

-- Have the compiler validate its intermediate code after every pass, markers included.
set_option compiler.check true

/-- A fresh array built from a run-time value, so it is not hoisted into a constant. -/
@[noinline] def mk (n : Nat) : Array Nat := Array.replicate n 7

/-- Returns its argument. The compiler keeps `xs` borrowed and returns a second reference. -/
@[noinline] def ident (xs : Array Nat) : Array Nat := xs

@[noinline] def plainPush (xs : Array Nat) : Array Nat := xs.push 1

/-- The basic contract. Small enough that the compiler inlines it into callers. -/
def bump (xs : @* Array Nat) (i : Nat) : @* Array Nat := xs.set! i 0

/-- The same contract behind a real call, so callers rely on the stored summary. -/
@[noinline] def bumpCall (xs : @* Array Nat) (i : Nat) : @* Array Nat := xs.set! i 0

/-! For `Stored.lean`: a function kept in a structure, and one that already holds an argument. -/

structure Handler where
  run : Array Nat → Array Nat → Array Nat
  tag : Nat

/-- The second parameter is lent, so a closure over this is built from its `_boxed` wrapper. -/
@[noinline] def bumpBy (xs : @* Array Nat) (other : @& Array Nat) : @* Array Nat := xs.push other.size

@[noinline] def bumpWith (seed : Array Nat) (xs : @* Array Nat) (other : @& Array Nat) : @* Array Nat :=
  xs.push (other.size + seed.size)

/-- A constant that is a function: `bumpWith` holding a constant. Fine by itself. -/
def heldBump : Array Nat → Array Nat → Array Nat := bumpWith #[1, 2]

@[noinline] def useHandler (h : Handler) (a : Array Nat) : Nat := (h.run a a).size + a.size + h.tag
