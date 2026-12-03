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
