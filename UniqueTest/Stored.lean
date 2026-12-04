import UniqueTest.Common

/-!
# Functions kept in data

A function that needs a unique argument cannot be put where its calls are not followed: whoever
takes it out of the structure later knows nothing of the contract. The compiler turns a closed
expression such as `bumpWith #[1, 2]` into a constant, sometimes behind a second constant that
only names it, and a constant from another module arrives with no code at all. Each of these was
once taken for plain shared data and let through.
-/

-- No captured value: a constant holding the function itself.
/--
error: `bumpBy` needs `xs` to be unique, but the function that would receive it is given to a constructor, where its calls cannot be followed
-/
#guard_msgs in
def table : Handler := { run := bumpBy, tag := 1 }

@[noinline] def runTable (n : Nat) : Nat := useHandler table (mk n)

/--
info: shared RC uniq:bumpBy/xs
---
info: 8
-/
#guard_msgs in
#eval runTable 3

-- A captured constant: the closure is built inside a constant of its own.
/--
error: `bumpWith` needs `xs` to be unique, but the function that would receive it is given to a constructor, where its calls cannot be followed
-/
#guard_msgs in
def tableHeld : Handler := { run := bumpWith #[1, 2], tag := 1 }

@[noinline] def runTableHeld (n : Nat) : Nat := useHandler tableHeld (mk n)

/--
info: shared RC uniq:bumpWith/xs
---
info: 8
-/
#guard_msgs in
#eval runTableHeld 3

-- The same closure as a constant defined in another file.
/--
error: `bumpWith` needs `xs` to be unique, but the function that would receive it is given to a constructor, where its calls cannot be followed
-/
#guard_msgs in
def tableImported : Handler := { run := heldBump, tag := 1 }

@[noinline] def runTableImported (n : Nat) : Nat := useHandler tableImported (mk n)

/--
info: shared RC uniq:bumpWith/xs
---
info: 8
-/
#guard_msgs in
#eval runTableImported 3
