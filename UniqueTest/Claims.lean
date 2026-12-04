import UniqueTest.Common

/-!
# Claims

`claim% "name" x` is where the proof stops and a run-time test takes over. The checker goes on from
a unique value; the test says whether that was true.
-/

/-- Stands for code the checker cannot follow: a value kept in a table next to a function. -/
structure Slot where
  state : Array Nat
  step : Array Nat → Array Nat

-- Accepted: the state is taken out of the structure and claimed.
#guard_msgs in
@[noinline] def stepClaimed (s : Slot) : Array Nat :=
  let { state, step := _ } := s
  bump (claim% "a slot's state" state) 0

-- A true claim prints nothing: the slot was the only holder and is gone.
@[noinline] def runTrueClaim (n : Nat) : Nat := (stepClaimed { state := mk n, step := id }).size

/--
info: 3
-/
#guard_msgs in
#eval runTrueClaim 3

-- A false claim is accepted by the checker and caught when it runs: `a` is still held.
@[noinline] def runFalseClaim (n : Nat) : Nat :=
  let a := mk n
  (stepClaimed { state := a, step := id }).size + a.size

/--
info: shared RC claim:a slot's state
shared RC uniq:bump/xs
---
info: 6
-/
#guard_msgs in
#eval runFalseClaim 3

-- A claim is not a way to keep the value as well: whoever still holds it holds a shared value.
/--
error: `bump` needs `xs` to be unique, but it was also given to a claim
-/
#guard_msgs in
@[noinline] def claimAndKeep (a : Array Nat) : Array Nat × Array Nat :=
  let c := claim% "kept as well" a
  (bump c 0, bump a 1)
