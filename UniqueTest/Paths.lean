import UniqueTest.Common

/-!
# Many paths

The checker follows branches one path at a time. Forty conditionals in a row are 2^40 paths, so it
also has to notice when two paths arrive at the point where they join in the same state, and
follow the rest once. These check both halves: that it does, and that it does not when the states
differ in something that matters afterwards.
-/

-- Accepted, and quickly: after each conditional `xs` is a unique array either way.
#guard_msgs in
def manyBranches (xs : @* Array Nat) (n : Nat) : @* Array Nat := Id.run do
  let mut xs := xs
  if n > 0 then xs := xs.push 0
  if n > 1 then xs := xs.push 1
  if n > 2 then xs := xs.push 2
  if n > 3 then xs := xs.push 3
  if n > 4 then xs := xs.push 4
  if n > 5 then xs := xs.push 5
  if n > 6 then xs := xs.push 6
  if n > 7 then xs := xs.push 7
  if n > 8 then xs := xs.push 8
  if n > 9 then xs := xs.push 9
  if n > 10 then xs := xs.push 10
  if n > 11 then xs := xs.push 11
  if n > 12 then xs := xs.push 12
  if n > 13 then xs := xs.push 13
  if n > 14 then xs := xs.push 14
  if n > 15 then xs := xs.push 15
  if n > 16 then xs := xs.push 16
  if n > 17 then xs := xs.push 17
  if n > 18 then xs := xs.push 18
  if n > 19 then xs := xs.push 19
  if n > 20 then xs := xs.push 20
  if n > 21 then xs := xs.push 21
  if n > 22 then xs := xs.push 22
  if n > 23 then xs := xs.push 23
  if n > 24 then xs := xs.push 24
  if n > 25 then xs := xs.push 25
  if n > 26 then xs := xs.push 26
  if n > 27 then xs := xs.push 27
  if n > 28 then xs := xs.push 28
  if n > 29 then xs := xs.push 29
  if n > 30 then xs := xs.push 30
  if n > 31 then xs := xs.push 31
  if n > 32 then xs := xs.push 32
  if n > 33 then xs := xs.push 33
  if n > 34 then xs := xs.push 34
  if n > 35 then xs := xs.push 35
  if n > 36 then xs := xs.push 36
  if n > 37 then xs := xs.push 37
  if n > 38 then xs := xs.push 38
  if n > 39 then xs := xs.push 39
  return xs

@[noinline] def runManyBranches (n : Nat) : Nat := (manyBranches (mk n) n).size

/-- info: 6 -/
#guard_msgs in
#eval runManyBranches 3

-- The two paths join holding different things: on one, `spare` is a second reference to `a`.
-- Whichever branch is followed first, the other must still be followed.
/--
error: `bump` needs `xs` to be unique, but an intermediate value still refers to the same value
-/
#guard_msgs in
@[noinline] def spareWhenBig (a : Array Nat) (n : Nat) : Array Nat × Array Nat :=
  let spare := if n > 3 then a else mk n
  (bump a 0, spare)

/--
error: `bump` needs `xs` to be unique, but an intermediate value still refers to the same value
-/
#guard_msgs in
@[noinline] def spareWhenSmall (a : Array Nat) (n : Nat) : Array Nat × Array Nat :=
  let spare := if n > 3 then mk n else a
  (bump a 0, spare)

-- The driver builds one array for both calls, because the compiler merges the two `mk n`.
/--
error: `bump` needs `xs` to be unique, but an intermediate value is used again afterwards, so a second reference to it is kept
-/
#guard_msgs in
@[noinline] def runSpare (n : Nat) : Nat :=
  (spareWhenBig (mk n) (n + 4)).1.size + (spareWhenSmall (mk n) n).1.size

/--
info: shared RC uniq:bump/xs
shared RC uniq:bump/xs
---
info: 6
-/
#guard_msgs in
#eval runSpare 3
