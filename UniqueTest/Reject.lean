import UniqueTest.Common

/-!
# Programs the checker rejects

Each definition states the error it must produce. Below it, a driver runs the definition and
states what the run-time marker prints: that is the evidence the rejection was right. Where
nothing prints, the rejection is conservative and the comment says why.
-/

-- Have the compiler validate its intermediate code after every pass, markers included.
set_option compiler.check true

-- Using a unique value twice.
/--
error: `bump` needs `xs` to be unique, but `xs` is used again afterwards, so a second reference to it is kept
-/
#guard_msgs in
def twice (xs : @* Array Nat) : Array Nat × Array Nat := (bump xs 0, bump xs 1)

@[noinline] def runTwice (n : Nat) : Nat := (twice (mk n)).1.size

/--
info: shared RC uniq:bump/xs
---
info: 3
-/
#guard_msgs in
#eval runTwice 3

-- A second name for the same value does not help.
/--
error: `bump` needs `xs` to be unique, but `xs` is used again afterwards, so a second reference to it is kept
-/
#guard_msgs in
def alias (xs : @* Array Nat) : Array Nat × Array Nat := let ys := xs; (bump ys 0, xs)

@[noinline] def runAlias (n : Nat) : Nat := (alias (mk n)).1.size

/--
info: shared RC uniq:bump/xs
---
info: 3
-/
#guard_msgs in
#eval runAlias 3

-- A result can only be promised unique if the argument it came from was.
/--
error: `leak` promises a unique result, and here that depends on `xs`, which is not marked `@*`
-/
#guard_msgs in
def leak (xs : Array Nat) : @* Array Nat := xs

/--
error: `leak` promises a unique result, but `a` is used again afterwards, so a second reference to it is kept
-/
#guard_msgs in
@[noinline] def runLeak (n : Nat) : Nat := let a := mk n; (leak a).size + a.size

/--
info: shared RC uniq:leak/result
---
info: 6
-/
#guard_msgs in
#eval runLeak 3

-- A borrowed argument still belongs to the caller.
/--
error: `lent` promises a unique result, but `xs` is only borrowed here, so the caller still holds it
-/
#guard_msgs in
def lent (xs : @& Array Nat) : @* Array Nat := xs

@[noinline] def runLent (n : Nat) : Nat := (lent (mk n)).size

/--
info: shared RC uniq:lent/result
---
info: 3
-/
#guard_msgs in
#eval runLent 3

-- One bad path is enough.
/--
error: `bump` needs `xs` to be unique, but `xs` is used again afterwards, so a second reference to it is kept
-/
#guard_msgs in
def condBad (c : Bool) (xs : @* Array Nat) : Array Nat × Array Nat :=
  if c then (bump xs 0, xs) else (xs, xs)

@[noinline] def runCondBad (n : Nat) : Nat := (condBad true (mk n)).1.size

/--
info: shared RC uniq:bump/xs
---
info: 3
-/
#guard_msgs in
#eval runCondBad 3

-- A function with a contract may only rely on parameters it marks.
/--
error: `bumpCall` needs `xs` to be unique, and here that depends on `ys`, which is not marked `@*`
-/
#guard_msgs in
def needsUnique (ys : Array Nat) : @* Array Nat := bumpCall ys 0

/--
error: `bumpCall` needs `xs` to be unique, but `a` is used again afterwards, so a second reference to it is kept
-/
#guard_msgs in
@[noinline] def runNeedsUnique (n : Nat) : Nat := let a := mk n; (needsUnique a).size + a.size

/--
info: shared RC uniq:bumpCall/xs
---
info: 6
-/
#guard_msgs in
#eval runNeedsUnique 3

-- A literal is hoisted into a constant that every call shares.
/--
error: `bump` needs `xs` to be unique, but this value is a constant, created once and shared by every use
-/
#guard_msgs in
def literal (n : Nat) : @* Array Nat := bump #[1, 2, 3] n

@[noinline] def runLiteral (n : Nat) : Nat := (literal n).size

/--
info: shared RC uniq:bump/xs
---
info: 3
-/
#guard_msgs in
#eval runLiteral 1

-- Two allocations written separately but textually identical: the compiler merges them into one
-- value, so `a` and `b` are the same array.
/--
error: `bump` needs `xs` to be unique, but `a` is used again afterwards, so a second reference to it is kept
-/
#guard_msgs in
def twoFresh (n : Nat) : Array Nat × Array Nat :=
  let a := Array.replicate n 0
  let b := Array.replicate n 0
  (bump a 0, bump b 1)

@[noinline] def runTwoFresh (n : Nat) : Nat := (twoFresh n).1.size

/--
info: shared RC uniq:bump/xs
---
info: 3
-/
#guard_msgs in
#eval runTwoFresh 3

-- The array is needed after the call, so the callee cannot have the only reference.
/--
error: `bump` needs `xs` to be unique, but `a` is used again afterwards, so a second reference to it is kept
-/
#guard_msgs in
def keptAlive (n : Nat) : Nat := let a := mk n; (bump a 0).size + a.size

/--
info: shared RC uniq:bump/xs
---
info: 6
-/
#guard_msgs in
#eval keptAlive 3

-- Conservative: `Array.reverse` does reverse a unique array in place, but it lives in Lean's own
-- library, which was not compiled with this checker, so nothing is known about its result.
-- Nothing prints at run time.
/--
error: `viaUnknown` promises a unique result, but it comes from `Array.reverse._redArg`, which makes no promise about its result
-/
#guard_msgs in
def viaUnknown (xs : @* Array Nat) : @* Array Nat := xs.reverse

@[noinline] def runViaUnknown (n : Nat) : Nat := (viaUnknown (mk n)).size

/-- info: 3 -/
#guard_msgs in
#eval runViaUnknown 3

-- Elements read out of an array are, as far as the checker knows, still held by the array.
-- Conservative when the outer array is itself unique: `Array.map` then takes each element out
-- before calling the function, so nothing prints. Saying so needs a contract on the elements
-- (`@* Array (@* Array Nat)`), which is the next milestone. With a shared outer array it is a
-- real violation, and both elements print.
/--
error: `bump` needs `xs` to be unique, but it comes from `Array.uget`, which makes no promise about its result
-/
#guard_msgs in
def mapBump (xss : Array (Array Nat)) : Array (Array Nat) := xss.map (bump · 0)

@[noinline] def runMapBump (n : Nat) : Nat := (mapBump #[mk n, mk (n + 1)]).size

/-- info: 2 -/
#guard_msgs in
#eval runMapBump 3

@[noinline] def runMapBumpShared (n : Nat) : Nat :=
  let xss := #[mk n, mk (n + 1)]
  (mapBump xss).size + xss.size

/--
info: shared RC uniq:bump/xs
shared RC uniq:bump/xs
---
info: 4
-/
#guard_msgs in
#eval runMapBumpShared 3

-- A definition with no parameters is evaluated once and shared, so it can promise nothing.
/--
error: `constant` is a constant, which is created once and shared, so its result cannot be `@*`
-/
#guard_msgs in
def constant : @* Array Nat := #[1, 2, 3]
