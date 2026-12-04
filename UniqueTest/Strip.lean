import UniqueTest.Common

/-!
# Removing proved markers

With `unique.strip`, a function the checker accepted is compiled without its markers: the
contract costs nothing at run time. The price is the second line of defence. A caller the checker
never saw, or one it rejected, can then hand over a shared value and nothing will say so.

That is what the test below shows. The same function is compiled with and without its markers, and
called by a function the checker rejects. Only the one that kept its markers prints.
-/

set_option compiler.check true

@[noinline] def kept (xs : @* Array Nat) (i : Nat) : @* Array Nat := xs.set! i 0

set_option unique.strip true in
@[noinline] def stripped (xs : @* Array Nat) (i : Nat) : @* Array Nat := xs.set! i 0

/--
error: `kept` needs `xs` to be unique, but `a` is used again afterwards, so a second reference to it is kept
-/
#guard_msgs in
@[noinline] def runKept (n : Nat) : Nat := let a := mk n; (kept a 0).size + a.size

/--
error: `stripped` needs `xs` to be unique, but `a` is used again afterwards, so a second reference to it is kept
-/
#guard_msgs in
@[noinline] def runStripped (n : Nat) : Nat := let a := mk n; (stripped a 0).size + a.size

/--
info: shared RC uniq:kept/xs
---
info: 6
-/
#guard_msgs in
#eval runKept 3

/-- info: 6 -/
#guard_msgs in
#eval runStripped 3

-- A rejected function keeps its markers whatever the option says.
set_option unique.strip true in
/--
error: `strippedBad` promises a unique result, and here that depends on `xs`, which is not marked `@*`
-/
#guard_msgs in
@[noinline] def strippedBad (xs : Array Nat) : @* Array Nat := xs

/--
error: `strippedBad` promises a unique result, but `a` is used again afterwards, so a second reference to it is kept
-/
#guard_msgs in
@[noinline] def runStrippedBad (n : Nat) : Nat := let a := mk n; (strippedBad a).size + a.size

/--
info: shared RC uniq:strippedBad/result
---
info: 6
-/
#guard_msgs in
#eval runStrippedBad 3
