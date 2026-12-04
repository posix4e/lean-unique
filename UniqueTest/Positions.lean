import UniqueTest.Common

/-!
# Where errors are shown

The checker works on compiled code, which has no source positions. Its findings are placed
afterwards, by looking up the names it does know in the command's source: the call of the function
whose contract was broken with the variable in question, or the binder that should have been
marked. Each expectation below starts with where the error landed, relative to the `#guard_msgs`
line.
-/

-- On the first call, which is the one that receives a shared value.
/--
@ +2:3...12
error: `bump` needs `xs` to be unique, but `xs` is used again afterwards, so a second reference to it is kept
-/
#guard_msgs (positions := true) in
def twiceP (xs : @* Array Nat) : Array Nat × Array Nat :=
  (bump xs 0,
   bump xs 1)

-- On the binder that should have been marked.
/--
@ +1:11...13
error: `bumpCall` needs `xs` to be unique, and here that depends on `zs`, which is not marked `@*`
-/
#guard_msgs (positions := true) in
def leakP (zs : Array Nat) : @* Array Nat :=
  bumpCall zs 0

-- Of two calls of the same function, on the one with the variable the error is about.
/--
@ +4:24...38
error: `bumpCall` needs `xs` to be unique, but `a` is used again afterwards, so a second reference to it is kept
-/
#guard_msgs (positions := true) in
def keptP (n : Nat) : Nat :=
  let a := mk n
  let b := mk (n + 1)
  (bumpCall b 0).size + (bumpCall a 0).size + a.size

-- A broken promise about the result, on the value returned.
/--
@ +2:2...4
error: `resultP` promises a unique result, but `ws` is only borrowed here, so the caller still holds it
-/
#guard_msgs (positions := true) in
def resultP (ws : @& Array Nat) : @* Array Nat :=
  ws

-- Through a loop: the compiled code is a specialised helper, the error is still on the user's call.
/--
@ +5:10...25
error: `bumpCall` needs `xs` to be unique, but `keep` is used again afterwards, so a second reference to it is kept
-/
#guard_msgs (positions := true) in
def loopP (xs : @* Array Nat) (keep : Array Nat) : Array Nat × Array Nat := Id.run do
  let mut ys := xs
  for i in [0:ys.size] do
    ys := bumpCall ys i
  return (bumpCall keep 0, keep)
