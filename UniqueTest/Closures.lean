import UniqueTest.Common

/-!
# Closures

A function that captures a unique value can be called once. At run time, calling a closure that
has a single reference moves what it captured into the call; calling one that is shared copies the
references, and the captured value is then no longer unique.

So the checker needs to know what a function does with a function it is given: call it once, or
keep it, or call it repeatedly. That is inferred per function, like everything else.
-/

set_option compiler.check true

@[noinline] def apply1 (k : Nat → Array Nat) (v : Nat) : Array Nat := k v
@[noinline] def apply2 (k : Nat → Array Nat) (v : Nat) : Array Nat × Array Nat := (k v, k (v + 1))
@[noinline] def applyVia (k : Nat → Array Nat) (v : Nat) : Array Nat := apply1 k (v + 1)
@[noinline] def applyTo (k : Array Nat → Array Nat) (xs : Array Nat) : Array Nat := k xs
@[noinline] def applyKeeping (k : Array Nat → Array Nat) (xs : Array Nat) : Array Nat × Array Nat :=
  (k xs, xs)
@[noinline] def keepFn (k : Nat → Array Nat) : Option (Nat → Array Nat) := some k

/-! ## Accepted -/

/-- `apply1` calls the function once, so `buf` arrives in `bump` still unique. -/
def once (buf : @* Array Nat) (v : Nat) : @* Array Nat := apply1 (fun v => bump buf v) v

/-- The same through two functions. -/
def onceVia (buf : @* Array Nat) (v : Nat) : @* Array Nat := applyVia (fun v => bump buf v) v

/-- Nothing captured: the unique value is the argument `applyTo` passes on untouched. -/
def passArg (buf : @* Array Nat) : @* Array Nat := applyTo (fun xs => bump xs 0) buf

@[noinline] def runClosures (n : Nat) : Nat :=
  (once (mk n) 0).size + (onceVia (mk (n + 1)) 0).size + (passArg (mk (n + 2))).size

/-- info: 12 -/
#guard_msgs in
#eval runClosures 3

/-! ## Rejected -/

-- Called twice: the first call sees a shared closure, so `buf` is copied into it.
/--
error: `bump` needs `xs` to be unique, but the function that would receive it may be kept or called more than once by `apply2`
-/
#guard_msgs in
def twiceK (buf : @* Array Nat) (v : Nat) : Array Nat × Array Nat := apply2 (fun v => bump buf v) v

@[noinline] def runTwiceK (n : Nat) : Nat := (twiceK (mk n) 0).1.size

/--
info: shared RC uniq:bump/xs
---
info: 3
-/
#guard_msgs in
#eval runTwiceK 3

-- The closure itself used twice by its creator.
/--
error: `bump` needs `xs` to be unique, but the function that would receive it is shared, so what it captured is too
-/
#guard_msgs in
def reused (buf : @* Array Nat) : Array Nat × Array Nat :=
  let k := fun v => bump buf v
  (apply1 k 0, apply1 k 1)

@[noinline] def runReused (n : Nat) : Nat := (reused (mk n)).1.size

/--
info: shared RC uniq:bump/xs
---
info: 3
-/
#guard_msgs in
#eval runReused 3

-- Captured while something else still held it.
/--
error: `bump` needs `xs` to be unique, but it was not unique when the function captured it
-/
#guard_msgs in
def capShared (buf : Array Nat) (v : Nat) : Array Nat × Array Nat :=
  (apply1 (fun v => bump buf v) v, buf)

@[noinline] def runCapShared (n : Nat) : Nat := (capShared (mk n) 0).1.size

/--
info: shared RC uniq:bump/xs
---
info: 3
-/
#guard_msgs in
#eval runCapShared 3

-- The function is called once, but with an argument its caller went on holding.
/--
error: `bump` needs `xs` to be unique, but the function is called by `applyKeeping` with a value that is not known to be unique
-/
#guard_msgs in
def keptArg (buf : @* Array Nat) : Array Nat × Array Nat := applyKeeping (fun xs => bump xs 0) buf

@[noinline] def runKeptArg (n : Nat) : Nat := (keptArg (mk n)).1.size

/--
info: shared RC uniq:bump/xs
---
info: 3
-/
#guard_msgs in
#eval runKeptArg 3

-- Stored: anyone may call it later, any number of times. Nothing runs here to print.
/--
error: `bump` needs `xs` to be unique, but the function that would receive it may be kept or called more than once by `keepFn`
-/
#guard_msgs in
def stored (buf : @* Array Nat) : Option (Nat → Array Nat) := keepFn (fun v => bump buf v)
