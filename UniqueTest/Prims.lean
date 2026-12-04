import UniqueTest.Common

/-!
# The trusted table, held to the runtime

Each entry in `Unique/Prims.lean` is a claim about C. The claims that were wrong were all of one
kind: an operation that updates in place or copies, and so "always" returns something unique, has
one path where it does neither and hands its argument straight back. If the argument was shared,
so is the result. These are those paths.
-/

/-- A fresh byte array built from a run-time value. -/
@[noinline] def mkBytes (n : Nat) : ByteArray := (ByteArray.emptyWithCapacity n).push 1 |>.push 2

/-! ## Rejected, and the marker fires -/

-- Out of range, `swapIfInBounds` returns its argument untouched.
/--
error: `swapFar` promises a unique result, and here that depends on `xs`, which is not marked `@*`
-/
#guard_msgs in
@[noinline] def swapFar (xs : Array Nat) (i : Nat) : @* Array Nat := xs.swapIfInBounds 0 i

/--
error: `swapFar` promises a unique result, but `a` is used again afterwards, so a second reference to it is kept
-/
#guard_msgs in
@[noinline] def runSwapFar (n : Nat) : Nat := let a := mk n; (swapFar a (n + 5)).size + a.size

/--
info: shared RC uniq:swapFar/result
---
info: 6
-/
#guard_msgs in
#eval runSwapFar 3

-- So does `ByteArray.set!`.
/--
error: `byteSetFar` promises a unique result, and here that depends on `b`, which is not marked `@*`
-/
#guard_msgs in
@[noinline] def byteSetFar (b : ByteArray) (i : Nat) : @* ByteArray := b.set! i 0

/--
error: `byteSetFar` promises a unique result, but `a` is used again afterwards, so a second reference to it is kept
-/
#guard_msgs in
@[noinline] def runByteSetFar (n : Nat) : Nat := let a := mkBytes n; (byteSetFar a (n + 5)).size + a.size

/--
info: shared RC uniq:byteSetFar/result
---
info: 4
-/
#guard_msgs in
#eval runByteSetFar 3

-- `copySlice` returns its destination untouched when the source offset is past the end.
/--
error: `copyFar` promises a unique result, and here that depends on `dest`, which is not marked `@*`
-/
#guard_msgs in
@[noinline] def copyFar (src dest : ByteArray) (i : Nat) : @* ByteArray := src.copySlice i dest 0 1

/--
error: `copyFar` promises a unique result, but `a` is used again afterwards, so a second reference to it is kept
-/
#guard_msgs in
@[noinline] def runCopyFar (n : Nat) : Nat :=
  let a := mkBytes n; (copyFar a a (n + 5)).size + a.size

/--
info: shared RC uniq:copyFar/result
---
info: 4
-/
#guard_msgs in
#eval runCopyFar 3

/-! ## Rejected, and nothing prints -/

-- `extract` copies into the empty byte array, which is a constant every use shares. Past the end
-- it returns that constant. The marker says nothing because a constant has no count to read.
/--
error: `tailOf` promises a unique result, but it comes from `ByteArray.extract`, which makes no promise about its result
-/
#guard_msgs in
@[noinline] def tailOf (b : ByteArray) (i : Nat) : @* ByteArray := b.extract i b.size

-- Conservative: in range, `set!` on a shared array copies it and the copy is unique. The checker
-- cannot tell the range, so it promises nothing.
/--
error: `byteSetNear` promises a unique result, and here that depends on `b`, which is not marked `@*`
-/
#guard_msgs in
@[noinline] def byteSetNear (b : ByteArray) : @* ByteArray := b.set! 0 0

/-! ## Accepted, and nothing prints: in range and out of it -/

@[noinline] def byteSet (b : @* ByteArray) (i : Nat) : @* ByteArray := b.set! i 0

/-- Copies into a destination of its own, so the result is unique wherever `i` is. -/
@[noinline] def slice (b : @& ByteArray) (i n : Nat) : @* ByteArray :=
  b.copySlice i (ByteArray.emptyWithCapacity n) 0 n

@[noinline] def grow (a : @* ByteArray) (b : @& ByteArray) : @* ByteArray := a ++ b

@[noinline] def swapNear (xs : @* Array Nat) (i : Nat) : @* Array Nat := xs.swapIfInBounds 0 i

@[noinline] def runPrims (n : Nat) : Nat :=
  let a := mkBytes n
  let s := slice a 1 n
  let far := slice a (n + 5) n
  let a := byteSet (byteSet a 0) (n + 5)
  let g := grow (grow s a) far
  (swapNear (swapNear (mk n) 1) (n + 5)).size + g.size + a.size

/--
info: 8
-/
#guard_msgs in
#eval runPrims 3
