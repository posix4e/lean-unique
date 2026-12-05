import UniqueTest.Common

/-!
# Arrays whose elements are unique

`@* Array (@* Array Nat)`: the array is unique, and each row is held by the array alone. A row can
then be taken out, updated in place and put back, which is what `Array.modify` and `Array.map` do:
read the slot, overwrite it with a placeholder (releasing the row), update, store back.

Run-time evidence comes from `bump`'s marker on each row.
-/

set_option compiler.check true

/-! ## Accepted -/

/-- Pushing unique rows onto an empty array. -/
def mkRows (n : Nat) : @* Array (@* Array Nat) :=
  ((Array.mkEmpty 2).push (mk (n + 1))).push (mk (n + 2))

/-- Take a row out, leaving a placeholder; update it; put it back. -/
def bumpAt (xss : @* Array (@* Array Nat)) (i : Nat) : @* Array (@* Array Nat) :=
  if h : i < xss.size then
    let (x, xss) := xss.swapAt i #[]
    xss.set! i (bump x 0)
  else xss

/-- `Array.map` becomes a loop over slots, specialised to `bump`. -/
def bumpAll (xss : @* Array (@* Array Nat)) : @* Array (@* Array Nat) := xss.map (bump · 0)

def bumpLoop (xss : @* Array (@* Array Nat)) : @* Array (@* Array Nat) := Id.run do
  let mut xss := xss
  for i in [0:xss.size] do
    xss := xss.modify i (bump · 0)
  return xss

/-- Dropping the array releases its rows, so the one read out is the caller's alone. -/
def firstRow (xss : @* Array (@* Array Nat)) (h : 0 < xss.size) : @* Array Nat := xss[0]

def addRow (xss : @* Array (@* Array Nat)) (row : @* Array Nat) : @* Array (@* Array Nat) :=
  xss.push row

/-- Reading through a borrowed array. -/
def sizes (xss : @& Array (@* Array Nat)) : Nat := xss.foldl (· + ·.size) 0

/--
No contract at all. The checker infers that this needs a unique array with unique rows, and holds
callers to it.
-/
def mapPlain (xss : Array (Array Nat)) : Array (Array Nat) := xss.map (bump · 0)

@[noinline] def runElements (n : Nat) : Nat :=
  let rows := mkRows n
  let rows := bumpAt rows 0
  let rows := bumpAt rows 99
  let rows := bumpAll rows
  let rows := bumpLoop rows
  let rows := addRow rows (mk (n + 3))
  let total := sizes rows
  let rows := mapPlain rows
  if h : 0 < rows.size then (bumpCall (firstRow rows h) 0).size + total else 0

/-- info: 19 -/
#guard_msgs in
#eval runElements 3

/--
One function, used both ways. `put` has no contract; its inferred summary says the result's rows
are unique if the array's were and the new row is. So it serves an array of shared rows and an
array of unique rows alike, and only the second can go on to `bumpAll`.
-/
def put (xss : Array (Array Nat)) (i : Nat) (row : Array Nat) : Array (Array Nat) :=
  xss.set! i row

@[noinline] def runPut (n : Nat) : Nat :=
  let kept := mk (n + 7)
  let a := put (mkRows n) 0 kept
  let b := bumpAll (put (mkRows (n + 10)) 0 (mk (n + 8)))
  a.size + b.size + kept.size

/-- info: 14 -/
#guard_msgs in
#eval runPut 3

/-! ## Rejected -/

-- The contract does not say the rows are unique, so `bump` cannot rely on it. Nothing prints when
-- the rows happen to be unique; with the same row in two slots, the first use does.
/--
error: `bump` needs `xs` to be unique, and here that is an element of `xss`, whose elements are not marked `@*`
-/
#guard_msgs in
def unmarked (xss : @* Array (Array Nat)) : @* Array (Array Nat) := xss.map (bump · 0)

/--
error: `bump` needs `xs` to be unique, which here is an element of an intermediate value, but one of its elements is not unique: it was also given to an array
-/
#guard_msgs in
@[noinline] def runUnmarked (n : Nat) : Nat :=
  let r := mk n
  (unmarked (((Array.mkEmpty 2).push r).push r)).size

/--
info: shared RC uniq:bump/xs
---
info: 2
-/
#guard_msgs in
#eval runUnmarked 3

-- `Array.replicate` puts one value in every slot.
/--
error: `sameRows` promises a result whose elements are unique, but every slot holds the same value
-/
#guard_msgs in
def sameRows (n : Nat) : @* Array (@* Array Nat) := Array.replicate n (mk n)

/--
error: `bump` needs `xs` to be unique, which here is an element of an intermediate value, but it comes from `sameRows`, which makes no promise about its elements
-/
#guard_msgs in
@[noinline] def runSameRows (n : Nat) : Nat := (bumpAll (sameRows n)).size

/--
info: shared RC uniq:bump/xs
shared RC uniq:bump/xs
---
info: 3
-/
#guard_msgs in
#eval runSameRows 3

-- A row that is not unique makes the array's rows not unique.
/--
error: `addShared` promises a result whose elements are unique, and here that depends on `row`, which is not marked `@*`
-/
#guard_msgs in
def addShared (xss : @* Array (@* Array Nat)) (row : Array Nat) : @* Array (@* Array Nat) :=
  xss.push row

/--
error: `bump` needs `xs` to be unique, which here is an element of an intermediate value, but it comes from `addShared`, which makes no promise about its elements
-/
#guard_msgs in
@[noinline] def runAddShared (n : Nat) : Nat :=
  let r := mk n
  (bumpAll (addShared (mkRows n) r)).size + r.size

/--
info: shared RC uniq:bump/xs
---
info: 6
-/
#guard_msgs in
#eval runAddShared 3

-- While the array is still needed, a row read out of it is still held by it.
/--
error: `bump` needs `xs` to be unique, but it is still held as an element of `xss`
-/
#guard_msgs in
def twoOut (xss : @* Array (@* Array Nat)) (i j : Nat) (hi : i < xss.size) (hj : j < xss.size) :
    Array Nat × Array Nat :=
  (bump xss[i] 0, bump xss[j] 0)

@[noinline] def runTwoOut (n : Nat) : Nat :=
  let rows := mkRows n
  if h : 1 < rows.size then (twoOut rows 0 1 (by omega) h).1.size else 0

/--
info: shared RC uniq:bump/xs
---
info: 4
-/
#guard_msgs in
#eval runTwoOut 3

-- Holding a row on the side means the array no longer has its rows to itself.
/--
error: `bumpAll` needs `xss` to be unique, but `r` still refers to an element of `xss`
---
error: `bump` needs `xs` to be unique, which here is an element of `xss`, but `r` still refers to an element of `xss`
-/
#guard_msgs in
def keepRow (xss : @* Array (@* Array Nat)) : Array (Array Nat) × Array Nat :=
  let r := xss[0]!
  (bumpAll xss, r)

@[noinline] def runKeepRow (n : Nat) : Nat := (keepRow (mkRows n)).2.size

/--
info: shared RC uniq:bump/xs
---
info: 4
-/
#guard_msgs in
#eval runKeepRow 3

-- Two reads under different index variables may be the same slot. If they are, overwriting it
-- releases the array's reference but the other variable still holds the row.
/--
error: `bump` needs `xs` to be unique, but it may be the same element as another one of `xss`, known under a different index
-/
#guard_msgs in
def twoSlots (xss : @* Array (@* Array Nat)) (i j : Nat) (hi : i < xss.size) (hj : j < xss.size) :
    Array Nat × Array Nat :=
  let a := xss[i]
  let b := xss[j]
  let xss := xss.set! i #[]
  (bump a 0, b.push xss.size)

@[noinline] def runTwoSlots (n : Nat) : Nat :=
  let rows := mkRows n
  if h : 0 < rows.size then (twoSlots rows 0 0 h h).1.size else 0

/--
info: shared RC uniq:bump/xs
---
info: 4
-/
#guard_msgs in
#eval runTwoSlots 3

-- A real catch. When `i` is out of bounds, `swapAt!` panics and hands back the placeholder as if it
-- were the row, and the placeholder is a constant that every call shares. `bumpAt` above checks
-- the bound instead. Not run here: the panic message carries library line numbers.
/--
error: `bump` needs `xs` to be unique, but it is part of a value that is not unique: it comes from `panicCore`, which makes no promise about its result
---
error: `bumpAtBang` promises a unique result, but it comes from `Array.set!`, whose result is only unique when its argument is
---
error: `bumpAtBang` promises a result whose elements are unique, but nothing says its elements are unique
-/
#guard_msgs in
def bumpAtBang (xss : @* Array (@* Array Nat)) (i : Nat) : @* Array (@* Array Nat) :=
  let (x, xss) := xss.swapAt! i #[]
  xss.set! i (bump x 0)

/-! ## Two holes found by proving a model of the checker, and by probing next to the first -/

-- `xss[i]!` out of range panics, carries on, and returns the type's default: a shared constant.
-- So what it returns is never known to be the row.
/--
error: `firstRowBang` promises a unique result, but it is an element of `xss`, and a read with `[i]!` returns a shared default value when the index is out of range
-/
#guard_msgs in
def firstRowBang (xss : @* Array (@* Array Nat)) : @* Array Nat := xss[0]!

@[noinline] def runFirstRowBang (n : Nat) : Nat :=
  let xss : Array (Array Nat) := Array.mkEmpty n
  (firstRowBang xss).size

-- Two rows read under different indices may be the same row, so neither is trusted. They are
-- still rows: while one is held, the array does not have its rows to itself.
/--
error: `bumpAll` needs `xss` to be unique, but `a` still refers to an element of `xss`
---
error: `bump` needs `xs` to be unique, which here is an element of `xss`, but `a` still refers to an element of `xss`
-/
#guard_msgs in
def heldTwo (xss : @* Array (@* Array Nat)) (i j : Nat) (hi : i < xss.size) (hj : j < xss.size) :
    Nat :=
  let a := xss[i]
  let b := xss[j]
  let k := b.size
  let ys := bumpAll xss
  ys.size + a.size + k

@[noinline] def runHeldTwo (n : Nat) : Nat :=
  let rows := mkRows n
  if h : 1 < rows.size then heldTwo rows 0 1 (by omega) h else 0

/--
info: shared RC uniq:bump/xs
---
info: 11
-/
#guard_msgs in
#eval runHeldTwo 3

-- A slot set to a shared value is remembered by the variable used as its index. A read under
-- another variable may be that very slot. Found by the proof of the model, as the fifth was.
/--
error: `bumpCall` needs `xs` to be unique, but it is an element of `xss`, and it may be the slot that was set to a value that is not unique
-/
#guard_msgs in
def flawedAlias (xss : @* Array (@* Array Nat)) (shared : Array Nat) (i j : Nat)
    (hi : i < xss.size) : Nat :=
  let xss := xss.set i shared
  if hj : j < xss.size then
    let row := xss[j]
    (bumpCall row 0).size + shared.size
  else 0

@[noinline] def runFlawedAlias (n : Nat) : Nat :=
  let rows := mkRows n
  let s := mk (n + 5)
  if h : 0 < rows.size then flawedAlias rows s 0 0 h + s.size else 0

/--
info: shared RC uniq:bumpCall/xs
---
info: 24
-/
#guard_msgs in
#eval runFlawedAlias 3

/-! ## Found by generating random programs (`scripts/fuzz`) -/

-- A row stored under `i`, then read under `j` and again under `i`. With `i = j` the two reads
-- are one row. Nothing was held when the second read happened, so the old guard said nothing.
/--
error: `bump` needs `xs` to be unique, but it may be the same element as another one of `xss`, known under a different index
-/
#guard_msgs in
def storedThenTwo (xss : @* Array (@* Array Nat)) (i j : Nat) : Nat :=
  let xss := xss.set! i (mk (i + 8))
  match xss[j]? with
  | none => 0
  | some r1 =>
    match xss[i]? with
    | none => 0
    | some r2 => (bump r2 0).size + (bump r1 0).size + xss.size

@[noinline] def runStoredThenTwo (n : Nat) : Nat := storedThenTwo (mkRows n) 0 0

/--
info: shared RC uniq:bump/xs
---
info: 18
-/
#guard_msgs in
#eval runStoredThenTwo 3

-- A row known under `j`, a store under `i` that may overwrite it, then both read back.
/--
error: `bump` needs `xs` to be unique, but it may have been overwritten: a slot of `xss` was set under a different index
-/
#guard_msgs in
def overwrittenThenTwo (xss : @* Array (@* Array Nat)) (i j : Nat) : Nat :=
  match xss[j]? with
  | none => 0
  | some r0 =>
    let k := r0.size
    let xss := xss.set! i (mk (i + 8))
    match xss[j]? with
    | none => 0
    | some r1 =>
      match xss[i]? with
      | none => 0
      | some r2 => (bump r2 0).size + (bump r1 0).size + xss.size + k

@[noinline] def runOverwrittenThenTwo (n : Nat) : Nat := overwrittenThenTwo (mkRows n) 0 0

/--
info: shared RC uniq:bump/xs
---
info: 22
-/
#guard_msgs in
#eval runOverwrittenThenTwo 3

-- Only the row read under `j` is used as unique; the one read under `i` is merely looked at.
/--
error: `bump` needs `xs` to be unique, but it may be the same element as another one of `xss`, known under a different index
-/
#guard_msgs in
def storedThenOne (xss : @* Array (@* Array Nat)) (i j : Nat) : Nat :=
  let xss := xss.set! i (mk (i + 8))
  match xss[j]? with
  | none => 0
  | some r1 =>
    match xss[i]? with
    | none => 0
    | some r2 => (bump r1 0).size + r2.size + xss.size

@[noinline] def runStoredThenOne (n : Nat) : Nat := storedThenOne (mkRows n) 0 0

/--
info: shared RC uniq:bump/xs
---
info: 18
-/
#guard_msgs in
#eval runStoredThenOne 3

-- A row is read and kept; a swap makes the checker lose track of which slot it was in, but
-- not of the fact that it is held.
/--
error: `bumpAll` needs `xss` to be unique, but an intermediate value still refers to an element of `xss`
---
error: `bump` needs `xs` to be unique, which here is an element of `xss`, but an intermediate value still refers to an element of `xss`
-/
#guard_msgs in
def heldAcrossSwap (xss : @* Array (@* Array Nat)) (i j : Nat) : Nat :=
  match xss[j]? with
  | none => 0
  | some r0 =>
    let xss := xss.swapIfInBounds i j
    (bumpAll xss).size + r0.size

@[noinline] def runHeldAcrossSwap (n : Nat) : Nat := heldAcrossSwap (mkRows n) 0 0

/--
info: shared RC uniq:bump/xs
---
info: 6
-/
#guard_msgs in
#eval runHeldAcrossSwap 3

/-! ## From the proof session's audit of the element rules -/

structure CounterP where
  buf : @* Array Nat
  n : Nat

@[noinline] def CounterP.bumpBuf (c : @* CounterP) : @* CounterP := { c with buf := bumpCall c.buf 0 }

@[noinline] def mkCs (n : Nat) : @* Array (@* CounterP) :=
  ((Array.mkEmpty 2).push { buf := mk n, n := 0 }).push { buf := mk (n + 1), n := 1 }

-- A part of the row in slot `i` is kept and the row let go; then the row in slot `j` is read.
-- If `i = j` its `buf` is the part still held.
/--
error: `CounterP.bumpBuf` needs `c` to be unique, but it may be the same element as another one of `cs`, known under a different index
-/
#guard_msgs in
def heldPart (cs : @* Array (@* CounterP)) (i j : Nat) (hi : i < cs.size) (hj : j < cs.size) : Nat :=
  let g := (cs[i]).buf
  let c := cs[j]
  let c := c.bumpBuf
  c.n + g.size

@[noinline] def runHeldPart (n : Nat) : Nat :=
  let cs := mkCs n
  if h : 0 < cs.size then heldPart cs 0 0 h h else 0

/--
info: shared RC uniq:bumpCall/xs
---
info: 3
-/
#guard_msgs in
#eval runHeldPart 3

-- A unique row is stored under `k`; the last slot is popped and a shared row pushed in its
-- place. A read under `k` does not find the row that was stored: with `k` last, it is the shared one.
/--
error: `bumpCall` needs `xs` to be unique, but it may be the same element as another one of `xss`, known under a different index
-/
#guard_msgs in
def popPush (xss : @* Array (@* Array Nat)) (v : @* Array Nat) (shared : Array Nat) (k : Nat) : Nat :=
  let xss := xss.set! k v
  let xss := xss.pop
  let xss := xss.push shared
  if h : k < xss.size then
    let x := xss[k]
    (bumpCall x 0).size + shared.size
  else 0

@[noinline] def runPopPush (n : Nat) : Nat := popPush (mkRows n) (mk (n + 4)) (mk (n + 9)) ((mkRows n).size - 1)

/--
info: shared RC uniq:bumpCall/xs
---
info: 24
-/
#guard_msgs in
#eval runPopPush 3

@[noinline] def bumpCs (cs : @* Array (@* CounterP)) : @* Array (@* CounterP) := cs.map (·.bumpBuf)

-- A field of a row is kept and the array handed on. The checker does not know what a row is
-- built with, so it cannot tell whether that field is under a contract; it has to assume so.
/--
error: `bumpCs` needs `cs` to be unique, but `buf` still refers to field `buf` of an intermediate value
---
error: `CounterP.bumpBuf` needs `c` to be unique, which here is an element of `cs`, but `buf` still refers to field `buf` of an intermediate value
-/
#guard_msgs in
def heldOne (cs : @* Array (@* CounterP)) (i : Nat) (hi : i < cs.size) : Nat :=
  let g := (cs[i]).buf
  let cs := bumpCs cs
  cs.size + g.size

@[noinline] def runHeldOne (n : Nat) : Nat :=
  let cs := mkCs n
  if h : 0 < cs.size then heldOne cs 0 h else 0

/--
info: shared RC uniq:bumpCall/xs
---
info: 5
-/
#guard_msgs in
#eval runHeldOne 3

-- The same when the row is no longer trusted (another index may name it) and nothing holds it:
-- a part of it is still held.
/--
error: `bumpCs` needs `cs` to be unique, but `buf` still refers to field `buf` of an intermediate value
---
error: `CounterP.bumpBuf` needs `c` to be unique, which here is an element of `cs`, but `buf` still refers to field `buf` of an intermediate value
-/
#guard_msgs in
def heldPartHand (cs : @* Array (@* CounterP)) (i j : Nat) (hi : i < cs.size) (hj : j < cs.size) :
    Nat :=
  let g := (cs[i]).buf
  let k := (cs[j]).n
  let cs := bumpCs cs
  cs.size + g.size + k

@[noinline] def runHeldPartHand (n : Nat) : Nat :=
  let cs := mkCs n
  if h : 0 < cs.size then heldPartHand cs 0 0 h h else 0

/--
info: shared RC uniq:bumpCall/xs
---
info: 5
-/
#guard_msgs in
#eval runHeldPartHand 3

-- The same with an array built here, whose type the checker does not have: what a row is built
-- with is then unknown, and a field of it has to be assumed to be under a contract.
/--
error: `bumpCs` needs `cs` to be unique, but `buf` still refers to a field of an intermediate value
---
error: `CounterP.bumpBuf` needs `c` to be unique, which here is an element of `cs`, but `buf` still refers to a field of an intermediate value
-/
#guard_msgs in
def heldOneLocal (n i : Nat) : Nat :=
  let cs : Array CounterP := ((Array.mkEmpty 2).push { buf := mk n, n := 0 }).push { buf := mk (n + 1), n := 1 }
  if h : i < cs.size then
    let g := (cs[i]).buf
    let cs := bumpCs cs
    cs.size + g.size
  else 0

/--
info: shared RC uniq:bumpCall/xs
---
info: 5
-/
#guard_msgs in
#eval heldOneLocal 3 0
