import UniqueTest.Common

/-!
# Unique values inside pairs, `Option` and `Except`

A function that builds a pair out of two arrays nobody else holds returns a pair whose halves are
each held by it alone. Nothing in `Prod` says so, so the function's summary does: for each
constructor the result can be, which fields it alone holds. A caller that takes a half out of a
pair it alone holds then owns that half.

The promise can be written down: `@*` on a type argument of the result, as in
`@* Array Nat × @* Array Nat` or `Option (@* Array Nat)`.
-/

set_option compiler.check true

namespace Parts

/-! ## Accepted -/

@[noinline] def twoArrays (n : Nat) : @* Array Nat × @* Array Nat := (mk n, mk (n + 1))

@[noinline] def usePair (n : Nat) : Nat :=
  let (a, b) := twoArrays n
  (bumpCall a 0).size + (bumpCall b 0).size

/-- A unique argument goes into the pair and comes back out of it. -/
@[noinline] def withCount (xs : @* Array Nat) : Nat × @* Array Nat := (xs.size, xs.push 1)

@[noinline] def useWithCount (n : Nat) : Nat :=
  let (k, xs) := withCount (mk n)
  (bumpCall xs 0).size + k

@[noinline] def maybeArray (n : Nat) : Option (@* Array Nat) :=
  if n == 0 then none else some (mk n)

@[noinline] def useOption (n : Nat) : Nat :=
  match maybeArray n with
  | some xs => (bumpCall xs 0).size
  | none => 0

@[noinline] def checked (xs : @* Array Nat) (i : Nat) : Except String (@* Array Nat) :=
  if i < xs.size then .ok (xs.set! i 1) else .error "out of range"

@[noinline] def useExcept (n : Nat) : Nat :=
  match checked (mk n) 0 with
  | .ok xs => (bumpCall xs 0).size
  | .error _ => 0

/-- No annotation anywhere: the promise is inferred and passes through a wrapper. -/
@[noinline] def plainPair (n : Nat) : Array Nat × Array Nat := (mk n, mk (n + 2))
@[noinline] def wrapped (n : Nat) : Array Nat × Array Nat := plainPair (n + 1)

@[noinline] def usePlain (n : Nat) : Nat :=
  let (a, b) := wrapped n
  (bumpCall a 0).size + (bumpCall b 0).size

/-- A loop that carries a pair of arrays, each updated in place. -/
@[noinline] def partition (xs : Array Nat) : Array Nat × Array Nat := Id.run do
  let mut small := Array.mkEmpty xs.size
  let mut big := Array.mkEmpty (xs.size + 1)
  for x in xs do
    if x < 5 then small := small.push x else big := big.push x
  return (small, big)

@[noinline] def usePartition (n : Nat) : Nat :=
  let (a, b) := partition (mk n)
  (bumpCall (a.push 1) 0).size + (bumpCall (b.push 1) 0).size

/-- The pair goes away and its halves, taken out first, are each still held once. -/
@[noinline] def swapHalves (n : Nat) : @* Array Nat × @* Array Nat :=
  let p := twoArrays n
  (p.2, p.1)

@[noinline] def useSwap (n : Nat) : Nat :=
  let (a, b) := swapHalves n
  (bumpCall a 0).size + (bumpCall b 0).size

/-- `checked` passed along: still the caller's own when it is `ok`. -/
@[noinline] def checkedTwice (xs : @* Array Nat) : Except String (@* Array Nat) :=
  match checked xs 0 with
  | .ok ys => checked ys 1
  | .error e => .error e

@[noinline] def useCheckedTwice (n : Nat) : Nat :=
  match checkedTwice (mk n) with
  | .ok xs => (bumpCall xs 0).size
  | .error _ => 0

/-- A loop that carries a pair as its state: each half is taken out, updated in place, put back. -/
@[noinline] def splitLoop (xs : @& Array Nat) (i : Nat) (acc : Array Nat × Array Nat) :
    Array Nat × Array Nat :=
  if h : i < xs.size then
    let x := xs[i]
    if x < 5 then splitLoop xs (i + 1) (acc.1.push x, acc.2)
    else splitLoop xs (i + 1) (acc.1, acc.2.push x)
  else acc

@[noinline] def useSplit (n : Nat) : Nat :=
  let (a, b) := splitLoop (mk n) 0 (mk (n + 1), mk (n + 2))
  (bumpCall a 0).size + (bumpCall b 0).size

/-- The same through the library's `foldl`: the loop the compiler makes for it carries the pair. -/
@[noinline] def splitFold (xs : @& Array Nat) : @* Array Nat × @* Array Nat :=
  xs.foldl (init := (Array.mkEmpty xs.size, Array.mkEmpty (xs.size + 1)))
    fun (a, b) x => if x < 5 then (a.push x, b) else (a, b.push x)

@[noinline] def useSplitFold (n : Nat) : Nat :=
  let (a, b) := splitFold (mk n)
  (bumpCall (a.push 1) 0).size + (bumpCall b 0).size

/-- The same about a parameter, written down: the pair alone holds its first half. -/
@[noinline] def takeFst (p : @* (@* Array Nat × Nat)) : @* Array Nat := p.1

@[noinline] def useTakeFst (n : Nat) : Nat := (bumpCall (takeFst (mk n, n)) 0).size

@[noinline] def runParts (n : Nat) : Nat :=
  usePair n + useWithCount n + useOption n + useExcept n + usePlain n + usePartition n
    + useSwap n + useCheckedTwice n + useSplit n + useTakeFst n + useSplitFold n

/-- info: 64 -/
#guard_msgs in
#eval runParts 3

/-! ## Rejected -/

-- One half is somebody else's.
/--
error: `Parts.sharedHalf` promises that a value inside its result is unique, but its field `snd` is not unique: `xs` is only borrowed here, so the caller still holds it
-/
#guard_msgs in
def sharedHalf (xs : @& Array Nat) : @* Array Nat × @* Array Nat := (mk xs.size, xs)

-- The same array twice.
/--
error: `Parts.twice` promises that a value inside its result is unique, but its field `fst` is not unique: `xs` is used again afterwards, so a second reference to it is kept
-/
#guard_msgs in
def twice (n : Nat) : @* Array Nat × @* Array Nat := let xs := mk n; (xs, xs)

-- Unique only if the argument was, and the argument does not say so.
/--
error: `Parts.passHalf` promises that a value inside its result is unique, and here that depends on `xs`, which is not marked `@*`
-/
#guard_msgs in
def passHalf (xs : Array Nat) : Nat × @* Array Nat := (0, xs)

-- One branch keeps the promise and the other does not.
/--
error: `Parts.sometimes` promises that a value inside its result is unique, but its field `val` is not unique: `xs` is only borrowed here, so the caller still holds it
-/
#guard_msgs in
def sometimes (xs : @& Array Nat) (n : Nat) : Option (@* Array Nat) :=
  if n == 0 then some (mk (n + 4)) else some xs

-- The error branch is a shared constant, which is fine. An `ok` that is one is not.
/--
error: `Parts.constOk` promises that a value inside its result is unique, but the result itself is not known to be unique
-/
#guard_msgs in
def constOk (n : Nat) : Except String (@* Array Nat) :=
  if n == 0 then .error "none" else .ok #[1, 2, 3]

@[noinline] def aliasedPair (n : Nat) : Array Nat × Array Nat := let xs := mk n; (xs, xs)

-- No promise is inferred for a pair holding one array twice.
/--
error: `bumpCall` needs `xs` to be unique, but it is field `fst` of an intermediate value, and `fst` is not marked `@*`
-/
#guard_msgs in
def useAliased (n : Nat) : Nat :=
  let (a, b) := aliasedPair n
  (bumpCall a 0).size + b.size

-- The pair is kept, so the half taken out of it is held twice.
/--
error: `bumpCall` needs `xs` to be unique, but `fst` is used again afterwards, so a second reference to it is kept
-/
#guard_msgs in
def keepPair (n : Nat) : Nat :=
  let p := twoArrays n
  (bumpCall p.1 0).size + p.2.size + p.1.size

@[noinline] def nested (n : Nat) : (Array Nat × Array Nat) × Array Nat := (twoArrays n, mk n)

-- A pair inside a pair: promises are followed further in than one level.
#guard_msgs in
def useNested (n : Nat) : Nat :=
  let r := nested n
  let p := r.1
  (bumpCall p.1 0).size + r.2.size

/-- info: 6 -/
#guard_msgs in
#eval useNested 3

@[noinline] def nestedTwice (n : Nat) : (Array Nat × Array Nat) × Array Nat :=
  let xs := mk n
  ((xs, mk (n + 1)), xs)

-- The same shape with one array in two places, one of them two levels down.
/--
error: `bumpCall` needs `xs` to be unique, but it is field `fst` of `fst`, and `fst` is not marked `@*`
-/
#guard_msgs in
def useNestedTwice (n : Nat) : Nat :=
  let r := nestedTwice n
  let p := r.1
  (bumpCall p.1 0).size + r.2.size

/--
info: shared RC uniq:bumpCall/xs
---
info: 6
-/
#guard_msgs in
#eval useNestedTwice 3

structure CounterL where
  buf : @* Array Nat
  n : Nat

@[noinline] def CounterL.push (c : @* CounterL) (v : Nat) : @* CounterL :=
  { c with buf := c.buf.push v, n := c.n + 1 }

/-- A `for` loop that returns early carries its variables two constructors down. -/
@[noinline] def loopEarly (xs : @& Array Nat) (n : Nat) : Nat := Id.run do
  let mut c : CounterL := { buf := Array.mkEmpty n, n := 0 }
  let mut total := 0
  for x in xs do
    if x == 99 then return 0
    c := c.push x
    total := total + x
  return c.n + total

/-- info: 9 -/
#guard_msgs in
#eval loopEarly (mk 0 |>.push 1 |>.push 2 |>.push 3) 4

@[noinline] def nOf (c : CounterL) : Nat := c.n

/-- The loop's shape written out: the counter sits two constructors down in the state. -/
@[noinline] def deepStep (k : Nat) (b : Option Nat × (CounterL × Nat)) : Option Nat × (CounterL × Nat) :=
  match k with
  | 0 => b
  | k + 1 => deepStep k (none, (b.2.1.push k, b.2.2 + k))

-- The counter is taken out of the state and kept, two levels down, and the state handed on.
/--
error: `Parts.CounterL.push` needs `c` to be unique, which here is field `fst` of `b`, but nothing says `b` alone holds that field
-/
#guard_msgs in
def deepHeld (n : Nat) : Nat :=
  let c : CounterL := { buf := Array.mkEmpty n, n := 0 }
  let b : Option Nat × (CounterL × Nat) := (none, (c, n))
  let kept := b.2.1
  let r := deepStep 3 b
  r.2.2 + nOf kept

/--
info: shared RC uniq:Parts.CounterL.push/c
---
info: 6
-/
#guard_msgs in
#eval deepHeld 3

-- The same loop starting from a counter whose buffer something else holds.
/--
error: `Parts.CounterL.push` needs `c` to be unique, which here is field `fst` of an intermediate value, but nothing says an intermediate value alone holds that field
-/
#guard_msgs in
def loopEarlyShared (xs : @& Array Nat) (s : Array Nat) : Nat := Id.run do
  let mut c : CounterL := { buf := s, n := 0 }
  let mut total := 0
  for x in xs do
    if x == 99 then return 0
    c := c.push x
    total := total + x
  return c.n + total + s.size

@[noinline] def countOf (xs : Array Nat) : Nat × Array Nat := (xs.size, xs)

-- The half is the caller's own only if the argument was, and here the argument is kept.
/--
error: `bumpCall` needs `xs` to be unique, but it is field `snd` of an intermediate value, and `snd` is not marked `@*`
-/
#guard_msgs in
def useCountOf (n : Nat) : Nat :=
  let xs := mk n
  let (k, ys) := countOf xs
  (bumpCall ys 0).size + xs.size + k

@[noinline] def freshOrConst (n : Nat) : Except (Array Nat) (Array Nat) :=
  if n == 0 then .ok #[1, 2, 3] else .error (mk n)

-- Fresh when it is `error`, a shared constant when it is `ok`: each branch is judged on its own.
/--
error: `bumpCall` needs `xs` to be unique, but it is a field of an intermediate value
-/
#guard_msgs in
def useFreshOrConst (n : Nat) : Nat :=
  match freshOrConst n with
  | .ok xs => (bumpCall xs 0).size
  | .error xs => (bumpCall xs 0).size

@[noinline] def wholeSize (e : @* Except (Array Nat) (Array Nat)) : Nat :=
  match e with
  | .ok xs => xs.size
  | .error xs => xs.size + 1

-- The same for the result itself: its caller's own when it is `error`, not when it is `ok`.
/--
error: `Parts.wholeSize` needs `e` to be unique, but it comes from `Parts.freshOrConst`, which makes no promise about its result
-/
#guard_msgs in
def useWhole (n : Nat) : Nat :=
  let r := freshOrConst n
  match r with
  | .ok _ => wholeSize r
  | .error _ => wholeSize r + 1

-- The parameter's type says nothing about its first half.
/--
error: `Parts.takeFstBad` promises a unique result, and here that is field `fst` of `p`, and the type of `p` does not mark that field `@*`
-/
#guard_msgs in
def takeFstBad (p : @* (Array Nat × Nat)) : @* Array Nat := p.1

-- The pair is the caller's own, but the array in it is held twice.
/--
error: `Parts.takeFst` promises a unique result, which here is field `fst` of an intermediate value, but nothing says an intermediate value alone holds that field
---
error: `bumpCall` needs `xs` to be unique, but it comes from `Parts.takeFst`, whose result is only unique when its argument is
-/
#guard_msgs in
def useTakeShared (n : Nat) : Nat :=
  let xs := mk n
  (bumpCall (takeFst (xs, n)) 0).size + xs.size

-- The loop hands back what it was given when nothing is pushed, and that was held twice.
/--
error: `bumpCall` needs `xs` to be unique, but it is field `fst` of an intermediate value, and `fst` is not marked `@*`
-/
#guard_msgs in
def useSplitShared (n : Nat) : Nat :=
  let xs := mk n
  let (a, b) := splitLoop (mk 0) 0 (xs, mk (n + 1))
  (bumpCall a 0).size + b.size + xs.size

-- The branch must follow the call. Here another call comes first, and the checker does not rely
-- on nothing having happened to the result in between. (This one would run fine.)
/--
error: `bumpCall` needs `xs` to be unique, but it is field `a` of `r`, and `a` is not marked `@*`
-/
#guard_msgs in
def lateMatch (n : Nat) : Nat :=
  let r := freshOrConst n
  let k := (mk (n + 1)).size
  match r with
  | .error xs => (bumpCall xs 0).size + k
  | .ok _ => k

/-! The run-time evidence for five of the rejections: the marker fires. -/

/--
info: shared RC uniq:Parts.takeFst/result
shared RC uniq:bumpCall/xs
---
info: 6
-/
#guard_msgs in
#eval useTakeShared 3

/--
info: shared RC uniq:bumpCall/xs
---
info: 10
-/
#guard_msgs in
#eval useSplitShared 3


/--
info: shared RC uniq:bumpCall/xs
---
info: 9
-/
#guard_msgs in
#eval useCountOf 3


/--
info: shared RC uniq:bumpCall/xs
---
info: 6
-/
#guard_msgs in
#eval useAliased 3

/--
info: shared RC uniq:bumpCall/xs
---
info: 10
-/
#guard_msgs in
#eval keepPair 3

end Parts
