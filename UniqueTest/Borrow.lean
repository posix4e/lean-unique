import UniqueTest.Elements
import UniqueTest.Structures

/-!
# Lending

A unique value can be lent (`@&`) and is still unique afterwards, provided the borrower kept
nothing: not the value, and not any part of it. The checker infers what each function keeps.
Keeping a part is the subtle case: the value itself comes back with one reference, but one of its
`@*` fields or elements now has two.
-/

set_option compiler.check true

/-! ## Accepted: the borrower only looks -/

@[noinline] def rowLen (xss : @& Array (Array Nat)) (i : Nat) : Nat := xss[i]!.size

/-- Lent twice, through two levels, then updated in place. -/
def lendThenBump (xss : @* Array (@* Array Nat)) : @* Array (@* Array Nat) :=
  let n := sizes xss + rowLen xss 0
  bumpAll (xss.push (mk n))

def lendCounter (c : @* Counter) : @* Counter :=
  let t := c.total
  (c.push t).bumpBuf

@[noinline] def runLend (n : Nat) : Nat :=
  (lendThenBump (mkRows n)).size + (lendCounter ((Counter.new n).push 1)).n

/-- info: 5 -/
#guard_msgs in
#eval runLend 3

/-! ## Rejected: the borrower keeps a part -/

@[noinline] def firstOf (xss : @& Array (Array Nat)) : Array Nat := xss[0]!
@[noinline] def bufOf (c : @& Counter) : Array Nat := c.buf
@[noinline] def boxRow (xss : @& Array (Array Nat)) : Option (Array Nat) := some xss[0]!

-- `firstOf` returns a row of the array it was lent. The array comes back with one reference;
-- the row has two.
/--
error: `bump` needs `xs` to be unique, which here is an element of `xss`, but `firstOf` may still hold one of its elements
-/
#guard_msgs in
def keepPart (xss : @* Array (@* Array Nat)) : Array (Array Nat) × Array Nat :=
  let r := firstOf xss
  (bumpAll xss, r)

@[noinline] def runKeepPart (n : Nat) : Nat := (keepPart (mkRows n)).2.size

/--
info: shared RC uniq:bump/xs
---
info: 4
-/
#guard_msgs in
#eval runKeepPart 3

-- The same through a structure field.
/--
error: `Counter.bumpBuf` needs `c` to be unique, but `bufOf` may still hold part of it
-/
#guard_msgs in
def keepBufVia (c : @* Counter) : Counter × Array Nat :=
  let b := bufOf c
  (c.bumpBuf, b)

@[noinline] def runKeepBufVia (n : Nat) : Nat := (keepBufVia ((Counter.new n).push 1)).2.size

/--
info: shared RC uniq:bump/xs
---
info: 1
-/
#guard_msgs in
#eval runKeepBufVia 3

-- The part does not have to be returned bare: here it is wrapped first.
/--
error: `bump` needs `xs` to be unique, which here is an element of `xss`, but `boxRow` may still hold one of its elements
-/
#guard_msgs in
def keepBoxed (xss : @* Array (@* Array Nat)) : Array (Array Nat) × Option (Array Nat) :=
  let r := boxRow xss
  (bumpAll xss, r)

@[noinline] def runKeepBoxed (n : Nat) : Nat := (keepBoxed (mkRows n)).1.size

/--
info: shared RC uniq:bump/xs
---
info: 2
-/
#guard_msgs in
#eval runKeepBoxed 3

-- Nor does it take a call: storing a row in a new value keeps it just the same.
/--
error: `bump` needs `xs` to be unique, which here is an element of `xss`, but part of it was given to a constructor
-/
#guard_msgs in
def localStore (xss : @* Array (@* Array Nat)) : Array (Array Nat) × Option (Array Nat) :=
  let r := some xss[0]!
  (bumpAll xss, r)

@[noinline] def runLocalStore (n : Nat) : Nat := (localStore (mkRows n)).1.size

/--
info: shared RC uniq:bump/xs
---
info: 2
-/
#guard_msgs in
#eval runLocalStore 3
