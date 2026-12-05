import UniqueTest.Common

/-!
# Structures

A field marked `@*` is held by its structure alone, when the structure is itself unique. So a
field can be taken out of a unique structure and updated in place, and a structure counts as
unique only while nobody holds one of its `@*` fields on the side.

The run-time marker on a `@* Counter` looks only at the reference to the counter, not at its
fields. Evidence about a field therefore comes from a marker where the field is used: `bump`, or
the promise on the result of `Counter.steal`.
-/

set_option compiler.check true

structure Counter where
  buf : @* Array Nat
  n : Nat

/-! ## Accepted -/

def Counter.new (n : Nat) : @* Counter := { buf := Array.mkEmpty n, n := 0 }

/-- The update takes `buf` out, releases `c`, pushes in place and builds the new counter. -/
def Counter.push (c : @* Counter) (v : Nat) : @* Counter :=
  { c with buf := c.buf.push v, n := c.n + 1 }

def Counter.push2 (c : @* Counter) (v : Nat) : @* Counter :=
  match c with
  | { buf, n } => { buf := buf.push v, n := n + 1 }

/-- Reading through a borrowed structure. -/
def Counter.total (c : @& Counter) : Nat := c.buf.size + c.n

/-- Giving up the structure hands over its unique field. -/
def Counter.steal (c : @* Counter) : @* Array Nat := c.buf

/-- A contract on the field's use: `bump` needs the buffer to be unique, and it is. -/
def Counter.bumpBuf (c : @* Counter) : @* Counter := { c with buf := bump c.buf 0 }

def Counter.ofArray (xs : @* Array Nat) : @* Counter := { buf := xs, n := 0 }

def Counter.twoSteps (c : @* Counter) : @* Counter := (c.push 1).push 2

def Counter.readThenPush (c : @* Counter) : @* Counter := let t := c.total; c.push t

@[noinline] def runCounters (n : Nat) : Nat :=
  let c := Counter.new (n + 1)
  let c := c.push 1
  let c := c.push2 2
  let c := c.bumpBuf
  let c := c.twoSteps
  let c := c.readThenPush
  let d := Counter.ofArray (mk (n + 2))
  (bumpCall c.steal 0).size + (bumpCall d.bumpBuf.steal 0).size

/-- info: 10 -/
#guard_msgs in
#eval runCounters 3

/-! ## Rejected -/

-- A borrowed structure still holds its field.
/--
error: `Counter.peekSteal` promises a unique result, but it is still held as field `buf` of `c`
-/
#guard_msgs in
def Counter.peekSteal (c : @& Counter) : @* Array Nat := c.buf

@[noinline] def runPeekSteal (n : Nat) : Nat :=
  let c := Counter.new (n + 1)
  (Counter.peekSteal c).size + c.total

/--
info: shared RC uniq:Counter.peekSteal/result
---
info: 0
-/
#guard_msgs in
#eval runPeekSteal 3

-- The field is only unique if the structure was.
/--
error: `Counter.stealShared` promises a unique result, and here that depends on `c`, which is not marked `@*`
-/
#guard_msgs in
def Counter.stealShared (c : Counter) : @* Array Nat := c.buf

/--
error: `Counter.stealShared` promises a unique result, which here comes out of `c`, but `c` is used again afterwards, so a second reference to it is kept
-/
#guard_msgs in
@[noinline] def runStealShared (n : Nat) : Nat :=
  let c := Counter.new (n + 1)
  (Counter.stealShared c).size + c.total

/--
info: shared RC uniq:Counter.stealShared/result
---
info: 0
-/
#guard_msgs in
#eval runStealShared 3

-- A field that is not marked `@*` promises nothing, however unique its structure.
structure Tagged where
  buf : Array Nat
  tag : Nat

/--
error: `Tagged.steal` promises a unique result, and here that is field `buf` of `t`, and `buf` is not marked `@*`
-/
#guard_msgs in
def Tagged.steal (t : @* Tagged) : @* Array Nat := t.buf

-- The caller is told as well: what it passes does hold `buf` twice.
/--
error: `Tagged.steal` promises a unique result, which here is field `buf` of `t`, but nothing says `t` alone holds that field
-/
#guard_msgs in
@[noinline] def runTaggedSteal (n : Nat) : Nat :=
  let a := mk n
  let t : Tagged := { buf := a, tag := 0 }
  t.steal.size + a.size

/--
info: shared RC uniq:Tagged.steal/result
---
info: 6
-/
#guard_msgs in
#eval runTaggedSteal 3

-- Building a unique structure needs unique values for its `@*` fields.
/--
error: `Counter.fromShared` promises a unique result, and here that depends on `xs`, which is not marked `@*`
-/
#guard_msgs in
def Counter.fromShared (xs : Array Nat) : @* Counter := { buf := xs, n := 0 }

/--
error: `Counter.fromShared` promises a unique result, but `a` is used again afterwards, so a second reference to it is kept
---
error: `Counter.steal` needs `c` to be unique, but it comes from `Counter.fromShared`, whose result is only unique when its argument is
-/
#guard_msgs in
@[noinline] def runFromShared (n : Nat) : Nat :=
  let a := mk n
  (Counter.fromShared a).steal.size + a.size

/--
info: shared RC uniq:Counter.steal/result
---
info: 6
-/
#guard_msgs in
#eval runFromShared 3

-- Holding the field on the side means the structure no longer has it to itself.
/--
error: `Counter.bumpBuf` needs `c` to be unique, but `buf` still refers to field `buf` of `c`
-/
#guard_msgs in
def Counter.keepBuf (c : @* Counter) : Counter × Array Nat := let b := c.buf; (c.bumpBuf, b)

@[noinline] def runKeepBuf (n : Nat) : Nat := (Counter.keepBuf ((Counter.new n).push 1)).2.size

/--
info: shared RC uniq:bump/xs
---
info: 1
-/
#guard_msgs in
#eval runKeepBuf 3

-- The same field used twice.
/--
error: `bump` needs `xs` to be unique, but `buf` is used again afterwards, so a second reference to it is kept
---
error: `Counter.dupBuf` promises a unique result, but its `@*` field `buf` is not unique: it was also given to `bump`
-/
#guard_msgs in
def Counter.dupBuf (c : @* Counter) : @* Counter := { buf := c.buf, n := (bump c.buf 0).size }

@[noinline] def runDupBuf (n : Nat) : Nat := (Counter.dupBuf ((Counter.new n).push 1)).n

/--
info: shared RC uniq:bump/xs
---
info: 1
-/
#guard_msgs in
#eval runDupBuf 3

-- A field given away on one path only. The field's object has no variable holding it afterwards,
-- only the structure, so it once looked untouched: reading it again and releasing the structure
-- made it seem unique while `stash` still held it. Found by the proof, not by a test. The branch
-- matters: without it the compiler merges the two reads into one variable.
@[noinline] def stash (xs : Array Nat) : Array (Array Nat) := #[xs]

/--
error: `bumpCall` needs `xs` to be unique, but it was also given to `stash`
-/
#guard_msgs in
@[noinline] def Counter.leak (c : @* Counter) (flag : Bool) : Nat :=
  let kept := if flag then stash c.buf else #[]
  let b := bumpCall c.buf 0
  kept.size + b.size

@[noinline] def runGivenAway (n : Nat) : Nat :=
  Counter.leak { buf := mk (n + 1), n := 0 } (n > 0)

/--
info: shared RC uniq:bumpCall/xs
---
info: 5
-/
#guard_msgs in
#eval runGivenAway 3
