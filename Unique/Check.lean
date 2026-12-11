module

public meta import Lean.Compiler.LCNF
public import Unique.Instrument
public import Unique.Summary
public import Unique.Prims
public import Unique.Fields

/-!
# The checker: prove that no marker can fire

This runs after the compiler has inserted reference counting (`explicitRc`), on the code that will
actually execute. Counting uses before that point is not enough: a function that only returns its
argument keeps it borrowed and returns a second reference, so a program that uses everything once
can still hand a shared value to an in-place update.

The checker follows every reference. Each tracked variable names an *object*; an object records
which variables hold a reference to it and how many (`holders`), and whether anything we cannot see
may hold one too (`ext`). `inc`, `dec`, calls and constructors move those counts around exactly as
the runtime will. A marker `dbgTraceIfShared "uniq:…" y` passes when `y` holds the only reference.

Structures: an object also records which objects its fields hold. Reading a field (`oproj`) names
the field's object, which the structure still holds. Releasing the last reference to a structure
that nobody else holds releases its fields, and a field marked `@*` then belongs to whoever took it
out. In the other direction, a structure counts as unique only while nobody holds one of its `@*`
fields on the side.

Arrays work the same way, slot by slot. Reading an element names the object in that slot, which
the array still holds. Overwriting the slot of a unique array happens in place and releases it.
That is the pattern behind `Array.modify`, `Array.map` and `swapAt`: read, overwrite with a
placeholder, update, store back. Slots are told apart by the index *variable*; two reads under
different variables might be the same slot, so both are then treated as shared.

Branches are followed one path at a time. A join point (they are not recursive) is followed once
for each distinct state it is entered in (`St.canon`), so paths that have come back together are
not followed twice and no merging of states is needed.
-/

public meta section

namespace Unique
open Lean Compiler LCNF

/-- Who may hold a reference to an object besides the variables we track. -/
inductive Ext where
  /-- Nobody: `holders` is the whole story. -/
  | none
  /-- The caller: this is parameter `param`, lent to us. -/
  | borrowed (param : Nat)
  /-- Unknown others; `why` says so in the user's terms. -/
  | shared (why : String)
  /-- The result of a call that is ours alone if it turns out to be built with certain
  constructors (the object's `shape` says which). Until a `cases` settles it, it is treated as
  shared everywhere; its references are followed as for any other object meanwhile. -/
  | unsure (why : String)
  deriving Inhabited, BEq

structure Obj where
  /-- Variables holding references, with how many each holds. No zero entries. -/
  holders : List (FVarId × Nat) := []
  ext : Ext := .none
  /-- What about our own parameters this object's uniqueness rests on. -/
  deps : Array Dep := #[]
  /-- The object whose field or slot holds one reference to this one, if any. -/
  parent : Option Nat := none
  /-- What that field is, for messages: "field `buf` of `c`". -/
  origin : String := ""
  /-- Objects held by our fields, by `oproj` slot. Only those read or built in this function. -/
  fields : List (Nat × Nat) := []
  /-- Our constructor, when known, for reading field contracts. -/
  ctor? : Option Name := none
  /-- Array elements read or stored in this function, by the variable used as index. -/
  slots : List (FVarId × Nat) := []
  /-- Array elements we know of but can no longer place: the array was reordered or shortened
  since. It still holds each of them, in some slot, unless that slot was the one dropped. -/
  strays : List Nat := []
  /-- Array slots currently holding a value that is not unique, by index variable. -/
  flawed : List FVarId := []
  /-- `some deps`: every element is held by this array alone, provided `deps`. -/
  elems : Option (Array Dep) := none
  /-- When `elems` is `none`, why, as a clause: "its elements are …". -/
  elemsWhy : String := ""
  /-- Set when a reference to some part of this object went somewhere we do not follow. -/
  partsHeld : Option String := none
  /-- This object is our parameter number `i`, as it arrived. -/
  param? : Option Nat := none
  /-- A closure: the function, and the objects it captured, in order. Captured values that were
  unique are also in `fields`, held by the closure alone. -/
  closure? : Option (Name × Array (Option Nat)) := none
  /-- The result of calling our function-valued parameter number `i`. -/
  fromCall? : Option Nat := none
  /-- Held in a field its structure makes no promise about: we saw it put there unique, or the
  function that built the structure says so. Holding it on the side does not make the structure
  any less unique, since nobody may rely on the structure for it. -/
  loose : Bool := false
  /-- For the result of a call: what the callee promises about its fields. -/
  shape : Shape := none
  /-- Why some field of this object, built here, is not held by it alone. -/
  fieldWhy : Option String := none
  /-- What type the value has, when the compiler's typed form of the code says. It tells what a
  field of it is built with, and what an array's elements are. -/
  type? : Option Expr := none
  /-- This object is our parameter number `i` (empty path) or sits inside it as it arrived, at
  the end of this path of (constructor, field) steps. -/
  paramPath : Option (Nat × List (Name × Nat)) := none
  /-- `shape` lists every constructor the value can be. False for what a promise says of a
  field's own fields, which speaks only of the constructors it names. -/
  shapeTotal : Bool := true
  /-- Shared, but sitting in a slot its array promised to hold alone. While a variable holds it,
  the array's promise about its elements is off. -/
  promised : Bool := false
  deriving Inhabited

def Obj.held (o : Obj) (x : FVarId) : Nat := (o.holders.lookup x).getD 0

def Obj.setHeld (o : Obj) (x : FVarId) (n : Nat) : Obj :=
  let rest := o.holders.filter (·.1 != x)
  { o with holders := if n == 0 then rest else (x, n) :: rest }

def Obj.total (o : Obj) : Nat := o.holders.foldl (· + ·.2) 0

/-- `x` holds the only reference among tracked variables. -/
def Obj.soleHolder (o : Obj) (x : FVarId) : Bool := o.holders.length == 1 && o.held x == 1

/-- Everything this object holds in a field or a slot. -/
def Obj.children (o : Obj) : List Nat := o.fields.map (·.2) ++ o.slots.map (·.2) ++ o.strays

structure St where
  objOf : Std.HashMap FVarId Nat := {}
  objs : Std.HashMap Nat Obj := {}
  next : Nat := 0
  jps : Std.HashMap FVarId (FunDecl .impure) := {}
  /-- For each join point, the variables that were in scope where it was declared. -/
  jpScope : Std.HashMap FVarId (Array FVarId) := {}
  /-- Let-bound values seen so far, to read a marker's tag back. -/
  vals : Std.HashMap FVarId (LetValue .impure) := {}
  /-- The latest call result that is still `unsure`, if any. -/
  pending : Option Nat := none
  deriving Inhabited

namespace St

def obj? (st : St) (x : FVarId) : Option Obj := do st.objs[← st.objOf[x]?]?

def getObj (st : St) (id : Nat) : Obj := st.objs[id]?.getD {}

def newObj (st : St) (x : FVarId) (o : Obj) : St :=
  { st with objOf := st.objOf.insert x st.next, objs := st.objs.insert st.next o, next := st.next + 1 }

def modifyId (st : St) (id : Nat) (f : Obj → Obj) : St := { st with objs := st.objs.modify id f }

def modifyObj (st : St) (x : FVarId) (f : Obj → Obj) : St :=
  match st.objOf[x]? with
  | some id => st.modifyId id f
  | none => st

/-- `x` becomes another name for `y`'s object, holding nothing yet. -/
def alias (st : St) (x y : FVarId) : St :=
  match st.objOf[y]? with
  | some id => { st with objOf := st.objOf.insert x id }
  | none => st

def addRef (st : St) (x : FVarId) (n : Nat := 1) : St :=
  st.modifyObj x fun o => o.setHeld x (o.held x + n)

def dropRef (st : St) (x : FVarId) (n : Nat := 1) : St :=
  st.modifyObj x fun o => o.setHeld x (o.held x - n)

/-- Move one reference from `x` to `y` (same object). -/
def moveRef (st : St) (x y : FVarId) : St :=
  (st.alias y x).modifyObj x fun o => (o.setHeld x (o.held x - 1)).setHeld y (o.held y + 1)

/-- A field or element that some variable holds on the side, if there is one (searching inwards). -/
partial def heldChild? (st : St) (o : Obj) : Option Obj :=
  o.children.findSome? fun cid =>
    let c := st.getObj cid
    match c.ext with
    -- Not under a contract, as a rule: holding it changes nothing. The exception is an element
    -- the array promised, which we stopped trusting but which is still held twice if held here.
    | .shared _ =>
      if !c.promised then none
      else if c.holders.isEmpty then st.heldChild? c    -- a part of it may be held all the same
      else some c
    | _ => if c.loose then none else if c.holders.isEmpty then st.heldChild? c else some c

/-- `x` holds the only reference and nothing holds the object in a field or slot. -/
def soleRef (o : Obj) (x : FVarId) : Bool := o.soleHolder x && o.parent.isNone

/-- As `soleRef`, and none of its fields or elements under a contract is held on the side. -/
def intact (st : St) (o : Obj) (x : FVarId) : Bool :=
  soleRef o x && (st.heldChild? o).isNone && o.partsHeld.isNone

/-- The runtime's own test: exactly one reference. An in-place update needs no more than this. -/
def sole (st : St) (x : FVarId) : Bool :=
  match st.obj? x with
  | some o => o.ext == .none && soleRef o x
  | none => false

/-- What a `@*` contract asks for: one reference, and its `@*` parts untouched. -/
def exclusive (st : St) (x : FVarId) : Bool :=
  match st.obj? x with
  | some o => o.ext == .none && st.intact o x
  | none => false

/-- The conditions under which every element of `x` is held by it alone, if that is known. -/
def elemsOk (st : St) (x : FVarId) : Option (Array Dep) := do
  let o ← st.obj? x
  if o.flawed.isEmpty && (st.heldChild? o).isNone && o.partsHeld.isNone then o.elems else none

/-- The object is gone: its fields and slots no longer hold what they held. -/
partial def free (st : St) (id : Nat) : St :=
  let o := st.getObj id
  o.children.foldl (init := st.modifyId id fun o => { o with fields := [], slots := [], strays := [] })
    fun st cid =>
      let st := st.modifyId cid fun c => { c with parent := none, loose := false, promised := false }
      let c := st.getObj cid
      if c.total == 0 && c.ext == .none then st.free cid else st

/-- `cid` is no longer held by its parent; if nothing else held it, it is gone too. -/
def orphan (st : St) (cid : Nat) : St :=
  let st := st.modifyId cid fun c => { c with parent := none, loose := false, promised := false }
  let c := st.getObj cid
  if c.total == 0 && c.ext == .none then st.free cid else st

/-- Whether the object `cid`, a field of object `pid`, is held by `pid` and by nothing else, with
its own `@*` parts untouched: what a promise about that field needs. -/
def cleanChild (st : St) (pid cid : Nat) : Bool :=
  let c := st.getObj cid
  c.parent == some pid && c.ext == .none && c.holders.isEmpty && (st.heldChild? c).isNone
    && c.partsHeld.isNone && c.flawed.isEmpty

/-- Drop `n` of `x`'s references, as `dec` does; if that was the last one anywhere, the object dies. -/
def release (st : St) (x : FVarId) (n : Nat := 1) : St :=
  let st := st.dropRef x n
  match st.objOf[x]? with
  | some id =>
    let o := st.getObj id
    if o.total == 0 && o.ext == .none && o.parent.isNone then st.free id else st
  | none => st

def share (st : St) (x : FVarId) (why : String) : St :=
  st.modifyObj x fun o => match o.ext with
    | .shared _ => o
    | _ => { o with ext := .shared why }

/--
An `unsure` result must be settled by the `cases` that follows its call. Once another call or a
`reuse` comes first, it is shared for good. That keeps the rule from resting on what the compiler
does in between: nothing that could touch the result's cell has run.
-/
def dropUnsure (st : St) : St :=
  match st.pending with
  | none => st
  | some id =>
    let st := st.modifyId id fun o => match o.ext with
      | .unsure w => { o with ext := .shared w }
      | _ => o
    { st with pending := none }

/-- Now that the object's constructor is known, settle whether an `unsure` one is ours alone. -/
def settleCtor (o : Obj) : Obj :=
  match o.ext, o.ctor? with
  | .unsure w, some ctor =>
    match (o.shape.bind (·.find? (·.ctor == ctor))).bind (·.own) with
    | some ds => { o with ext := .none, deps := unionDep o.deps ds }
    | none => { o with ext := .shared w }
  | _, _ => o

/-- How many (constructor, field) steps into a parameter a condition may reach. A recursive type
has no deepest field: without a bound, a function over a list would rest on its argument's tail,
then the tail's tail, one step further each round of the fixed point. Past the bound a field is
simply not known to be its holder's own. -/
def maxPath : Nat := 4

/--
What it rests on that, following `path` from object `id`, each object is held only by the one
before it, in the field named; `none` if that is not known. A step whose object is known to be
built with another constructor passes: the condition is only about the constructors named.
-/
partial def partAt (st : St) (id : Nat) (path : List (Name × Nat)) : Option (Array Dep) :=
  match path with
  | [] => some #[]
  | (ctor, slot) :: rest =>
    let o := st.getObj id
    let promised (cs : Array CtorShape) : Option (Array Dep) :=
      match cs.find? (·.ctor == ctor) with
      | none => if o.shapeTotal then some #[] else none       -- never built with `ctor`
      | some c =>
        let whole : Path := (slot, rest)
        (whole :: whole.prefixes).foldlM (init := #[]) fun acc q =>
          (c.slots.find? (·.1 == q)).map fun (_, ds) => unionDep acc ds
    match o.ctor? with
    | some c =>
      if c != ctor then some #[]
      else match o.fields.lookup slot with
        | some cid =>
          if st.cleanChild id cid then (st.partAt cid rest).map (unionDep (st.getObj cid).deps) else none
        | none =>
          match o.paramPath with
          | some (i, p) => arrived i p
          | none => o.shape.bind promised
    | none =>
      -- Built with we do not know what, and nothing read out of it. A parameter passed along
      -- as it came (a wrapper does this) hands on its caller's word, which names the constructor.
      if !o.fields.isEmpty then none
      else match o.paramPath with
        | some (i, p) => arrived i p
        | none => o.shape.bind promised
where
  /-- Inside our own parameter, nothing on `path` read: it is as our caller handed it over. -/
  arrived (i : Nat) (p : List (Name × Nat)) : Option (Array Dep) :=
    if p.length + path.length > maxPath then none      -- deeper than conditions reach
    else some <| (List.range path.length).foldl (init := #[]) fun acc k =>
      insertDep acc { param := i, part := p ++ path.take (k + 1) }

/-- `partAt` from `x`, which must itself be ours and intact. -/
def partOk (st : St) (x : FVarId) (path : List (Name × Nat)) : Option (Array Dep) := do
  let id ← st.objOf[x]?
  let o := st.getObj id
  guard (o.ext == .none && st.intact o x)
  (st.partAt id path).map (unionDep o.deps)

def depsOf (st : St) (x : FVarId) : Array Dep := (st.obj? x).map (·.deps) |>.getD #[]

/--
Everything about the state that code using only `roots` can come to depend on, written out so that
two states with the same text behave the same from here on. Objects are numbered in the order they
are reached from `roots` (through fields, slots and parents), so the numbers a path happened to
hand out do not matter, and neither do objects nothing in `roots` can reach. Every field of every
reached object is in the text; a variable outside `roots` that still holds a reference is in it
by name, so two paths that differ there are simply not recognised as the same.
-/
def canon (st : St) (roots : Array FVarId) : String := Id.run do
  let mut number : Std.HashMap Nat Nat := {}
  let mut order : Array Nat := #[]
  let mut out := ""
  for r in roots do
    match st.objOf[r]? with
    | none => out := out ++ "-;"
    | some id =>
      if !number.contains id then
        number := number.insert id order.size
        order := order.push id
      out := out ++ s!"{number[id]!};"
  let sortNames (xs : List (String × Nat)) := (xs.toArray.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)).toList
  let mut i := 0
  while i < order.size do
    let o := st.getObj order[i]!
    i := i + 1
    -- Number whatever this object points at before writing it.
    let mut refs : Array Nat := #[]
    for id in o.parent.toList ++ o.fields.map (·.2) ++ o.slots.map (·.2) ++ o.strays ++
        (o.closure?.map fun c => c.2.toList.filterMap id).getD [] do
      if !number.contains id then
        number := number.insert id order.size
        order := order.push id
      refs := refs.push id
    let n (id : Nat) : Nat := number[id]?.getD 0
    let ext := match o.ext with
      | .none => "n"
      | .borrowed p => s!"b{p}"
      | .shared w => s!"s{w}"
      | .unsure w => s!"u{w}"
    let holders := sortNames (o.holders.map fun (x, k) => (toString x.name, k))
    let fields := (o.fields.toArray.qsort fun a b => a.1 < b.1).toList.map fun (slot, id) => (slot, n id)
    let slots := sortNames (o.slots.map fun (x, id) => (toString x.name, n id))
    let flawed := (o.flawed.map (toString ·.name)).toArray.qsort (· < ·)
    let closure := o.closure?.map fun (f, caps) => (f, caps.map fun (c : Option Nat) => c.map n)
    out := out ++ s!"|{holders}/{ext}/{repr o.deps}/{o.parent.map n}/{o.origin}/{fields}/{o.ctor?}/{slots}/{flawed}/{repr o.elems}/{o.elemsWhy}/{o.partsHeld}/{o.param?}/{closure}/{o.fromCall?}/{o.loose}/{repr o.shape}/{o.fieldWhy}/{o.promised}/{o.strays.map n}/{o.type?.map (·.hash)}/{o.paramPath}/{o.shapeTotal}"
  return out ++ s!"~{st.pending.bind (number[·]?)}"

end St

structure Ctx where
  /-- Everything compiled together: one strongly connected component plus its constants. -/
  batch : Array (Decl .impure)
  /-- Summaries of the batch as they stand in the current round of the fixed point. -/
  locals : NameMap Summary
  /-- The declaration being analysed has no parameters: a value computed once. -/
  constant : Bool := false

/-- What one function's analysis accumulates over all its paths. -/
structure Acc where
  requires : Array Requirement := #[]
  result : Option Result := none
  escapes : Array Nat := #[]
  partEscapes : Array Nat := #[]
  elemEscapes : Array Nat := #[]
  fnUses : Array FnUse := #[]
  /-- For each `return` seen, the function-valued parameter whose call produced the value, if any. -/
  retCalls : Array (Option Nat) := #[]
  /-- What every `return` seen so far promises about the result's fields. -/
  shape : Option Shape := none
  /-- Why some returned value's field is not known to be held by it alone, if that happened. -/
  shapeWhy : Option String := none
  /-- Keyed by marker and variable, so one mistake is reported once. -/
  errors : Array (String × Finding) := #[]
  /-- Why some returned value's elements are not known to be unique, if that happened. -/
  elemsWhy : Option String := none
  /-- Join points already followed, with the state they were entered in (`St.canon`). -/
  seen : Std.HashSet String := {}
  /-- Jumps followed so far, to stop with a message instead of running for ever. -/
  jumps : Nat := 0
  /-- Pieces of code looked at so far, over all paths. -/
  steps : Nat := 0
  /-- The function was too large to follow to the end; nothing above is complete. -/
  gaveUp : Bool := false
  /-- The compiler's count of work done when this function's analysis began. -/
  startedAt : Nat := 0

/-- How many jumps to a join point one function's analysis may follow. Paths that arrive at a join
point in a state already seen there are not followed again, so this is reached only by code whose
branches leave different things held at each of many joins in a row. -/
def maxJumps : Nat := 200000

/-- How much of one function the checker will look at, counted in pieces of code over all paths,
before it gives up on that function and says nothing about it. -/
def maxSteps : Nat := 50000

/-- How much of the compiler's own measure of work (the one `maxHeartbeats` limits, in its small
units) one pass over one function may use. The default allowance for a whole declaration is two
hundred million; this is a fortieth of it, and a function is passed over a few times. -/
def maxWork : Nat := 5000000

abbrev M := ReaderT Ctx <| StateRefT Acc CompilerM

private def addRequire (r : Requirement) : M Unit :=
  modify fun acc =>
    if acc.requires.any (·.dep == r.dep) then acc
    else { acc with requires := (acc.requires.push r).qsort (·.dep.lt ·.dep) }

/-- A marker passed on the strength of `deps`: our callers must make those hold. -/
private def requireDeps (deps : Array Dep) (tag : String) (via : Bool) : M Unit :=
  for d in deps do addRequire { param := d.param, elems := d.elems, part := d.part, tag, via }

private def addEscape (i : Nat) : M Unit :=
  modify fun acc => { acc with escapes := insertNat acc.escapes i }

private def addPartEscape (i : Nat) : M Unit :=
  modify fun acc => { acc with partEscapes := insertNat acc.partEscapes i }

private def addElemEscape (i : Nat) : M Unit :=
  modify fun acc => { acc with elemEscapes := insertNat acc.elemEscapes i }

/-- Record a use of function-valued parameter `u.param`. A second use means it is not used once. -/
private def addFnUse (u : FnUse) : M Unit :=
  modify fun acc =>
    match acc.fnUses.findIdx? (·.param == u.param) with
    | some k => { acc with fnUses := acc.fnUses.set! k { param := u.param, once := false } }
    | none => { acc with fnUses := (acc.fnUses.push u).qsort (·.param < ·.param) }

private def addError (key msg : String) (callee? var? : Option String := none) : M Unit :=
  modify fun acc =>
    if acc.errors.any (·.1 == key) then acc
    else { acc with errors := acc.errors.push (key, { msg, callee?, var? }) }

/-- The function a marker's tag belongs to, when the tag is a parameter's and so marks a call. -/
private def calleeOf (tag : String) : Option String :=
  match tag.splitOn "/" with
  | [_, "result"] => none
  | [owner, _] => some owner
  | _ => none

/-- A variable's name as the user wrote it, if the user wrote it. -/
private def userName? (x : FVarId) : M (Option String) := do
  let name := toString (← getBinderName x)
  return if name.startsWith "_" then none else some name

/-- Report a finding: straight away, or held until the source is at hand to place it (`Locate`). -/
private def report (decl : Name) (f : Finding) : CoreM Unit := do
  if unique.locate.get (← getOptions) then
    modifyEnv (pendingExt.modifyState · (·.push { f with decl }))
  else logError f.msg

/-- How a variable is named in a message. Compiler temporaries are not the user's words. -/
private def nameOf (x : FVarId) : M String := do
  let name := toString (← getBinderName x)
  return if name.startsWith "_" then "an intermediate value" else s!"`{name}`"

/-- `f/xs` reads "`f` needs `xs` to be unique"; `f/result` reads "`f` promises a unique result". -/
def describeTag (tag : String) : String :=
  match tag.splitOn "/" with
  | [owner, "result"] => s!"`{owner}` promises a unique result"
  | [owner, binder] =>
    if binder.startsWith "argument " then s!"`{owner}` needs its {binder} to be unique"
    else s!"`{owner}` needs `{binder}` to be unique"
  | _ => s!"`{tag}` must be unique"

/-- Why `x` is not known to hold the only reference, in the user's terms. -/
private def why (st : St) (x : FVarId) : M String := do
  let some o := st.obj? x | return s!"{← nameOf x} is not a value the checker follows"
  match o.ext with
  | .shared w | .unsure w => return w
  | .borrowed _ => return s!"{← nameOf x} is only borrowed here, so the caller still holds it"
  | .none =>
    if o.parent.isSome then
      return s!"it is still held as {if o.origin.isEmpty then "part of another value" else o.origin}"
    if o.held x > 1 then
      return s!"{← nameOf x} is used again afterwards, so a second reference to it is kept"
    if let some (y, _) := o.holders.find? (·.1 != x) then
      return s!"{← nameOf y} still refers to the same value"
    if let some c := st.heldChild? o then
      if let some (y, _) := c.holders.head? then
        return s!"{← nameOf y} still refers to {c.origin}"
    if let some w := o.partsHeld then return w
    return s!"{← nameOf x} holds no reference of its own"

/-- Why the elements of `x` are not known to be held by it alone. -/
private def whyElems (st : St) (x : FVarId) : M String := do
  let some o := st.obj? x | return s!"{← nameOf x} is not a value the checker follows"
  if let some w := o.partsHeld then return w
  if o.elems.isNone then
    return if o.elemsWhy.isEmpty then "nothing says its elements are unique" else o.elemsWhy
  if !o.flawed.isEmpty then return "one of its slots was set to a value that is not unique"
  if let some c := st.heldChild? o then
    if let some (y, _) := c.holders.head? then
      return s!"{← nameOf y} still refers to {c.origin}"
  return "nothing says its elements are unique"

private def isObjType (t : Expr) : Bool := t.isConstOf `obj || t.isConstOf `tobj

/-- The string in a hoisted constant `let x := "…"; return x`. -/
private def literalOf? (decl : Decl .impure) : Option String :=
  match decl.value with
  | .code (.let { value := .lit (.str s), .. } _) => some s
  | _ => none

/-- The tag of the marker whose string argument is `t`, if it is one of ours. -/
private def resolveRaw? (st : St) (t : FVarId) : M (Option String) := do
  match st.vals[t]? with
    | some (.lit (.str s)) => pure (some s)
    | some (.fap c #[]) =>
      match (← read).batch.find? (·.name == c) with
      | some d => pure (literalOf? d)
      | none => pure ((← getLocalImpureDecl? c).bind literalOf?)
    | _ => pure none

private def resolveTag? (st : St) (t : FVarId) : M (Option String) :=
  return (← resolveRaw? st t).bind markerTag?

structure Callee where
  summary : Summary
  /-- False when we know nothing: no summary, not a primitive. -/
  known : Bool
  /-- Whether parameter `i` takes ownership of its argument. -/
  owned : Nat → Bool

/-- Types whose values cannot contain a reference to anything else. -/
private def plainData : List Name := [
  ``Nat, ``Int, ``Bool, ``Unit, ``PUnit, ``Char, ``String, ``Float, ``Float32, ``Ordering,
  ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize]

/-- Whether `f`'s result is plain data, going by its type in the compiler or in the environment. -/
private def returnsPlainData (f : Name) : CoreM Bool := do
  let type? ← match ← getMonoDecl? f with
    | some decl => pure (some decl.type)
    | none => pure ((← getEnv).find? f |>.map (·.type))
  let some type := type? | return false
  match (resultType type).consumeMData with
  | .const n _ => return plainData.contains n
  | _ => return false

private def getCallee (f : Name) : M Callee := do
  let ctx ← read
  if let some d := ctx.batch.find? (·.name == f) then
    return {
      summary := (ctx.locals.find? f).getD { resultShape := some #[] }
      known := true
      owned := fun i => !((d.params[i]?.map (·.borrow)).getD false) }
  let sig? ← getImpureSignature? f
  let owned := fun i => !(((sig?.bind (·.params[i]?)).map (·.borrow)).getD false)
  if let some s := primTable[f]? then return { summary := s, known := true, owned }
  if let some s := findSummary? (← getEnv) f then return { summary := s, known := true, owned }
  -- Nothing is known about `f`. A pure function can keep a borrowed argument only inside what it
  -- returns, so if it returns plain data, nothing was kept.
  return { summary := { result := .shared }, known := ← returnsPlainData f, owned }

/-- What a parameterless definition's code returns, if it is one let-bound value. -/
private partial def returnedValue? (code : Code .impure)
    (vals : List (FVarId × LetValue .impure) := []) : Option (LetValue .impure) :=
  match code with
  | .let d k => returnedValue? k ((d.fvarId, d.value) :: vals)
  | .inc _ _ _ _ k _ => returnedValue? k vals
  | .dec _ _ _ _ _ k _ => returnedValue? k vals
  | .return x => vals.lookup x
  | _ => none

/-- `some (fn, n)` if this code returns `fn` with `n` arguments supplied, or a constant that does. -/
private def closureOfCode? (code : Code .impure) : Option (Sum (Name × Nat) Name) :=
  match returnedValue? code with
  | some (.pap fn args) => some (.inl (fn, args.size))
  | some (.fap c #[]) => some (.inr c)
  | _ => none

/--
The function a constant is, if it is one. A closed expression such as `f c₁ c₂` with constants for
arguments becomes a constant holding a closure, sometimes behind another constant that only names
it. In this module the code says so; for a constant from another module, its summary does.
-/
private partial def constClosure? (f : Name) (fuel : Nat := 8) : M (Option (Name × Nat)) := do
  if fuel == 0 then return none
  let decl? ← match (← read).batch.find? (·.name == f) with
    | some d => pure (some d)
    | none => getLocalImpureDecl? f
  match decl? with
  | some d =>
    unless d.params.isEmpty do return none
    let .code body := d.value | return none
    match closureOfCode? body with
    | some (.inl r) => return some r
    | some (.inr c) => constClosure? c (fuel - 1)
    | none => return none
  | none => return (findSummary? (← getEnv) f).bind (·.constClosure)

/--
A reference to object `id` is going somewhere we do not follow. Whatever holds `id` in a field or
slot, and whatever holds that, no longer has its parts to itself. If the outermost holder is a
parameter lent to us, our caller needs to know.
-/
private partial def taint (st : St) (id : Nat) (w : String) : M St := do
  let some pid := (st.getObj id).parent | return st
  let parent := st.getObj pid
  -- An element kept elsewhere costs an array only what it knew about its elements.
  let viaSlot := parent.slots.any (·.2 == id) || parent.strays.contains id
  let st := st.modifyId pid fun p =>
    if viaSlot then { p with elems := none, elemsWhy := w }
    else { p with partsHeld := p.partsHeld <|> some w }
  if let .borrowed i := parent.ext then
    if viaSlot then addElemEscape i else addPartEscape i
  taint st pid w

/-- `o` is going somewhere its calls cannot be followed. -/
private def fnEscapes (o : Obj) (dest : String) : M Unit := do
  if let some i := o.param? then addFnUse { param := i, once := false }
  if let some (fn, _) := o.closure? then
    if let some r := (← getCallee fn).summary.requires[0]? then
      addError s!"{r.tag} {fn}"
        s!"{describeTag r.tag}, but the function that would receive it is given to {dest}, where its calls cannot be followed"

/-- One of `a`'s references is handed to `dest`, which may keep it. -/
private def consume (st : St) (a : FVarId) (dest : String) : M St := do
  let some o := st.obj? a | return st
  fnEscapes o dest
  if let .borrowed i := o.ext then addEscape i
  let st ← match st.objOf[a]? with
    | some id => taint st id s!"part of it was given to {dest}"
    | none => pure st
  let st := st.dropRef a
  let some o := st.obj? a | return st
  -- Anyone still holding the value now shares it with whatever `dest` did with its reference:
  -- a variable, or the field or slot it sits in.
  return if o.total > 0 || o.parent.isSome then st.share a s!"it was also given to {dest}" else st

/-- `a` is lent to `f`, which may keep a reference. -/
private def lendEscaping (st : St) (a : FVarId) (f : Name) : M St := do
  let some o := st.obj? a | return st
  fnEscapes o s!"`{f}`"
  if let .borrowed i := o.ext then addEscape i
  let st ← match st.objOf[a]? with
    | some id => taint st id s!"part of it was lent to `{f}`, which may keep a reference to it"
    | none => pure st
  return st.share a s!"it was lent to `{f}`, which may keep a reference to it"

private def marker (st : St) (x : FVarId) (tag : String) (y : FVarId) : M St := do
  if st.exclusive y then
    -- A value with an origin was taken out of something else, and rests on that.
    requireDeps (st.depsOf y) tag ((st.obj? y).any (!·.origin.isEmpty))
    return st.moveRef y x
  else
    addError s!"{tag} {← nameOf y}" s!"{describeTag tag}, but {← why st y}" (calleeOf tag) (← userName? y)
    -- Carry on as if it held, so one mistake is reported once.
    return (st.dropRef y).newObj x { holders := [(x, 1)] }

/-- What the call site knows about each argument, taken before any argument is consumed. -/
structure ArgFacts where
  var : Nat → Option FVarId
  /-- Whether a condition the callee states about its parameters holds of our arguments. -/
  holds : Dep → Bool
  /-- What that rests on, in terms of our own parameters. -/
  rests : Dep → Array Dep

/-- Bind `x` to the result of calling `f`, as `f`'s summary describes it. -/
private def bindResult (st : St) (x : FVarId) (f : Name) (callee : Callee) (args : ArgFacts) :
    M St := do
  let noPromise := s!"it comes from `{f}`, which makes no promise about its result"
  let conditional := s!"it comes from `{f}`, whose result is only unique when its argument is"
  let noElems := s!"it comes from `{f}`, which makes no promise about its elements"
  let rests (ds : Array Dep) := ds.foldl (init := #[]) fun acc d => unionDep acc (args.rests d)
  -- A promise counts only if what it rests on holds of our arguments.
  let kept (ds : Array Dep) : Option (Array Dep) := if ds.all args.holds then some (rests ds) else none
  let shape : Shape := callee.summary.resultShape.map fun cs => cs.map fun c =>
    match c.own.bind kept with
    | some own =>
      let slots := c.slots.filterMap fun (q, ds) => (kept ds).map ((q, ·))
      { c with own := some own, slots := slots.filter fun (q, _) => q.prefixes.all fun r => slots.any (·.1 == r) }
    | none => { c with own := none, slots := #[] }
  -- Not the caller's own in general, but perhaps when built with a particular constructor.
  let orUnsure (w : String) : Obj :=
    if (shape.getD #[]).any (·.own.isSome) then { holders := [(x, 1)], ext := .unsure w, shape }
    else { holders := [(x, 1)], ext := .shared w }
  let st := { st with pending := some st.next }
  match callee.summary.result with
  | .shared => return st.newObj x (orUnsure noPromise)
  | .tracked deps aliases elems =>
    let ok := deps.all args.holds
    let elems := elems.bind fun ds => if ds.all args.holds then some (rests ds) else none
    match aliases with
    | #[] =>
      if ok then
        return st.newObj x { holders := [(x, 1)], deps := rests deps, elems, elemsWhy := noElems, shape }
      else
        return st.newObj x (orUnsure conditional)
    | #[i] =>
      -- The result may be the borrowed argument itself, with one more reference: ours.
      match args.var i with
      | some a =>
        if (st.obj? a).isSome then
          let st := ((st.alias x a).addRef x).modifyObj x fun o =>
            { o with deps := unionDep o.deps (rests deps) }
          return if ok then st else st.share x conditional
        else
          return st.newObj x { holders := [(x, 1)], ext := .shared noPromise }
      | none => return st.newObj x { holders := [(x, 1)], ext := .shared noPromise }
    | _ =>
      let mut st := st
      for i in aliases do
        if let some a := args.var i then st := st.share a s!"`{f}` may have returned it"
      return st.newObj x { holders := [(x, 1)], ext := .shared noPromise }

/--
The closure in `k` (function `fn`, captured objects `caps`) is called with `extra` after the
captured values. `once` says the caller holds it to a single call. If the closure has one reference
at that point, the runtime moves the captured values into the call instead of copying references,
so a value that was unique when captured is unique inside. Checks `fn`'s requirements on that
basis and returns what is needed to bind the call's result.
-/
private def applyClosure (st : St) (k : FVarId) (fn : Name) (caps : Array (Option Nat))
    (extra : Array (Option FVarId)) (once : Bool) (via : String) : M (St × Callee × ArgFacts) := do
  let callee ← getCallee fn
  let kid := st.objOf[k]?
  let live := once && st.sole k
  -- A captured value that the closure alone holds, and that moves into the call.
  let cap (p : Nat) : Option Obj := do
    let c := st.getObj (← caps[p]?.join)
    if live && c.parent == kid && c.ext == .none && c.holders.isEmpty
        && (st.heldChild? c).isNone && c.partsHeld.isNone then some c else none
  let ext (p : Nat) : Option FVarId := extra[p - caps.size]?.join
  let facts : ArgFacts := {
    var := fun _ => none
    holds := fun d =>
      if !d.part.isEmpty then false     -- a field of something a closure holds: not followed
      else if d.param < caps.size then
        if d.elems then ((cap d.param).bind fun c => if c.flawed.isEmpty then c.elems else none).isSome
        else (cap d.param).isSome
      else match ext d.param with
        | some a => if d.elems then (st.elemsOk a).isSome else st.exclusive a
        | none => false
    rests := fun d =>
      if d.param < caps.size then
        match cap d.param with
        | some c => if d.elems then c.elems.getD #[] else c.deps
        | none => #[]
      else match ext d.param with
        | some a => if d.elems then (st.elemsOk a).getD #[] else st.depsOf a
        | none => #[] }
  for r in callee.summary.requires do
    if facts.holds r.dep then
      requireDeps (facts.rests r.dep) r.tag true
    else
      let reason ←
        if !once then pure s!"the function that would receive it may be kept or called more than once{via}"
        else if r.param < caps.size then
          if live then pure "it was not unique when the function captured it"
          else pure "the function that would receive it is shared, so what it captured is too"
        else match ext r.param with
          | some a => why st a
          | none => pure s!"the function is called{via} with a value that is not known to be unique"
      addError s!"{r.tag} {fn}" s!"{describeTag r.tag}, but {reason}" (calleeOf r.tag)
  -- The closure is used up. If it was the only reference, what it captured went into the call;
  -- otherwise the captured values are now held twice.
  let mut st := st.dropRef k
  if let some kid := kid then
    for cid in (st.getObj kid).children do
      st := if live then st.modifyId cid fun c => { c with parent := none }
        else st.modifyId cid fun c => { c with ext := .shared "it was captured by a function that is shared" }
    if live then st := st.modifyId kid fun o => { o with fields := [] }
  return (st, callee, facts)

/--
If `a` is one of our parameters exactly as it arrived (ours alone if the caller's was, nothing
taken out or put in), which one. Only then can a caller reason about it in our place.
-/
private def pristineParam? (st : St) (a : FVarId) : Option Nat := do
  let o ← st.obj? a
  let i ← o.param?
  if st.exclusive a && st.elemsOk a == some #[{ param := i, elems := true }] then some i else none

private def call (st : St) (x : FVarId) (type : Expr) (f : Name) (args : Array (Arg .impure)) :
    M St := do
  let st := st.dropUnsure
  let callee ← getCallee f
  let argVar (i : Nat) : Option FVarId :=
    match args[i]? with
    | some (.fvar a) => some a
    | _ => none
  -- Look at every argument before any of them is consumed.
  let excl := args.map fun
    | .fvar a => st.exclusive a
    | _ => false
  let depsOf := args.map fun
    | .fvar a => st.depsOf a
    | _ => #[]
  let elemsOf := args.map fun
    | .fvar a => st.elemsOk a
    | _ => none
  let facts : ArgFacts := {
    var := argVar
    holds := fun d => match d.part with
      | _ :: _ => ((argVar d.param).bind (st.partOk · d.part)).isSome
      | [] => if d.elems then (elemsOf[d.param]?.join).isSome else excl[d.param]?.getD false
    rests := fun d => match d.part with
      | _ :: _ => ((argVar d.param).bind (st.partOk · d.part)).getD #[]
      | [] => if d.elems then (elemsOf[d.param]?.join).getD #[] else depsOf[d.param]?.getD #[] }
  for r in callee.summary.requires do
    if let some a := argVar r.param then
      if facts.holds r.dep then
        requireDeps (facts.rests r.dep) r.tag (r.via || (st.obj? a).any (!·.origin.isEmpty))
      else if let some (ctor, slot) := r.part.getLast? then
        let field := ((← ctorFields ctor)[slot]?.join.map (·.name.eraseMacroScopes)).getD `it
        addError s!"{r.tag} part {← nameOf a}"
          s!"{describeTag r.tag}, which here is field `{field}` of {← nameOf a}, but nothing says {← nameOf a} alone holds that field"
          (calleeOf r.tag) (← userName? a)
      else if r.elems then
        addError s!"{r.tag} elements {← nameOf a}"
          s!"{describeTag r.tag}, which here is an element of {← nameOf a}, but {← whyElems st a}"
          (calleeOf r.tag) (← userName? a)
      else if r.via then
        addError s!"{r.tag} {← nameOf a}"
          s!"{describeTag r.tag}, which here comes out of {← nameOf a}, but {← why st a}"
          (calleeOf r.tag) (← userName? a)
      else
        addError s!"{r.tag} {← nameOf a}" s!"{describeTag r.tag}, but {← why st a}"
          (calleeOf r.tag) (← userName? a)
  let mut st := st
  -- Set when `f` returns what a closure we passed it returned.
  let mut viaClosure : Option (Name × Callee × ArgFacts) := none
  -- Set when `f` returns what our own function-valued parameter returned.
  let mut passedOn : Option Nat := none
  for i in [0:args.size] do
    if let some a := argVar i then
      let o := (st.obj? a).getD {}
      let use? := if callee.known then callee.summary.fnUses.find? (·.param == i) else none
      if let (some (fn, caps), some use) := (o.closure?, use?) then
        -- `f` calls the closure we hand it: check that call here, where we know what it captured.
        let extra := use.args.map (·.bind argVar)
        let (st', fnCallee, fnFacts) ← applyClosure st a fn caps extra use.once s!" by `{f}`"
        st := st'
        if callee.summary.resultOfCall == some i then viaClosure := some (fn, fnCallee, fnFacts)
      else if let (some j, some use) := (o.param?, use?) then
        -- Our own function-valued parameter, passed along: `f`'s use of it is our use of it.
        let passed := use.args.map fun q => q.bind argVar |>.bind (pristineParam? st)
        let once := use.once && st.sole a
        addFnUse { param := j, once, args := passed }
        if once && callee.summary.resultOfCall == some i then passedOn := some j
        st := st.dropRef a
      else if callee.owned i then
        st ← consume st a s!"`{f}`"
      else if !callee.known || callee.summary.escapes.contains i then
        st ← lendEscaping st a f
      else if callee.summary.partEscapes.contains i then
        if let some id := st.objOf[a]? then
          let w := s!"`{f}` may still hold part of it"
          st := st.modifyId id fun o => { o with partsHeld := o.partsHeld <|> some w }
          st ← taint st id w
      else if callee.summary.elemEscapes.contains i then
        if let some id := st.objOf[a]? then
          let w := s!"`{f}` may still hold one of its elements"
          st := st.modifyId id fun o => { o with elems := none, elemsWhy := w }
          if let .borrowed j := (st.getObj id).ext then addElemEscape j
          st ← taint st id w
  unless isObjType type do return st
  st ← match viaClosure with
    | some (fn, fnCallee, fnFacts) => bindResult st x fn fnCallee fnFacts
    | none => bindResult st x f callee facts
  if passedOn.isSome then st := st.modifyObj x fun o => { o with fromCall? := passedOn }
  -- Remember which structure the result is, so its fields can be read against their contracts.
  let env ← getEnv
  let base := if f.isStr && f.getString! == "_redArg" then f.getPrefix else f
  let ctor? := (env.find? base).bind fun info => structCtor? env (resultType info.type)
  -- And what type it has, from the compiler's typed form of `f`, so its fields' fields can be read.
  let type? ← match ← getMonoDecl? f with
    | some d => let t := resultType d.type; pure (if t.hasLooseBVars then none else some t)
    | none => pure none
  let ctor? := ctor? <|> type?.bind (structCtor? env)
  return st.modifyObj x fun o => St.settleCtor { o with ctor? := o.ctor? <|> ctor?, type? := o.type? <|> type? }

/--
After an update that is in place when the array is unique and a copy when it is not, the result is
the caller's own either way. What rested on the array being unique is now only what we know about
its elements: a copy shares them with the original.
-/
private def settle (handsBack : Bool) (a : Obj) : Obj :=
  { a with deps := if handsBack then a.deps else #[], elems := a.elems.map (unionDep · a.deps) }

/--
An operation on an array element. `none` means it could not be followed (the array is not one we
track, or is not unique and so is copied) and the caller falls back to the ordinary call rule.
-/
private def elemOp (st : St) (x : FVarId) (tracked : Bool) (ep : ElemPrim)
    (args : Array (Arg .impure)) : M (Option St) := do
  let var? (i : Nat) : Option FVarId :=
    match args[i]? with
    | some (.fvar v) => some v
    | _ => none
  let some arr := var? ep.arr | return none
  let some aid := st.objOf[arr]? | return none
  let a := st.getObj aid
  let arrName ← nameOf arr
  match ep.op with
  | .read owned =>
    unless tracked do return some st
    let key? := var? ep.idx
    let hold (st : St) : St := if owned then st.addRef x else st
    -- The same slot read again is the same object, unless this read may return something else.
    if let (false, some cid) := (ep.orDefault, key?.bind fun k => a.slots.lookup k) then
      return some (hold { st with objOf := st.objOf.insert x cid })
    -- Slots are told apart by index variable, and two variables may name one slot. So an
    -- element known under another variable, whether read or stored, held or not, may be this
    -- very one: neither is trusted from here on. A read that may return a default is not even
    -- trusted to be the element known under its own variable.
    let out := (a.slots.filter fun (k, _) => ep.orDefault || some k != key?).map (·.2) ++ a.strays
    let others := out.filter fun cid => (st.getObj cid).ext == .none
    let maybeSame := s!"it may be the same element as another one of {arrName}, known under a different index"
    let mut st := st
    for cid in others do
      st := st.modifyId cid fun c => { c with ext := .shared maybeSame, promised := true }
    -- A read with no index variable cannot be told apart from anything later.
    if key?.isNone then
      st := st.modifyId aid fun a => { a with elems := none, elemsWhy := "one of its elements was read at an index the checker cannot name" }
    let element := s!"it is an element of {arrName}, and"
    let promised := a.elems.isSome
    let origin := s!"an element of {arrName}"
    let child : Obj :=
      if ep.orDefault then
        { parent := some aid, promised, origin
          ext := .shared s!"{element} a read with `[i]!` returns a shared default value when the index is out of range" }
      else if !out.isEmpty then
        { parent := some aid, ext := .shared maybeSame, promised, origin }
      else if key?.any a.flawed.contains then
        { parent := some aid, ext := .shared s!"{element} that slot was set to a value that is not unique" }
      else if !a.flawed.isEmpty then
        -- Another index variable may name the very slot that was set.
        { parent := some aid, promised, origin
          ext := .shared s!"{element} it may be the slot that was set to a value that is not unique" }
      else match a.elems with
        | some ds => { parent := some aid, deps := unionDep a.deps ds, origin := s!"an element of {arrName}" }
        | none =>
          let clause := if a.elemsWhy.isEmpty then "nothing says its elements are unique" else a.elemsWhy
          { parent := some aid, ext := .shared s!"{element} {clause}" }
    -- What an element is built with, when the array's type is known: its fields can then be
    -- read against their own contracts.
    let env ← getEnv
    let elemType? := a.type?.bind fun t =>
      let t := t.consumeMData
      if t.isAppOfArity ``Array 1 then some t.appArg! else none
    let child := { child with type? := elemType?, ctor? := elemType?.bind (structCtor? env) }
    let cid := st.next
    st := hold (st.newObj x child)
    if let some k := key? then
      st := st.modifyId aid fun a => { a with slots := (k, cid) :: a.slots }
    return some st
  | .store | .push =>
    -- A shared array is copied; that is the ordinary call rule.
    unless st.sole arr do return none
    let key? := if ep.op == .store then var? ep.idx else none
    -- In place: `x` is the same array.
    let mut st := (st.moveRef arr x).modifyId aid (settle ep.handsBack)
    if ep.op == .store then
      -- An element known under another variable, or one we can no longer place, may have been
      -- the one overwritten.
      let known := (a.slots.filter fun (k', _) => some k' != key?).map (·.2) ++ a.strays
      for cid in known do
        if (st.getObj cid).ext == .none then
          let w := s!"it may have been overwritten: a slot of {arrName} was set under a different index"
          st := st.modifyId cid fun c => { c with promised := true, ext := .shared w }
    if let some k := key? then
      -- Whatever the slot held is released.
      if let some cid := a.slots.lookup k then st := st.orphan cid
      st := st.modifyId aid fun a =>
        { a with slots := a.slots.filter (·.1 != k), flawed := a.flawed.filter (· != k) }
    if let some v := var? ep.val then
      if let some vid := st.objOf[v]? then
        if st.exclusive v then
          -- The reference moves from the variable into the slot.
          let vdeps := st.depsOf v
          st := (st.dropRef v).modifyId vid fun c =>
            { c with parent := some aid, origin := "an element of the array built here" }
          st := st.modifyId aid fun a => { a with
            elems := a.elems.map (unionDep · vdeps)
            slots := match key? with
              | some k => (k, vid) :: a.slots
              | none => a.slots }
        else
          let w ← why st v
          st ← consume st v "an array"
          st := st.modifyId aid fun a =>
            match key? with
            | some k => { a with flawed := k :: a.flawed }
            | none => { a with elems := none, elemsWhy := s!"one of its elements is not unique: {w}" }
    return some st
  | .keep reorders =>
    unless st.sole arr do return none
    let st := (st.moveRef arr x).modifyId aid (settle ep.handsBack)
    -- Elements may have changed slots (a swap), or the last one is gone (a pop): which is where
    -- is no longer known. The array still holds them, and one a variable holds is still held.
    let _ := reorders
    return some <| st.modifyId aid fun a =>
      let a := { a with strays := a.slots.map (·.2) ++ a.strays, slots := [] }
      if a.flawed.isEmpty then a
      else { a with flawed := [], elems := none
                    elemsWhy := "one of its slots was set to a value that is not unique" }

/--
`x := ctor args`. An argument for a `@*` field that arrives unique becomes a field object held by
`x` alone. If it does not arrive unique, `x` is built all the same but cannot count as unique.
-/
private def build (st : St) (x : FVarId) (tracked : Bool) (info : CtorInfo)
    (args : Array (Arg .impure)) : M St := do
  let fields ← ctorFields info.name
  -- Object arguments are in slot order unless the constructor spills, which we do not follow.
  let positional := args.size == fields.size
  let id := st.next
  let mut st := st
  let mut held : List (Nat × Nat) := []
  let mut deps : Array Dep := #[]
  let mut flaw : Option String := none
  let mut fieldWhy : Option String := none
  for slot in [0:args.size] do
    let .fvar a := args[slot]! | continue
    let field? := if positional then fields[slot]?.join else none
    match field?, st.objOf[a]? with
    | some field, some cid =>
      if field.unique then
        if st.exclusive a then
          -- The reference moves from the variable into the field.
          deps := unionDep deps (st.depsOf a)
          st := (st.dropRef a).modifyId cid fun c =>
            { c with parent := some id, origin := s!"field `{field.name}` of the value built here" }
          held := (slot, cid) :: held
        else
          if flaw.isNone then
            flaw := some s!"its `@*` field `{field.name}` is not unique: {← why st a}"
          st ← consume st a "a constructor"
      else if tracked && st.exclusive a then
        -- No contract on this field, but we can see what goes into it: the only reference.
        fnEscapes (st.getObj cid) "a constructor"
        st := (st.dropRef a).modifyId cid fun c =>
          { c with parent := some id, loose := true
                   origin := s!"field `{field.name}` of the value built here" }
        held := (slot, cid) :: held
      else
        if fieldWhy.isNone then
          fieldWhy := some s!"its field `{field.name}` is not unique: {← why st a}"
        st ← consume st a "a constructor"
    | _, _ => st ← consume st a "a constructor"
  unless tracked do return st
  return st.newObj x {
    holders := [(x, 1)]
    ext := match flaw with
      | some w => .shared w
      | none => .none
    deps
    fields := held
    fieldWhy
    ctor? := some info.name }

/-- `x := y.slot`. Names the object the field holds; `y` still holds it. -/
private def project (st : St) (x : FVarId) (slot : Nat) (y : FVarId) : M St := do
  let yName ← nameOf y
  let some pid := st.objOf[y]? | return st.newObj x { ext := .shared s!"it is a field of {yName}" }
  -- A result that can only be one constructor with fields is that constructor: it has a field.
  let st := st.modifyId pid fun p => match p.ctor?, p.shape with
    | none, some #[c] => if p.shapeTotal then St.settleCtor { p with ctor? := some c.ctor } else p
    | _, _ => p
  let parent := st.getObj pid
  -- The same field read twice is the same object.
  if let some cid := parent.fields.lookup slot then
    return { st with objOf := st.objOf.insert x cid }
  let field? ← match parent.ctor? with
    | some ctor => pure ((← ctorFields ctor)[slot]?.join)
    | none => pure none
  -- What the function that returned `y` promised about this field, if `y` is known to be built
  -- with the constructor the promise is about.
  let entry? : Option CtorShape := do
    let ctor ← parent.ctor?
    guard (parent.ext == .none)
    (← parent.shape).find? (·.ctor == ctor)
  let promised? : Option (Array Dep) := do (← (← entry?).slots.find? (·.1 == (slot, []))).2
  -- What the same promise says of this field's own fields, by the constructor it would be.
  let inner : Shape := entry?.bind fun c =>
    let deeper := c.slots.filterMap fun ((s, steps), ds) =>
      match steps with
      | (c', s') :: rest => if s == slot then some (c', ((s', rest), ds)) else none
      | [] => none
    if deeper.isEmpty then none
    else some <| deeper.foldl (init := #[]) fun acc (c', q) =>
      match acc.findIdx? (·.ctor == c') with
      | some k => acc.modify k fun e => { e with slots := e.slots.push q }
      | none => acc.push { ctor := c', own := some #[], slots := #[q] }
  let env ← getEnv
  let childType? := field?.bind (·.typeIn parent.type?)
  let childCtor? := (field?.bind (·.ctor?)) <|> childType?.bind (structCtor? env)
  -- The function that returned `y` never returns this constructor, as far as is known so far:
  -- this code is not reached, and anything may be said of it.
  let promised? := promised? <|> do
    let ctor ← parent.ctor?
    let cs ← parent.shape
    guard (parent.ext == .none && parent.shapeTotal && !cs.any (·.ctor == ctor))
    some #[]
  let child : Obj := match field? with
    | some field =>
      let field := { field with name := field.name.eraseMacroScopes }
      if field.unique then
        { parent := some pid, deps := parent.deps, ctor? := childCtor?, type? := childType?
          origin := s!"field `{field.name}` of {yName}" }
      else if let some ds := promised? then
        { parent := some pid, deps := unionDep parent.deps ds, ctor? := childCtor?, type? := childType?
          loose := true, shape := inner, shapeTotal := false
          origin := s!"field `{field.name}` of {yName}" }
      else if let (some (i, path), some ctor, true) := (parent.paramPath, parent.ctor?, parent.paramPath.any (·.2.length < St.maxPath)) then
        -- A field of our own parameter, or of something inside it as it arrived. Whether that
        -- alone held it is our caller's to say: assume it, and record that whatever follows
        -- rests on it.
        let here := path ++ [(ctor, slot)]
        { parent := some pid, ctor? := childCtor?, type? := childType?, loose := true
          deps := insertDep parent.deps { param := i, part := here }
          paramPath := some (i, here)
          origin := s!"field `{field.name}` of {yName}" }
      else
        let w := s!"it is field `{field.name}` of {yName}, and `{field.name}` is not marked `@*`"
        { parent := some pid, ext := .shared w, ctor? := childCtor?, type? := childType? }
    | none =>
      let w := match parent.ext with
        | .shared w => s!"it is part of a value that is not unique: {w}"
        | _ => s!"it is a field of {yName}"
      -- What `y` is built with is not known, so neither is whether this field is under a
      -- contract. It may be: while it is held, `y` does not count as having its parts to itself.
      { parent := some pid, ext := .shared w, promised := true, origin := s!"a field of {yName}" }
  let cid := st.next
  return (st.newObj x child).modifyId pid fun p => { p with fields := (slot, cid) :: p.fields }

private def letDecl (st : St) (d : LetDecl .impure) : M St := do
  let st := { st with vals := st.vals.insert d.fvarId d.value }
  let x := d.fvarId
  let tracked := isObjType d.type
  let fresh (st : St) : St := if tracked then st.newObj x { holders := [(x, 1)] } else st
  match d.value with
  | .fap f args =>
    if f == ``dbgTraceIfShared && args.size == 3 then
      if let (.fvar t, .fvar y) := (args[1]!, args[2]!) then
        if ((← resolveRaw? st t).bind claimTag?).isSome then
          -- `claim%`: taken on trust here and tested when the program runs. Whatever else held the
          -- value keeps what it held, as if the reference had been given away; the result is a
          -- value of its own, with nothing known about its fields or elements.
          let st ← consume st y "a claim"
          return fresh st
        match ← resolveTag? st t with
        | some tag => return ← marker st x tag y
        | none => return st.moveRef y x    -- somebody else's probe: it just returns its argument
    if args.isEmpty then
      -- The compiler hoists literals and other closed expressions into `_closed_N` constants.
      let what := if (toString f).contains "._closed_" then "this value" else s!"`{f}`"
      let w := s!"{what} is a constant, created once and shared by every use"
      -- A function whose captured values are all constants is hoisted into a constant closure.
      -- What it captured is shared, so nothing is recorded as held by it.
      let closure? := (← constClosure? f).map fun (fn, held) => (fn, Array.replicate held none)
      -- Which constructor a constant was built with still tells its branch apart from the others.
      let decl? ← match (← read).batch.find? (·.name == f) with
        | some d => pure (some d)
        | none => getLocalImpureDecl? f
      let ctor? := decl?.bind fun d => match d.value with
        | .code body => match returnedValue? body with
          | some (.ctor info _) => some info.name
          | _ => none
        | _ => none
      return if tracked then st.newObj x { ext := .shared w, closure?, ctor? } else st
    if let some ep := elemPrims[f]? then
      if let some st ← elemOp st x tracked ep args then return st
    let st ← call st x d.type f args
    -- What the trusted operations do to elements.
    if emptyArrays.contains f then
      return st.modifyObj x fun o => { o with elems := some #[] }
    if f == ``Array.replicate then
      return st.modifyObj x fun o => { o with elemsWhy := "every slot holds the same value" }
    if elemPrims.contains f then
      let w := "it is a copy of an array that was not unique, so its elements are held twice"
      return st.modifyObj x fun o => { o with elemsWhy := w }
    return st
  | .ctor (i := info) (args := args) .. => build st x tracked info args
  | .reuse (i := info) (args := args) .. => build st.dropUnsure x tracked info args
  | .pap f args =>
    -- A closure. A value that is unique when captured is held by the closure alone.
    let id := st.next
    let mut st := st
    let mut caps : Array (Option Nat) := #[]
    let mut held : List (Nat × Nat) := []
    for slot in [0:args.size] do
      let .fvar a := args[slot]! | caps := caps.push none; continue
      let cid? := st.objOf[a]?
      caps := caps.push cid?
      match cid? with
      | some cid =>
        if st.exclusive a then
          st := (st.dropRef a).modifyId cid fun c =>
            { c with parent := some id, origin := "a value captured by a function" }
          held := (slot, cid) :: held
        else
          st ← consume st a "a closure"
      | none => pure ()
    return st.newObj x { holders := [(x, 1)], closure? := some (f, caps), fields := held }
  | .fvar g args =>
    if args.isEmpty then
      return (st.alias x g).share x "it has a second name"
    let argVars := args.map fun
      | .fvar a => some a
      | _ => none
    let st := st.dropUnsure
    let o := (st.obj? g).getD {}
    let consumeArgs (st : St) : M St := do
      let mut st := st
      for a in argVars do
        if let some a := a then st ← consume st a "a function value's call"
      return st
    let w := "it is the result of calling a function value"
    if let some (fn, caps) := o.closure? then
      -- A closure built in this function: check the call directly.
      let (st, callee, facts) ← applyClosure st g fn caps argVars true ""
      let st ← consumeArgs st
      if tracked then return ← bindResult st x fn callee facts else return st
    if let some i := o.param? then
      -- Calling a function we were given. Whoever passed it knows what it needs.
      let once := st.sole g
      addFnUse { param := i, once, args := argVars.map fun a => a.bind (pristineParam? st) }
      let st ← consumeArgs (st.dropRef g)
      let fromCall? := if once then some i else none
      return if tracked then st.newObj x { holders := [(x, 1)], ext := .shared w, fromCall? } else st
    let st ← consumeArgs st
    return if tracked then st.newObj x { holders := [(x, 1)], ext := .shared w } else st
  | .reset (var := y) .. => return fresh (st.dropUnsure.release y)
  | .oproj (i := slot) (var := y) .. => if tracked then project st x slot y else return st
  | .lit (.str _) =>
    return st.newObj x { holders := [(x, 1)], ext := .shared "it is a string literal" }
  | .box .. => return fresh st
  | _ => return st

/-- The most fields a structure may have for the checker to look inside each of them unasked. -/
private def maxWidth : Nat := 4

/--
What object `id` can promise about its fields, and theirs, down to `fuel` further levels: each
path whose object is held only by the one before it, with nothing taken out and kept. Three
sources: fields we saw filled or read and that are clean; what the function it came from promised
of fields we never read; and, for a parameter or something inside one as it arrived, the fields
never read, which are as the caller handed them over.
-/
private partial def promisedParts (st : St) (id : Nat) (fuel : Nat) : M (Array (Path × Array Dep)) := do
  let o := st.getObj id
  let some ctor := o.ctor? | return #[]
  let mut out : Array (Path × Array Dep) := #[]
  for (slot, cid) in o.fields do
    if st.cleanChild id cid then
      let c := st.getObj cid
      out := out.push ((slot, []), c.deps)
      if fuel > 0 then
        if let some cc := c.ctor? then
          for ((s, rest), ds) in ← promisedParts st cid (fuel - 1) do
            out := out.push ((slot, (cc, s) :: rest), ds)
  if let some entry := o.shape.bind (·.find? (·.ctor == ctor)) then
    for (q, ds) in entry.slots do
      if (o.fields.lookup q.1).isNone then out := out.push (q, ds)
  if let some (i, path) := o.paramPath then
    let env ← getEnv
    let fields ← ctorFields ctor
    for slot in [0:fields.size] do
      let some field := fields[slot]! | continue
      unless (o.fields.lookup slot).isNone do continue
      -- Looking inside every field of a wide structure, at every return, costs more than it is
      -- worth: pairs and small structures are what carry a unique value through a result.
      let inside := if fields.size ≤ maxWidth then field.typeIn o.type? else none
      out := out ++ (← arrived env i (path ++ [(ctor, slot)]) inside (min fuel 2)).map
        fun (steps, ds) => ((slot, steps), unionDep o.deps ds)
  return out
where
  /-- The untouched inside of a parameter at `here`, as paths from there, each with the one
  condition it rests on. -/
  arrived (env : Environment) (i : Nat) (here : List (Name × Nat)) (type? : Option Expr) (fuel : Nat) :
      M (Array (List (Name × Nat) × Array Dep)) := do
    let mut out := #[([], #[{ param := i, part := here }])]
    let some cc := type?.bind (structCtor? env) | return out
    if fuel == 0 then return out
    let fields ← ctorFields cc
    if fields.size > maxWidth then return out
    for slot in [0:fields.size] do
      let some field := fields[slot]! | continue
      for (steps, ds) in ← arrived env i (here ++ [(cc, slot)]) (field.typeIn type?) (fuel - 1) do
        out := out.push ((cc, slot) :: steps, ds)
    return out

private def ret (st : St) (x : FVarId) : M Unit := do
  -- Returning something still held in a field or slot leaves its holder without it to itself.
  if let some id := st.objOf[x]? then discard <| taint st id "part of it was returned"
  -- A hoisted constant "returns" its value only to become that constant; uses are checked there.
  unless (← read).constant do
    if let some o := st.obj? x then fnEscapes o "the caller"
  modify fun acc => { acc with retCalls := acc.retCalls.push ((st.obj? x).bind (·.fromCall?)) }
  let elems := st.elemsOk x
  let contribution : Result :=
    match st.obj? x with
    | none => .tracked #[] #[] (some #[])
    | some o =>
      match o.ext with
      | .shared _ | .unsure _ => .shared
      | .borrowed i => if st.intact o x then .tracked #[] #[i] elems else .shared
      | .none => if st.intact o x then .tracked o.deps #[] elems else .shared
  -- What this value promises about its fields. A promise is made only for a field this value
  -- alone holds, with nothing taken out of it and kept: the rule for the value itself, one level in.
  let parts ← match st.objOf[x]? with
    | some id => promisedParts st id 3
    | none => pure #[]
  let shape : Shape := match st.objOf[x]? with
    | none => some #[]            -- not an object: it has no fields to ask about
    | some id =>
      let o := st.getObj id
      let ours := o.ext == .none && st.intact o x
      -- The result of a call, handed on with nothing read out of it: whatever its function said.
      let handedOn := ours && o.fields.isEmpty && o.paramPath.isNone && o.shape.isSome && o.shapeTotal
      match (if handedOn then none else o.ctor?) with
      | some ctor =>
        if ours then some #[{ ctor, own := some o.deps, slots := parts.qsort (·.1.lt ·.1) }]
        else some #[{ ctor }]
      | none =>
        -- Whatever the function it came from said, if it comes to us and leaves untouched.
        if !o.fields.isEmpty || !o.shapeTotal then none
        else if ours then o.shape.map (·.map fun c => { c with own := c.own.map (unionDep o.deps) })
        else match o.ext with
          | .unsure _ => if st.intact o x then o.shape else none
          | _ => none
  let shapeWhy? := (st.obj? x).bind (·.fieldWhy)
  let elemsWhy? ← if elems.isNone && (st.obj? x).isSome then pure (some (← whyElems st x)) else pure none
  modify fun acc =>
    { acc with
      shape := some <| match acc.shape with
        | none => shape
        | some s => s.join shape
      shapeWhy := acc.shapeWhy <|> shapeWhy?
      elemsWhy := acc.elemsWhy <|> elemsWhy?
      result := some <| match acc.result with
        | none => contribution
        | some r => r.join contribution }

private partial def go (st : St) (code : Code .impure) : M Unit := do
  if (← get).gaveUp then return
  if (← get).steps ≥ maxSteps then
    modify fun acc => { acc with gaveUp := true }
    return
  -- The count above stands in for work done; every so often, look at the work itself.
  if (← get).steps % 64 == 0 then
    if (← IO.getNumHeartbeats) - (← get).startedAt > maxWork then
      modify fun acc => { acc with gaveUp := true }
      return
  modify fun acc => { acc with steps := acc.steps + 1 }
  match code with
  | .let d k => go (← letDecl st d) k
  | .jp d k =>
    let scope := st.objOf.fold (init := #[]) fun acc x _ => acc.push x
    let scope := scope.qsort fun a b => a.name.quickLt b.name
    go { st with jps := st.jps.insert d.fvarId d, jpScope := st.jpScope.insert d.fvarId scope } k
  | .jmp j args =>
    let some d := st.jps[j]? | return
    let mut st := st
    for p in d.params, a in args do
      if let .fvar a := a then
        if (st.obj? a).isSome then
          st := if p.borrow then st.alias p.fvarId a else st.moveRef a p.fvarId
    -- The code from here on can only name what was in scope where the join point was declared,
    -- and its parameters. If it has been followed from this state before, it would say the same.
    let roots := (st.jpScope[j]?.getD #[]) ++ d.params.map (·.fvarId)
    let key := s!"{j.name}:{st.canon roots}"
    if (← get).seen.contains key then return
    if (← get).jumps ≥ maxJumps then
      modify fun acc => { acc with gaveUp := true }
      return
    modify fun acc => { acc with seen := acc.seen.insert key, jumps := acc.jumps + 1 }
    go st d.value
  | .cases c =>
    for alt in c.alts do
      match alt with
      -- Inside the branch we know which constructor the scrutinee is.
      | .ctorAlt info k _ =>
        go (st.modifyObj c.discr fun o => St.settleCtor { o with ctor? := some info.name }) k
      | _ => go st alt.getCode
  | .return x => ret st x
  | .unreach _ => pure ()
  | .inc x n _ _ k _ => go (st.addRef x n) k
  | .dec x n _ _ _ k _ => go (st.release x n) k
  | .oset (y := y) (k := k) .. =>
    match y with
    | .fvar y => go (← consume st y "a constructor") k
    | _ => go st k
  | .del (k := k) .. | .uset (k := k) .. | .sset (k := k) .. | .setTag (k := k) .. => go st k

private def analyzeDecl (decl : Decl .impure) (ctx : Ctx) : CompilerM Acc := do
  let .code body := decl.value | return { result := some .shared }
  let env ← getEnv
  let binderTypes := ((env.find? decl.name).map fun info => binderTypes info.type).getD #[]
  -- A helper the compiler made (a specialised loop) has no declaration to read types from, but
  -- the compiler's own typed form of it does.
  let monoTypes ← match ← getMonoDecl? decl.name with
    | some m => pure (if m.params.size == decl.params.size then m.params.map (·.type) else #[])
    | none => pure #[]
  let mut st : St := {}
  for i in [0:decl.params.size] do
    let p := decl.params[i]!
    if isObjType p.type then
      let ctor? := (monoTypes[i]?.bind (structCtor? env)) <|> (binderTypes[i]?.bind (structCtor? env))
      -- Assumed of every parameter, and recorded as a dependency: it is ours alone if the caller's
      -- was, and its elements are its own if the caller's were. Whoever relies on either turns the
      -- dependency into a requirement on our callers.
      let elems := some #[{ param := i, elems := true }]
      st := st.newObj p.fvarId <|
        let type? := monoTypes[i]?
        let paramPath := some (i, [])
        if p.borrow then { ext := .borrowed i, ctor?, elems, param? := some i, type?, paramPath }
        else { holders := [(p.fvarId, 1)], deps := #[{ param := i }], ctor?, elems, param? := some i, type?, paramPath }
  let startedAt ← IO.getNumHeartbeats
  let (_, acc) ← (go st body).run { ctx with constant := decl.params.isEmpty } |>.run { startedAt }
  return acc

private def Acc.toSummary (acc : Acc) : Summary :=
  { requires := acc.requires
    result := acc.result.getD (.tracked #[] #[] (some #[]))
    resultShape := acc.shape.getD (some #[])
    escapes := acc.escapes
    partEscapes := acc.partEscapes
    elemEscapes := acc.elemEscapes
    fnUses := acc.fnUses
    resultOfCall := match acc.retCalls[0]? with
      | some (some i) => if acc.retCalls.all (· == some i) then some i else none
      | _ => none }

/-- A function with a contract may rely on its parameters only as far as the contract says. -/
private def checkContract (d : Decl .impure) (s : Summary) (acc : Acc) (contract : Contract) :
    CompilerM Bool := do
  let mut ok := true
  let label (i : Nat) : String :=
    match contract.params[i]? with
    | some (binder, _) => binderLabel binder i
    | none => s!"argument {i + 1}"
  -- For a field: `@*` on the type argument the field's type is, as in `(p : @* (@* Array Nat × Nat))`.
  let mut marked : Array Dep := #[]
  let resultDeps := match s.result with
    | .tracked ds _ es => ds ++ es.getD #[]
    | .shared => #[]
  let shapeDeps := (s.resultShape.getD #[]).flatMap fun c =>
    c.own.getD #[] ++ c.slots.flatMap (·.2)
  for dep in s.requires.map (·.dep) ++ resultDeps ++ shapeDeps do
    if let [(ctor, slot)] := dep.part then
      if let some j := ((← ctorFields ctor)[slot]?.join).bind (·.tparam?) then
        if (contract.paramArgs[dep.param]?.bind (·[j]?)).getD false then marked := marked.push dep
  let declared (dep : Dep) : Bool :=
    if !dep.part.isEmpty then marked.contains dep
    else if dep.elems then contract.elemParams[dep.param]?.getD false
    else (contract.params[dep.param]?.map (·.2)).getD false
  for r in s.requires do
    unless declared r.dep do
      ok := false
      if let some (ctor, slot) := r.part.getLast? then
        let field? := (← ctorFields ctor)[slot]?.join
        let name := (field?.map (·.name.eraseMacroScopes)).getD `it
        let fix := if (field?.bind (·.tparam?)).isSome then s!"the type of `{label r.param}` does not mark that field `@*`"
          else s!"`{name}` is not marked `@*`"
        report d.name { binder? := label r.param, msg := s!"{describeTag r.tag}, and here that is field `{name}` of `{label r.param}`, and {fix}" }
      else if r.elems then
        report d.name { binder? := label r.param, msg := s!"{describeTag r.tag}, and here that is an element of `{label r.param}`, whose elements are not marked `@*`" }
      else
        report d.name { binder? := label r.param, msg := s!"{describeTag r.tag}, and here that depends on `{label r.param}`, which is not marked `@*`" }
  if contract.resultElems then
    let promise := s!"`{d.name}` promises a result whose elements are unique"
    match s.result with
    | .tracked _ _ (some deps) =>
      for dep in deps do
        unless declared dep do
          ok := false
          let what := if dep.elems then s!"the elements of `{label dep.param}`, which are" else s!"`{label dep.param}`, which is"
          report d.name { binder? := label dep.param, msg := s!"{promise}, and here that depends on {what} not marked `@*`" }
    | _ =>
      ok := false
      report d.name { msg := s!"{promise}, but {acc.elemsWhy.getD "nothing says they are"}" }
  -- `@*` on a type argument of the result, as in `@* Array Nat × Nat` or `Option (@* Array Nat)`:
  -- every field of that type, in every constructor the result can be, is held by it alone.
  if contract.resultArgs.any id then
    let env ← getEnv
    let type := ((env.find? d.name).map (resultType ·.type)).getD (.sort 0)
    let promise := s!"`{d.name}` promises that a value inside its result is unique"
    match type.consumeMData.getAppFn with
    | .const ind _ =>
      let some (.inductInfo info) := env.find? ind
        | ok := false
          report d.name { msg := s!"{promise}, but `{ind}` is not a type the checker can look inside" }
      for ctor in info.ctors do
        let fields ← ctorFields ctor
        for slot in [0:fields.size] do
          let some field := fields[slot]! | continue
          let some j := field.tparam? | continue
          unless contract.resultArgs[j]?.getD false do continue
          let field := { field with name := field.name.eraseMacroScopes }
          let entry? := s.resultShape.map (·.find? (·.ctor == ctor))
          let kept? : Option (Array Dep) := match entry? with
            | some (some c) => do
              let own ← c.own
              unionDep own (← c.slots.find? (·.1 == (slot, []))).2
            | some none => some #[]         -- the result is never built with this constructor
            | none => none
          match kept? with
          | some deps =>
            for dep in deps do
              unless declared dep do
                ok := false
                let what := if dep.elems then s!"the elements of `{label dep.param}`, which are" else s!"`{label dep.param}`, which is"
                report d.name { binder? := label dep.param, msg := s!"{promise}, and here that depends on {what} not marked `@*`" }
          | none =>
            ok := false
            let reason := acc.shapeWhy.getD <|
              if (entry?.join.map (·.own.isNone)).getD (s.result == .shared) then
                "the result itself is not known to be unique"
              else s!"nothing says field `{field.name}` of `{ctor}` is"
            report d.name { msg := s!"{promise}, but {reason}" }
    | _ =>
      ok := false
      report d.name { msg := s!"{promise}, but its type is not one the checker can look inside" }
  return ok

/-- What can be said of a function the checker did not finish: nothing good. -/
private def unknownSummary (d : Decl .impure) : Summary :=
  let all := (Array.range d.params.size)
  { result := .shared, escapes := all, partEscapes := all, elemEscapes := all
    fnUses := all.map fun i => { param := i, once := false } }

/-- Every function called anywhere in this code. -/
private partial def calledIn (code : Code .impure) (acc : Array Name := #[]) : Array Name :=
  match code with
  | .let d k =>
    let acc := match d.value with
      | .fap f _ | .pap f _ => if acc.contains f then acc else acc.push f
      | _ => acc
    calledIn k acc
  | .jp d k => calledIn k (calledIn d.value acc)
  | .cases c => c.alts.foldl (init := acc) fun acc alt => calledIn alt.getCode acc
  | .inc (k := k) .. | .dec (k := k) .. | .del (k := k) .. | .oset (k := k) .. | .uset (k := k) ..
  | .sset (k := k) .. | .setTag (k := k) .. => calledIn k acc
  | .return .. | .jmp .. | .unreach .. => acc

/--
Whether a function the checker gave up on has any contract at stake: a marker or claim of its own,
or a call of something that needs a unique argument. If not, giving up costs only precision.
-/
private def contractAtStake (d : Decl .impure) (locals : NameMap Summary) : CoreM Bool := do
  let .code body := d.value | return false
  let env ← getEnv
  return (calledIn body).any fun f =>
    f == ``dbgTraceIfShared ||
    !((locals.find? f <|> findSummary? env f <|> primTable[f]?).map (·.requires.isEmpty)).getD true

/--
Check one batch: iterate the batch's summaries to a fixed point, then report and store. Returns
the declarations with nothing to report, whose markers are therefore proved.
-/
def checkBatch (decls : Array (Decl .impure)) : CompilerM (Array Name) := do
  let mut proved : Array Name := #[]
  let mut locals : NameMap Summary := {}
  for d in decls do locals := locals.insert d.name { resultShape := some #[] }
  let mut accs : Array Acc := #[]
  -- Functions too large to follow. Once given up on, a function is not tried again.
  let mut tooBig : Array Name := #[]
  -- Each round can only add requirements, escapes, or weaken a result, so this terminates.
  let mut converged := false
  for _ in [0:unique.rounds.get (← getOptions)] do
    let mut changed := false
    accs := #[]
    for d in decls do
      let acc ← if tooBig.contains d.name then pure { gaveUp := true }
        else analyzeDecl d { batch := decls, locals }
      if acc.gaveUp && !tooBig.contains d.name then tooBig := tooBig.push d.name
      accs := accs.push acc
      let s := if acc.gaveUp then unknownSummary d else acc.toSummary
      if locals.find? d.name != some s then
        locals := locals.insert d.name s
        changed := true
    unless changed do
      converged := true
      break
  -- Summaries that were still changing when the rounds ran out are not a fixed point. Nothing in
  -- the batch is proved from them: every function is recorded as unknown and keeps its markers.
  unless converged do
    let mut reported := false
    for d in decls do
      saveSummary d.name (unknownSummary d)
      -- One error for the batch: its functions stand or fall together.
      if !reported && (← contractAtStake d locals) then
        reported := true
        report d.name { msg := "the uniqueness checker did not settle on this function within its rounds (`unique.rounds`), and a `@*` contract depends on it, so nothing here is proved; split it up, raise the limit, or leave it unchecked with `set_option unique.check false in`" }
    return #[]
  for d in decls, acc in accs do
    let constClosure ← if d.params.isEmpty then
        (constClosure? d.name).run { batch := decls, locals } |>.run' {}
      else pure none
    if acc.gaveUp then
      saveSummary d.name (unknownSummary d)
      if ← contractAtStake d locals then
        report d.name { msg := "this function is too large for the uniqueness checker to follow, and a `@*` contract depends on it; split it up, or leave it unchecked with `set_option unique.check false in`" }
      continue
    let s := { acc.toSummary with constClosure }
    saveSummary d.name s
    for (_, f) in acc.errors do report d.name f
    let kept ← match ← getContract? d.name with
      | some contract => checkContract d s acc contract
      | none => pure true
    if acc.errors.isEmpty && kept then proved := proved.push d.name
  return proved

/-- The string a marker was given, read back from the code: a literal, or a hoisted constant. -/
private def markerString? (batch : Array (Decl .impure))
    (vals : Std.HashMap FVarId (LetValue .impure)) (t : FVarId) : CoreM (Option String) := do
  match vals[t]? with
  | some (.lit (.str s)) => return some s
  | some (.fap c #[]) =>
    match batch.find? (·.name == c) with
    | some d => return literalOf? d
    | none => return (← getLocalImpureDecl? c).bind literalOf?
  | _ => return none

/--
Remove the contract markers from code the checker accepted: `let x := dbgTraceIfShared tag y; k`
becomes `k` with `y` for `x`. A marker takes one reference and hands the same one back, so nothing
else changes. Claims stay: they are the places the checker did not prove.
-/
private partial def strip (batch : Array (Decl .impure))
    (vals : Std.HashMap FVarId (LetValue .impure)) (code : Code .impure) :
    CompilerM (Code .impure) := do
  match code with
  | .let d k =>
    let vals := vals.insert d.fvarId d.value
    if let .fap ``dbgTraceIfShared #[_, .fvar t, .fvar y] := d.value then
      if ((← markerString? batch vals t).bind markerTag?).isSome then
        eraseLetDecl d
        let k ← mapFVarM (fun z => pure (if z == d.fvarId then y else z)) k
        return ← strip batch vals k
    return code.updateCont! (← strip batch vals k)
  | .jp d k =>
    let d ← d.updateValue (← strip batch vals d.value)
    return code.updateFun! d (← strip batch vals k)
  | .cases c =>
    return code.updateAlts! (← c.alts.mapM fun alt => return alt.updateCode (← strip batch vals alt.getCode))
  | .inc (k := k) .. | .dec (k := k) .. | .del (k := k) .. | .oset (k := k) .. | .uset (k := k) ..
  | .sset (k := k) .. | .setTag (k := k) .. => return code.updateCont! (← strip batch vals k)
  | .return .. | .jmp .. | .unreach .. => return code

def checkPass : Pass where
  name := `uniqueCheck
  phase := .impure
  run decls := do
    unless unique.check.get (← getOptions) do return decls
    let proved ← checkBatch decls
    unless unique.strip.get (← getOptions) do return decls
    decls.mapM fun d => do
      match d.value with
      | .code body => if proved.contains d.name then return { d with value := .code (← strip decls {} body) } else return d
      | _ => return d

end Unique
