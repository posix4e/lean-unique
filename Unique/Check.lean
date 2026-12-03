import Lean.Compiler.LCNF
import Unique.Instrument
import Unique.Summary
import Unique.Prims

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

Branches are followed one path at a time, including through join points (which are not recursive),
so no merging of states is needed.
-/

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
  deriving Inhabited, BEq

structure Obj where
  /-- Variables holding references, with how many each holds. No zero entries. -/
  holders : List (FVarId × Nat) := []
  ext : Ext := .none
  /-- Our own parameters whose uniqueness on entry this object's uniqueness rests on. -/
  deps : Array Nat := #[]
  deriving Inhabited

def Obj.held (o : Obj) (x : FVarId) : Nat := (o.holders.lookup x).getD 0

def Obj.setHeld (o : Obj) (x : FVarId) (n : Nat) : Obj :=
  let rest := o.holders.filter (·.1 != x)
  { o with holders := if n == 0 then rest else (x, n) :: rest }

def Obj.total (o : Obj) : Nat := o.holders.foldl (· + ·.2) 0

/-- `x` holds the only reference among tracked variables. -/
def Obj.soleHolder (o : Obj) (x : FVarId) : Bool := o.holders.length == 1 && o.held x == 1

structure St where
  objOf : Std.HashMap FVarId Nat := {}
  objs : Std.HashMap Nat Obj := {}
  next : Nat := 0
  jps : Std.HashMap FVarId (FunDecl .impure) := {}
  /-- Let-bound values seen so far, to read a marker's tag back. -/
  vals : Std.HashMap FVarId (LetValue .impure) := {}
  deriving Inhabited

namespace St

def obj? (st : St) (x : FVarId) : Option Obj := do st.objs[← st.objOf[x]?]?

def newObj (st : St) (x : FVarId) (o : Obj) : St :=
  { st with objOf := st.objOf.insert x st.next, objs := st.objs.insert st.next o, next := st.next + 1 }

def modifyObj (st : St) (x : FVarId) (f : Obj → Obj) : St :=
  match st.objOf[x]? with
  | some id => { st with objs := st.objs.modify id f }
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

def exclusive (st : St) (x : FVarId) : Bool :=
  match st.obj? x with
  | some o => o.ext == .none && o.soleHolder x
  | none => false

def share (st : St) (x : FVarId) (why : String) : St :=
  st.modifyObj x fun o => match o.ext with
    | .shared _ => o
    | _ => { o with ext := .shared why }

def depsOf (st : St) (x : FVarId) : Array Nat := (st.obj? x).map (·.deps) |>.getD #[]

end St

structure Ctx where
  /-- Everything compiled together: one strongly connected component plus its constants. -/
  batch : Array (Decl .impure)
  /-- Summaries of the batch as they stand in the current round of the fixed point. -/
  locals : NameMap Summary

/-- What one function's analysis accumulates over all its paths. -/
structure Acc where
  requires : Array Requirement := #[]
  result : Option Result := none
  escapes : Array Nat := #[]
  /-- Keyed by marker and variable, so one mistake is reported once. -/
  errors : Array (String × String) := #[]

abbrev M := ReaderT Ctx <| StateRefT Acc CompilerM

private def addRequire (r : Requirement) : M Unit :=
  modify fun acc =>
    if acc.requires.any (·.param == r.param) then acc
    else { acc with requires := (acc.requires.push r).qsort (·.param < ·.param) }

private def addEscape (i : Nat) : M Unit :=
  modify fun acc => { acc with escapes := insertNat acc.escapes i }

private def addError (key msg : String) : M Unit :=
  modify fun acc =>
    if acc.errors.any (·.1 == key) then acc else { acc with errors := acc.errors.push (key, msg) }

private def nameOf (x : FVarId) : M String := return toString (← getBinderName x)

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
  let some o := st.obj? x | return s!"`{← nameOf x}` is not a value the checker follows"
  match o.ext with
  | .shared w => return w
  | .borrowed _ => return s!"`{← nameOf x}` is only borrowed here, so the caller still holds it"
  | .none =>
    if o.held x > 1 then
      return s!"`{← nameOf x}` is used again afterwards, so a second reference to it is kept"
    if let some (y, _) := o.holders.find? (·.1 != x) then
      return s!"`{← nameOf y}` still refers to the same value"
    return s!"`{← nameOf x}` holds no reference of its own"

private def isObjType (t : Expr) : Bool := t.isConstOf `obj || t.isConstOf `tobj

/-- The string in a hoisted constant `let x := "…"; return x`. -/
private def literalOf? (decl : Decl .impure) : Option String :=
  match decl.value with
  | .code (.let { value := .lit (.str s), .. } _) => some s
  | _ => none

/-- The tag of the marker whose string argument is `t`, if it is one of ours. -/
private def resolveTag? (st : St) (t : FVarId) : M (Option String) := do
  let raw? ← match st.vals[t]? with
    | some (.lit (.str s)) => pure (some s)
    | some (.fap c #[]) =>
      match (← read).batch.find? (·.name == c) with
      | some d => pure (literalOf? d)
      | none => pure ((← getLocalImpureDecl? c).bind literalOf?)
    | _ => pure none
  return raw?.bind markerTag?

structure Callee where
  summary : Summary
  /-- False when we know nothing: no summary, not a primitive. -/
  known : Bool
  /-- Whether parameter `i` takes ownership of its argument. -/
  owned : Nat → Bool

private def getCallee (f : Name) : M Callee := do
  let ctx ← read
  if let some d := ctx.batch.find? (·.name == f) then
    return {
      summary := (ctx.locals.find? f).getD {}
      known := true
      owned := fun i => !((d.params[i]?.map (·.borrow)).getD false) }
  let sig? ← getImpureSignature? f
  let owned := fun i => !(((sig?.bind (·.params[i]?)).map (·.borrow)).getD false)
  if let some s := primTable[f]? then return { summary := s, known := true, owned }
  if let some s := findSummary? (← getEnv) f then return { summary := s, known := true, owned }
  return { summary := { result := .shared }, known := false, owned }

/-- One of `a`'s references is handed to `dest`, which may keep it. -/
private def consume (st : St) (a : FVarId) (dest : String) : M St := do
  let some o := st.obj? a | return st
  if let .borrowed i := o.ext then addEscape i
  let st := st.dropRef a
  let some o := st.obj? a | return st
  -- Anyone still holding the value now shares it with whatever `dest` did with its reference.
  return if o.total > 0 then st.share a s!"it was also given to {dest}" else st

/-- `a` is lent to `f`, which may keep a reference. -/
private def lendEscaping (st : St) (a : FVarId) (f : Name) : M St := do
  let some o := st.obj? a | return st
  if let .borrowed i := o.ext then addEscape i
  return st.share a s!"it was lent to `{f}`, which may keep a reference to it"

private def marker (st : St) (x : FVarId) (tag : String) (y : FVarId) : M St := do
  if st.exclusive y then
    for j in st.depsOf y do addRequire { param := j, tag }
    return st.moveRef y x
  else
    addError s!"{tag} {← nameOf y}" s!"{describeTag tag}, but {← why st y}"
    -- Carry on as if it held, so one mistake is reported once.
    return (st.dropRef y).newObj x { holders := [(x, 1)] }

private def call (st : St) (x : FVarId) (type : Expr) (f : Name) (args : Array (Arg .impure)) :
    M St := do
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
  for r in callee.summary.requires do
    if let some a := argVar r.param then
      if excl[r.param]! then
        for j in depsOf[r.param]! do addRequire { param := j, tag := r.tag }
      else
        addError s!"{r.tag} {← nameOf a}" s!"{describeTag r.tag}, but {← why st a}"
  let mut st := st
  for i in [0:args.size] do
    if let some a := argVar i then
      if callee.owned i then
        st ← consume st a s!"`{f}`"
      else if !callee.known || callee.summary.escapes.contains i then
        st ← lendEscaping st a f
  unless isObjType type do return st
  let noPromise := s!"it comes from `{f}`, which makes no promise about its result"
  let conditional := s!"it comes from `{f}`, whose result is only unique when its argument is"
  match callee.summary.result with
  | .shared => return st.newObj x { holders := [(x, 1)], ext := .shared noPromise }
  | .tracked deps aliases =>
    let ok := deps.all fun i => excl[i]?.getD false
    let newDeps := deps.foldl (init := #[]) fun acc i => unionNat acc (depsOf[i]?.getD #[])
    match aliases with
    | #[] =>
      if ok then return st.newObj x { holders := [(x, 1)], deps := newDeps }
      else return st.newObj x { holders := [(x, 1)], ext := .shared conditional }
    | #[i] =>
      -- The result may be the borrowed argument itself, with one more reference: ours.
      match argVar i with
      | some a =>
        if (st.obj? a).isSome then
          st := ((st.alias x a).addRef x).modifyObj x fun o =>
            { o with deps := unionNat o.deps newDeps }
          return if ok then st else st.share x conditional
        else
          return st.newObj x { holders := [(x, 1)], ext := .shared noPromise }
      | none => return st.newObj x { holders := [(x, 1)], ext := .shared noPromise }
    | _ =>
      for i in aliases do
        if let some a := argVar i then st := st.share a s!"`{f}` may have returned it"
      return st.newObj x { holders := [(x, 1)], ext := .shared noPromise }

private def letDecl (st : St) (d : LetDecl .impure) : M St := do
  let st := { st with vals := st.vals.insert d.fvarId d.value }
  let x := d.fvarId
  let tracked := isObjType d.type
  let fresh (st : St) : St := if tracked then st.newObj x { holders := [(x, 1)] } else st
  match d.value with
  | .fap f args =>
    if f == ``dbgTraceIfShared && args.size == 3 then
      if let (.fvar t, .fvar y) := (args[1]!, args[2]!) then
        match ← resolveTag? st t with
        | some tag => return ← marker st x tag y
        | none => return st.moveRef y x    -- somebody else's probe: it just returns its argument
    if args.isEmpty then
      -- The compiler hoists literals and other closed expressions into `_closed_N` constants.
      let what := if (toString f).contains "._closed_" then "this value" else s!"`{f}`"
      let w := s!"{what} is a constant, created once and shared by every use"
      return if tracked then st.newObj x { ext := .shared w } else st
    call st x d.type f args
  | .ctor (args := args) .. | .reuse (args := args) .. =>
    let mut st := st
    for a in args do
      if let .fvar a := a then st ← consume st a "a constructor"
    return fresh st
  | .pap f args =>
    -- A function value can be called by anyone, any number of times: its contract is unenforceable.
    let callee ← getCallee f
    if let some r := callee.summary.requires[0]? then
      addError s!"{r.tag} {f}" s!"{describeTag r.tag}, but `{f}` is used here as a function value, where that cannot be checked yet"
    let mut st := st
    for a in args do
      if let .fvar a := a then st ← consume st a "a closure"
    return fresh st
  | .fvar g args =>
    let mut st := st
    for a in args do
      if let .fvar a := a then st ← consume st a "a closure call"
    if args.isEmpty then
      return (st.alias x g).share x "it has a second name"
    let w := "it is the result of calling a function value"
    return if tracked then st.newObj x { holders := [(x, 1)], ext := .shared w } else st
  | .reset (var := y) .. => return fresh (st.dropRef y)
  | .oproj (var := y) .. =>
    let w := s!"it is a field of `{← nameOf y}`"
    return if tracked then st.newObj x { ext := .shared w } else st
  | .lit (.str _) =>
    return st.newObj x { holders := [(x, 1)], ext := .shared "it is a string literal" }
  | .box .. => return fresh st
  | _ => return st

private def ret (st : St) (x : FVarId) : M Unit := do
  let contribution : Result :=
    match st.obj? x with
    | none => .tracked #[] #[]
    | some o =>
      match o.ext with
      | .shared _ => .shared
      | .borrowed i => if o.soleHolder x then .tracked #[] #[i] else .shared
      | .none => if o.soleHolder x then .tracked o.deps #[] else .shared
  modify fun acc =>
    { acc with result := some <| match acc.result with
        | none => contribution
        | some r => r.join contribution }

private partial def go (st : St) (code : Code .impure) : M Unit := do
  match code with
  | .let d k => go (← letDecl st d) k
  | .jp d k => go { st with jps := st.jps.insert d.fvarId d } k
  | .jmp j args =>
    let some d := st.jps[j]? | return
    let mut st := st
    for p in d.params, a in args do
      if let .fvar a := a then
        if (st.obj? a).isSome then
          st := if p.borrow then st.alias p.fvarId a else st.moveRef a p.fvarId
    go st d.value
  | .cases c => for alt in c.alts do go st alt.getCode
  | .return x => ret st x
  | .unreach _ => pure ()
  | .inc x n _ _ k _ => go (st.addRef x n) k
  | .dec x n _ _ _ k _ => go (st.dropRef x n) k
  | .oset (y := y) (k := k) .. =>
    match y with
    | .fvar y => go (← consume st y "a constructor") k
    | _ => go st k
  | .del (k := k) .. | .uset (k := k) .. | .sset (k := k) .. | .setTag (k := k) .. => go st k

private def analyzeDecl (decl : Decl .impure) (ctx : Ctx) : CompilerM Acc := do
  let .code body := decl.value | return { result := some .shared }
  let mut st : St := {}
  for i in [0:decl.params.size] do
    let p := decl.params[i]!
    if isObjType p.type then
      st := st.newObj p.fvarId <|
        if p.borrow then { ext := .borrowed i }
        -- Ours alone, provided the caller's was: recorded as a dependency on parameter `i`.
        else { holders := [(p.fvarId, 1)], deps := #[i] }
  let (_, acc) ← (go st body).run ctx |>.run {}
  return acc

private def Acc.toSummary (acc : Acc) : Summary :=
  { requires := acc.requires, result := acc.result.getD (.tracked #[] #[]), escapes := acc.escapes }

/-- Check one batch: iterate the batch's summaries to a fixed point, then report and store. -/
def checkBatch (decls : Array (Decl .impure)) : CompilerM Unit := do
  let mut locals : NameMap Summary := {}
  for d in decls do locals := locals.insert d.name {}
  let mut accs : Array Acc := #[]
  -- Each round can only add requirements, escapes, or weaken a result, so this terminates.
  for _ in [0:64] do
    let mut changed := false
    accs := #[]
    for d in decls do
      let acc ← analyzeDecl d { batch := decls, locals }
      accs := accs.push acc
      let s := acc.toSummary
      if locals.find? d.name != some s then
        locals := locals.insert d.name s
        changed := true
    unless changed do break
  for d in decls, acc in accs do
    let s := acc.toSummary
    saveSummary d.name s
    for (_, e) in acc.errors do logError e
    -- A function with a contract may rely on a parameter being unique only if it says so.
    if let some contract ← getContract? d.name then
      for r in s.requires do
        unless (contract.params[r.param]?.map (·.2)).getD false do
          let p := match contract.params[r.param]? with
            | some (binder, _) => binderLabel binder r.param
            | none => s!"argument {r.param + 1}"
          logError s!"{describeTag r.tag}, and here that depends on `{p}`, which is not marked `@*`"

def checkPass : Pass where
  name := `uniqueCheck
  phase := .impure
  run decls := do
    if unique.check.get (← getOptions) then checkBatch decls
    return decls

end Unique
