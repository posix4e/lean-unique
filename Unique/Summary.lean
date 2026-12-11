module

public meta import Lean

/-!
# What a function does to uniqueness, as its callers see it

The checker never looks inside a callee. It reads a summary: which parameters must arrive unique,
whether the result is unique, and which borrowed parameters may come back out. Helper functions the
compiler invents (specialised loops, `f._redArg`) have no signature to annotate, so every function
gets an inferred summary, stored here so later declarations and other modules can use it.
-/

public meta section

namespace Unique
open Lean

/-- `unique.check`: run the static checker. Off leaves only the run-time markers. -/
register_option unique.check : Bool := {
  defValue := true
  descr := "statically check `@*` uniqueness contracts"
}

/--
Something about a parameter that a conclusion rests on: that it was unique on entry, or (`elems`)
that it was an array whose elements were each held by it alone.
-/
structure Dep where
  param : Nat
  elems : Bool := false
  /-- A path of (constructor, field) steps into the parameter, when not empty: that the object
  at the end of it was held only by the object one step before, in that field. Nothing if some
  object along the way was built with another constructor. -/
  part : List (Name × Nat) := []
  deriving Inhabited, BEq, Repr

private def Dep.key (d : Dep) : Nat × Nat × String :=
  (d.param, match d.part with
    | [] => if d.elems then (1, "") else (0, "")
    | path => (2, toString path))

def Dep.lt (a b : Dep) : Bool :=
  let (p, k, s) := a.key
  let (p', k', s') := b.key
  p < p' || (p == p' && (k < k' || (k == k' && s < s')))

def insertDep (xs : Array Dep) (x : Dep) : Array Dep :=
  if xs.contains x then xs else (xs.push x).qsort Dep.lt

def unionDep (xs ys : Array Dep) : Array Dep := ys.foldl insertDep xs

/-- A parameter (or its elements) must be unique on entry, because marker `tag` is reached with it. -/
structure Requirement where
  param : Nat
  elems : Bool := false
  part : List (Name × Nat) := []
  tag : String
  /-- The value under the contract is not the parameter itself but something taken out of it. -/
  via : Bool := false
  deriving Inhabited, BEq, Repr

def Requirement.dep (r : Requirement) : Dep := { param := r.param, elems := r.elems, part := r.part }

/-- The result of a call, relative to the call's arguments. -/
inductive Result where
  /-- No promise. -/
  | shared
  /--
  The caller holds the only reference, provided `deps` held of the arguments, and once the
  (borrowed) arguments at `aliases` are released: the result may be one of them. With
  `elems := some deps'`, the result's elements are each held by it alone, provided `deps'`.
  -/
  | tracked (deps : Array Dep) (aliases : Array Nat) (elems : Option (Array Dep))
  deriving Inhabited, BEq, Repr

def insertNat (xs : Array Nat) (x : Nat) : Array Nat :=
  if xs.contains x then xs else (xs.push x).qsort (· < ·)

def unionNat (xs ys : Array Nat) : Array Nat := ys.foldl insertNat xs

def Result.join : Result → Result → Result
  | .tracked d a e, .tracked d' a' e' =>
    let elems := match e, e' with
      | some x, some y => some (unionDep x y)
      | _, _ => none
    .tracked (unionDep d d') (unionNat a a') elems
  | _, _ => .shared

/-- A field of a value, then (constructor, field) steps further in. -/
abbrev Path := Nat × List (Name × Nat)

def Path.lt (a b : Path) : Bool := a.1 < b.1 || (a.1 == b.1 && toString a.2 < toString b.2)

/-- Every path that must be promised for `p` to mean anything: the shorter ones. -/
def Path.prefixes (p : Path) : List Path := (List.range p.2.length).map fun k => (p.1, p.2.take k)

/--
What a function promises about a result built with constructor `ctor`. `own`: the caller holds
the only reference to it, provided these conditions held of the arguments. `slots`: then the object
at the end of each listed path is held only by the object one step before it, under the
conditions beside it. A path is a field of the result and then (constructor, field) steps; one is
listed only if every shorter one is.
-/
structure CtorShape where
  ctor : Name
  own : Option (Array Dep) := none
  slots : Array (Path × Array Dep) := #[]
  deriving Inhabited, BEq, Repr

/--
What a result promises about its fields, constructor by constructor. `none` is no promise. `some
cs` lists every constructor with object fields the result can be; one that is not listed, the
result never is. This is finer than `Result`: a function that returns either a fresh `Except.ok`
or a shared constant `Except.error` has a `shared` result, and a result that is its caller's own
whenever it is `ok`.
-/
abbrev Shape := Option (Array CtorShape)

private def joinSlots (xs ys : Array (Path × Array Dep)) : Array (Path × Array Dep) :=
  let both := xs.filterMap fun (p, ds) => (ys.find? (·.1 == p)).map fun (_, ds') => (p, unionDep ds ds')
  -- A path one side dropped takes the longer ones through it with it.
  both.filter fun (p, _) => p.prefixes.all fun q => both.any (·.1 == q)

def Shape.join : Shape → Shape → Shape
  | some xs, some ys =>
    let both := xs.map fun x =>
      match ys.find? (·.ctor == x.ctor) with
      | some y =>
        match x.own, y.own with
        | some d, some d' => { x with own := some (unionDep d d'), slots := joinSlots x.slots y.slots }
        | _, _ => { x with own := none, slots := #[] }
      | none => x
    let all := both ++ ys.filter fun y => !xs.any (·.ctor == y.ctor)
    some (all.qsort fun a b => a.ctor.toString < b.ctor.toString)
  | _, _ => none

/--
What a function does with a parameter that is itself a function. `once`: it calls it at most
once, holding the only reference to it at that moment, so whatever the closure captured moves into
the call untouched. `args` says which of the outer function's own parameters it passes along.
-/
structure FnUse where
  param : Nat
  once : Bool
  args : Array (Option Nat) := #[]
  deriving Inhabited, BEq, Repr

structure Summary where
  requires : Array Requirement := #[]
  /-- Starts at the most optimistic value; the fixed point only moves it towards `shared`. -/
  result : Result := .tracked #[] #[] (some #[])
  /-- What the result promises constructor by constructor, whatever `result` says of it overall. -/
  resultShape : Shape := none
  /-- Borrowed parameters that may end up held somewhere the caller cannot see. -/
  escapes : Array Nat := #[]
  /-- Parameters some part of which (a field, an element) may end up held where the caller cannot see. -/
  partEscapes : Array Nat := #[]
  /-- The same, for array elements: the array is still the caller's own, its elements are not. -/
  elemEscapes : Array Nat := #[]
  /-- How function-valued parameters are used. A parameter not listed is not called here. -/
  fnUses : Array FnUse := #[]
  /-- The result is exactly what calling this function-valued parameter returned. -/
  resultOfCall : Option Nat := none
  /-- For a definition with no parameters whose value is a function: the function it was built
  from and how many arguments it already holds. Its callers' obligations are that function's. -/
  constClosure : Option (Name × Nat) := none
  deriving Inhabited, BEq, Repr

/-- `unique.locate`: place each error on the expression it is about, not on the declaration. -/
register_option unique.locate : Bool := {
  defValue := true
  descr := "report uniqueness errors at the offending expression"
}

/--
`unique.rounds`: how many rounds the checker's fixed point may take over one batch of functions.
A batch that is still changing when they run out is not checked: nothing in it counts as proved.
-/
register_option unique.rounds : Nat := {
  defValue := 64
  descr := "rounds the uniqueness checker's fixed point may take over one batch"
}

/-- `unique.strip`: remove a contract's run-time marker from a function the checker accepted. -/
register_option unique.strip : Bool := {
  defValue := false
  descr := "remove proved `@*` markers from compiled code (claims are kept)"
}

/--
An error from the checker, with what is needed to find it in the source. The checker runs on
compiled code, which has no positions; these are the names it does have.
-/
structure Finding where
  /-- The compiled declaration the finding is about; with `msg`, what tells findings apart. -/
  decl : Name := .anonymous
  msg : String
  /-- The function whose contract is at stake, when the error is at a call of it. -/
  callee? : Option String := none
  /-- The user's variable the error is about. -/
  var? : Option String := none
  /-- A binder of the declaration itself that should have been marked. -/
  binder? : Option String := none
  deriving Inhabited, Repr

/-- Findings waiting to be placed and reported once the command's source information is at hand. -/
initialize pendingExt : EnvExtension (Array Finding) ←
  registerEnvExtension (mkInitial := pure #[]) (asyncMode := .sync)
    (replay? := some fun oldState newState _ otherState =>
      otherState ++ newState.extract oldState.size newState.size)

/--
Findings shown without a command of their own to belong to (see `Locate`), so that they are shown
once. A linter cannot change the environment, hence a reference.
-/
initialize strayRef : IO.Ref (Array (Name × String)) ← IO.mkRef #[]

abbrev SummaryMap := PHashMap Name Summary

/-- Summaries by declaration name. Compilation is asynchronous, hence `.sync` and the replay. -/
initialize summaryExt : PersistentEnvExtension (Name × Summary) (Name × Summary) SummaryMap ←
  registerPersistentEnvExtension {
    mkInitial := pure {}
    addImportedFn := fun mods => pure <|
      mods.foldl (init := {}) fun m entries => entries.foldl (init := m) fun m (n, s) => m.insert n s
    addEntryFn := fun m (n, s) => m.insert n s
    exportEntriesFn := fun m => m.foldl (init := #[]) fun acc n s => acc.push (n, s)
    asyncMode := .sync
    replay? := some fun oldState newState _ otherState =>
      PersistentHashMap.foldlNewEntries (·.insert · ·) newState oldState otherState
  }

def findSummary? (env : Environment) (declName : Name) : Option Summary :=
  (summaryExt.getState env).find? declName

def saveSummary (declName : Name) (s : Summary) : CoreM Unit :=
  modifyEnv (summaryExt.addEntry · (declName, s))

end Unique
