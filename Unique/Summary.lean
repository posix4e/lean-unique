import Lean

/-!
# What a function does to uniqueness, as its callers see it

The checker never looks inside a callee. It reads a summary: which parameters must arrive unique,
whether the result is unique, and which borrowed parameters may come back out. Helper functions the
compiler invents (specialised loops, `f._redArg`) have no signature to annotate, so every function
gets an inferred summary, stored here so later declarations and other modules can use it.
-/

namespace Unique
open Lean

/-- `unique.check`: run the static checker. Off leaves only the run-time markers. -/
register_option unique.check : Bool := {
  defValue := true
  descr := "statically check `@*` uniqueness contracts"
}

/-- Parameter `param` must be unique on entry, because marker `tag` is reached with it. -/
structure Requirement where
  param : Nat
  tag : String
  deriving Inhabited, BEq, Repr

/-- The result of a call, relative to the call's arguments. -/
inductive Result where
  /-- No promise. -/
  | shared
  /--
  The caller holds the only reference, provided the arguments at `deps` were unique when passed,
  and once the (borrowed) arguments at `aliases` are released: the result may be one of them.
  -/
  | tracked (deps aliases : Array Nat)
  deriving Inhabited, BEq, Repr

def insertNat (xs : Array Nat) (x : Nat) : Array Nat :=
  if xs.contains x then xs else (xs.push x).qsort (· < ·)

def unionNat (xs ys : Array Nat) : Array Nat := ys.foldl insertNat xs

def Result.join : Result → Result → Result
  | .tracked d a, .tracked d' a' => .tracked (unionNat d d') (unionNat a a')
  | _, _ => .shared

structure Summary where
  requires : Array Requirement := #[]
  /-- Starts at the most optimistic value; the fixed point only moves it towards `shared`. -/
  result : Result := .tracked #[] #[]
  /-- Borrowed parameters that may end up held somewhere the caller cannot see. -/
  escapes : Array Nat := #[]
  deriving Inhabited, BEq, Repr

def Summary.requiresParam (s : Summary) (i : Nat) : Option Requirement :=
  s.requires.find? (·.param == i)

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
