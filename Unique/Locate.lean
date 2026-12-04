module

public meta import Lean.Elab.Command
public import Unique.Summary

/-!
# Putting errors where the mistake is

The checker reads compiled code, where there are no source positions, so on its own it can only
point at the declaration. But it knows names: the function whose contract was broken, the user's
variable, the binder that should have been marked. After each command the elaborator still has the
source and what every piece of it elaborated to. This pass takes the checker's findings for that
command and looks those names up: the call of that function with that variable, or the binder.

There is one checker. This only decides where its message is shown; if it finds nothing, the
message goes on the declaration's name, as before.
-/

public meta section

namespace Unique
open Lean Elab Command

/-- A place in the source, with whether it mentions the variable we are looking for. -/
private structure Spot where
  stx : Syntax
  start : String.Pos.Raw
  mentions : Bool

private def sameName (c : Name) (wanted : String) : Bool :=
  toString c == wanted || toString (privateToUserName c) == wanted

private def isLocalNamed (lctx : LocalContext) (wanted : String) (e : Expr) : Bool :=
  match e.consumeMData with
  | .fvar id => (lctx.find? id).any (toString ·.userName == wanted)
  | _ => false

/-- Every call of `callee` in the command, in source order. -/
private def callsOf (trees : PersistentArray InfoTree) (callee : String) (var? : Option String) :
    Array Spot :=
  let spots := trees.foldl (init := #[]) fun acc tree =>
    tree.foldInfo (init := acc) fun _ info acc =>
      match info with
      | .ofTermInfo ti =>
        match ti.expr.getAppFn.consumeMData.constName?, ti.stx.getPos? true with
        | some c, some start =>
          if sameName c callee && ti.expr.getAppNumArgs > 0 then
            let mentions := var?.any fun v => ti.expr.getAppArgs.any (isLocalNamed ti.lctx v)
            acc.push { stx := ti.stx, start, mentions }
          else acc
        | _, _ => acc
      | _ => acc
  spots.qsort (·.start < ·.start)

/-- The first place a local variable of this name appears: as a binder, or in use. -/
private def localNamed (trees : PersistentArray InfoTree) (name : String) (binder : Bool) :
    Option Syntax :=
  let spots : Array Spot := trees.foldl (init := #[]) fun acc tree =>
    tree.foldInfo (init := acc) fun _ info acc =>
      match info with
      | .ofTermInfo ti =>
        match ti.stx.getPos? true with
        | some start =>
          if ti.isBinder == binder && isLocalNamed ti.lctx name ti.expr then
            acc.push { stx := ti.stx, start, mentions := true }
          else acc
        | none => acc
      | _ => acc
  (spots.qsort (·.start < ·.start))[0]?.map (·.stx)

/-- Where in the command a finding belongs, if its names can be found there. -/
def locate (trees : PersistentArray InfoTree) (f : Finding) : Option Syntax := do
  if let some b := f.binder? then return ← localNamed trees b true
  if let some callee := f.callee? then
    let calls := callsOf trees callee f.var?
    -- The call that mentions the variable, if any does; otherwise the first call.
    if let some spot := calls.find? (·.mentions) <|> calls[0]? then return spot.stx
  if let some v := f.var? then return ← localNamed trees v false
  none

/-- The declaration's name in a command, to fall back on. -/
private def declName? (stx : Syntax) : Option Syntax :=
  (stx.find? (·.getKind == ``Lean.Parser.Command.declId)).map (·[0])

/--
The user's declarations a compiled declaration may have come from: itself, what its name extends
(`f._redArg`, `f._lam_0`), and for a specialisation `g._at_.f.spec_0` the `f` it was made for.
-/
private def origins (decl : Name) : List Name :=
  let rec prefixes : Name → List Name
    | .anonymous => []
    | n@(.str p _) => n :: prefixes p
    | n@(.num p _) => n :: prefixes p
  let rec afterAt : List Name → List Name
    | [] => []
    | .str .anonymous "_at_" :: rest => rest
    | _ :: rest => afterAt rest
  let user := afterAt decl.components
  prefixes decl ++ prefixes (user.foldl (init := .anonymous) fun acc c => acc ++ c)

/-- Whether `decl` came from the command `stx`: one of its origins is declared inside it. -/
private def declaredIn (stx : Syntax) (decl : Name) : CommandElabM (Option Bool) := do
  let some range := stx.getRange? | return none
  let fileMap ← getFileMap
  let first := (fileMap.toPosition range.start).line
  let last := (fileMap.toPosition range.stop).line
  let mut known := false
  for origin in origins decl do
    if let some ranges ← findDeclarationRanges? origin then
      known := true
      if first ≤ ranges.range.pos.line && ranges.range.pos.line ≤ last then return some true
  return if known then some false else none

/--
Shows the findings that belong to this command. The findings stay where the checker left them (a
linter cannot change the environment), so each command picks out its own. One whose origin cannot
be worked out at all is shown at the first command that sees it, once.
-/
def locateLinter : Linter where
  run stx := do
    let pending := pendingExt.getState (← getEnv)
    if pending.isEmpty then return
    let trees ← getInfoTrees
    let mut shown : Array (Name × String) := #[]
    for f in pending do
      if shown.contains (f.decl, f.msg) then continue
      match ← declaredIn stx f.decl with
      | some true => pure ()
      | some false => continue
      | none =>
        if (← strayRef.get).contains (f.decl, f.msg) then continue
        strayRef.modify (·.push (f.decl, f.msg))
      shown := shown.push (f.decl, f.msg)
      logErrorAt ((locate trees f <|> declName? stx).getD stx) f.msg

initialize addLinter locateLinter

end Unique
