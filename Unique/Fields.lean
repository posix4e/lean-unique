module

public meta import Lean.Compiler.LCNF
public import Unique.Syntax
public meta import Lean.Compiler.LCNF.ToImpureType

/-!
# Contracts on structure fields

    structure Counter where
      buf : @* Array Nat
      n : Nat

A field marked `@*` is held by its structure alone, *when the structure itself is unique*. That is
the rule that lets `{ c with buf := c.buf.push v }` update in place: take the field out, release
the structure, and the field's only reference is the one just taken.

The checker needs to know, for the `i`-th object slot of a constructor (what `oproj[i]` reads),
which field that is and whether it is `@*`. The annotation is read from the constructor's type in
the environment, the slot numbering from the compiler's own layout.
-/

public meta section

namespace Unique
open Lean Compiler LCNF

structure Field where
  name : Name
  unique : Bool
  /-- The field's own constructor, when its type is a structure, so nested fields can be read. -/
  ctor? : Option Name
  /-- The field's type is exactly the inductive type's parameter number `i`, as `fst : α` is. -/
  tparam? : Option Nat := none
  /-- The field's type, when it does not depend on the type's parameters. -/
  type? : Option Expr := none
  deriving Inhabited

/-- The type of a field of a value of type `parent?`, when it can be worked out. -/
def Field.typeIn (field : Field) (parent? : Option Expr) : Option Expr :=
  match field.tparam? with
  | some j => parent?.bind fun t => t.consumeMData.getAppArgs[j]?
  | none => field.type?

/-- The constructor of the structure at the head of `type`, if it is one. -/
def structCtor? (env : Environment) (type : Expr) : Option Name :=
  match type.consumeMData.getAppFn with
  | .const n _ => if isStructure env n then some (getStructureCtor env n).name else none
  | _ => none

/-- The fields of `ctor` that are stored as objects, indexed by their `oproj` slot. -/
def ctorFields (ctor : Name) : CoreM (Array (Option Field)) := do
  let env ← getEnv
  let some (.ctorInfo val) := env.find? ctor | return #[]
  let layout ← try getCtorLayout ctor catch _ => return #[]
  let mut type := val.type
  for _ in [0:val.numParams] do
    if let .forallE _ _ body _ := type then type := body
  let mut slots : Array (Option Field) := #[]
  let mut nth := 0
  for info in layout.fieldInfo do
    let .forallE name fieldType body _ := type | break
    if let .object slot _ := info then
      while slots.size ≤ slot do slots := slots.push none
      -- Under `numParams + nth` binders, the type parameters are the outermost ones.
      let tparam? := match fieldType.consumeMData with
        | .bvar k => if k ≥ nth && k < nth + val.numParams then some (val.numParams + nth - 1 - k) else none
        | _ => none
      slots := slots.set! slot (some {
        name
        unique := isMarkedUnique fieldType
        ctor? := structCtor? env fieldType
        tparam?
        type? := if fieldType.hasLooseBVars then none else some fieldType.consumeMData })
    type := body
    nth := nth + 1
  return slots

end Unique
