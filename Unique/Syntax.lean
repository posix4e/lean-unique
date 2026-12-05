module

public meta import Lean

/-!
# `@* T`: a value nobody else holds

`(xs : @* Array Nat)` on a parameter is the caller's obligation: on entry, `xs` has exactly one
reference. On a result it is the function's promise. The annotation is metadata on the type, in the
same way as Lean's own `@&`, so the kernel sees the plain type and every existing theorem applies.

The compiler drops this metadata when it lowers a definition, so the contract is read here, from the
declaration's type in the environment.
-/

public meta section

namespace Unique
open Lean Elab Term

def markUnique (e : Expr) : Expr := mkAnnotation `unique e

def isMarkedUnique (e : Expr) : Bool := (annotation? `unique e).isSome

/-- `@* T` is `T`, held by exactly one reference. -/
syntax:lead (name := uniqueType) "@* " term:lead : term

@[term_elab uniqueType] def elabUniqueType : TermElab := fun stx expectedType? => do
  match stx with
  | `(@* $e) => return markUnique (← elabTerm e expectedType?)
  | _ => throwUnsupportedSyntax

/--
`claim% "name" x` is `x`, claimed to have exactly one reference at this point.

For the places the checker cannot follow: a value taken out of a structure that holds a function,
or handed over by code that was not checked. The checker takes the claim on trust and goes on from
a unique value. The claim is tested when the program runs: it is a call of `dbgTraceIfShared`,
which on Lean's runtime prints `shared RC claim:name` and carries on, and on a runtime that takes
contracts seriously stops. It looks at the outermost reference only, so it says nothing about
`@*` fields or elements. Every use is a place where the proof stops; keep them few and named.
-/
syntax:max (name := claimTerm) "claim% " str ppSpace term:max : term

macro_rules
  | `(claim% $name $x) => `(dbgTraceIfShared $(Lean.quote ("claim:" ++ name.getString)) $x)

/-- What a declaration's type says about uniqueness, binder by binder. -/
structure Contract where
  /-- Binder name and whether it is `@*`, in order. -/
  params : Array (Name × Bool)
  /-- Whether the result is `@*`. -/
  result : Bool
  /-- Whether each binder is an array whose elements are `@*`, as in `Array (@* T)`. -/
  elemParams : Array Bool := #[]
  /-- Whether the result is an array whose elements are `@*`. -/
  resultElems : Bool := false
  /-- Which type arguments of the result are `@*`, as both are in `@* Array Nat × @* Array Nat`. -/
  resultArgs : Array Bool := #[]
  /-- The same for each binder: `(p : @* (@* Array Nat × Nat))`. -/
  paramArgs : Array (Array Bool) := #[]
  deriving Inhabited, Repr

/-- `Array (@* T)`, with or without `@*` on the array itself. -/
def hasUniqueElems (type : Expr) : Bool :=
  let type := type.consumeMData
  type.isAppOfArity ``Array 1 && isMarkedUnique type.appArg!

def Contract.ofType (type : Expr) : Contract := Id.run do
  let mut params := #[]
  let mut elemParams := #[]
  let mut paramArgs := #[]
  let typeArgs (t : Expr) : Array Bool :=
    if t.consumeMData.isAppOf ``Array then #[] else t.consumeMData.getAppArgs.map isMarkedUnique
  let mut e := type
  repeat
    match e with
    | .forallE n d b _ =>
      params := params.push (n, isMarkedUnique d)
      elemParams := elemParams.push (hasUniqueElems d)
      paramArgs := paramArgs.push (typeArgs d)
      e := b
    | _ => break
  -- `Array (@* T)` is about elements, which have rules of their own.
  return { params, result := isMarkedUnique e, elemParams, resultElems := hasUniqueElems e
           resultArgs := typeArgs e, paramArgs }

/-- The types of a declaration's binders, in order. -/
def binderTypes (type : Expr) : Array Expr := Id.run do
  let mut types := #[]
  let mut e := type
  repeat
    match e with
    | .forallE _ d b _ =>
      types := types.push d
      e := b
    | _ => break
  return types

/-- What is left of a declaration's type after its binders. -/
def resultType : Expr → Expr
  | .forallE _ _ b _ => resultType b
  | e => e

def Contract.isTrivial (c : Contract) : Bool :=
  !c.result && !c.resultElems && c.resultArgs.all (!·) && c.paramArgs.all (·.all (!·)) && c.params.all (!·.2) && c.elemParams.all (!·)

/-- The contract of `declName`, or `none` when its type has no `@*` at a binder or the result. -/
def getContract? (declName : Name) : CoreM (Option Contract) := do
  let some info := (← getEnv).find? declName | return none
  let c := Contract.ofType info.type
  return if c.isTrivial then none else some c

end Unique
