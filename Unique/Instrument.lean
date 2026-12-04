module

public meta import Lean.Compiler.LCNF
public import Unique.Syntax

/-!
# Contracts become markers

The optimiser inlines small functions, splits off `f._redArg`, and turns loops into specialised
helpers, so "check the contract at the call" has no stable place to happen. Instead, before any
optimisation, each `@*` binder gets a marker that travels with the code:

    let xs := dbgTraceIfShared "uniq:f/xs" xs₀     -- parameter, at entry
    let r  := dbgTraceIfShared "uniq:f/result" r₀  -- result, at each return

`dbgTraceIfShared` is Lean's own probe (`@[never_extract]`, so it is not hoisted into a constant).
It gives the same contract two readings: at run time it prints `shared RC <tag>` when the value has
more than one reference, and the checker proves statically that it never can.
-/

public meta section

namespace Unique
open Lean Compiler LCNF

/-- How a binder is named in messages: its name in the type, or its position if it has none. -/
def binderLabel (binder : Name) (index : Nat) : String :=
  if binder.isAnonymous || binder.hasMacroScopes then s!"argument {index + 1}" else toString binder

def paramTag (declName : Name) (label : String) : String := s!"uniq:{declName}/{label}"

def resultTag (declName : Name) : String := s!"uniq:{declName}/result"

/-- The tag of a marker, if this string is one. -/
def markerTag? (s : String) : Option String :=
  if s.startsWith "uniq:" then some (s.drop 5).toString else none

/-- The name of a claim (`claim% "name" x`), if this string is one's tag. -/
def claimTag? (s : String) : Option String :=
  if s.startsWith "claim:" then some (s.drop 6).toString else none

/-- `Type u` level of an LCNF type, for instantiating `dbgTraceIfShared.{u}`. -/
private def typeLevel (type : Expr) : CompilerM Level := do
  match (← InferType.Pure.getLevel? type |>.run {}) with
  | some u => return u.dec.getD .zero
  | none => return .zero

/-- The value `dbgTraceIfShared tag y`, with the string bound first. -/
private def mkMarkerValue (tag : String) (y : FVarId) (type : Expr) :
    CompilerM (LetDecl .pure × LetValue .pure) := do
  let str ← mkAuxLetDecl (.lit (.str tag))
  let u ← typeLevel type
  return (str, .const ``dbgTraceIfShared [u] #[.type type, .fvar str.fvarId, .fvar y])

/-- Wrap every `return` of the function itself (not of a local lambda) in the result marker. -/
private partial def markReturns (tag : String) (code : Code .pure) : CompilerM (Code .pure) := do
  match code with
  | .let decl k => return code.updateLet! decl (← markReturns tag k)
  | .fun decl k => return code.updateFun! decl (← markReturns tag k)
  | .jp decl k =>
    let decl ← decl.updateValue (← markReturns tag decl.value)
    return code.updateFun! decl (← markReturns tag k)
  | .cases c =>
    let alts ← c.alts.mapM fun alt => return alt.updateCode (← markReturns tag alt.getCode)
    return code.updateAlts! alts
  | .return fvarId =>
    let type ← getType fvarId
    let (str, value) ← mkMarkerValue tag fvarId type
    let r ← mkLetDecl (← mkFreshBinderName `_r) type value
    return .let str (.let r (.return r.fvarId))
  | .jmp .. | .unreach .. => return code

/--
Give parameter `p` a fresh identity and rebind the old one to the marker, so the body is untouched:
`fun p => body` becomes `fun p₀ => let p := dbgTraceIfShared tag p₀; body`.
-/
private def markParam (tag : String) (p : Param .pure) (body : Code .pure) :
    CompilerM (Param .pure × Code .pure) := do
  -- A unique parameter is owned: the function may consume it.
  let p₀ ← mkParam p.binderName p.type (borrow := false)
  let (str, value) ← mkMarkerValue tag p₀.fvarId p.type
  let decl : LetDecl .pure := { fvarId := p.fvarId, binderName := p.binderName, type := p.type, value }
  modifyLCtx fun lctx => (lctx.eraseParam p).addLetDecl decl
  return (p₀, .let str (.let decl body))

def instrumentDecl (decl : Decl .pure) : CompilerM (Decl .pure) := do
  let .code body := decl.value | return decl
  let some contract ← getContract? decl.name | return decl
  if contract.result && decl.params.isEmpty then
    logError m!"`{decl.name}` is a constant, which is created once and shared, so its result cannot be `@*`"
    return decl
  let mut body := body
  if contract.result then
    body ← markReturns (resultTag decl.name) body
  let mut params := decl.params
  -- Parameters are the value's binders, in the order of the type's binders.
  for i in [0:params.size] do
    if let some (binder, true) := contract.params[i]? then
      let tag := paramTag decl.name (binderLabel binder i)
      let (p₀, body') ← markParam tag params[i]! body
      params := params.set! i p₀
      body := body'
  return { decl with params, value := .code body }

def instrumentPass : Pass :=
  .mkPerDeclaration `uniqueInstrument .base instrumentDecl

end Unique
