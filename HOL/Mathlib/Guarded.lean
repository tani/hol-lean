import HOL.Library.Export.Common

namespace HOL.Mathlib
open Lean Meta

/-- A public conversion valid only under explicit side conditions. -/
initialize guardedExt : SimpExtension ← registerSimpAttr `hol_guarded "conditional HOL statements"

private theorem andCongr {p q r : Prop} (h : p → q = r) : (p ∧ q) = (p ∧ r) :=
  propext (and_congr_right fun hp => Iff.of_eq (h hp))

private partial def premises (p h : Expr) : MetaM (Array (Expr × Expr)) := do
  let mut facts := #[(p, h)]
  if p.isAppOfArity ``And 2 then
    facts := facts ++ (← premises p.appFn!.appArg! (← mkAppM ``And.left #[h]))
    facts := facts ++ (← premises p.appArg! (← mkAppM ``And.right #[h]))
  return facts

private def guard? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``And 2 then some (e.appFn!.appArg!, e.appArg!)
  else if e.isArrow then some (e.bindingDomain!, e.bindingBody!) else none

-- Do not install the premises as simp rules: e.g. x = y must not rename x
-- throughout the statement. Only the registered conditional conversions may fire.
private partial def guarded (ctx : Simp.Context) (facts : Array (Expr × Expr)) (e : Expr) :
    MetaM Simp.Result := do
  -- Retain outer hypotheses across a block of binders. For instance the
  -- commutativity law in FINITE_RECURSION precedes the set and its finiteness.
  if let .forallE n t b bi := e then
    if b.hasLooseBVar 0 then
      return ← withLocalDecl n bi t fun x => do
        let r ← guarded ctx facts (b.instantiate1 x)
        let some pf := r.proof? | return { expr := e }
        let proof ← mkForallCongr (← mkLambdaFVars #[x] pf)
        return { expr := ← mkForallFVars #[x] r.expr, proof? := some proof }
  let methods := { Simp.mkDefaultMethodsCore #[] with discharge? := fun goal => do
    for (p, h) in facts do
      if ← withReducible (isDefEq p goal) then return some h
    return none }
  let r ← if facts.isEmpty then pure ({ expr := e } : Simp.Result)
    else Prod.fst <$> Simp.main e ctx (methods := methods)
  let some (p, q) := guard? r.expr | return r
  unless ← isProp p do return r
  withLocalDeclD `premise p fun h => do
    let s ← guarded ctx (facts ++ (← premises p h)) q
    let some pf := s.proof? | return r
    let f ← mkLambdaFVars #[h] pf
    if r.expr.isArrow then
      return ← r.mkEqTrans { expr := ← mkForallFVars #[h] s.expr, proof? := some (← mkForallCongr f) }
    if s.expr.containsFVar h.fvarId! then return r
    let proof ← mkAppM ``andCongr #[f]
    let out := mkApp r.expr.appFn! s.expr
    r.mkEqTrans { expr := out, proof? := some proof }

private def guardProc (e : Expr) : SimpM Simp.Step := do
  let some (_, q) := guard? e | return .continue
  let thms ← guardedExt.getTheorems
  if thms.lemmaNames.isEmpty || !(← isProp e) then return .continue
  unless (q.find? fun t => match t.getAppFn.constName? with
    | some n => thms.post.root.contains (.const n t.getAppNumArgs)
    | none => false).isSome do return .continue
  let ctx ← Simp.mkContext (config := { failIfUnchanged := false })
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let r ← guarded ctx #[] e
  return if r.proof?.isSome then .visit r else .continue

simproc_decl guardedArrow (∀ _, _) := guardProc
simproc_decl guardedAnd (_ ∧ _) := guardProc
attribute [hol_native_proc] guardedArrow guardedAnd

end HOL.Mathlib
