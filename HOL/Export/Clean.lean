import HOL.Export.Builtin
/-
Native form of translated statements: `∀ x, p x` for `All fun x => p x`, `↔` for
equality of propositions, literals for numerals, and no β-redexes.
-/
namespace HOL.Export
open Lean Meta

/-- The value of a binary numeral. -/
partial def numeralValue? (e : Expr) : Option Nat :=
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``BIT0, #[n] => (2 * ·) <$> numeralValue? n
  | some ``BIT1, #[n] => (2 * · + 1) <$> numeralValue? n
  | some ``NUMERAL, #[n] => numeralValue? n
  | some ``OfNat.ofNat, #[_, .lit (.natVal n), _] => some n
  | _, _ => none

/-- One step of `unfoldNative` at the root of `e`. -/
def unfoldRoot (env : Environment) (unfolds : NameSet) (e : Expr) : Expr := Id.run do
  let f := e.getAppFn
  if f.isLambda then return e.headBeta
  let .const c us := f | return e
  let args := e.getAppArgs
  if c == ``NUMERAL || c == ``BIT0 || c == ``BIT1 then
    if let some n := numeralValue? e then return mkNatLit n
  if args.size = 2 then
    -- keep the names of bound variables
    if c == ``All then
      return match args[1]! with
        | .lam x t b _ => .forallE x t b .default
        | P => .forallE `x args[0]! (.app (P.liftLooseBVars 0 1) (.bvar 0)) .default
    if c == ``Exists && !args[1]!.isLambda then
      return mkApp2 f args[0]!
        (.lam `x args[0]! (.app (args[1]!.liftLooseBVars 0 1) (.bvar 0)) .default)
    if c == ``ExUnique then
      if let .lam x t b _ := args[1]! then
        let uniq := .forallE (x.appendAfter "'") (t.liftLooseBVars 0 1) (.forallE `h ((args[1]!.liftLooseBVars 0 2).app (.bvar 0))
          (mkApp3 (.const ``Eq [1]) (t.liftLooseBVars 0 3) (.bvar 1) (.bvar 2)) .default) .default
        return mkApp2 (.const ``Exists [1]) t (.lam x t (mkApp2 (.const ``And []) b uniq) .default)
  if unfolds.contains c then
    if let some info := env.find? c then
      if let some v := info.value? then
        return v.instantiateLevelParams info.levelParams us |>.beta args
  return e

/-- Apply `unfoldRoot` everywhere once, innermost first. -/
partial def unfoldPass (step : Expr → Expr) (e : Expr) : StateM (_root_.Std.HashMap Expr Expr) Expr := do
  if let some r := (← get)[e]? then return r
  let r ← match e with
    | .app .. => do
      let f := e.getAppFn
      let f' ← if f.isConst then pure f else unfoldPass step f
      pure <| step (mkAppN f' (← e.getAppArgs.mapM (unfoldPass step)))
    | .const .. => pure <| step e
    | .lam n t b bi => pure <| .lam n (← unfoldPass step t) (← unfoldPass step b) bi
    | .forallE n t b bi => pure <| .forallE n (← unfoldPass step t) (← unfoldPass step b) bi
    | .letE n t v b nd => pure <| .letE n (← unfoldPass step t) (← unfoldPass step v) (← unfoldPass step b) nd
    | .mdata _ e => unfoldPass step e
    | .proj s i e => pure <| .proj s i (← unfoldPass step e)
    | e => pure e
  modify (·.insert e r)
  return r

/-- Unfold the connectives and the other definitions tagged `hol_unfold`, and
β-reduce.  The result is definitionally equal to `e`. -/
partial def unfoldNative (e : Expr) : CoreM Expr := do
  let step := unfoldRoot (← getEnv) (← getMaps).unfolds
  let rec loop (e : Expr) : Expr :=
    let e' : Expr := Id.run <| (unfoldPass step e).run' {}
    if e' == e then e else loop e'
  return loop e

/-- The native form `s'` of a closed statement `s`, and a proof of `s = s'`. -/
def clean (s : Expr) : MetaM (Expr × Expr) := do
  let s₁ ← unfoldNative s
  let some cleanExt ← getSimpExtension? `hol_clean | throwError "hol_clean: no such simp set"
  let thms ← ({} : SimpTheorems).addConst ``eq_iff
  let ctx ← Simp.mkContext (config := { failIfUnchanged := false })
    (simpTheorems := #[thms, ← cleanExt.getTheorems])
    (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← simp s₁ ctx
  let pf ← match r.proof? with
    | some p => pure p
    | none => mkEqRefl r.expr
  -- `s` and `s₁` are definitionally equal
  return (r.expr, ← mkExpectedTypeHint pf (← mkEq s r.expr))

end HOL.Export
