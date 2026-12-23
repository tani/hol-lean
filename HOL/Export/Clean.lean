import HOL.Export.Builtin
/-
Native form of translated statements: `∀ x, p x` for `All fun x => p x`, `↔` for
equality of propositions, literals for numerals, and no β-redexes.
-/
namespace HOL.Export
open Lean Meta

/-- The value of a binary numeral. -/
def numeralValue? : Expr → Option Nat
  | .app (.const c _) n =>
    if c == ``BIT0 then (2 * ·) <$> numeralValue? n
    else if c == ``BIT1 then (2 * · + 1) <$> numeralValue? n
    else if c == ``NUMERAL then numeralValue? n
    else none
  | .app (.app (.app (.const c _) _) (.lit (.natVal n))) _ =>
    if c == ``OfNat.ofNat then some n else none
  | _ => none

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
def unfoldPass (step : Expr → Expr) (e : Expr) : StateM (_root_.Std.HashMap Expr Expr) Expr :=
  visit false e
where
  -- Do not rewrite the head of an application at an intermediate arity.
  visit (spine : Bool) (e : Expr) : StateM (_root_.Std.HashMap Expr Expr) Expr := do
    if !spine then
      if let some r := (← get)[e]? then return r
    let r ← match e with
      | .app f x => do
        let a := Expr.app (← visit true f) (← visit false x)
        pure (if spine then a else step a)
      | .const .. => pure (if spine then e else step e)
      | .lam n t b bi => pure <| .lam n (← visit false t) (← visit false b) bi
      | .forallE n t b bi => pure <| .forallE n (← visit false t) (← visit false b) bi
      | .letE n t v b nd => pure <| .letE n (← visit false t) (← visit false v) (← visit false b) nd
      | .mdata _ a => visit false a
      | .proj s i a => pure <| .proj s i (← visit false a)
      | e => pure e
    if !spine then modify (·.insert e r)
    return r

/-- One traversal for primitive connectives and one per registered definition.
    Presentation need not reach a fixed point. Its equality is checked by Lean. -/
def present (step : Expr → Expr) (symbols : List Name) (e : Expr) : Expr :=
  let pass (a : Expr) : Expr := (unfoldPass step a).run' {}
  go pass symbols (pass e)
where
  go (pass : Expr → Expr) : List Name → Expr → Expr
    | [], a => a
    | _ :: ns, a =>
      let b := pass a
      if b == a then a else go pass ns b

def unfoldNative (e : Expr) : CoreM Expr := do
  let unfolds := (← getMaps).unfolds
  return present (unfoldRoot (← getEnv) unfolds) unfolds.toList e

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
