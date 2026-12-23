import HOL.Export.Ext
/-
Goals about types of reals with a `HOL.RealPort` (see `HOL/Port/Real.lean`) are rewritten to goals about the reals of
HOL.  Bound variables of the type `R`, or of types made of it such as `R → Prop`, are replaced by variables for the
reals of HOL; operations are rewritten with the theorems tagged `hol_port`; and `x : R` is left in terms `toHol x` only,
which are variables for `hol_light`.

The tactic does not depend on the port, so that its theorems are given by their names here.
-/
namespace HOL.Frontend.Port
open Lean Meta

/-- Is `HOL/Port/Real.lean` imported? -/
def available (env : Environment) : Bool := env.contains `HOL.Transfer

/-- The type that corresponds to `A` and the instance of `HOL.Transfer`, if `A` has other reals than those of HOL. -/
def transfer? (A : Expr) : MetaM (Option (Expr × Expr)) := do
  if A.hasLooseBVars || A.isProp then return none
  unless (← withReducible (whnf (← inferType A))) == .sort 1 do return none
  let B ← mkFreshExprMVar (some (.sort 1))
  let some inst ← synthInstance? (mkApp2 (.const `HOL.Transfer []) A B) | return none
  let B ← instantiateMVars B
  if B == A || B.hasExprMVar then return none
  return some (B, ← instantiateMVars inst)

/-- Those parts of the proof `inst` of `HOL.Transfer A B` that convert numbers are written with `toHol`, and those
that do nothing are left out. -/
def convert (to : Bool) (A B inst x : Expr) : Expr :=
  if inst.isAppOf `HOL.Transfer.same then x
  else if inst.isAppOfArity `HOL.Transfer.real 2 then
    mkApp3 (.const (if to then `HOL.RealPort.toHol else `HOL.RealPort.ofHol) []) A inst.appArg! x
  else mkApp4 (.const (if to then `HOL.Transfer.to else `HOL.Transfer.of) []) A B inst x

/-- `x` and the types and the instance, for a term `toHol x` or `HOL.Transfer.to x` -/
def isTo? (e : Expr) : Option (Expr × Expr × Expr × Expr) :=
  match e.getAppFn.constName?, e.getAppArgs with
  | some `HOL.RealPort.toHol, #[A, p, x] =>
    some (A, .const `HOL.Types.real [], mkApp2 (.const `HOL.Transfer.real []) A p, x)
  | some `HOL.Transfer.to, #[A, B, t, x] => some (A, B, t, x)
  | _, _ => none

def isOf (e : Expr) : Bool := e.isAppOfArity `HOL.RealPort.ofHol 3 || e.isAppOfArity `HOL.Transfer.of 4

/-- The function is a variable, or one that is the counterpart of a variable of HOL, applied to arguments. -/
partial def isVariable (f : Expr) : Bool :=
  f.isFVar || isOf f || (f.isApp && isVariable f.appFn!)

/-- `r` for `e`, with a proof of an equation that has these sides up to reduction -/
def by_ (e r proof : Expr) : MetaM Simp.Step := do
  return .visit { expr := r, proof? := some (← mkExpectedTypeHint proof (← mkEq e r)) }

/-- `t.to (f a) = s.to f (r.to a)`: the right side, and a proof -/
def application (f a : Expr) : MetaM (Option (Expr × Expr)) := do
  let .forallE _ A C _ ← whnfR (← inferType f) | return none
  if C.hasLooseBVars then return none
  let some (BD, inst) ← transfer? (.forallE `x A C .default) | return none
  unless inst.isAppOfArity `HOL.Transfer.arrow 6 do return none
  let #[A, B, C, D, s, t] := inst.getAppArgs | return none
  let r := .app (convert true (.forallE `x A C .default) BD inst f) (convert true A B s a)
  return some (r, mkAppN (.const `HOL.Transfer.app_eq []) #[A, B, C, D, s, t, f, a])

/-- One step from other reals to those of HOL -/
def toHolPre : Simp.Simproc := fun e => do
  match e with
  | .forallE x A b _ =>
    if !(← isProp e) || (← isProp A) then return .continue
    let some (B, t) ← transfer? A | return .continue
    let e' := .forallE x B ((b.liftLooseBVars 1 1).instantiate1 (convert false A B t (.bvar 0))) .default
    by_ e e' (mkApp4 (.const `HOL.Transfer.forall_eq []) A B t (.lam x A b .default))
  | .app .. =>
    if let some (A, B, t, x) := isTo? e then
      let x := x.consumeMData
      if isOf x then return ← by_ e x.appArg! (mkApp4 (.const `HOL.Transfer.to_of []) A B t x.appArg!)
      if let .lam n _ b _ := x then
        let #[A, B, C, D, s, t] := t.getAppArgs | return .continue
        let body := (b.liftLooseBVars 1 1).instantiate1 (convert false A B s (.bvar 0))
        let e' := Expr.lam n B (convert true C D t body) .default
        return .visit { expr := e' }
      if let .app f a := x then
        if x.isAppOfArity ``Prod.mk 4 then
          let #[A, B, C, D, s, t] := t.getAppArgs | return .continue
          let e' := mkApp4 (.const ``Prod.mk [0, 0]) B D (convert true A B s x.appFn!.appArg!) (convert true C D t a)
          return .visit { expr := e' }
        if let #[_, c, a, b] := (if x.isAppOf ``Export.Cond then x.getAppArgs else #[]) then
          return ← by_ e (mkApp4 (.const ``Export.Cond [1]) B c (convert true A B t a) (convert true A B t b))
            (mkAppN (.const `HOL.Transfer.cond_eq []) #[A, B, t, c, a, b])
        if isVariable f then
          if let some (r, h) ← application f a then return ← by_ e r h
      return .continue
    if let some (A, a, b) := e.eq? then
      let some (B, t) ← transfer? A | return .continue
      return ← by_ e (mkApp3 (.const ``Eq [1]) B (convert true A B t a) (convert true A B t b))
        (mkAppN (.const `HOL.Transfer.eq_eq []) #[A, B, t, a, b])
    if let some (A, a, b) := e.ne? then
      if (← transfer? A).isNone then return .continue
      return .visit { expr := mkNot (mkApp3 (.const ``Eq [1]) A a b) }
    if let (``Exists, #[A, P]) := e.getAppFnArgs then
      let some (B, t) ← transfer? A | return .continue
      let n := if let .lam n .. := P then n else `x
      let e' := mkApp2 (.const ``Exists [1]) B (.lam n B ((P.liftLooseBVars 0 1).beta #[convert false A B t (.bvar 0)]) .default)
      return ← by_ e e' (mkApp4 (.const `HOL.Transfer.exists_eq []) A B t P)
    -- a predicate or another function whose values are no reals
    let .app f a := e | return .continue
    if isVariable f && !isOf e then
      unless (← transfer? (← inferType e)).isSome do
        if let some (r, h) ← application f a then return ← by_ e r h
    return .continue
  | _ => return .continue

/-- The variable `x` for `toHol x`: `hol_light` uses its name. -/
def variable? (e : Expr) : Expr :=
  match isTo? e with
  | some (_, _, _, x) => if x.isFVar then x else e
  | none => e

end HOL.Frontend.Port
