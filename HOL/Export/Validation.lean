import HOL.Export.Statement

/- Translation validation. This module has no MetaM actions. Its inputs include
   an actual Lean environment, the HOL theorem and the registration table.
   The kernel judgments below refer to the checked kernel environment, not to
   the elaborator's prediction about a pending declaration. -/
namespace HOL.Export.Statement
open Lean

/-- A theorem (not an axiom or a definition), with the indicated type up to
    Lean kernel conversion. The constants emitted by HOL have no level parameters. -/
def HasTheorem (env : Environment) (n : Name) (expected : Expr) : Prop :=
  ∃ info : TheoremVal, env.toKernelEnv.find? n = some (.thmInfo info) ∧
    info.levelParams = [] ∧ ∃ actual,
      Lean.Kernel.check env {} (.const n []) = .ok actual ∧
      Lean.Kernel.isDefEq env {} actual expected = .ok true

def hasTheorem (env : Environment) (n : Name) (expected : Expr) : Bool :=
  match env.toKernelEnv.find? n with
  | some (.thmInfo info) =>
    info.levelParams.isEmpty && match Lean.Kernel.check env {} (.const n []) with
      | .ok actual => Lean.Kernel.isDefEqGuarded env {} actual expected
      | .error _ => false
  | _ => false

theorem hasTheorem_iff (env : Environment) (n : Name) (expected : Expr) :
    hasTheorem env n expected = true ↔ HasTheorem env n expected := by
  unfold hasTheorem HasTheorem
  cases h : env.toKernelEnv.find? n with
  | none => simp
  | some ci =>
    cases ci <;> try solve | simp
    cases he : Lean.Kernel.check env {} (.const n []) with
    | error => simp
    | ok a =>
      simp only [Except.ok.injEq, exists_eq_left']
      unfold Lean.Kernel.isDefEqGuarded
      cases hd : Lean.Kernel.isDefEq env {} a expected <;> simp

/-- The public theorem and the equality certificate refer to the same target.
    No proof-generator behavior, implementation of simp or hash property occurs
    among the hypotheses of the validation theorem. -/
def Exported (env : Environment) (maps : Maps) (th : Thm) (n : Name) (target : Expr) : Prop :=
  ∃ raw, Represents maps th raw ∧ HasTheorem env (n ++ `raw) raw ∧
    HasTheorem env (n ++ `correspondence)
      (.app (.app (.app (.const ``Eq [1]) (.sort 0)) raw) target) ∧
    HasTheorem env n target

def validate (env : Environment) (maps : Maps) (th : Thm) (n : Name) : Option Expr := do
  let raw ← compile maps th
  let .thmInfo info ← env.toKernelEnv.find? n | none
  guard (hasTheorem env (n ++ `raw) raw)
  guard (hasTheorem env (n ++ `correspondence) (mkApp3 (.const ``Eq [1]) (.sort 0) raw info.type))
  guard (hasTheorem env n info.type)
  return info.type

theorem validate_correct {env : Environment} {maps : Maps} {th : Thm} {n : Name} {s : Expr}
    (h : validate env maps th n = some s) : Exported env maps th n s := by
  unfold validate at h
  cases hc : compile maps th with
  | none => simp [hc] at h
  | some raw =>
    cases hn : env.toKernelEnv.find? n with
    | none => simp [hc, hn] at h
    | some ci =>
      cases ci <;> try solve | simp [hc, hn] at h
      rename_i info
      simp only [hc, hn, Option.bind_eq_bind, Option.bind_some, guard, pure,
        failure] at h
      split at h <;> try contradiction
      simp only [Option.bind_some] at h
      split at h <;> try contradiction
      simp only [Option.bind_some] at h
      split at h <;> try contradiction
      simp only [Option.bind_some] at h
      cases h
      exact ⟨raw, compile_correct hc, (hasTheorem_iff ..).mp (by assumption),
        (hasTheorem_iff ..).mp (by assumption), (hasTheorem_iff ..).mp (by assumption)⟩

/-- The result of a successful export. Both the source theorem and the requested
    public name are indices, so a receipt for another theorem cannot be reused. -/
structure Receipt (th : Thm) (n : Name) where
  env : Environment
  target : Expr
  accepted : validate env (mapExt.getState env) th n = some target

/-- The vocabulary is read from the very environment whose declarations were
    checked. A caller cannot supply a different table to obtain a receipt. -/
def Receipt.maps {th : Thm} {n : Name} (r : Receipt th n) : Maps :=
  mapExt.getState r.env

def validated (env : Environment) (th : Thm) (n : Name) :
    Option (Receipt th n) :=
  match h : validate env (mapExt.getState env) th n with
  | some s => some ⟨env, s, h⟩
  | none => none

theorem Receipt.correct {th : Thm} {n : Name} (r : Receipt th n) :
    Exported r.env r.maps th n r.target := validate_correct r.accepted

end HOL.Export.Statement
