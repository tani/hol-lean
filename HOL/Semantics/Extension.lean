import HOL.Semantics.Soundness
import HOL.Spec.Standard
/- Models extend along declarations; the standard theory has a model. -/
namespace HOL
open Term

/-- `M'` agrees with `M` on everything expressible in the theory `T`. -/
structure Agrees (T : Decls) (M M' : Interp) : Prop where
  ty : ∀ τ δ, T.wfTy τ → τ.den M'.ty δ = τ.den M.ty δ
  const : ∀ c σ δ, (c, σ) ∈ T.tmConsts → HEq (M'.const c σ δ) (M.const c σ δ)

/-- Evaluation only depends on the interpretation of the symbols of `T` and on
the type variables of the term. -/
theorem Term.eval_agrees {T : Decls} (hT : Decls.Wf T) {M M' : Interp} (hM : Model T M)
    (hM' : Model T M') (h : Agrees T M M') {t : Term} (ht : Decls.WT T t) {δ δ' : TyVal}
    (hδ : ∀ a ∈ t.tyvars, δ' a = δ a) (ρ : Val M.ty δ) (ρ' : Val M'.ty δ')
    (hρ : ∀ x τ, freeIn (x, τ) t = true → HEq (ρ' x τ) (ρ x τ)) :
    HEq (t.eval M' δ' ρ' t.typeOf) (t.eval M δ ρ t.typeOf) := sorry

/-- Validity of formulas of `T` is preserved and reflected: semantic conservativity. -/
theorem Agrees.valid_iff {T : Decls} (hT : Decls.Wf T) {M M' : Interp} (hM : Model T M)
    (hM' : Model T M') (h : Agrees T M M') {Γ : List Term} {φ : Term}
    (hφ : Decls.WT T φ ∧ φ.typeOf = .bool) (hΓ : ∀ h ∈ Γ, Decls.WT T h ∧ h.typeOf = .bool) :
    Valid M' Γ φ ↔ Valid M Γ φ := sorry

/-- Every declaration other than an axiom extends every model, without changing
the meaning of existing symbols. -/
theorem Model.extend {T : Decls} {d : Decl} (hT : Decls.Wf (d :: T)) (hd : ∀ φ, d ≠ .newAxiom φ)
    {M : Interp} (hM : Model T M) : ∃ M', Model (d :: T) M' ∧ Agrees T M M' := sorry

/-- The standard theories have a model.  No assumption, no axiom beyond Lean's. -/
theorem standard_has_model {T : Decls} (hT : Decls.Wf T) (hs : T.standard = true) :
    ∃ M, Model T M := sorry

/-- HOL Light is consistent: a propositional variable is not derivable. -/
theorem consistency {T : Decls} (hT : Decls.Wf T) (hs : T.standard = true) :
    ¬ Decls.Derives T [] (.var "p" .bool) := sorry

end HOL
