import HOL.Semantics.Eval
/- Type instantiation is semantically a change of type valuation. -/
namespace HOL
open Term

/-- The type valuation corresponding to a type substitution. -/
noncomputable def TyVal.subst (I : TyInterp) (δ : TyVal) (i : TySubst) : TyVal :=
  fun a => (Ty.lookup i a).den I δ

theorem Ty.den_subst (I : TyInterp) (δ : TyVal) (i : TySubst) (τ : Ty) :
    (τ.subst i).den I δ = τ.den I (δ.subst I i) := sorry

theorem Term.eval_inst {T : Decls} {M : Interp} (hM : Model T M) {t t' : Term}
    (ht : Decls.WT T t) {i : TySubst} (e : inst i t = .ok t') {δ : TyVal}
    (ρ : Val M.ty δ) (ρ' : Val M.ty (δ.subst M.ty i))
    (hρ : ∀ x τ, freeIn (x, τ) t = true → HEq (ρ x (τ.subst i)) (ρ' x τ)) :
    HEq (t'.eval M δ ρ (t.typeOf.subst i)) (t.eval M (δ.subst M.ty i) ρ' t.typeOf) := sorry

theorem Valid.instType {T : Decls} {M : Interp} (hM : Model T M) {i : TySubst}
    {Γ Γ' : List Term} {φ φ' : Term}
    (hφ : Decls.WT T φ ∧ φ.typeOf = .bool) (hΓ : ∀ h ∈ Γ, Decls.WT T h ∧ h.typeOf = .bool)
    (eΓ : instList i Γ = some Γ') (eφ : inst i φ = .ok φ') (h : Valid M Γ φ) :
    Valid M Γ' φ' := sorry

end HOL
