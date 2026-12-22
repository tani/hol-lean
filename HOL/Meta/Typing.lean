import HOL.Spec.Theory
/- Typing metatheory: the syntactic operations and the rules preserve well-typedness. -/
namespace HOL
open Term

theorem Ty.subst_nil (τ : Ty) : τ.subst [] = τ := sorry


/-- Type substitutions compose. -/
theorem Ty.subst_comp (i j : TySubst) : ∃ k : TySubst, ∀ τ : Ty,
    (τ.subst j).subst i = τ.subst k := sorry

theorem Term.Alpha.refl (t : Term) : Alpha t t := sorry
theorem Term.Alpha.typeOf_eq {s t} (h : Alpha s t) : s.typeOf = t.typeOf := sorry

/-- `variant` returns a name that is not free. -/
theorem Term.variant_not_free (avoid : Term) (x : String) (ty : Ty) :
    freeIn (variant avoid x ty, ty) avoid = false := sorry

theorem Term.mem_frees {v : String × Ty} {t : Term} : v ∈ t.frees ↔ freeIn v t = true := sorry

theorem Term.typeOf_vsubst {θ : TmSubst} (hθ : ∀ p ∈ θ, p.1.typeOf = p.2.2) (t : Term) :
    (vsubst θ t).typeOf = t.typeOf := sorry

theorem Term.size_renameFree (v z t) : (renameFree v z t).size = t.size := sorry

namespace Decls

theorem wfTy_subst {T : Decls} {i : TySubst} (hi : OkTySubst T i) {τ : Ty} (h : T.wfTy τ) :
    T.wfTy (τ.subst i) := sorry
theorem WT.wfTy {T : Decls} {t : Term} (h : WT T t) : T.wfTy t.typeOf := sorry
theorem WT.vsubst {T : Decls} {θ : TmSubst} (hθ : OkSubst T θ) {t : Term} (h : WT T t) :
    WT T (Term.vsubst θ t) := sorry
theorem WT.alpha {T : Decls} {s t : Term} (hs : WT T s) (h : Alpha s t) : WT T t := sorry
theorem WT.inst {T : Decls} {i : TySubst} (hi : OkTySubst T i) {t t' : Term} (h : WT T t)
    (e : Term.inst i t = .ok t') : WT T t' ∧ t'.typeOf = t.typeOf.subst i := sorry
theorem WT.mkEq {T : Decls} {s t : Term} (hs : WT T s) (ht : WT T t)
    (h : t.typeOf = s.typeOf) : WT T (Term.mkEq s t) := sorry
theorem WT.of_mkEq {T : Decls} {s t : Term} (h : WT T (Term.mkEq s t)) :
    WT T s ∧ WT T t ∧ t.typeOf = s.typeOf := sorry

/-- Monotonicity in the theory. -/
theorem wfTy.mono {T T' : Decls} (h : T <:+ T') {τ : Ty} (hτ : T.wfTy τ) : T'.wfTy τ := sorry
theorem WT.mono {T T' : Decls} (h : T <:+ T') {t : Term} (ht : WT T t) : WT T' t := sorry
theorem Derives.mono {T T' : Decls} (h : T <:+ T') {Γ : List Term} {φ : Term}
    (d : Derives T Γ φ) : Derives T' Γ φ := sorry

/-- Generic types of constants are well formed and unique. -/
theorem Wf.tmConst_wfTy {T : Decls} (h : Wf T) {c σ} (hc : (c, σ) ∈ T.tmConsts) : T.wfTy σ := sorry
theorem Wf.tmConst_unique {T : Decls} (h : Wf T) {c σ σ'} (hc : (c, σ) ∈ T.tmConsts)
    (hc' : (c, σ') ∈ T.tmConsts) : σ = σ' := sorry
theorem Wf.axioms_wt {T : Decls} (h : Wf T) {φ} (hφ : φ ∈ T.axioms) :
    WT T φ ∧ φ.typeOf = .bool := sorry

/-- Everything derivable is a sequent of well-typed formulas. -/
theorem Derives.wt {T : Decls} (hT : Wf T) {Γ : List Term} {φ : Term} (d : Derives T Γ φ) :
    (WT T φ ∧ φ.typeOf = .bool) ∧ ∀ h ∈ Γ, WT T h ∧ h.typeOf = .bool := sorry

end Decls
end HOL
