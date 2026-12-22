import HOL.Semantics.Model
import HOL.Meta.Typing
/- Basic properties of evaluation: equality, free variables, α, substitution. -/
namespace HOL
open Term

variable {M : Interp} {δ : TyVal}

theorem Val.update_same (ρ : Val M.ty δ) (x τ v) : ρ.update x τ v x τ = v := sorry
theorem Val.update_other (ρ : Val M.ty δ) {x τ y τ'} (v) (h : (y, τ') ≠ (x, τ)) :
    ρ.update x τ v y τ' = ρ y τ' := sorry

theorem Term.eval_congr {t : Term} {ρ ρ' : Val M.ty δ}
    (h : ∀ x τ, freeIn (x, τ) t = true → ρ x τ = ρ' x τ) (τ : Ty) :
    t.eval M δ ρ τ = t.eval M δ ρ' τ := sorry

theorem Term.holds_mkEq (heq : ∀ (a : Ty) (δ : TyVal),
      M.const "=" (.fn a (.fn a .bool)) δ = fun x y => x = y)
    {s t : Term} (h : t.typeOf = s.typeOf) (ρ : Val M.ty δ) :
    (mkEq s t).Holds M δ ρ ↔ s.eval M δ ρ s.typeOf = t.eval M δ ρ s.typeOf := sorry

theorem Term.Alpha.eval_eq {s t : Term} (h : Alpha s t) (ρ : Val M.ty δ) (τ : Ty) :
    s.eval M δ ρ τ = t.eval M δ ρ τ := sorry

/-- The valuation corresponding to a substitution. -/
noncomputable def Val.subst (ρ : Val M.ty δ) (θ : TmSubst) : Val M.ty δ :=
  fun x τ => (Term.lookup θ x τ).eval M δ ρ τ

theorem Term.eval_vsubst {θ : TmSubst} (hθ : ∀ p ∈ θ, p.1.typeOf = p.2.2) (t : Term)
    (ρ : Val M.ty δ) (τ : Ty) :
    (vsubst θ t).eval M δ ρ τ = t.eval M δ (ρ.subst θ) τ := sorry

end HOL
