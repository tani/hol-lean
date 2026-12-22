import HOL.Semantics.Inst
/- Soundness: whatever HOL Light derives is true in Lean. -/
namespace HOL
open Term

/-- **Soundness.**  `Γ ⊢ φ` in HOL Light implies `⟦Γ⟧ ⊢ ⟦φ⟧` in Lean, in every model. -/
theorem soundness {T : Decls} (hT : Decls.Wf T) {M : Interp} (hM : Model T M)
    {Γ : List Term} {φ : Term} (d : Decls.Derives T Γ φ) : Valid M Γ φ := by
  induction d with
  | refl _ =>
    intro δ ρ _
    exact (holds_mkEq hM.eq rfl ρ).2 rfl
  | trans d₁ d₂ ha ih₁ ih₂ =>
    rename_i s t t' u
    intro δ ρ hh
    have ty₁ := (d₁.wt hT).1.1.of_mkEq.2.2
    have ty₂ := (d₂.wt hT).1.1.of_mkEq.2.2
    have tyα : t'.typeOf = s.typeOf := ha.typeOf_eq.symm.trans ty₁
    have e₁ := (holds_mkEq hM.eq ty₁ ρ).1 (ih₁ δ ρ fun h m => hh h (List.mem_append_left _ m))
    have e₂ := (holds_mkEq hM.eq ty₂ ρ).1 (ih₂ δ ρ fun h m => hh h (List.mem_append_right _ m))
    rw [tyα] at e₂
    exact (holds_mkEq hM.eq (ty₂.trans tyα) ρ).2 (e₁.trans ((ha.eval_eq ρ _).trans e₂))
  | mkComb d₁ d₂ hf hx ih₁ ih₂ =>
    rename_i f g x y a b
    intro δ ρ hh
    have ty₁ := (d₁.wt hT).1.1.of_mkEq.2.2
    have ty₂ := (d₂.wt hT).1.1.of_mkEq.2.2
    have e₁ := (holds_mkEq hM.eq ty₁ ρ).1 (ih₁ δ ρ fun h m => hh h (List.mem_append_left _ m))
    have e₂ := (holds_mkEq hM.eq ty₂ ρ).1 (ih₂ δ ρ fun h m => hh h (List.mem_append_right _ m))
    have hg : g.typeOf = .fn a b := ty₁.trans hf
    refine (holds_mkEq hM.eq (by simp only [typeOf, hf, hg]) ρ).2 ?_
    subst hx
    rw [hf] at e₁
    have tb : (Term.comb f x).typeOf = b := by simp only [typeOf, hf]
    rw [tb, InstLemmas.eval_comb M f x ρ rfl, InstLemmas.eval_comb M g y ρ ty₂, e₁, e₂]
  | abs x ty _ d₁ hfree ih =>
    rename_i s t
    intro δ ρ hh
    have ty₁ := (d₁.wt hT).1.1.of_mkEq.2.2
    refine (holds_mkEq hM.eq (by simp only [typeOf, ty₁]) ρ).2 ?_
    simp only [typeOf, Term.eval, ite_true]
    funext v
    refine (holds_mkEq hM.eq ty₁ _).1 (ih δ (ρ.update x ty v) fun h m => ?_)
    -- the hypotheses do not depend on the abstracted variable
    refine (eval_congr (fun y τ hy => ?_) .bool).mp (hh h m)
    refine (Val.update_other ρ v fun e => ?_).symm
    rw [e, hfree h m] at hy
    exact Bool.noConfusion hy
  | beta _ _ =>
    rename_i x ty t _ _
    intro δ ρ _
    refine (holds_mkEq (s := .comb (.abs x ty t) (.var x ty)) (t := t) hM.eq rfl ρ).2 ?_
    simp only [typeOf, Term.eval, ite_true]
    refine (congrFun (ite_eq_left rfl) _).trans (eval_congr (fun y τ _ => ?_) _)
    by_cases e : (y, τ) = (x, ty)
    · cases e; exact Val.update_same ..
    · exact Val.update_other _ _ e
  | assume _ _ =>
    intro δ ρ hh
    exact hh _ List.mem_cons_self
  | eqMp d₁ d₂ ha ih₁ ih₂ =>
    rename_i φ φ' ψ
    intro δ ρ hh
    have ty₁ := (d₁.wt hT).1.1.of_mkEq.2.2
    have e₁ := (holds_mkEq hM.eq ty₁ ρ).1 (ih₁ δ ρ fun h m => hh h (List.mem_append_left _ m))
    have h₂ := ih₂ δ ρ fun h m => hh h (List.mem_append_right _ m)
    rw [ha.typeOf_eq, (d₂.wt hT).1.2] at e₁
    exact e₁.mp ((ha.eval_eq ρ .bool).mpr h₂)
  | deductAntisym d₁ d₂ ih₁ ih₂ =>
    intro δ ρ hh
    have b₁ := (d₁.wt hT).1.2
    have b₂ := (d₂.wt hT).1.2
    refine (holds_mkEq hM.eq (b₂.trans b₁.symm) ρ).2 ?_
    rw [b₁]
    refine propext ⟨fun h => ih₂ δ ρ ?_, fun h => ih₁ δ ρ ?_⟩
    · intro g m
      rcases List.mem_cons.1 m with rfl | m
      · exact h
      · exact hh g (List.mem_append_right _ m)
    · intro g m
      rcases List.mem_cons.1 m with rfl | m
      · exact h
      · exact hh g (List.mem_append_left _ m)
  | inst θ hθ d₁ ih =>
    intro δ ρ hh
    obtain ⟨wφ, wΓ⟩ := d₁.wt hT
    have tyθ := fun p hp => (hθ p hp).2
    refine (eval_vsubst tyθ wφ.1 ρ wφ.2).mpr (ih δ (ρ.subst θ) fun h m => ?_)
    exact (eval_vsubst tyθ (wΓ h m).1 ρ (wΓ h m).2).mp (hh _ (List.mem_map.2 ⟨h, m, rfl⟩))
  | instType i _ d₁ eΓ eφ ih =>
    exact ih.instType hM (d₁.wt hT).1 (d₁.wt hT).2 eΓ eφ
  | ax hφ => exact hM.axioms _ hφ
  | weaken _ hsub _ ih =>
    intro δ ρ hh
    refine ih δ ρ fun h m => ?_
    obtain ⟨h', m', ha⟩ := hsub h m
    exact (ha.eval_eq ρ .bool).mpr (hh h' m')

end HOL
