import HOL.Semantics.Inst
/- Soundness: whatever HOL Light derives is true in Lean. -/
namespace HOL

/-- **Soundness.**  `Γ ⊢ φ` in HOL Light implies `⟦Γ⟧ ⊢ ⟦φ⟧` in Lean, in every model. -/
theorem soundness {T : Decls} (hT : Decls.Wf T) {M : Interp} (hM : Model T M)
    {Γ : List Term} {φ : Term} (d : Decls.Derives T Γ φ) : Valid M Γ φ := sorry

end HOL
