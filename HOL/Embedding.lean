import HOL.Semantics.Extension

/- A typed intermediate language for the HOL Lean specification.
   No dependencies on Mathlib, syntax elaborators or proof replay. -/
namespace HOL.Embedding
open Decls

inductive Code (T : Decls) : Ty → Type where
  | var (x : String) (a : Ty) (ok : T.wfTy a) : Code T a
  | con (c : String) (a : Ty) (ok : T.wfTy a)
      (instanceOf : ∃ σ i, (c, σ) ∈ T.tmConsts ∧ σ.subst i = a) : Code T a
  | app {a b : Ty} : Code T (.fn a b) → Code T a → Code T b
  | lam (x : String) (a : Ty) {b : Ty} (ok : T.wfTy a) : Code T b → Code T (.fn a b)

namespace Code
variable {T : Decls} {a b : Ty}

def erase : {τ : Ty} → Code T τ → Term
  | _, .var x σ _ => .var x σ
  | _, .con c σ _ _ => .const c σ
  | _, .app f s => .comb f.erase s.erase
  | _, .lam x σ _ s => .abs x σ s.erase

/-- Interpretation by native Lean application and abstraction. -/
noncomputable def denote (M : Interp) (δ : TyVal) :
    {τ : Ty} → Code T τ → Val M.ty δ → (τ.den M.ty δ).carrier
  | _, .var x σ _, ρ => ρ x σ
  | _, .con c σ _ _, _ => M.const c σ δ
  | _, .app f s, ρ => f.denote M δ ρ (s.denote M δ ρ)
  | _, .lam x σ _ s, ρ => fun v => s.denote M δ (ρ.update x σ v)

theorem typed (p : Code T a) : T.WT p.erase ∧ p.erase.typeOf = a := by
  induction p with
  | var x τ ok => exact ⟨.var x ok, rfl⟩
  | con c τ ok inst =>
      obtain ⟨σ, i, h, rfl⟩ := inst
      exact ⟨.const i h ok, rfl⟩
  | app f s ih₁ ih₂ =>
      exact ⟨.comb ih₁.1 ih₂.1 ih₁.2 ih₂.2, typeOf_comb ih₁.2⟩
  | lam x σ ok s ih =>
      exact ⟨.abs x ok ih.1, congrArg (Ty.fn σ) ih.2⟩

def reindex (p : Code T a) (e : a = b) : Code T b := e ▸ p

theorem erase_reindex (p : Code T a) (e : a = b) : (p.reindex e).erase = p.erase := by
  cases e
  rfl

private theorem instanceOf {c : String} {τ : Ty} (ht : T.WT (.const c τ)) :
    ∃ σ i, (c, σ) ∈ T.tmConsts ∧ σ.subst i = τ := by
  cases ht with
  | const i h _ => exact ⟨_, i, h, rfl⟩

/-- Structural compilation. All evidence and reindexing casts erase at runtime. -/
def compile : (t : Term) → T.WT t → Code T t.typeOf
  | .var x τ, h => .var x τ h.wfTy
  | .const c τ, h => .con c τ h.wfTy (instanceOf h)
  | .comb f x, h =>
      .app ((compile f h.of_comb.1).reindex h.of_comb.2.2) (compile x h.of_comb.2.1)
  | .abs x τ s, h => .lam x τ h.of_abs.1 (compile s h.of_abs.2)

theorem erase_compile (t : Term) (h : T.WT t) : (compile t h).erase = t := by
  induction t with
  | var | const => rfl
  | comb f x ihf ihx => simp only [compile, erase, erase_reindex, ihf, ihx]
  | abs x τ s ih => simp only [compile, erase, ih]

theorem recover {t : Term} (ht : T.WT t) : ∀ {τ : Ty}, t.typeOf = τ →
    ∃ p : Code T τ, p.erase = t := by
  intro τ e
  exact ⟨(compile t ht).reindex e, (erase_reindex _ _).trans (erase_compile _ _)⟩

theorem erase_heq (p : Code T a) (q : Code T b) (h : p.erase = q.erase) : HEq p q := by
  induction p generalizing b with
  | var | con =>
      cases q <;> simp only [erase, Term.var.injEq, Term.const.injEq, reduceCtorEq] at h
      all_goals obtain ⟨rfl,rfl⟩ := h; rfl
  | app f s ih₁ ih₂ =>
      cases q <;> simp only [erase, Term.comb.injEq, reduceCtorEq] at h
      rename_i b' t g
      have ha := s.typed.2.symm.trans ((congrArg Term.typeOf h.2).trans t.typed.2)
      have hb := f.typed.2.symm.trans ((congrArg Term.typeOf h.1).trans g.typed.2)
      cases ha
      cases hb
      cases eq_of_heq (ih₁ g h.1)
      cases eq_of_heq (ih₂ t h.2)
      rfl
  | lam x σ ok s ih =>
      cases q <;> simp only [erase, Term.abs.injEq, reduceCtorEq] at h
      rename_i y τ b' w t
      obtain ⟨rfl, rfl, e⟩ := h
      have hb := s.typed.2.symm.trans ((congrArg Term.typeOf e).trans t.typed.2)
      cases hb
      cases eq_of_heq (ih t e)
      rfl

theorem exact_image (T : Decls) (t : Term) (τ : Ty) :
    (T.WT t ∧ t.typeOf = τ) ↔
    ∃ p : Code T τ, p.erase = t ∧ ∀ q : Code T τ, q.erase = t → q = p := by
  constructor
  · rintro ⟨h,e⟩
    obtain ⟨p, rfl⟩ := recover h e
    exact ⟨p, rfl, fun q eq => eq_of_heq (q.erase_heq p eq)⟩
  · rintro ⟨p, rfl, _⟩
    exact p.typed

theorem agrees (p : Code T a) (M : Interp) (δ : TyVal) (ρ : Val M.ty δ) :
    p.denote M δ ρ = p.erase.eval M δ ρ a := by
  induction p generalizing ρ with
  | var => exact (Term.eval_var _ _ _).symm
  | con => exact (Term.eval_const _ _ _).symm
  | app f s ih₁ ih₂ =>
      simp only [erase, denote, Term.eval_comb, ih₁, ih₂]
      rw [s.typed.2]
  | lam x σ ok s ih =>
      simp only [erase, denote, Term.eval_abs, ih]

/-- The typed translation commutes with simultaneous capture-avoiding substitution. -/
theorem term_subst (p : Code T a) {θ : TmSubst} (ok : T.OkSubst θ) :
    ∃ q : Code T a, q.erase = p.erase.vsubst θ ∧
      ∀ (M : Interp) (δ : TyVal) (ρ : Val M.ty δ),
        q.denote M δ ρ = p.denote M δ (ρ.subst θ) := by
  have same : ∀ v ∈ θ, v.1.typeOf = v.2.2 := fun v hv => (ok v hv).2
  obtain ⟨q, eq⟩ := recover (WT.vsubst ok p.typed.1)
    ((Term.typeOf_vsubst same p.erase).trans p.typed.2)
  refine ⟨q, eq, fun M δ ρ => ?_⟩
  rw [agrees, eq, agrees, Term.eval_vsubst same p.typed.1 ρ p.typed.2]

noncomputable def pull (I : TyInterp) (δ : TyVal) (i : TySubst)
    (ρ : Val I δ) : Val I (δ.subst I i) :=
  fun x τ => cast (congrArg HolType.carrier (Ty.den_subst I δ i τ)) (ρ x (τ.subst i))

/-- Instantiation is total. The same target works for all models and valuations. -/
theorem type_subst (p : Code T a) {i : TySubst} (ok : T.OkTySubst i) :
    ∃ q : Code T (a.subst i), Term.inst i p.erase = .ok q.erase ∧
      ∀ (M : Interp), Model T M → ∀ (δ : TyVal) (ρ : Val M.ty δ),
        HEq (q.denote M δ ρ) (p.denote M (δ.subst M.ty i) (pull M.ty δ i ρ)) := by
  obtain ⟨u, e⟩ := Term.inst_total i p.erase
  obtain ⟨wu, ty⟩ := WT.inst ok p.typed.1 e
  obtain ⟨q, eq⟩ := recover wu (ty.trans (congrArg (Ty.subst i) p.typed.2))
  refine ⟨q, by rw [eq]; exact e, fun M hM δ ρ => ?_⟩
  have step := Term.eval_inst hM p.typed.1 e ρ (pull M.ty δ i ρ)
    (fun x τ _ => (cast_heq _ _).symm)
  rw [p.typed.2] at step
  rw [agrees, eq, agrees]
  exact step

/-- Typed sequent validity quantifies only over translations of the premises. -/
def Entails (M : Interp) (Γ : List Term) (p : Code T .bool) : Prop :=
  ∀ (δ : TyVal) (ρ : Val M.ty δ),
    (∀ r : Code T .bool, r.erase ∈ Γ → r.denote M δ ρ) → p.denote M δ ρ

theorem entails_iff {Γ : List Term} (p : Code T .bool) (M : Interp)
    (hΓ : ∀ t ∈ Γ, T.WT t ∧ t.typeOf = .bool) :
    Entails M Γ p ↔ Valid M Γ p.erase := by
  constructor
  · intro h δ ρ hh
    unfold Term.Holds
    rw [← agrees]
    apply h δ ρ
    intro r hr
    rw [agrees]
    exact hh _ hr
  · intro h δ ρ hh
    rw [agrees]
    apply h δ ρ
    intro t ht
    obtain ⟨r, er⟩ := recover (hΓ t ht).1 (hΓ t ht).2
    subst t
    unfold Term.Holds
    rw [← agrees]
    exact hh r ht

theorem derivation (wf : Wf T) {Γ : List Term} {φ : Term} (d : T.Derives Γ φ) :
    ∃ p : Code T .bool, p.erase = φ ∧ ∀ M, Model T M → Entails M Γ p := by
  obtain ⟨⟨wt, ty⟩, hΓ⟩ := d.wt wf
  obtain ⟨p, rfl⟩ := recover wt ty
  exact ⟨p, rfl, fun M hM => (entails_iff p M hΓ).2 (soundness wf hM d)⟩

theorem standard (wf : Wf T) (std : T.standard = true) :
    ∃ M, Model T M ∧ ∀ {Γ φ}, T.Derives Γ φ →
      ∃ p : Code T .bool, p.erase = φ ∧ Entails M Γ p := by
  obtain ⟨M, hM⟩ := standard_has_model wf std
  refine ⟨M, hM, ?_⟩
  intro Γ φ d
  obtain ⟨p, hp, he⟩ := derivation wf d
  exact ⟨p, hp, he M hM⟩

end Code
end HOL.Embedding
