import HOL.Semantics.Model
import HOL.Meta.Typing
/- Basic properties of evaluation: equality, free variables, α, substitution. -/
namespace HOL
open Term

variable {M : Interp} {δ : TyVal}

theorem Val.update_same (ρ : Val M.ty δ) (x τ v) : ρ.update x τ v x τ = v := by
  simp [Val.update]

theorem Val.update_other (ρ : Val M.ty δ) {x τ y τ'} (v) (h : (y, τ') ≠ (x, τ)) :
    ρ.update x τ v y τ' = ρ y τ' := by
  unfold Val.update
  rw [dite_eq_right]
  rintro ⟨rfl, rfl⟩
  exact h rfl

/-! ### Unfolding equations -/

theorem Term.eval_var (ρ : Val M.ty δ) (x : String) (ty : Ty) :
    (Term.var x ty).eval M δ ρ ty = ρ x ty := by
  simp [Term.eval]

theorem Term.eval_var_ne (ρ : Val M.ty δ) (x : String) {ty τ : Ty} (h : ty ≠ τ) :
    (Term.var x ty).eval M δ ρ τ = (τ.den M.ty δ).default := by
  simp [Term.eval, h]

theorem Term.eval_const (ρ : Val M.ty δ) (c : String) (ty : Ty) :
    (Term.const c ty).eval M δ ρ ty = M.const c ty δ := by
  simp [Term.eval]

theorem Term.eval_comb (ρ : Val M.ty δ) (s t : Term) (τ : Ty) :
    (Term.comb s t).eval M δ ρ τ =
      (s.eval M δ ρ (.fn t.typeOf τ)) (t.eval M δ ρ t.typeOf) := by
  simp only [Term.eval]

theorem Term.eval_abs (ρ : Val M.ty δ) (x : String) (ty : Ty) (t : Term) (b : Ty) :
    (Term.abs x ty t).eval M δ ρ (.fn ty b) =
      fun v => t.eval M δ (ρ.update x ty v) b := by
  simp [Term.eval]

/-- Two abstractions over the same type have equal values if their bodies do. -/
theorem Term.eval_abs_ext {x y : String} {ty : Ty} {s t : Term} {ρ ρ' : Val M.ty δ} {τ : Ty}
    (h : ∀ b, τ = .fn ty b → ∀ v, s.eval M δ (ρ.update x ty v) b = t.eval M δ (ρ'.update y ty v) b) :
    (Term.abs x ty s).eval M δ ρ τ = (Term.abs y ty t).eval M δ ρ' τ := by
  cases τ with
  | fn a b =>
    by_cases e : ty = a
    · subst e
      rw [eval_abs, eval_abs]
      funext v
      exact h b rfl v
    · simp [Term.eval, e]
  | _ => simp [Term.eval]

/-- The value of a term depends on its free variables only. -/
theorem Term.eval_congr {t : Term} {ρ ρ' : Val M.ty δ}
    (h : ∀ x τ, freeIn (x, τ) t = true → ρ x τ = ρ' x τ) (τ : Ty) :
    t.eval M δ ρ τ = t.eval M δ ρ' τ := by
  induction t generalizing ρ ρ' τ with
  | var x ty =>
    by_cases e : ty = τ
    · subst e
      rw [eval_var, eval_var]
      exact h x ty (by simp [freeIn])
    · rw [eval_var_ne _ _ e, eval_var_ne _ _ e]
  | const c ty => simp only [Term.eval]
  | comb s t ihs iht =>
    rw [eval_comb, eval_comb,
      ihs (fun x σ hx => h x σ (by simp [freeIn, hx])),
      iht (fun x σ hx => h x σ (by simp [freeIn, hx]))]
  | abs x ty t ih =>
    refine eval_abs_ext fun b _ v => ih (fun y σ hy => ?_) b
    by_cases e : (y, σ) = (x, ty)
    · cases e
      rw [Val.update_same, Val.update_same]
    · rw [Val.update_other _ _ e, Val.update_other _ _ e]
      refine h y σ ?_
      simp only [freeIn, hy, Bool.and_true, Bool.not_eq_true', decide_eq_false_iff_not]
      exact fun e' => e e'.symm

theorem Term.eval_update_of_not_free {t : Term} {ρ : Val M.ty δ} {x : String} {ty : Ty}
    (h : freeIn (x, ty) t = false) (v) (τ : Ty) :
    t.eval M δ (ρ.update x ty v) τ = t.eval M δ ρ τ := by
  refine eval_congr (fun y σ hy => Val.update_other _ _ fun e => ?_) τ
  rw [e, h] at hy
  cases hy

theorem Term.holds_mkEq (heq : ∀ (a : Ty) (δ : TyVal),
      M.const "=" (.fn a (.fn a .bool)) δ = fun x y => x = y)
    {s t : Term} (h : t.typeOf = s.typeOf) (ρ : Val M.ty δ) :
    (mkEq s t).Holds M δ ρ ↔ s.eval M δ ρ s.typeOf = t.eval M δ ρ s.typeOf := by
  unfold Holds mkEq eqConst
  rw [eval_comb, eval_comb, h, eval_const, heq]

/-! ### α-equivalence -/

/-- `typeOf` is invariant under α, relative to binders with matching types. -/
theorem Term.AlphaEnv.typeOf_eq' {env s t} (h : AlphaEnv env s t)
    (henv : ∀ v w, AlphaVar env v w → v.2 = w.2) : s.typeOf = t.typeOf := by
  induction h with
  | var h => exact henv _ _ h
  | const c ty => rfl
  | comb _ _ ihs _ => simp only [typeOf, ihs henv]
  | abs _ ih =>
    simp only [typeOf]
    rw [ih]
    intro v w h
    cases h with
    | hit => rfl
    | skip _ _ h => exact henv _ _ h

/-- α-equivalent terms agree at valuations related through the environment. -/
theorem Term.AlphaEnv.eval_eq {env s t} (h : AlphaEnv env s t) {ρ ρ' : Val M.ty δ}
    (henv : ∀ x y a b, AlphaVar env (x, a) (y, b) → a = b ∧ ρ x a = ρ' y a) (τ : Ty) :
    s.eval M δ ρ τ = t.eval M δ ρ' τ := by
  induction h generalizing ρ ρ' τ with
  | @var env x y a b h =>
    obtain ⟨rfl, hr⟩ := henv _ _ _ _ h
    by_cases e : a = τ
    · subst e
      rw [eval_var, eval_var, hr]
    · rw [eval_var_ne _ _ e, eval_var_ne _ _ e]
  | const c ty => simp only [Term.eval]
  | comb _ ht ihs iht =>
    rw [eval_comb, eval_comb, ihs henv, iht henv,
      ht.typeOf_eq' fun v w h => (henv v.1 w.1 v.2 w.2 h).1]
  | abs _ ih =>
    refine eval_abs_ext fun b _ v => ih (fun x' y' a' b' h => ?_) b
    cases h with
    | hit => exact ⟨rfl, by rw [Val.update_same, Val.update_same]⟩
    | skip hv hw h =>
      obtain ⟨rfl, hr⟩ := henv _ _ _ _ h
      exact ⟨rfl, by rw [Val.update_other _ _ hv, Val.update_other _ _ hw, hr]⟩

theorem Term.Alpha.eval_eq {s t : Term} (h : Alpha s t) (ρ : Val M.ty δ) (τ : Ty) :
    s.eval M δ ρ τ = t.eval M δ ρ τ := by
  refine AlphaEnv.eval_eq h (fun x y a b h => ?_) τ
  cases h
  exact ⟨rfl, rfl⟩

/-! ### Substitution: lookups and free variables -/

/-- A lookup either misses or returns the image of some pair. -/
theorem Term.lookup_cases (θ : TmSubst) (x : String) (ty : Ty) :
    lookup θ x ty = .var x ty ∨ (lookup θ x ty, (x, ty)) ∈ θ := by
  induction θ with
  | nil => exact .inl rfl
  | cons p θ ih =>
    obtain ⟨t, v⟩ := p
    unfold lookup
    split
    · next e => subst e; exact .inr (List.mem_cons_self ..)
    · exact ih.imp id (List.mem_cons_of_mem _)

/-- Dropping the pairs for a variable does not affect the others. -/
theorem Term.lookup_filter_ne (θ : TmSubst) {v : String × Ty} {y : String} {σ : Ty}
    (h : (y, σ) ≠ v) :
    lookup (θ.filter (fun p => decide (p.2 ≠ v))) y σ = lookup θ y σ := by
  induction θ with
  | nil => rfl
  | cons p θ ih =>
    obtain ⟨t, w⟩ := p
    by_cases e : w = v
    · subst e
      rw [List.filter_cons_of_neg (by simp), ih]
      simp only [lookup, ite_eq_right (Ne.symm h)]
    · rw [List.filter_cons_of_pos (by simp [e])]
      simp only [lookup, ih]

theorem Term.lookup_filter_self (θ : TmSubst) (x : String) (ty : Ty) :
    lookup (θ.filter (fun p => decide (p.2 ≠ (x, ty)))) x ty = .var x ty := by
  rcases lookup_cases (θ.filter (fun p => decide (p.2 ≠ (x, ty)))) x ty with h | h
  · exact h
  · simp at h

/-- The three ways in which `vsubst` treats an abstraction. -/
theorem Term.vsubst_abs_cases (θ : TmSubst) (x : String) (ty : Ty) (s : Term) :
    let θ' := θ.filter (fun p => decide (p.2 ≠ (x, ty)))
    (θ' = [] ∧ vsubst θ (.abs x ty s) = .abs x ty s) ∨
    ((∀ p ∈ θ', freeIn p.2 s = true → freeIn (x, ty) p.1 = false) ∧
      vsubst θ (.abs x ty s) = .abs x ty (vsubst θ' s)) ∨
    ∃ x', freeIn (x', ty) (vsubst θ' s) = false ∧
      vsubst θ (.abs x ty s) = .abs x' ty (vsubst ((.var x' ty, (x, ty)) :: θ') s) := by
  intro θ'
  rw [vsubst]
  dsimp only [θ']
  generalize θ.filter (fun p => decide (p.2 ≠ (x, ty))) = θ'
  cases θ' with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons q qs =>
    refine .inr ?_
    dsimp only
    split
    · exact .inr ⟨_, variant_not_free _ _ _, rfl⟩
    · next h =>
      refine .inl ⟨fun p hp hs => ?_, rfl⟩
      cases hx : freeIn (x, ty) p.1 with
      | false => rfl
      | true => exact absurd (List.any_eq_true.2 ⟨p, hp, by rw [hx, hs]; rfl⟩) h

/-- No capture: the image of a variable `≠ (x, ty)` does not contain `(x, ty)`. -/
theorem Term.not_free_lookup {θ : TmSubst} {s : Term} {v w : String × Ty}
    (h : ∀ p ∈ θ, freeIn p.2 s = true → freeIn w p.1 = false)
    (hs : freeIn v s = true) (hv : v ≠ w) : freeIn w (lookup θ v.1 v.2) = false := by
  rcases lookup_cases θ v.1 v.2 with e | e
  · rw [e]
    simp [freeIn, hv]
  · exact h _ e hs

/-- Images of free variables are not captured. -/
theorem Term.freeIn_vsubst {t : Term} {θ : TmSubst} {v w : String × Ty}
    (hv : freeIn v t = true) (hw : freeIn w (lookup θ v.1 v.2) = true) :
    freeIn w (vsubst θ t) = true := by
  induction t generalizing θ v w with
  | var x ty =>
    simp only [freeIn, decide_eq_true_eq] at hv
    subst hv
    exact hw
  | const c ty => cases hv
  | comb s t ihs iht =>
    simp only [freeIn, vsubst, Bool.or_eq_true] at hv ⊢
    exact hv.imp (fun h => ihs h hw) (fun h => iht h hw)
  | abs x ty s ih =>
    simp only [freeIn, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hv
    obtain ⟨hne, hv⟩ := hv
    have hl := lookup_filter_ne θ (y := v.1) (σ := v.2) (Ne.symm hne)
    have habs : ∀ {y s'}, (y, ty) ≠ w → freeIn w s' = true →
        freeIn w (.abs y ty s') = true := fun h h' => by simp [freeIn, h, h']
    rw [← hl] at hw
    rcases vsubst_abs_cases θ x ty s with ⟨e, h⟩ | ⟨hc, h⟩ | ⟨x', hx', h⟩ <;> rw [h]
    · rw [e] at hw
      simp only [lookup, freeIn, decide_eq_true_eq] at hw
      subst hw
      exact habs hne hv
    · refine habs (fun e => ?_) (ih hv hw)
      rw [← e, not_free_lookup hc hv (Ne.symm hne)] at hw
      cases hw
    · refine habs (fun e => ?_) (ih hv ?_)
      · rw [← e] at hw
        rw [ih hv hw] at hx'
        cases hx'
      · simpa only [lookup, ite_eq_right hne] using hw

/-! ### Substitution: evaluation -/

/-- The valuation corresponding to a substitution. -/
noncomputable def Val.subst (ρ : Val M.ty δ) (θ : TmSubst) : Val M.ty δ :=
  fun x τ => (Term.lookup θ x τ).eval M δ ρ τ

/-- Substitution lemma in general form.  An image `p.1` may be evaluated at a
type other than its own only if this gives the default value; otherwise `t` must
be well typed and evaluated at its own type.  See `eval_vsubst`. -/
theorem Term.eval_vsubst_aux {T : Decls} {θ : TmSubst}
    (hθ : ∀ p ∈ θ, p.1.typeOf = p.2.2) (t : Term) (ρ : Val M.ty δ) (τ : Ty)
    (H : (∀ p ∈ θ, ∀ (ρ : Val M.ty δ) (τ : Ty), p.2.2 ≠ τ →
        p.1.eval M δ ρ τ = (τ.den M.ty δ).default) ∨ (T.WT t ∧ t.typeOf = τ)) :
    (vsubst θ t).eval M δ ρ τ = t.eval M δ (ρ.subst θ) τ := by
  induction t generalizing θ ρ τ with
  | var x ty =>
    by_cases e : ty = τ
    · subst e
      rw [eval_var]
      rfl
    · rw [eval_var_ne _ _ e]
      rcases H with H | H
      · rcases lookup_cases θ x ty with h | h
        · rw [vsubst, h, eval_var_ne _ _ e]
        · exact H _ h ρ τ e
      · exact absurd H.2 e
  | const c ty => simp only [vsubst, Term.eval]
  | comb s t ihs iht =>
    rw [vsubst, eval_comb, eval_comb, typeOf_vsubst hθ, ihs hθ, iht hθ]
    · refine H.imp id fun ⟨h, _⟩ => ?_
      cases h with
      | comb _ ht _ _ => exact ⟨ht, rfl⟩
    · refine H.imp id fun ⟨h, e⟩ => ?_
      cases h with
      | comb hs _ h1 h2 =>
        simp only [typeOf, h1] at e
        exact ⟨hs, by rw [h1, h2, e]⟩
  | abs x ty s ih =>
    -- facts about the filtered substitution
    have hθ' : ∀ p ∈ θ.filter (fun p => decide (p.2 ≠ (x, ty))), p.1.typeOf = p.2.2 :=
      fun p hp => hθ p (List.mem_filter.1 hp).1
    -- the hypothesis on types, for the body
    have H' : ∀ b, τ = .fn ty b → T.WT (.abs x ty s) ∧ (Term.abs x ty s).typeOf = τ →
        T.WT s ∧ s.typeOf = b := by
      rintro b rfl ⟨h, e⟩
      cases h with
      | abs _ _ h => exact ⟨h, by simpa [typeOf] using e⟩
    rcases vsubst_abs_cases θ x ty s with ⟨e, h⟩ | ⟨hc, h⟩ | ⟨x', hx', h⟩ <;> rw [h]
    · -- the substitution is void
      refine eval_congr (fun y σ hy => ?_) τ
      simp only [freeIn, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hy
      rw [Val.subst, ← lookup_filter_ne θ (Ne.symm hy.1), e]
      exact (eval_var ..).symm
    · -- no capture, the binder is kept
      refine eval_abs_ext fun b hb v => ?_
      rw [ih hθ' _ _ (H.imp (fun h p hp => h p (List.mem_filter.1 hp).1) (H' b hb))]
      refine eval_congr (fun y σ hy => ?_) b
      by_cases e : (y, σ) = (x, ty)
      · cases e
        rw [Val.update_same, Val.subst, lookup_filter_self, eval_var, Val.update_same]
      · rw [Val.update_other _ _ e, Val.subst,
          eval_update_of_not_free (not_free_lookup hc hy e), lookup_filter_ne θ e, Val.subst]
    · -- the binder is renamed to `x'`
      refine eval_abs_ext fun b hb v => ?_
      rw [ih]
      · refine eval_congr (fun y σ hy => ?_) b
        by_cases e : (y, σ) = (x, ty)
        · cases e
          rw [Val.update_same, Val.subst, lookup, ite_eq_left rfl, eval_var, Val.update_same]
        · have hf : freeIn (x', ty)
              (lookup (θ.filter (fun p => decide (p.2 ≠ (x, ty)))) y σ) = false := by
            rw [← Bool.not_eq_true]
            intro hf
            rw [freeIn_vsubst (v := (y, σ)) hy hf] at hx'
            cases hx'
          rw [Val.update_other _ _ e, Val.subst, lookup, ite_eq_right (Ne.symm e),
            eval_update_of_not_free hf, lookup_filter_ne θ e, Val.subst]
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · rfl
        · exact hθ' p hp
      · refine H.imp (fun h p hp => ?_) (H' b hb)
        rcases List.mem_cons.1 hp with rfl | hp
        · exact fun ρ τ e => eval_var_ne ρ x' e
        · exact h p (List.mem_filter.1 hp).1

/-- The substitution lemma.  The term must be well typed and evaluated at its own
type: at a wrong type `τ` the value of an application is
`(default : A → B) a`, which is not provably `(default : B)`, so replacing a
variable by an application can change the junk value. -/
theorem Term.eval_vsubst {T : Decls} {θ : TmSubst} (hθ : ∀ p ∈ θ, p.1.typeOf = p.2.2)
    {t : Term} (ht : T.WT t) (ρ : Val M.ty δ) {τ : Ty} (hτ : t.typeOf = τ) :
    (vsubst θ t).eval M δ ρ τ = t.eval M δ (ρ.subst θ) τ :=
  eval_vsubst_aux hθ t ρ τ (.inr ⟨ht, hτ⟩)

/-- Renaming a variable is unproblematic at all types and for all raw terms. -/
theorem Term.eval_renameFree (v : String × Ty) (z : String) (t : Term) (ρ : Val M.ty δ)
    (τ : Ty) :
    (renameFree v z t).eval M δ ρ τ = t.eval M δ (ρ.update v.1 v.2 (ρ z v.2)) τ := by
  unfold renameFree
  rw [eval_vsubst_aux (T := []) (by simp [typeOf])]
  · refine eval_congr (fun y σ _ => ?_) τ
    by_cases e : (y, σ) = v
    · subst e
      rw [Val.update_same, Val.subst, lookup, ite_eq_left rfl, eval_var]
    · rw [Val.update_other _ _ e, Val.subst, lookup, ite_eq_right (Ne.symm e), lookup, eval_var]
  · refine .inl fun p hp ρ τ e => ?_
    cases List.mem_singleton.1 hp
    exact eval_var_ne ρ z e

end HOL
