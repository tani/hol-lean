import HOL.Meta.Typing
/-
Free variables of substitution instances, and the proof that the type instantiation
`inst` always succeeds: the exception `Clash` never leaves it, and the fuel suffices.
-/
namespace HOL
open Term

/-! ### Free variables of a substitution instance -/

namespace InstLemmas

theorem lookup_mem_or (θ : TmSubst) (w : String × Ty) :
    (lookup θ w.1 w.2, w) ∈ θ ∨ lookup θ w.1 w.2 = .var w.1 w.2 := by
  induction θ with
  | nil => exact .inr rfl
  | cons p θ ih =>
    obtain ⟨t, v⟩ := p
    by_cases h : v = w
    · subst h; exact .inl (by simp [Term.lookup])
    · have e : lookup ((t, v) :: θ) w.1 w.2 = lookup θ w.1 w.2 := by simp [Term.lookup, h]
      rw [e]
      exact ih.imp (List.mem_cons_of_mem _) id

/-- Dropping the pairs for the binder `b`. -/
theorem lookup_filter_ne (θ : TmSubst) {b w : String × Ty} (h : w ≠ b) :
    lookup (θ.filter fun p => decide (p.2 ≠ b)) w.1 w.2 = lookup θ w.1 w.2 := by
  induction θ with
  | nil => rfl
  | cons p θ ih =>
    obtain ⟨t, v⟩ := p
    by_cases hv : v = b
    · have : v ≠ w := fun e => h (e ▸ hv)
      simp_all [Term.lookup]
    · by_cases hw : v = w <;> simp_all [Term.lookup]

theorem lookup_filter_self (θ : TmSubst) (b : String × Ty) :
    lookup (θ.filter fun p => decide (p.2 ≠ b)) b.1 b.2 = .var b.1 b.2 := by
  refine (lookup_mem_or _ b).resolve_left fun h => ?_
  simp at h

theorem freeIn_var {v w : String × Ty} : freeIn v (.var w.1 w.2) = true ↔ w = v := by
  simp [freeIn]

/-- The free variables of `vsubst θ t`: those of the terms put in for free variables of `t`. -/
theorem freeIn_vsubst_iff (v : String × Ty) (t : Term) : ∀ θ : TmSubst,
    freeIn v (vsubst θ t) = true ↔
      ∃ w, freeIn w t = true ∧ freeIn v (lookup θ w.1 w.2) = true := by
  induction t generalizing v with
  | var x ty => intro θ; simp [vsubst, freeIn]
  | const c ty => intro θ; simp [vsubst, freeIn]
  | comb s t ihs iht =>
    intro θ
    simp only [vsubst, freeIn, Bool.or_eq_true, ihs, iht]
    constructor
    · rintro (⟨w, h, h'⟩ | ⟨w, h, h'⟩)
      · exact ⟨w, .inl h, h'⟩
      · exact ⟨w, .inr h, h'⟩
    · rintro ⟨w, h | h, h'⟩
      · exact .inl ⟨w, h, h'⟩
      · exact .inr ⟨w, h, h'⟩
  | abs x ty s ih =>
    intro θ
    have habs : ∀ (z : String) (r : Term) (u : String × Ty),
        freeIn u (.abs z ty r) = true ↔ (z, ty) ≠ u ∧ freeIn u r = true := by
      intro z r u; simp [freeIn]
    have hne := fun w (h : w ≠ (x, ty)) => lookup_filter_ne θ h
    have hself := lookup_filter_self θ (x, ty)
    simp only [vsubst]
    generalize hi : θ.filter (fun p => decide (p.2 ≠ (x, ty))) = i' at hne hself ⊢
    cases i' with
    | nil =>
      simp only [habs]
      constructor
      · rintro ⟨h, h'⟩
        exact ⟨v, ⟨h, h'⟩, by rw [← hne v (Ne.symm h)]; exact freeIn_var.2 rfl⟩
      · rintro ⟨w, ⟨h, h'⟩, hv⟩
        rw [← hne w (Ne.symm h)] at hv
        exact freeIn_var.1 hv ▸ ⟨h, h'⟩
    | cons p l =>
      simp only
      generalize hj : p :: l = j at hne hself ⊢
      split
      · -- the binder is renamed
        have hx' := variant_not_free (vsubst j s) x ty
        generalize variant (vsubst j s) x ty = x' at hx' ⊢
        simp only [habs, ih]
        have hl : ∀ w : String × Ty, w ≠ (x, ty) →
            lookup ((.var x' ty, (x, ty)) :: j) w.1 w.2 = lookup θ w.1 w.2 := by
          intro w hw
          rw [← hne w hw]; simp [Term.lookup, Ne.symm hw]
        constructor
        · rintro ⟨h, w, h', hv⟩
          by_cases hw : w = (x, ty)
          · subst hw
            simp [Term.lookup, freeIn] at hv
            exact absurd hv h
          · exact ⟨w, ⟨Ne.symm hw, h'⟩, hl w hw ▸ hv⟩
        · rintro ⟨w, ⟨h, h'⟩, hv⟩
          refine ⟨?_, w, h', (hl w (Ne.symm h)).symm ▸ hv⟩
          rintro rfl
          rw [← hne w (Ne.symm h)] at hv
          rw [(ih _ j).2 ⟨w, h', hv⟩] at hx'
          exact Bool.noConfusion hx'
      · -- no capture
        rename_i hc
        simp only [habs, ih]
        constructor
        · rintro ⟨h, w, h', hv⟩
          by_cases hw : w = (x, ty)
          · subst hw
            rw [hself] at hv
            exact absurd (freeIn_var.1 hv) h
          · exact ⟨w, ⟨Ne.symm hw, h'⟩, hne w hw ▸ hv⟩
        · rintro ⟨w, ⟨h, h'⟩, hv⟩
          rw [← hne w (Ne.symm h)] at hv
          refine ⟨?_, w, h', hv⟩
          rintro rfl
          rcases lookup_mem_or j w with hm | hm
          · exact hc (List.any_eq_true.2 ⟨_, hm, by simp [hv, h']⟩)
          · rw [hm] at hv
            exact h (freeIn_var.1 hv).symm

theorem lookup_single_self (z : String) (b : String × Ty) :
    lookup [(.var z b.2, b)] b.1 b.2 = .var z b.2 := by simp [Term.lookup]

theorem lookup_single_ne (z : String) {b w : String × Ty} (h : w ≠ b) :
    lookup [(.var z b.2, b)] w.1 w.2 = .var w.1 w.2 := by
  simp [Term.lookup, Ne.symm h]

/-- Free variables of a renamed term. -/
theorem freeIn_renameFree {v b : String × Ty} {z : String} {t : Term} :
    freeIn v (renameFree b z t) = true ↔
      (freeIn b t = true ∧ v = (z, b.2)) ∨ (freeIn v t = true ∧ v ≠ b) := by
  rw [renameFree, freeIn_vsubst_iff]
  constructor
  · rintro ⟨w, h, h'⟩
    by_cases hw : w = b
    · subst hw
      rw [lookup_single_self] at h'
      exact .inl ⟨h, ((freeIn_var (w := (z, w.2))).1 h').symm⟩
    · rw [lookup_single_ne z hw] at h'
      have := freeIn_var.1 h'
      subst this
      exact .inr ⟨h, hw⟩
  · rintro (⟨h, rfl⟩ | ⟨h, h'⟩)
    · exact ⟨b, h, by rw [lookup_single_self]; exact (freeIn_var (w := (z, b.2))).2 rfl⟩
    · exact ⟨v, h, by rw [lookup_single_ne z h']; exact freeIn_var.2 rfl⟩

/-- `freshFor` avoids the given variables. -/
theorem freshFor_not_mem (vs : List (String × Ty)) (ty : Ty) (y : String) :
    (instAux.freshFor vs ty y, ty) ∉ vs := by
  have key : ∀ (vs : List (String × Ty)) (t : Term) (w : String × Ty),
      (w ∈ vs ∨ freeIn w t = true) →
      freeIn w (vs.foldl (fun t v => .comb t (.var v.1 v.2)) t) = true := by
    intro vs
    induction vs with
    | nil => intro t w h; simpa using h
    | cons v vs ih =>
      intro t w h
      refine ih _ w ?_
      rcases h with h | h
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inr (by simp [freeIn])
        · exact .inl h
      · exact .inr (by simp [freeIn, h])
  intro h
  have h1 := key vs (.const "" .bool) _ (.inl h)
  rw [instAux.freshFor, variant_not_free] at h1
  exact Bool.noConfusion h1

/-! ### `inst` always succeeds -/

/-- With enough fuel, a clash is caused by a free variable whose instance is captured by a
binder of the environment. -/
theorem instAux_clash (i : TySubst) (n : Nat) : ∀ (env : InstEnv) (t : Term) (w : String × Ty),
    t.size ≤ n → instAux i n env t = .clash w.1 w.2 →
    ∃ v : String × Ty, freeIn v t = true ∧ w = (v.1, v.2.subst i) ∧ env.lookup w v ≠ v := by
  induction n with
  | zero => intro env t w hn; cases t <;> simp [size] at hn
  | succ n ih =>
    intro env t w hn h
    cases t with
    | var x ty =>
      unfold instAux at h
      simp only at h
      split at h
      · cases h
      · next hne =>
        simp only [InstResult.clash.injEq] at h
        have e : w = (x, ty.subst i) := Prod.ext h.1.symm h.2.symm
        exact ⟨(x, ty), by simp [freeIn], e, e ▸ hne⟩
    | const c ty => simp [instAux] at h
    | comb f x =>
      simp only [size] at hn
      unfold instAux at h
      split at h
      · next a b h1 =>
        obtain ⟨v, h2, h3⟩ := ih env f w (by omega) (h1.trans h)
        exact ⟨v, by simp [freeIn, h2], h3⟩
      · split at h
        · next a b h1 =>
          obtain ⟨v, h2, h3⟩ := ih env x w (by omega) (h1.trans h)
          exact ⟨v, by simp [freeIn, h2], h3⟩
        · cases h
    | abs y ty t =>
      simp only [size] at hn
      unfold instAux at h
      simp only at h
      split at h
      · cases h
      · next a b h1 =>
        obtain ⟨v, h2, h3, h4⟩ := ih _ t (a, b) (by omega) h1
        split at h
        · -- the clash is with an outer binder
          next hne =>
          cases h
          have h4 : env.lookup w v ≠ v := by
            rwa [InstEnv.lookup, ite_eq_right (Ne.symm hne)] at h4
          refine ⟨v, ?_, h3, h4⟩
          simp only [freeIn, h2, Bool.and_true, Bool.not_eq_true', decide_eq_false_iff_not]
          rintro rfl
          exact hne h3
        · -- the clash is with this binder, which is renamed to `z`
          clear h1 h2 h3 h4
          have hz := freshFor_not_mem (t.frees.map fun v => (v.1, v.2.subst i)) (ty.subst i) y
          generalize instAux.freshFor (t.frees.map fun v => (v.1, v.2.subst i)) (ty.subst i) y = z
            at h hz
          split at h
          · cases h
          · next a b h1 =>
            cases h
            obtain ⟨v, h2, h3, h4⟩ := ih _ _ w (by rw [size_renameFree]; omega) h1
            rcases freeIn_renameFree.1 h2 with ⟨-, rfl⟩ | ⟨h2, hne⟩
            · rw [InstEnv.lookup, ite_eq_left h3.symm] at h4
              exact absurd rfl h4
            · have hw : (z, ty.subst i) ≠ w := by
                intro e
                exact hz (List.mem_map.2 ⟨v, mem_frees.2 h2, by rw [e, h3]⟩)
              rw [InstEnv.lookup, ite_eq_right hw] at h4
              exact ⟨v, by simp [freeIn, h2, Ne.symm hne], h3, h4⟩

end InstLemmas

/-- `inst` never signals a clash. -/
theorem Term.inst_total (i : TySubst) (t : Term) : ∃ t', Term.inst i t = .ok t' := by
  unfold Term.inst
  split
  · exact ⟨t, rfl⟩
  · cases h : instAux i t.size [] t with
    | ok t' => exact ⟨t', rfl⟩
    | clash a b =>
      obtain ⟨v, -, -, h⟩ := InstLemmas.instAux_clash i _ [] t (a, b) (Nat.le_refl _) h
      exact absurd rfl h

end HOL
