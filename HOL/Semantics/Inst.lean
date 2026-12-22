import HOL.Semantics.Eval
/- Type instantiation is semantically a change of type valuation. -/
namespace HOL
open Term

/-- The type valuation corresponding to a type substitution. -/
noncomputable def TyVal.subst (I : TyInterp) (δ : TyVal) (i : TySubst) : TyVal :=
  fun a => (Ty.lookup i a).den I δ

mutual
theorem Ty.den_subst (I : TyInterp) (δ : TyVal) (i : TySubst) : (τ : Ty) →
    (τ.subst i).den I δ = τ.den I (δ.subst I i)
  | .var _ => rfl
  | .bool => rfl
  | .fn a b => by simp only [Ty.subst, Ty.den, Ty.den_subst I δ i a, Ty.den_subst I δ i b]
  | .app c args => by simp only [Ty.subst, Ty.den, Ty.denList_subst I δ i args]
theorem Ty.denList_subst (I : TyInterp) (δ : TyVal) (i : TySubst) : (τs : List Ty) →
    Ty.denList I δ (Ty.substList i τs) = Ty.denList I (δ.subst I i) τs
  | [] => rfl
  | t :: ts => by
    simp only [Ty.substList, Ty.denList, Ty.den_subst I δ i t, Ty.denList_subst I δ i ts]
end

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

/-! ### Heterogeneous equality between elements of equal types -/

theorem app_heq {A A' B B' : HolType} (hA : A = A') (hB : B = B')
    {f : (HolType.arrow A B).carrier} {g : (HolType.arrow A' B').carrier}
    {a : A.carrier} {a' : A'.carrier} (hf : HEq f g) (ha : HEq a a') : HEq (f a) (g a') := by
  subst hA hB; cases hf; cases ha; rfl

theorem lam_heq {A A' B B' : HolType} (hA : A = A') (hB : B = B')
    {f : (HolType.arrow A B).carrier} {g : (HolType.arrow A' B').carrier}
    (h : ∀ a a', HEq a a' → HEq (f a) (g a')) : HEq f g := by
  subst hA hB
  exact heq_of_eq (funext fun a => eq_of_heq (h a a HEq.rfl))

/-- Updated valuations agree across an instantiation if no two variables get identified. -/
theorem update_heq {M : Interp} {δ : TyVal} {i : TySubst} {ρ : Val M.ty δ}
    {ρ' : Val M.ty (δ.subst M.ty i)} {y : String} {ty : Ty} {a : ((ty.subst i).den M.ty δ).carrier}
    {a' : (ty.den M.ty (δ.subst M.ty i)).carrier} (ha : HEq a a') {x : String} {τ : Ty}
    (h : (x, τ) ≠ (y, ty) → (x, τ.subst i) ≠ (y, ty.subst i) ∧ HEq (ρ x (τ.subst i)) (ρ' x τ)) :
    HEq (ρ.update y (ty.subst i) a x (τ.subst i)) (ρ'.update y ty a' x τ) := by
  by_cases e : (x, τ) = (y, ty)
  · cases e
    rw [Val.update_same, Val.update_same]
    exact ha
  · obtain ⟨h1, h2⟩ := h e
    rw [Val.update_other _ _ h1, Val.update_other _ _ e]
    exact h2

/-! ### Correctness of `instAux` -/

/-- What a successful run of `instAux` guarantees: the right type, no identification of a free
variable with a binder of the environment, and the right value. -/
structure Correct (M : Interp) (i : TySubst) (env : InstEnv) (t t' : Term) : Prop where
  type : t'.typeOf = t.typeOf.subst i
  noClash : ∀ v : String × Ty, freeIn v t = true → env.lookup (v.1, v.2.subst i) v = v
  value : ∀ (δ : TyVal) (ρ : Val M.ty δ) (ρ' : Val M.ty (δ.subst M.ty i)),
    (∀ x τ, freeIn (x, τ) t = true → HEq (ρ x (τ.subst i)) (ρ' x τ)) →
    HEq (t'.eval M δ ρ (t.typeOf.subst i)) (t.eval M (δ.subst M.ty i) ρ' t.typeOf)

/-- Going under a binder which has been instantiated without clash. -/
theorem Correct.abs {M : Interp} {i : TySubst} {env : InstEnv} {y : String} {ty : Ty}
    {t t' : Term} (h : Correct M i (((y, ty), (y, ty.subst i)) :: env) t t') :
    Correct M i env (.abs y ty t) (.abs y (ty.subst i) t') := by
  -- a free variable other than the binder stays different from the binder
  have key : ∀ v : String × Ty, freeIn v t = true → v ≠ (y, ty) →
      (v.1, v.2.subst i) ≠ (y, ty.subst i) ∧ env.lookup (v.1, v.2.subst i) v = v := by
    intro v hv hne
    have := h.noClash v hv
    by_cases e : (y, ty.subst i) = (v.1, v.2.subst i)
    · rw [InstEnv.lookup, ite_eq_left e] at this
      exact absurd this.symm hne
    · rw [InstEnv.lookup, ite_eq_right e] at this
      exact ⟨Ne.symm e, this⟩
  have habs : ∀ v : String × Ty, freeIn v t = true → v ≠ (y, ty) →
      freeIn v (.abs y ty t) = true := by
    intro v hv hne; simp [freeIn, hv, Ne.symm hne]
  refine ⟨by simp only [typeOf, Ty.subst, h.type], ?_, ?_⟩
  · intro v hv
    simp only [freeIn, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hv
    exact (key v hv.2 (Ne.symm hv.1)).2
  · intro δ ρ ρ' hρ
    simp only [typeOf, Ty.subst, Term.eval, ite_true]
    refine lam_heq (Ty.den_subst _ _ _ _) (Ty.den_subst _ _ _ _) fun a a' ha => ?_
    refine h.value δ _ _ fun x τ hx => update_heq ha fun hne => ?_
    exact ⟨(key _ hx hne).1, hρ x τ (habs _ hx hne)⟩

/-- Renaming a binder does not change the value of an abstraction. -/
theorem eval_abs_renameFree {T : Decls} {M : Interp} {δ : TyVal} (ρ : Val M.ty δ) {y z : String}
    {ty : Ty} {t : Term} (ht : Decls.WT T t) (hz : freeIn (z, ty) t = false) :
    (Term.abs z ty (renameFree (y, ty) z t)).eval M δ ρ (.fn ty t.typeOf) =
      (Term.abs y ty t).eval M δ ρ (.fn ty t.typeOf) := by
  simp only [Term.eval, ite_true]
  funext a
  rw [renameFree, eval_vsubst (by simp [typeOf]) ht _ rfl]
  refine eval_congr (fun x σ hx => ?_) _
  unfold Val.subst
  by_cases e : (x, σ) = (y, ty)
  · cases e
    rw [lookup_single_self z (y, ty), Val.update_same]
    simp only [Term.eval, ite_true, Val.update_same]
  · rw [lookup_single_ne z (w := (x, σ)) e, Val.update_other _ _ e]
    simp only [Term.eval, ite_true]
    refine Val.update_other _ _ fun e' => ?_
    rw [e', hz] at hx
    exact Bool.noConfusion hx

theorem eval_type_heq (M : Interp) {δ : TyVal} (t : Term) (ρ : Val M.ty δ) {σ τ : Ty}
    (h : σ = τ) : HEq (t.eval M δ ρ σ) (t.eval M δ ρ τ) := by subst h; rfl

theorem eval_comb (M : Interp) {δ : TyVal} (s t : Term) (ρ : Val M.ty δ) {a : Ty}
    (h : t.typeOf = a) (τ : Ty) :
    (Term.comb s t).eval M δ ρ τ = s.eval M δ ρ (.fn a τ) (t.eval M δ ρ a) := by
  subst h; rfl

theorem const_heq (M : Interp) (c : String) (δ : TyVal) {τ τ' : Ty} (h : τ = τ') :
    HEq (M.const c τ δ) (M.const c τ' δ) := by subst h; rfl

theorem instAux_correct {T : Decls} {M : Interp} (hM : Model T M) (i : TySubst) (n : Nat) :
    ∀ (env : InstEnv) (t t' : Term), Decls.WT T t → instAux i n env t = .ok t' →
      Correct M i env t t' := by
  induction n with
  | zero => intro env t t' _ e; simp [instAux] at e
  | succ n ih =>
    intro env t t' ht e
    cases ht with
    | var x hty =>
      rename_i ty
      simp only [instAux] at e
      split at e
      · rename_i hl
        cases e
        refine ⟨rfl, ?_, ?_⟩
        · intro v hv
          have : (x, ty) = v := by simpa [freeIn] using hv
          subst this; exact hl
        · intro δ ρ ρ' hρ
          simp only [typeOf, Term.eval, ite_true]
          exact hρ x ty (by simp [freeIn])
      · cases e
    | const j hc hty =>
      rename_i c σ
      cases e
      refine ⟨rfl, fun v hv => by simp [freeIn] at hv, ?_⟩
      intro δ ρ ρ' _
      simp only [typeOf, Term.eval, ite_true]
      -- both sides are the value of the constant at its generic type
      obtain ⟨k, hk⟩ := Ty.subst_comp i j
      refine (const_heq M c δ (hk σ)).trans ?_
      refine (hM.uniform c σ hc k δ (fun a => (Ty.lookup j a).den M.ty (δ.subst M.ty i))
        fun a _ => ?_).trans (hM.uniform c σ hc j _ _ fun a _ => rfl).symm
      have : (Ty.lookup j a).subst i = Ty.lookup k a := hk (.var a)
      rw [← this, Ty.den_subst]
    | comb hf hx htf htx =>
      rename_i f x a b
      simp only [instAux] at e
      split at e
      · cases e
      rename_i f' ef
      split at e
      · cases e
      rename_i x' ex
      cases e
      have cf := ih env f f' hf ef
      have cx := ih env x x' hx ex
      have tf' : f'.typeOf = .fn (a.subst i) (b.subst i) := by rw [cf.type, htf]; rfl
      refine ⟨by simp only [typeOf, tf', htf], ?_, ?_⟩
      · intro v hv
        simp only [freeIn, Bool.or_eq_true] at hv
        exact hv.elim (cf.noClash v) (cx.noClash v)
      · intro δ ρ ρ' hρ
        have vf := cf.value δ ρ ρ' fun x τ h => hρ x τ (by simp [freeIn, h])
        have vx := cx.value δ ρ ρ' fun x τ h => hρ x τ (by simp [freeIn, h])
        have tb : (Term.comb f x).typeOf = b := by simp only [typeOf, htf]
        rw [htf] at vf
        rw [htx] at vx
        refine (eval_type_heq M _ ρ (congrArg (Ty.subst i) tb)).trans
          (HEq.trans ?_ (eval_type_heq M _ ρ' tb).symm)
        rw [eval_comb M _ _ ρ (cx.type.trans (congrArg (Ty.subst i) htx)), eval_comb M _ _ ρ' htx]
        exact app_heq (Ty.den_subst _ _ _ _) (Ty.den_subst _ _ _ _) vf vx
    | abs y hty hs =>
      rename_i ty s
      simp only [instAux] at e
      split at e
      · rename_i s' es
        cases e
        exact (ih _ s s' hs es).abs
      · split at e
        · cases e
        have hz := freshFor_not_mem (s.frees.map fun v => (v.1, v.2.subst i)) (ty.subst i) y
        generalize instAux.freshFor (s.frees.map fun v => (v.1, v.2.subst i)) (ty.subst i) y = z
          at hz e
        split at e
        · rename_i s' es
          cases e
          -- `z` is distinct from all instantiated free variables of the body
          have hfr : ∀ v : String × Ty, freeIn v s = true → (v.1, v.2.subst i) ≠ (z, ty.subst i) :=
            fun v hv e' => hz (e' ▸ List.mem_map.2 ⟨v, mem_frees.2 hv, rfl⟩)
          have hzs : freeIn (z, ty) s = false :=
            Bool.eq_false_iff.2 fun h => hfr _ h rfl
          have hty1 : (renameFree (y, ty) z s).typeOf = s.typeOf :=
            typeOf_vsubst (by simp [typeOf]) s
          have hwt : Decls.WT T (renameFree (y, ty) z s) :=
            hs.vsubst (by
              intro p hp
              rw [List.mem_singleton] at hp
              subst hp
              exact ⟨.var z hty, rfl⟩)
          have c := (ih _ _ s' hwt es).abs
          refine ⟨by rw [c.type]; simp only [typeOf, hty1], ?_, ?_⟩
          · intro v hv
            simp only [freeIn, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hv
            refine c.noClash v ?_
            have h1 : freeIn v (renameFree (y, ty) z s) = true :=
              freeIn_renameFree.2 (.inr ⟨hv.2, Ne.symm hv.1⟩)
            have h2 : (z, ty) ≠ v := by
              rintro rfl
              exact hfr _ hv.2 rfl
            simp [freeIn, h1, h2]
          · intro δ ρ ρ' hρ
            have v := c.value δ ρ ρ' fun x τ h => by
              simp only [freeIn, Bool.and_eq_true, Bool.not_eq_true',
                decide_eq_false_iff_not] at h
              refine hρ x τ ?_
              rcases freeIn_renameFree.1 h.2 with ⟨_, h'⟩ | ⟨h1, h2⟩
              · exact absurd h'.symm h.1
              · simp [freeIn, h1, Ne.symm h2]
            have tb : (Term.abs z ty (renameFree (y, ty) z s)).typeOf = .fn ty s.typeOf := by
              simp only [typeOf, hty1]
            have v' := ((eval_type_heq M _ ρ (congrArg (Ty.subst i) tb)).symm.trans v).trans
              (eval_type_heq M _ ρ' tb)
            rwa [eval_abs_renameFree ρ' hs hzs] at v'
        · cases e

/-- The empty type substitution does nothing. -/
theorem eval_nil_heq (M : Interp) (t : Term) {δ δ' : TyVal} (hδ : δ' = δ) (ρ : Val M.ty δ)
    (ρ' : Val M.ty δ') {σ τ : Ty} (hτ : σ = τ)
    (hρ : ∀ x τ, freeIn (x, τ) t = true → HEq (ρ x τ) (ρ' x τ)) :
    HEq (t.eval M δ ρ σ) (t.eval M δ' ρ' τ) := by
  subst hδ hτ
  exact heq_of_eq (eval_congr (fun x τ h => eq_of_heq (hρ x τ h)) _)

theorem val_heq {I : TyInterp} {δ : TyVal} (ρ : Val I δ) (x : String) {σ τ : Ty} (h : σ = τ) :
    HEq (ρ x σ) (ρ x τ) := by subst h; rfl

end InstLemmas
open InstLemmas

theorem Term.eval_inst {T : Decls} {M : Interp} (hM : Model T M) {t t' : Term}
    (ht : Decls.WT T t) {i : TySubst} (e : inst i t = .ok t') {δ : TyVal}
    (ρ : Val M.ty δ) (ρ' : Val M.ty (δ.subst M.ty i))
    (hρ : ∀ x τ, freeIn (x, τ) t = true → HEq (ρ x (τ.subst i)) (ρ' x τ)) :
    HEq (t'.eval M δ ρ (t.typeOf.subst i)) (t.eval M (δ.subst M.ty i) ρ' t.typeOf) := by
  cases i with
  | nil =>
    cases e
    exact eval_nil_heq M t rfl ρ ρ' (Ty.subst_nil _) fun x τ h =>
      (val_heq ρ x (Ty.subst_nil τ).symm).trans (hρ x τ h)
  | cons p i => exact (instAux_correct hM _ _ [] t t' ht e).value δ ρ ρ' hρ

theorem Term.holds_inst {T : Decls} {M : Interp} (hM : Model T M) {t t' : Term}
    (ht : Decls.WT T t) (hb : t.typeOf = .bool) {i : TySubst} (e : inst i t = .ok t') {δ : TyVal}
    (ρ : Val M.ty δ) (ρ' : Val M.ty (δ.subst M.ty i))
    (hρ : ∀ x τ, HEq (ρ x (τ.subst i)) (ρ' x τ)) :
    t'.Holds M δ ρ ↔ t.Holds M (δ.subst M.ty i) ρ' := by
  have h := eval_inst hM ht e ρ ρ' fun x τ _ => hρ x τ
  rw [hb] at h
  exact iff_of_eq (eq_of_heq h)

/-- Every member of the original list has an instance in the instantiated list. -/
theorem Term.instList_mem {i : TySubst} {Γ Γ' : List Term} (e : instList i Γ = some Γ') :
    ∀ h ∈ Γ, ∃ h' ∈ Γ', inst i h = .ok h' := by
  induction Γ generalizing Γ' with
  | nil => intro h hm; cases hm
  | cons t ts ih =>
    simp only [instList] at e
    split at e
    · rename_i t' ts' et ets
      cases e
      intro h hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact ⟨t', List.mem_cons_self, et⟩
      · obtain ⟨h', hm', e'⟩ := ih ets h hm
        exact ⟨h', List.mem_cons_of_mem _ hm', e'⟩
    · cases e

theorem Valid.instType {T : Decls} {M : Interp} (hM : Model T M) {i : TySubst}
    {Γ Γ' : List Term} {φ φ' : Term}
    (hφ : Decls.WT T φ ∧ φ.typeOf = .bool) (hΓ : ∀ h ∈ Γ, Decls.WT T h ∧ h.typeOf = .bool)
    (eΓ : instList i Γ = some Γ') (eφ : inst i φ = .ok φ') (h : Valid M Γ φ) :
    Valid M Γ' φ' := by
  intro δ ρ hh
  let ρ' : Val M.ty (δ.subst M.ty i) := fun x τ =>
    cast (congrArg HolType.carrier (Ty.den_subst M.ty δ i τ)) (ρ x (τ.subst i))
  have hρ : ∀ x τ, HEq (ρ x (τ.subst i)) (ρ' x τ) := fun x τ => (cast_heq _ _).symm
  refine (holds_inst hM hφ.1 hφ.2 eφ ρ ρ' hρ).2 (h _ ρ' fun g hg => ?_)
  obtain ⟨g', hg', eg⟩ := instList_mem eΓ g hg
  exact (holds_inst hM (hΓ g hg).1 (hΓ g hg).2 eg ρ ρ' hρ).1 (hh g' hg')

end HOL
