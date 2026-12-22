import HOL.Spec.Theory
/- Typing metatheory: the syntactic operations and the rules preserve well-typedness. -/
namespace HOL
open Term

/-! ### Type substitution -/

mutual
theorem Ty.subst_nil : (τ : Ty) → τ.subst [] = τ
  | .var _ => rfl
  | .bool => rfl
  | .fn a b => by simp only [Ty.subst, Ty.subst_nil a, Ty.subst_nil b]
  | .app _ l => by simp only [Ty.subst, Ty.substList_nil l]
theorem Ty.substList_nil : (l : List Ty) → Ty.substList [] l = l
  | [] => rfl
  | t :: ts => by simp only [Ty.substList, Ty.subst_nil t, Ty.substList_nil ts]
end

theorem Ty.length_substList (i : TySubst) (l : List Ty) :
    (Ty.substList i l).length = l.length := by
  induction l with
  | nil => rfl
  | cons t ts ih => simp only [Ty.substList, List.length_cons, ih]

/-- The composition of two type substitutions: first `j`, then `i`. -/
def Ty.compSubst (i j : TySubst) : TySubst := j.map (fun p => (p.1.subst i, p.2)) ++ i

theorem Ty.lookup_compSubst (i j : TySubst) (v : String) :
    Ty.lookup (Ty.compSubst i j) v = (Ty.lookup j v).subst i := by
  induction j with
  | nil => rfl
  | cons p j ih =>
    obtain ⟨t, w⟩ := p
    by_cases h : w = v
    · simp [Ty.compSubst, Ty.lookup, h]
    · simpa [Ty.compSubst, Ty.lookup, h] using ih

mutual
theorem Ty.subst_compSubst (i j : TySubst) :
    (τ : Ty) → (τ.subst j).subst i = τ.subst (Ty.compSubst i j)
  | .var v => by simp only [Ty.subst, Ty.lookup_compSubst]
  | .bool => rfl
  | .fn a b => by simp only [Ty.subst, Ty.subst_compSubst i j a, Ty.subst_compSubst i j b]
  | .app _ l => by simp only [Ty.subst, Ty.substList_compSubst i j l]
theorem Ty.substList_compSubst (i j : TySubst) :
    (l : List Ty) → Ty.substList i (Ty.substList j l) = Ty.substList (Ty.compSubst i j) l
  | [] => rfl
  | t :: ts => by
    simp only [Ty.substList, Ty.subst_compSubst i j t, Ty.substList_compSubst i j ts]
end

/-- Type substitutions compose. -/
theorem Ty.subst_comp (i j : TySubst) : ∃ k : TySubst, ∀ τ : Ty,
    (τ.subst j).subst i = τ.subst k := ⟨Ty.compSubst i j, Ty.subst_compSubst i j⟩

/-! ### α-equivalence -/

/-- Environments whose entries are pairs of identical variables relate every
variable to itself. -/
theorem Term.AlphaVar.refl {env : List ((String × Ty) × (String × Ty))}
    (h : ∀ p ∈ env, p.1 = p.2) (v : String × Ty) : AlphaVar env v v := by
  induction env with
  | nil => exact .nil v
  | cons p env ih =>
    obtain ⟨a, b⟩ := p
    have hab : a = b := h (a, b) List.mem_cons_self
    subst hab
    by_cases hv : v = a
    · subst hv; exact .hit _ _ _
    · exact .skip hv hv (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem Term.AlphaEnv.refl (t : Term) : ∀ {env : List ((String × Ty) × (String × Ty))},
    (∀ p ∈ env, p.1 = p.2) → AlphaEnv env t t := by
  induction t with
  | var x ty => exact fun h => .var (AlphaVar.refl h _)
  | const c ty => exact fun _ => .const c ty
  | comb s t ihs iht => exact fun h => .comb (ihs h) (iht h)
  | abs x ty t ih =>
    refine fun h => .abs (ih fun p hp => ?_)
    rcases List.mem_cons.1 hp with rfl | hp
    · rfl
    · exact h p hp

theorem Term.Alpha.refl (t : Term) : Alpha t t :=
  AlphaEnv.refl t fun _ hp => nomatch hp

/-- Environments built by `AlphaEnv` pair variables of the same type. -/
theorem Term.AlphaVar.snd_eq {env : List ((String × Ty) × (String × Ty))} {v w : String × Ty}
    (h : AlphaVar env v w) (henv : ∀ p ∈ env, p.1.2 = p.2.2) : v.2 = w.2 := by
  induction h with
  | nil v => rfl
  | hit v w env => exact henv (v, w) List.mem_cons_self
  | skip _ _ _ ih => exact ih fun p hp => henv p (List.mem_cons_of_mem _ hp)

/-- Pushing binders of equal type preserves the invariant of `AlphaVar.snd_eq`. -/
theorem Term.alphaEnv_cons {env : List ((String × Ty) × (String × Ty))}
    (henv : ∀ p ∈ env, p.1.2 = p.2.2) (x y : String) (ty : Ty) :
    ∀ p ∈ ((x, ty), (y, ty)) :: env, p.1.2 = p.2.2 := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · rfl
  · exact henv p hp

theorem Term.AlphaEnv.typeOf_eq {env : List ((String × Ty) × (String × Ty))} {s t : Term}
    (h : AlphaEnv env s t) (henv : ∀ p ∈ env, p.1.2 = p.2.2) : s.typeOf = t.typeOf := by
  induction h with
  | var h => exact h.snd_eq henv
  | const c ty => rfl
  | comb _ _ ihs _ => simp only [typeOf, ihs henv]
  | abs _ ih => simp only [typeOf, ih (alphaEnv_cons henv _ _ _)]

theorem Term.Alpha.typeOf_eq {s t} (h : Alpha s t) : s.typeOf = t.typeOf :=
  AlphaEnv.typeOf_eq h fun _ hp => nomatch hp

/-! ### Free variables and variants -/

theorem Term.length_lt_nameBound {x : String} {ty : Ty} {t : Term}
    (h : freeIn (x, ty) t = true) : x.length < nameBound t := by
  induction t with
  | var y ty' =>
    have h' : (y, ty') = (x, ty) := by simpa only [freeIn, decide_eq_true_eq] using h
    cases h'
    exact Nat.lt_succ_self _
  | const c ty' => simp [freeIn] at h
  | comb s t ihs iht =>
    simp only [freeIn, Bool.or_eq_true] at h
    simp only [nameBound]
    rcases h with h | h
    · have := ihs h; omega
    · have := iht h; omega
  | abs y ty' t ih =>
    simp only [freeIn, Bool.and_eq_true] at h
    exact ih h.2

/-- Each step of `variantAux` lengthens the name, so enough fuel guarantees freshness. -/
theorem Term.variantAux_not_free (avoid : Term) (ty : Ty) (n : Nat) : ∀ x : String,
    nameBound avoid ≤ n + x.length → freeIn (variantAux avoid ty n x, ty) avoid = false := by
  induction n with
  | zero =>
    intro x hx
    refine Bool.eq_false_iff.2 fun h => ?_
    have := length_lt_nameBound h
    simp only [variantAux] at this
    omega
  | succ n ih =>
    intro x hx
    by_cases h : freeIn (x, ty) avoid = true
    · simp only [variantAux, h, ite_true]
      refine ih _ ?_
      have : ("'" : String).length = 1 := rfl
      rw [String.length_append]
      omega
    · simp only [variantAux, h, ite_false, Bool.false_eq_true]

/-- `variant` returns a name that is not free. -/
theorem Term.variant_not_free (avoid : Term) (x : String) (ty : Ty) :
    freeIn (variant avoid x ty, ty) avoid = false :=
  variantAux_not_free avoid ty _ x (by omega)

theorem Term.mem_frees {v : String × Ty} {t : Term} : v ∈ t.frees ↔ freeIn v t = true := by
  induction t with
  | var x ty => simp only [frees, freeIn, List.mem_singleton, decide_eq_true_eq, eq_comm (a := v)]
  | const c ty => simp [frees, freeIn]
  | comb s t ihs iht => simp only [frees, freeIn, List.mem_append, Bool.or_eq_true, ihs, iht]
  | abs x ty t ih =>
    simp only [frees, freeIn, List.mem_filter, ih, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not, ne_eq, eq_comm (a := v), and_comm]

/-! ### Term substitution -/

theorem Term.lookup_nil (x : String) (ty : Ty) : lookup [] x ty = .var x ty := rfl

/-- The result of a lookup is the variable itself or an image of that variable. -/
theorem Term.lookup_eq_or_mem (θ : TmSubst) (x : String) (ty : Ty) :
    lookup θ x ty = .var x ty ∨ (lookup θ x ty, (x, ty)) ∈ θ := by
  induction θ with
  | nil => exact .inl rfl
  | cons p θ ih =>
    obtain ⟨t, v⟩ := p
    by_cases h : v = (x, ty)
    · subst h; right; simp [lookup]
    · simp only [lookup, h, ite_false]
      exact ih.imp id (List.mem_cons_of_mem _)

/-- Shape of a substitution instance of an abstraction: unchanged, or the body is
substituted under a binder of the same type, using entries of `θ` and possibly
one variable renaming the old binder. -/
theorem Term.vsubst_abs_shape (θ : TmSubst) (x : String) (ty : Ty) (s : Term) :
    vsubst θ (.abs x ty s) = .abs x ty s ∨
    ∃ y θ', vsubst θ (.abs x ty s) = .abs y ty (vsubst θ' s) ∧
      ∀ p ∈ θ', p ∈ θ ∨ p = (.var y ty, (x, ty)) := by
  have hf : ∀ p ∈ θ.filter (fun p => decide (p.2 ≠ (x, ty))), p ∈ θ :=
    fun p hp => (List.mem_filter.1 hp).1
  simp only [vsubst]
  split
  · exact .inl rfl
  · right
    split
    · refine ⟨_, _, rfl, fun p hp => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact .inr rfl
      · exact .inl (hf p hp)
    · exact ⟨x, _, rfl, fun p hp => .inl (hf p hp)⟩

theorem Term.typeOf_vsubst {θ : TmSubst} (hθ : ∀ p ∈ θ, p.1.typeOf = p.2.2) (t : Term) :
    (vsubst θ t).typeOf = t.typeOf := by
  induction t generalizing θ with
  | var x ty =>
    rcases lookup_eq_or_mem θ x ty with h | h
    · simp only [vsubst, h]
    · exact hθ _ h
  | const c ty => rfl
  | comb s t ihs _ => simp only [vsubst, typeOf, ihs hθ]
  | abs x ty s ih =>
    rcases vsubst_abs_shape θ x ty s with h | ⟨y, θ', h, hθ'⟩
    · rw [h]
    · rw [h]
      simp only [typeOf]
      rw [ih fun p hp => ?_]
      rcases hθ' p hp with hp | rfl
      · exact hθ p hp
      · rfl

/-- Substituting terms of size one preserves size. -/
theorem Term.size_vsubst {θ : TmSubst} (hθ : ∀ p ∈ θ, p.1.size = 1) (t : Term) :
    (vsubst θ t).size = t.size := by
  induction t generalizing θ with
  | var x ty =>
    rcases lookup_eq_or_mem θ x ty with h | h
    · simp only [vsubst, h]
    · exact hθ _ h
  | const c ty => rfl
  | comb s t ihs iht => simp only [vsubst, size, ihs hθ, iht hθ]
  | abs x ty s ih =>
    rcases vsubst_abs_shape θ x ty s with h | ⟨y, θ', h, hθ'⟩
    · rw [h]
    · rw [h]
      simp only [size]
      rw [ih fun p hp => ?_]
      rcases hθ' p hp with hp | rfl
      · exact hθ p hp
      · rfl

theorem Term.size_renameFree (v z t) : (renameFree v z t).size = t.size := by
  refine size_vsubst (fun p hp => ?_) t
  rw [List.mem_singleton.1 hp]
  rfl

theorem Term.typeOf_renameFree (v z t) : (renameFree v z t).typeOf = t.typeOf := by
  refine typeOf_vsubst (fun p hp => ?_) t
  rw [List.mem_singleton.1 hp]
  rfl

theorem Term.typeOf_mkEq (s t : Term) : (mkEq s t).typeOf = .bool := rfl

/-- Members of `instList i Γ` are instances of members of `Γ`. -/
theorem Term.mem_instList {i : TySubst} {Γ Γ' : List Term} (h : instList i Γ = some Γ')
    {t' : Term} (ht' : t' ∈ Γ') : ∃ t ∈ Γ, inst i t = .ok t' := by
  induction Γ generalizing Γ' with
  | nil =>
    cases h
    cases ht'
  | cons t ts ih =>
    simp only [instList] at h
    split at h
    · rename_i u us hu hus
      cases h
      rcases List.mem_cons.1 ht' with rfl | ht'
      · exact ⟨t, List.mem_cons_self, hu⟩
      · obtain ⟨s, hs, e⟩ := ih hus ht'
        exact ⟨s, List.mem_cons_of_mem _ hs, e⟩
    · cases h

namespace Decls

/-! ### Well-formed types and well-typed terms -/

theorem wfTy_lookup {T : Decls} {i : TySubst} (hi : OkTySubst T i) (v : String) :
    T.wfTy (Ty.lookup i v) := by
  induction i with
  | nil => simp only [Ty.lookup, Decls.wfTy]
  | cons p i ih =>
    simp only [Ty.lookup]
    split
    · exact hi p List.mem_cons_self
    · exact ih fun q hq => hi q (List.mem_cons_of_mem _ hq)

mutual
theorem wfTy_substAux {T : Decls} {i : TySubst} (hi : OkTySubst T i) :
    (τ : Ty) → T.wfTy τ = true → T.wfTy (τ.subst i) = true
  | .var v, _ => wfTy_lookup hi v
  | .bool, _ => by simp only [Ty.subst, Decls.wfTy]
  | .fn a b, h => by
    simp only [Decls.wfTy, Ty.subst, Bool.and_eq_true] at h ⊢
    exact ⟨wfTy_substAux hi a h.1, wfTy_substAux hi b h.2⟩
  | .app c l, h => by
    simp only [Decls.wfTy, Ty.subst, Bool.and_eq_true, Ty.length_substList] at h ⊢
    exact ⟨h.1, wfTyList_subst hi l h.2⟩
theorem wfTyList_subst {T : Decls} {i : TySubst} (hi : OkTySubst T i) :
    (l : List Ty) → T.wfTyList l = true → T.wfTyList (Ty.substList i l) = true
  | [], _ => by simp only [Ty.substList, wfTyList]
  | t :: ts, h => by
    simp only [wfTyList, Ty.substList, Bool.and_eq_true] at h ⊢
    exact ⟨wfTy_substAux hi t h.1, wfTyList_subst hi ts h.2⟩
end

theorem wfTy_subst {T : Decls} {i : TySubst} (hi : OkTySubst T i) {τ : Ty} (h : T.wfTy τ) :
    T.wfTy (τ.subst i) := wfTy_substAux hi τ h

theorem wfTy_fn {T : Decls} {a b : Ty} : T.wfTy (.fn a b) = true ↔ T.wfTy a ∧ T.wfTy b := by
  simp only [Decls.wfTy, Bool.and_eq_true]

theorem wfTy_bool {T : Decls} : T.wfTy .bool = true := by simp only [Decls.wfTy]

theorem wfTyList_vars (T : Decls) (vs : List String) : T.wfTyList (vs.map .var) = true := by
  induction vs with
  | nil => simp only [List.map_nil, wfTyList]
  | cons v vs ih => simp only [List.map_cons, wfTyList, Decls.wfTy, ih, Bool.and_self]

theorem typeOf_comb {s t : Term} {a b : Ty} (h : s.typeOf = .fn a b) :
    (Term.comb s t).typeOf = b := by simp only [typeOf, h]

theorem WT.wfTy {T : Decls} {t : Term} (h : WT T t) : T.wfTy t.typeOf := by
  induction h with
  | var _ h => exact h
  | const _ _ h => exact h
  | comb _ _ hs _ ihs _ =>
    rw [typeOf_comb hs]
    rw [hs] at ihs
    exact (wfTy_fn.1 ihs).2
  | abs _ h _ ih => exact wfTy_fn.2 ⟨h, ih⟩

/-- Inversion for applications. -/
theorem WT.of_comb {T : Decls} {s t : Term} (h : WT T (.comb s t)) :
    WT T s ∧ WT T t ∧ s.typeOf = .fn t.typeOf (Term.comb s t).typeOf := by
  cases h with
  | comb hs ht e e' => exact ⟨hs, ht, by rw [typeOf_comb e, e', e]⟩

/-- Inversion for abstractions. -/
theorem WT.of_abs {T : Decls} {x : String} {ty : Ty} {t : Term} (h : WT T (.abs x ty t)) :
    T.wfTy ty ∧ WT T t := by
  cases h with
  | abs _ h ht => exact ⟨h, ht⟩

/-- A constant at its generic type is well typed. -/
theorem WT.const_generic {T : Decls} {c : String} {σ : Ty} (hc : (c, σ) ∈ T.tmConsts)
    (hσ : T.wfTy σ) : WT T (.const c σ) := by
  have h := WT.const (T := T) (c := c) (σ := σ) [] hc (by rwa [Ty.subst_nil])
  rwa [Ty.subst_nil] at h

theorem WT.vsubst {T : Decls} {θ : TmSubst} (hθ : OkSubst T θ) {t : Term} (h : WT T t) :
    WT T (Term.vsubst θ t) := by
  induction h generalizing θ with
  | @var x ty h =>
    rcases lookup_eq_or_mem θ x ty with e | e
    · simp only [Term.vsubst, e]
      exact .var x h
    · exact (hθ _ e).1
  | const i hc h => exact .const i hc h
  | comb _ _ hs ht ihs iht =>
    have hty : ∀ p ∈ θ, p.1.typeOf = p.2.2 := fun p hp => (hθ p hp).2
    exact .comb (ihs hθ) (iht hθ) ((typeOf_vsubst hty _).trans hs) ((typeOf_vsubst hty _).trans ht)
  | @abs x ty t h ht ih =>
    rcases vsubst_abs_shape θ x ty t with e | ⟨y, θ', e, hθ'⟩
    · rw [e]
      exact .abs x h ht
    · rw [e]
      refine .abs y h (ih fun p hp => ?_)
      rcases hθ' p hp with hp | rfl
      · exact hθ p hp
      · exact ⟨.var y h, rfl⟩

theorem WT.renameFree {T : Decls} {x : String} {ty : Ty} (h : T.wfTy ty) (z : String) {t : Term}
    (ht : WT T t) : WT T (Term.renameFree (x, ty) z t) := by
  refine WT.vsubst (fun p hp => ?_) ht
  rw [List.mem_singleton.1 hp]
  exact ⟨.var z h, rfl⟩

theorem WT.alphaEnv {T : Decls} {env : List ((String × Ty) × (String × Ty))} {s t : Term}
    (h : AlphaEnv env s t) (henv : ∀ p ∈ env, p.1.2 = p.2.2) (hs : WT T s) : WT T t := by
  induction h with
  | @var env x y a b h =>
    have e : a = b := h.snd_eq henv
    subst e
    cases hs with
    | var _ h => exact .var y h
  | const c ty => exact hs
  | comb h h' ihs iht =>
    cases hs with
    | comb hs ht e e' =>
      exact .comb (ihs henv hs) (iht henv ht) ((h.typeOf_eq henv).symm.trans e)
        ((h'.typeOf_eq henv).symm.trans e')
  | abs _ ih =>
    cases hs with
    | abs _ h hs => exact .abs _ h (ih (alphaEnv_cons henv _ _ _) hs)

theorem WT.alpha {T : Decls} {s t : Term} (hs : WT T s) (h : Alpha s t) : WT T t :=
  WT.alphaEnv h (fun _ hp => nomatch hp) hs

/-- The recursive part of `inst` preserves typing, whatever the environment and fuel. -/
theorem WT.instAux {T : Decls} {i : TySubst} (hi : OkTySubst T i) (n : Nat) :
    ∀ {env : InstEnv} {t t' : Term}, WT T t → Term.instAux i n env t = .ok t' →
      WT T t' ∧ t'.typeOf = t.typeOf.subst i := by
  induction n with
  | zero =>
    intro env t t' _ e
    simp only [Term.instAux] at e
    cases e
  | succ n ih =>
    intro env t t' h e
    cases h with
    | var x h =>
      simp only [Term.instAux] at e
      split at e
      · cases e
        exact ⟨.var x (wfTy_subst hi h), rfl⟩
      · cases e
    | @const c σ j hc h =>
      simp only [Term.instAux] at e
      cases e
      have hw := wfTy_subst hi h
      rw [Ty.subst_compSubst] at hw
      refine ⟨?_, rfl⟩
      rw [Ty.subst_compSubst]
      exact .const _ hc hw
    | @comb s t a b hs ht es et =>
      simp only [Term.instAux] at e
      split at e
      · cases e
      · rename_i s' hs'
        split at e
        · cases e
        · rename_i u' hu'
          cases e
          obtain ⟨ws, ts⟩ := ih hs hs'
          obtain ⟨wt, tt⟩ := ih ht hu'
          rw [es, Ty.subst] at ts
          rw [et] at tt
          exact ⟨.comb ws wt ts tt, by rw [typeOf_comb ts, typeOf_comb es]⟩
    | @abs y ty t h ht =>
      simp only [Term.instAux] at e
      split at e
      · rename_i u hu
        cases e
        obtain ⟨w, tt⟩ := ih ht hu
        exact ⟨.abs y (wfTy_subst hi h) w, by simp only [typeOf, tt, Ty.subst]⟩
      · split at e
        · cases e
        · split at e
          · rename_i u hu
            cases e
            obtain ⟨w, tt⟩ := ih (WT.renameFree h _ ht) hu
            rw [typeOf_renameFree] at tt
            exact ⟨.abs _ (wfTy_subst hi h) w, by simp only [typeOf, tt, Ty.subst]⟩
          · cases e

theorem WT.inst {T : Decls} {i : TySubst} (hi : OkTySubst T i) {t t' : Term} (h : WT T t)
    (e : Term.inst i t = .ok t') : WT T t' ∧ t'.typeOf = t.typeOf.subst i := by
  cases i with
  | nil =>
    cases e
    exact ⟨h, (Ty.subst_nil _).symm⟩
  | cons p i => exact WT.instAux hi _ h e

theorem eq_mem_tmConsts (T : Decls) :
    ("=", Ty.fn (.var "A") (.fn (.var "A") .bool)) ∈ T.tmConsts :=
  List.mem_append_right _ (List.mem_singleton.2 rfl)

theorem WT.eqConst {T : Decls} {ty : Ty} (h : T.wfTy ty) : WT T (Term.eqConst ty) :=
  WT.const [(ty, "A")] (eq_mem_tmConsts T) (wfTy_fn.2 ⟨h, wfTy_fn.2 ⟨h, wfTy_bool⟩⟩)

theorem WT.mkEq {T : Decls} {s t : Term} (hs : WT T s) (ht : WT T t)
    (h : t.typeOf = s.typeOf) : WT T (Term.mkEq s t) :=
  .comb (.comb (WT.eqConst hs.wfTy) hs rfl rfl) ht rfl h

theorem WT.of_mkEq {T : Decls} {s t : Term} (h : WT T (Term.mkEq s t)) :
    WT T s ∧ WT T t ∧ t.typeOf = s.typeOf := by
  obtain ⟨h₁, ht, e⟩ := h.of_comb
  injection e with e _
  exact ⟨h₁.of_comb.2.1, ht, e.symm⟩

/-! ### Monotonicity in the theory -/

theorem tyConsts_mono {T T' : Decls} (h : T <:+ T') {p} (hp : p ∈ T.tyConsts) :
    p ∈ T'.tyConsts := by
  obtain ⟨d, hd, hp⟩ := List.mem_flatMap.1 hp
  exact List.mem_flatMap.2 ⟨d, h.subset hd, hp⟩

theorem tmConsts_mono {T T' : Decls} (h : T <:+ T') {p} (hp : p ∈ T.tmConsts) :
    p ∈ T'.tmConsts := by
  rcases List.mem_append.1 hp with hp | hp
  · obtain ⟨d, hd, hp⟩ := List.mem_flatMap.1 hp
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨d, h.subset hd, hp⟩)
  · exact List.mem_append_right _ hp

theorem axioms_mono {T T' : Decls} (h : T <:+ T') {φ} (hφ : φ ∈ T.axioms) :
    φ ∈ T'.axioms := by
  obtain ⟨d, hd, hφ⟩ := List.mem_flatMap.1 hφ
  exact List.mem_flatMap.2 ⟨d, h.subset hd, hφ⟩

mutual
theorem wfTy_monoAux {T T' : Decls} (h : T <:+ T') :
    (τ : Ty) → T.wfTy τ = true → T'.wfTy τ = true
  | .var _, _ => by simp only [Decls.wfTy]
  | .bool, _ => wfTy_bool
  | .fn a b, hτ =>
    wfTy_fn.2 ⟨wfTy_monoAux h a (wfTy_fn.1 hτ).1, wfTy_monoAux h b (wfTy_fn.1 hτ).2⟩
  | .app c l, hτ => by
    simp only [Decls.wfTy, Bool.and_eq_true, decide_eq_true_eq] at hτ ⊢
    exact ⟨tyConsts_mono h hτ.1, wfTyList_mono h l hτ.2⟩
theorem wfTyList_mono {T T' : Decls} (h : T <:+ T') :
    (l : List Ty) → T.wfTyList l = true → T'.wfTyList l = true
  | [], _ => by simp only [wfTyList]
  | t :: ts, hl => by
    simp only [wfTyList, Bool.and_eq_true] at hl ⊢
    exact ⟨wfTy_monoAux h t hl.1, wfTyList_mono h ts hl.2⟩
end

theorem wfTy.mono {T T' : Decls} (h : T <:+ T') {τ : Ty} (hτ : T.wfTy τ) : T'.wfTy τ :=
  wfTy_monoAux h τ hτ

theorem WT.mono {T T' : Decls} (h : T <:+ T') {t : Term} (ht : WT T t) : WT T' t := by
  induction ht with
  | var x hw => exact .var x (wfTy.mono h hw)
  | const i hc hw => exact .const i (tmConsts_mono h hc) (wfTy.mono h hw)
  | comb _ _ e e' ihs iht => exact .comb ihs iht e e'
  | abs x hw _ ih => exact .abs x (wfTy.mono h hw) ih

theorem Derives.mono {T T' : Decls} (h : T <:+ T') {Γ : List Term} {φ : Term}
    (d : Derives T Γ φ) : Derives T' Γ φ := by
  induction d with
  | refl ht => exact .refl (ht.mono h)
  | trans _ _ a ih₁ ih₂ => exact .trans ih₁ ih₂ a
  | mkComb _ _ e e' ih₁ ih₂ => exact .mkComb ih₁ ih₂ e e'
  | abs x ty hw _ hf ih => exact .abs x ty (wfTy.mono h hw) ih hf
  | beta hw ht => exact .beta (wfTy.mono h hw) (ht.mono h)
  | assume ht e => exact .assume (ht.mono h) e
  | eqMp _ _ a ih₁ ih₂ => exact .eqMp ih₁ ih₂ a
  | deductAntisym _ _ ih₁ ih₂ => exact .deductAntisym ih₁ ih₂
  | inst θ hθ _ ih => exact .inst θ (fun p hp => ⟨(hθ p hp).1.mono h, (hθ p hp).2⟩) ih
  | instType i hi _ e e' ih =>
    exact .instType i (fun p hp => wfTy.mono h (hi p hp)) ih e e'
  | ax hφ => exact .ax (axioms_mono h hφ)
  | weaken _ hs hw ih => exact .weaken ih hs fun t ht => ⟨(hw t ht).1.mono h, (hw t ht).2⟩

/-! ### Well-formed theories -/

/-- `Derives.wt`, relative to the well-typedness of the axioms. -/
theorem Derives.wt_of_axioms {T : Decls} (hax : ∀ φ ∈ T.axioms, WT T φ ∧ φ.typeOf = .bool)
    {Γ : List Term} {φ : Term} (d : Derives T Γ φ) :
    (WT T φ ∧ φ.typeOf = .bool) ∧ ∀ h ∈ Γ, WT T h ∧ h.typeOf = .bool := by
  -- hypotheses of a rule with two premises
  have happ : ∀ {Γ Δ : List Term}, (∀ h ∈ Γ, WT T h ∧ h.typeOf = .bool) →
      (∀ h ∈ Δ, WT T h ∧ h.typeOf = .bool) → ∀ h ∈ Γ ++ Δ, WT T h ∧ h.typeOf = .bool :=
    fun h₁ h₂ h hm => (List.mem_append.1 hm).elim (h₁ h) (h₂ h)
  have hnil : ∀ h ∈ ([] : List Term), WT T h ∧ h.typeOf = .bool := fun _ hm => nomatch hm
  induction d with
  | refl ht => exact ⟨⟨.mkEq ht ht rfl, rfl⟩, hnil⟩
  | trans _ _ a ih₁ ih₂ =>
    obtain ⟨hs, _, e₁⟩ := ih₁.1.1.of_mkEq
    obtain ⟨_, hu, e₂⟩ := ih₂.1.1.of_mkEq
    exact ⟨⟨.mkEq hs hu ((e₂.trans a.typeOf_eq.symm).trans e₁), rfl⟩, happ ih₁.2 ih₂.2⟩
  | mkComb _ _ ef ex ih₁ ih₂ =>
    obtain ⟨hf, hg, e₁⟩ := ih₁.1.1.of_mkEq
    obtain ⟨hx, hy, e₂⟩ := ih₂.1.1.of_mkEq
    have eg := e₁.trans ef
    refine ⟨⟨.mkEq (.comb hf hx ef ex) (.comb hg hy eg (e₂.trans ex)) ?_, rfl⟩, happ ih₁.2 ih₂.2⟩
    rw [typeOf_comb eg, typeOf_comb ef]
  | abs x ty hw _ _ ih =>
    obtain ⟨hs, ht, e⟩ := ih.1.1.of_mkEq
    exact ⟨⟨.mkEq (.abs x hw hs) (.abs x hw ht) (by simp only [typeOf, e]), rfl⟩, ih.2⟩
  | beta hw ht =>
    exact ⟨⟨.mkEq (.comb (.abs _ hw ht) (.var _ hw) rfl rfl) ht rfl, rfl⟩, hnil⟩
  | assume ht e =>
    refine ⟨⟨ht, e⟩, fun h hm => ?_⟩
    rw [List.mem_singleton.1 hm]
    exact ⟨ht, e⟩
  | eqMp _ _ a ih₁ ih₂ =>
    obtain ⟨_, hψ, e⟩ := ih₁.1.1.of_mkEq
    exact ⟨⟨hψ, (e.trans a.typeOf_eq).trans ih₂.1.2⟩, happ ih₁.2 ih₂.2⟩
  | deductAntisym _ _ ih₁ ih₂ =>
    exact ⟨⟨.mkEq ih₁.1.1 ih₂.1.1 (ih₂.1.2.trans ih₁.1.2.symm), rfl⟩,
      happ (fun h hm => ih₁.2 h (List.mem_cons_of_mem _ hm))
        (fun h hm => ih₂.2 h (List.mem_cons_of_mem _ hm))⟩
  | inst θ hθ _ ih =>
    have key : ∀ t, WT T t ∧ t.typeOf = .bool →
        WT T (Term.vsubst θ t) ∧ (Term.vsubst θ t).typeOf = .bool := fun t ht =>
      ⟨ht.1.vsubst hθ, (typeOf_vsubst (fun p hp => (hθ p hp).2) t).trans ht.2⟩
    refine ⟨key _ ih.1, fun h hm => ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hm
    exact key t (ih.2 t ht)
  | instType i hi _ e e' ih =>
    have key : ∀ t t', WT T t ∧ t.typeOf = .bool → Term.inst i t = .ok t' →
        WT T t' ∧ t'.typeOf = .bool := fun t t' ht et => by
      obtain ⟨w, ty⟩ := ht.1.inst hi et
      rw [ht.2, Ty.subst] at ty
      exact ⟨w, ty⟩
    refine ⟨key _ _ ih.1 e', fun h hm => ?_⟩
    obtain ⟨t, ht, et⟩ := mem_instList e hm
    exact key t h (ih.2 t ht) et
  | ax hφ => exact ⟨hax _ hφ, hnil⟩
  | weaken _ _ hw ih => exact ⟨ih.1, hw⟩

theorem mem_tmConsts_cons {d : Decl} {T : Decls} {p} :
    p ∈ Decls.tmConsts (d :: T) ↔ p ∈ d.tmConsts ∨ p ∈ T.tmConsts := by
  simp only [Decls.tmConsts, List.flatMap_cons, List.append_assoc, List.mem_append]

theorem mem_axioms_cons {d : Decl} {T : Decls} {φ} :
    φ ∈ Decls.axioms (d :: T) ↔ φ ∈ d.axioms ∨ φ ∈ T.axioms := by
  simp only [Decls.axioms, List.flatMap_cons, List.mem_append]

/-- The predicate of a type definition is a well-typed predicate on `repTy P`. -/
theorem typeDef_pred {T : Decls} {P x : Term} (h : WT T (.comb P x))
    (hb : (Term.comb P x).typeOf = .bool) :
    WT T P ∧ P.typeOf = .fn (Decl.repTy P) .bool ∧ T.wfTy (Decl.repTy P) := by
  obtain ⟨hP, _, e⟩ := h.of_comb
  rw [hb] at e
  have er : Decl.repTy P = x.typeOf := by simp only [Decl.repTy, e]
  have hw := hP.wfTy
  rw [e] at hw
  rw [er]
  exact ⟨hP, e, (wfTy_fn.1 hw).1⟩

/-- The type introduced by a type definition is well formed in the extended theory. -/
theorem wfTy_newTy (T : Decls) (n abs rep : String) (vs : List String) (P x : Term) :
    Decls.wfTy (.typeDef n abs rep vs P x :: T) (Decl.newTy n vs) = true := by
  simp only [Decl.newTy, Decls.wfTy, wfTyList_vars, Bool.and_true, decide_eq_true_eq,
    List.length_map]
  exact List.mem_flatMap.2 ⟨_, List.mem_cons_self, List.mem_singleton.2 rfl⟩

/-- Constants and axioms of a well-formed theory are well typed.  The two facts are
proved together, as type definitions depend on derivability in the smaller theory. -/
theorem Wf.wt {T : Decls} (h : Wf T) : (∀ p ∈ T.tmConsts, T.wfTy p.2) ∧
    (∀ φ ∈ T.axioms, WT T φ ∧ φ.typeOf = .bool) := by
  induction h with
  | nil =>
    refine ⟨fun p hp => ?_, fun _ hφ => nomatch hφ⟩
    have hp : p ∈ [("=", Ty.fn (.var "A") (.fn (.var "A") .bool))] := hp
    rw [List.mem_singleton.1 hp]
    simp only [Decls.wfTy, Bool.and_self]
  | @cons d T _ hd ih =>
    have hs : T <:+ d :: T := List.suffix_cons d T
    -- it suffices to consider what the new declaration contributes
    suffices hnew : (∀ p ∈ d.tmConsts, Decls.wfTy (d :: T) p.2) ∧
        ((∀ p ∈ d.tmConsts, Decls.wfTy (d :: T) p.2) →
          ∀ φ ∈ d.axioms, WT (d :: T) φ ∧ φ.typeOf = .bool) by
      refine ⟨fun p hp => ?_, fun φ hφ => ?_⟩
      · exact (mem_tmConsts_cons.1 hp).elim (hnew.1 p) fun hp => wfTy.mono hs (ih.1 p hp)
      · exact (mem_axioms_cons.1 hφ).elim (hnew.2 hnew.1 φ) fun hφ =>
          ⟨(ih.2 φ hφ).1.mono hs, (ih.2 φ hφ).2⟩
    -- the new constants are well typed at their generic types
    have hconst : ∀ {c σ}, (c, σ) ∈ d.tmConsts →
        (∀ p ∈ d.tmConsts, Decls.wfTy (d :: T) p.2) → WT (d :: T) (.const c σ) :=
      fun hc hw => .const_generic (mem_tmConsts_cons.2 (.inl hc)) (hw _ hc)
    cases d with
    | newType n k => exact ⟨fun _ hp => (nomatch hp), fun _ _ hφ => nomatch hφ⟩
    | newConst c ty =>
      refine ⟨fun p hp => ?_, fun _ _ hφ => nomatch hφ⟩
      rw [List.mem_singleton.1 hp]
      exact wfTy.mono hs hd.1
    | newAxiom ψ =>
      refine ⟨fun _ hp => (nomatch hp), fun _ φ hφ => ?_⟩
      rw [List.mem_singleton.1 hφ]
      exact ⟨hd.1.mono hs, hd.2⟩
    | constDef c r =>
      refine ⟨fun p hp => ?_, fun hw φ hφ => ?_⟩
      · rw [List.mem_singleton.1 hp]
        exact wfTy.mono hs hd.1.wfTy
      · rw [List.mem_singleton.1 hφ]
        exact ⟨.mkEq (hconst (List.mem_singleton.2 rfl) hw) (hd.1.mono hs) rfl, rfl⟩
    | typeDef n abs rep vs P x =>
      obtain ⟨_, _, _, _, _, _, _, _, _, hder⟩ := hd
      have hPx := (Derives.wt_of_axioms ih.2 hder).1
      obtain ⟨hP, eP, hr⟩ := typeDef_pred hPx.1 hPx.2
      have hr' := wfTy.mono hs hr
      have ha := wfTy_newTy T n abs rep vs P x
      refine ⟨fun p hp => ?_, fun hw φ hφ => ?_⟩
      · simp only [Decl.tmConsts, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact wfTy_fn.2 ⟨hr', ha⟩
        · exact wfTy_fn.2 ⟨ha, hr'⟩
      · have habs := hconst (c := abs) (List.mem_cons_self) hw
        have hrep := hconst (c := rep) (List.mem_cons_of_mem _ List.mem_cons_self) hw
        have hva := WT.var (T := .typeDef n abs rep vs P x :: T) "a" ha
        have hvr := WT.var (T := .typeDef n abs rep vs P x :: T) "r" hr'
        simp only [Decl.axioms, Decl.typeDefAxioms, List.mem_cons, List.not_mem_nil,
          or_false] at hφ
        rcases hφ with rfl | rfl
        · exact ⟨.mkEq (.comb habs (.comb hrep hva rfl rfl) rfl rfl) hva rfl, rfl⟩
        · refine ⟨.mkEq (.comb (hP.mono hs) hvr eP rfl)
            (.mkEq (.comb hrep (.comb habs hvr rfl rfl) rfl rfl) hvr rfl) ?_, rfl⟩
          rw [typeOf_comb eP, typeOf_mkEq]

/-- Generic types of constants are well formed and unique. -/
theorem Wf.tmConst_wfTy {T : Decls} (h : Wf T) {c σ} (hc : (c, σ) ∈ T.tmConsts) : T.wfTy σ :=
  h.wt.1 _ hc

/-- A new declaration introduces only fresh constants, each with a single type. -/
theorem OkDecl.tmConsts_fresh {T : Decls} {d : Decl} (hd : OkDecl T d) :
    (∀ p ∈ d.tmConsts, p.1 ∉ T.tmConsts.map Prod.fst) ∧
    (∀ p ∈ d.tmConsts, ∀ q ∈ d.tmConsts, p.1 = q.1 → p = q) := by
  cases d with
  | newType n k => exact ⟨fun _ hp => (nomatch hp), fun _ hp => nomatch hp⟩
  | newAxiom φ => exact ⟨fun _ hp => (nomatch hp), fun _ hp => nomatch hp⟩
  | newConst c ty =>
    refine ⟨fun p hp => ?_, fun p hp q hq _ => ?_⟩
    · rw [List.mem_singleton.1 hp]; exact hd.2
    · rw [List.mem_singleton.1 hp, List.mem_singleton.1 hq]
  | constDef c r =>
    refine ⟨fun p hp => ?_, fun p hp q hq _ => ?_⟩
    · rw [List.mem_singleton.1 hp]; exact hd.2.1
    · rw [List.mem_singleton.1 hp, List.mem_singleton.1 hq]
  | typeDef n abs rep vs P x =>
    obtain ⟨_, _, _, ha, hr, hne, _⟩ := hd
    simp only [Decl.tmConsts, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨fun p hp => ?_, fun p hp q hq e => ?_⟩
    · rcases hp with rfl | rfl
      · exact ha
      · exact hr
    · rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · rfl
      · exact absurd e hne
      · exact absurd e.symm hne
      · rfl

theorem Wf.tmConst_unique {T : Decls} (h : Wf T) {c σ σ'} (hc : (c, σ) ∈ T.tmConsts)
    (hc' : (c, σ') ∈ T.tmConsts) : σ = σ' := by
  induction h with
  | nil =>
    have hc : (c, σ) ∈ [("=", Ty.fn (.var "A") (.fn (.var "A") .bool))] := hc
    have hc' : (c, σ') ∈ [("=", Ty.fn (.var "A") (.fn (.var "A") .bool))] := hc'
    exact congrArg Prod.snd ((List.mem_singleton.1 hc).trans (List.mem_singleton.1 hc').symm)
  | cons _ hd ih =>
    obtain ⟨hfresh, huniq⟩ := OkDecl.tmConsts_fresh hd
    rcases mem_tmConsts_cons.1 hc with h | h <;> rcases mem_tmConsts_cons.1 hc' with h' | h'
    · exact congrArg Prod.snd (huniq _ h _ h' rfl)
    · exact (hfresh _ h (List.mem_map.2 ⟨_, h', rfl⟩)).elim
    · exact (hfresh _ h' (List.mem_map.2 ⟨_, h, rfl⟩)).elim
    · exact ih h h'

theorem Wf.axioms_wt {T : Decls} (h : Wf T) {φ} (hφ : φ ∈ T.axioms) :
    WT T φ ∧ φ.typeOf = .bool := h.wt.2 φ hφ

/-- Everything derivable is a sequent of well-typed formulas. -/
theorem Derives.wt {T : Decls} (hT : Wf T) {Γ : List Term} {φ : Term} (d : Derives T Γ φ) :
    (WT T φ ∧ φ.typeOf = .bool) ∧ ∀ h ∈ Γ, WT T h ∧ h.typeOf = .bool :=
  Derives.wt_of_axioms (fun _ => hT.axioms_wt) d

end Decls
end HOL
