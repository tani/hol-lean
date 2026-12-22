import HOL.Semantics.Soundness
import HOL.Spec.Standard
/-
Models extend along declarations; the standard theory has a model.

Constants are interpreted by a *generic value*, one for each generic type `σ`
and type valuation; the value at an instance `σ.subst i` is the generic value at
the valuation composed with `i` (`Interp.ofGen`).  This makes uniformity hold by
construction.  `Model.extend_core` packages the construction; each kind of
declaration then only has to supply generic values and check its own axioms.
-/
namespace HOL
open Term

/-! ### Heterogeneous equality -/

theorem heq_app {A A' B B' : HolType} (hA : A = A') (hB : B = B')
    {f : A.carrier → B.carrier} {f' : A'.carrier → B'.carrier} {x : A.carrier} {x' : A'.carrier}
    (hf : HEq f f') (hx : HEq x x') : HEq (f x) (f' x') := by
  subst hA hB; cases hf; cases hx; rfl

theorem heq_fun {A A' B B' : HolType} (hA : A = A') (hB : B = B')
    {f : A.carrier → B.carrier} {f' : A'.carrier → B'.carrier}
    (h : ∀ x x', HEq x x' → HEq (f x) (f' x')) : HEq f f' := by
  subst hA hB; exact heq_of_eq (funext fun x => eq_of_heq (h x x HEq.rfl))

theorem heq_default {A B : HolType} (h : A = B) : HEq A.default B.default := by
  subst h; rfl

/-! ### Types: variables, substitution, denotation -/

mutual
/-- The denotation of a type depends only on its type variables. -/
theorem Ty.den_congr (I : TyInterp) {δ δ' : TyVal} : ∀ (τ : Ty), (∀ a ∈ τ.vars, δ a = δ' a) →
    τ.den I δ = τ.den I δ'
  | .var v, h => h v (by simp [Ty.vars])
  | .bool, _ => rfl
  | .fn a b, h => by
    simp only [Ty.vars, List.mem_append] at h
    simp only [Ty.den]
    rw [Ty.den_congr I a fun x hx => h x (.inl hx), Ty.den_congr I b fun x hx => h x (.inr hx)]
  | .app c args, h => by
    simp only [Ty.den]
    rw [Ty.denList_congr I args (by simpa only [Ty.vars] using h)]
theorem Ty.denList_congr (I : TyInterp) {δ δ' : TyVal} : ∀ (l : List Ty),
    (∀ a ∈ Ty.varsList l, δ a = δ' a) → Ty.denList I δ l = Ty.denList I δ' l
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Ty.varsList, List.mem_append] at h
    simp only [Ty.denList]
    rw [Ty.den_congr I t fun x hx => h x (.inl hx),
      Ty.denList_congr I ts fun x hx => h x (.inr hx)]
end

mutual
/-- An instance determines the substitution on the type variables of the generic type. -/
theorem Ty.subst_inj {i j : TySubst} : ∀ (τ : Ty), τ.subst i = τ.subst j →
    ∀ a ∈ τ.vars, Ty.lookup i a = Ty.lookup j a
  | .var v, h, a, ha => by
    simp only [Ty.vars, List.mem_singleton] at ha; subst ha; simpa only [Ty.subst] using h
  | .bool, _, a, ha => by simp [Ty.vars] at ha
  | .fn s t, h, a, ha => by
    simp only [Ty.subst, Ty.fn.injEq] at h
    simp only [Ty.vars, List.mem_append] at ha
    exact ha.elim (Ty.subst_inj s h.1 a) (Ty.subst_inj t h.2 a)
  | .app c args, h, a, ha => by
    simp only [Ty.subst, Ty.app.injEq, true_and] at h
    exact Ty.substList_inj args h a (by simpa only [Ty.vars] using ha)
theorem Ty.substList_inj {i j : TySubst} : ∀ (l : List Ty), Ty.substList i l = Ty.substList j l →
    ∀ a ∈ Ty.varsList l, Ty.lookup i a = Ty.lookup j a
  | [], _, a, ha => by simp [Ty.varsList] at ha
  | t :: ts, h, a, ha => by
    simp only [Ty.substList, List.cons.injEq] at h
    simp only [Ty.varsList, List.mem_append] at ha
    exact ha.elim (Ty.subst_inj t h.1 a) (Ty.substList_inj ts h.2 a)
end

mutual
theorem Ty.wfTy_lookup {T : Decls} {i : TySubst} : ∀ (τ : Ty), T.wfTy (τ.subst i) = true →
    ∀ a ∈ τ.vars, T.wfTy (Ty.lookup i a) = true
  | .var v, h, a, ha => by
    simp only [Ty.vars, List.mem_singleton] at ha; subst ha; simpa only [Ty.subst] using h
  | .bool, _, a, ha => by simp [Ty.vars] at ha
  | .fn s t, h, a, ha => by
    simp only [Ty.subst, Decls.wfTy, Bool.and_eq_true] at h
    simp only [Ty.vars, List.mem_append] at ha
    exact ha.elim (Ty.wfTy_lookup s h.1 a) (Ty.wfTy_lookup t h.2 a)
  | .app c args, h, a, ha => by
    simp only [Ty.subst, Decls.wfTy, Bool.and_eq_true] at h
    exact Ty.wfTyList_lookup args h.2 a (by simpa only [Ty.vars] using ha)
theorem Ty.wfTyList_lookup {T : Decls} {i : TySubst} : ∀ (l : List Ty),
    T.wfTyList (Ty.substList i l) = true → ∀ a ∈ Ty.varsList l, T.wfTy (Ty.lookup i a) = true
  | [], _, a, ha => by simp [Ty.varsList] at ha
  | t :: ts, h, a, ha => by
    simp only [Ty.substList, Decls.wfTyList, Bool.and_eq_true] at h
    simp only [Ty.varsList, List.mem_append] at ha
    exact ha.elim (Ty.wfTy_lookup t h.1 a) (Ty.wfTyList_lookup ts h.2 a)
end

mutual
theorem Ty.vars_lookup {i : TySubst} {b : String} : ∀ (τ : Ty), ∀ a ∈ τ.vars,
    b ∈ (Ty.lookup i a).vars → b ∈ (τ.subst i).vars
  | .var v, a, ha, h => by
    simp only [Ty.vars, List.mem_singleton] at ha; subst ha; simpa only [Ty.subst] using h
  | .bool, a, ha, _ => by simp [Ty.vars] at ha
  | .fn s t, a, ha, h => by
    simp only [Ty.vars, List.mem_append] at ha
    simp only [Ty.subst, Ty.vars, List.mem_append]
    exact ha.imp (fun ha => Ty.vars_lookup s a ha h) (fun ha => Ty.vars_lookup t a ha h)
  | .app c args, a, ha, h => by
    simp only [Ty.subst, Ty.vars]
    exact Ty.varsList_lookup args a (by simpa only [Ty.vars] using ha) h
theorem Ty.varsList_lookup {i : TySubst} {b : String} : ∀ (l : List Ty), ∀ a ∈ Ty.varsList l,
    b ∈ (Ty.lookup i a).vars → b ∈ Ty.varsList (Ty.substList i l)
  | [], a, ha, _ => by simp [Ty.varsList] at ha
  | t :: ts, a, ha, h => by
    simp only [Ty.varsList, List.mem_append] at ha
    simp only [Ty.substList, Ty.varsList, List.mem_append]
    exact ha.imp (fun ha => Ty.vars_lookup t a ha h) (fun ha => Ty.varsList_lookup ts a ha h)
end

mutual
/-- The denotation of a well-formed type depends only on the declared type constructors. -/
theorem Ty.den_interp {T : Decls} {I J : TyInterp}
    (h : ∀ c k, (c, k) ∈ T.tyConsts → ∀ args, I c args = J c args) (δ : TyVal) :
    ∀ τ : Ty, T.wfTy τ = true → τ.den I δ = τ.den J δ
  | .var _, _ => rfl
  | .bool, _ => rfl
  | .fn a b, w => by
    simp only [Decls.wfTy, Bool.and_eq_true] at w
    simp only [Ty.den]
    rw [Ty.den_interp h δ a w.1, Ty.den_interp h δ b w.2]
  | .app c args, w => by
    simp only [Decls.wfTy, Bool.and_eq_true, decide_eq_true_eq] at w
    simp only [Ty.den]
    rw [Ty.denList_interp h δ args w.2, h c _ w.1]
theorem Ty.denList_interp {T : Decls} {I J : TyInterp}
    (h : ∀ c k, (c, k) ∈ T.tyConsts → ∀ args, I c args = J c args) (δ : TyVal) :
    ∀ l : List Ty, T.wfTyList l = true → Ty.denList I δ l = Ty.denList J δ l
  | [], _ => rfl
  | t :: ts, w => by
    simp only [Decls.wfTyList, Bool.and_eq_true] at w
    simp only [Ty.denList]
    rw [Ty.den_interp h δ t w.1, Ty.denList_interp h δ ts w.2]
end

theorem Term.vars_typeOf : ∀ (t : Term), ∀ a ∈ t.typeOf.vars, a ∈ t.tyvars
  | .var _ _, _, h => h
  | .const _ _, _, h => h
  | .comb s t, a, h => by
    have ih := Term.vars_typeOf s a
    simp only [typeOf] at h
    simp only [tyvars, List.mem_append]
    split at h
    · next e => exact .inl (ih (by rw [e]; simp [Ty.vars, h]))
    · simp [Ty.vars] at h
  | .abs _ ty t, a, h => by
    simp only [typeOf, Ty.vars, List.mem_append] at h
    simp only [tyvars, List.mem_append]
    exact h.imp id (Term.vars_typeOf t a)

/-! ### Agreement of interpretations -/

/-- The uniformity clause of `Model`. -/
def Uniform (T : Decls) (M : Interp) : Prop :=
  ∀ c σ, (c, σ) ∈ T.tmConsts → ∀ (i : TySubst) (δ δ' : TyVal),
    (∀ a ∈ σ.vars, (Ty.lookup i a).den M.ty δ = δ' a) →
    HEq (M.const c (σ.subst i) δ) (M.const c σ δ')

/-- `M'` agrees with `M` on everything expressible in the theory `T`. -/
structure Agrees (T : Decls) (M M' : Interp) : Prop where
  ty : ∀ τ δ, T.wfTy τ → τ.den M'.ty δ = τ.den M.ty δ
  const : ∀ c σ δ, (c, σ) ∈ T.tmConsts → HEq (M'.const c σ δ) (M.const c σ δ)

theorem Agrees.refl (T : Decls) (M : Interp) : Agrees T M M :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ => HEq.rfl⟩

theorem Agrees.ty_congr {T : Decls} {M M' : Interp} (h : Agrees T M M') {τ : Ty} (w : T.wfTy τ)
    {δ δ' : TyVal} (hδ : ∀ a ∈ τ.vars, δ' a = δ a) : τ.den M'.ty δ' = τ.den M.ty δ :=
  (Ty.den_congr _ τ hδ).trans (h.ty τ δ w)

/-- `Term.eval_agrees`, assuming uniformity only, so that it can be used while a
model is being constructed. -/
theorem Term.eval_agrees' {T : Decls} {M M' : Interp} (hM : Uniform T M) (hM' : Uniform T M')
    (h : Agrees T M M') {t : Term} (ht : Decls.WT T t) {δ δ' : TyVal} :
    (∀ a ∈ t.tyvars, δ' a = δ a) → ∀ (ρ : Val M.ty δ) (ρ' : Val M'.ty δ'),
    (∀ x τ, freeIn (x, τ) t = true → HEq (ρ' x τ) (ρ x τ)) →
    HEq (t.eval M' δ' ρ' t.typeOf) (t.eval M δ ρ t.typeOf) := by
  induction ht with
  | @var x ty w =>
    intro _ ρ ρ' hρ
    simp only [typeOf, Term.eval, ite_true]
    exact hρ x ty (by simp [freeIn])
  | @const c σ i hc w =>
    intro hδ ρ ρ' _
    simp only [tyvars] at hδ
    simp only [typeOf, Term.eval, ite_true]
    refine (hM' c σ hc i δ' (δ.subst M.ty i) fun a ha => ?_).trans
      ((h.const c σ _ hc).trans (hM c σ hc i δ _ fun _ _ => rfl).symm)
    exact h.ty_congr (Ty.wfTy_lookup σ w a ha) fun b hb => hδ b (Ty.vars_lookup σ a ha hb)
  | @comb s t a b hs ht es et ihs iht =>
    intro hδ ρ ρ' hρ
    subst et
    simp only [tyvars, List.mem_append] at hδ
    simp only [freeIn, Bool.or_eq_true] at hρ
    have h1 := ihs (fun a ha => hδ a (.inl ha)) ρ ρ' fun x τ hx => hρ x τ (.inl hx)
    have h2 := iht (fun a ha => hδ a (.inr ha)) ρ ρ' fun x τ hx => hρ x τ (.inr hx)
    have w := hs.wfTy
    have vs := Term.vars_typeOf s
    rw [es] at h1 w vs
    simp only [Decls.wfTy, Bool.and_eq_true] at w
    simp only [Ty.vars, List.mem_append] at vs
    have e : (Term.comb s t).typeOf = b := by simp only [typeOf, es]
    rw [e]
    exact heq_app (h.ty_congr w.1 fun a ha => hδ a (.inl (vs a (.inl ha))))
      (h.ty_congr w.2 fun a ha => hδ a (.inl (vs a (.inr ha)))) h1 h2
  | @abs x ty t w ht ih =>
    intro hδ ρ ρ' hρ
    simp only [tyvars, List.mem_append] at hδ
    simp only [typeOf, Term.eval, ite_true]
    refine heq_fun (h.ty_congr w fun a ha => hδ a (.inl ha))
      (h.ty_congr ht.wfTy fun a ha => hδ a (.inr (Term.vars_typeOf t a ha))) fun v v' hv => ?_
    refine ih (fun a ha => hδ a (.inr ha)) _ _ fun y τ hy => ?_
    by_cases e : (y, τ) = (x, ty)
    · cases e; rw [Val.update_same, Val.update_same]; exact hv
    · rw [Val.update_other _ _ e, Val.update_other _ _ e]
      exact hρ y τ (by simp [freeIn, hy, Ne.symm e])

/-- Evaluation only depends on the interpretation of the symbols of `T` and on
the type variables of the term. -/
theorem Term.eval_agrees {T : Decls} (_hT : Decls.Wf T) {M M' : Interp} (hM : Model T M)
    (hM' : Model T M') (h : Agrees T M M') {t : Term} (ht : Decls.WT T t) {δ δ' : TyVal}
    (hδ : ∀ a ∈ t.tyvars, δ' a = δ a) (ρ : Val M.ty δ) (ρ' : Val M'.ty δ')
    (hρ : ∀ x τ, freeIn (x, τ) t = true → HEq (ρ' x τ) (ρ x τ)) :
    HEq (t.eval M' δ' ρ' t.typeOf) (t.eval M δ ρ t.typeOf) :=
  Term.eval_agrees' hM.uniform hM'.uniform h ht hδ ρ ρ' hρ

theorem Term.eval_const_self (M : Interp) (δ : TyVal) (ρ : Val M.ty δ) (c : String) (τ : Ty) :
    (Term.const c τ).eval M δ ρ τ = M.const c τ δ := by simp only [Term.eval, ite_true]

theorem Term.eval_var_self (M : Interp) (δ : TyVal) (ρ : Val M.ty δ) (x : String) (τ : Ty) :
    (Term.var x τ).eval M δ ρ τ = ρ x τ := by simp only [Term.eval, ite_true]

theorem Term.eval_mkEq {M : Interp} {δ : TyVal} (heq : ∀ (a : Ty) (δ : TyVal),
      M.const "=" (.fn a (.fn a .bool)) δ = fun x y => x = y)
    {s t : Term} (h : t.typeOf = s.typeOf) (ρ : Val M.ty δ) :
    (mkEq s t).eval M δ ρ .bool = (s.eval M δ ρ s.typeOf = t.eval M δ ρ s.typeOf) :=
  propext (Term.holds_mkEq heq h ρ)

theorem Term.freeIn_wfTy {T : Decls} {t : Term} (ht : Decls.WT T t) {x : String} {τ : Ty}
    (h : freeIn (x, τ) t = true) : T.wfTy τ := by
  induction ht with
  | var y w => simp only [freeIn, decide_eq_true_eq, Prod.mk.injEq] at h; exact h.2 ▸ w
  | const => simp [freeIn] at h
  | comb _ _ _ _ ih1 ih2 => simp only [freeIn, Bool.or_eq_true] at h; exact h.elim ih1 ih2
  | abs _ _ _ ih => simp only [freeIn, Bool.and_eq_true] at h; exact ih h.2

open Classical in
/-- Move a valuation between interpretations, where the types have the same denotation. -/
noncomputable def Val.transport {I J : TyInterp} {δ : TyVal} (ρ : Val I δ) : Val J δ :=
  fun x τ => if h : τ.den I δ = τ.den J δ then cast (congrArg HolType.carrier h) (ρ x τ)
    else (τ.den J δ).default

theorem Val.transport_heq {I J : TyInterp} {δ : TyVal} (ρ : Val I δ) (x : String) {τ : Ty}
    (h : τ.den I δ = τ.den J δ) : HEq (ρ.transport (J := J) x τ) (ρ x τ) := by
  simp only [Val.transport, dite_eq_left h]; exact cast_heq _ _

theorem Term.holds_agrees {T : Decls} {M M' : Interp} (hM : Uniform T M) (hM' : Uniform T M')
    (h : Agrees T M M') {φ : Term} (hφ : Decls.WT T φ ∧ φ.typeOf = .bool) {δ : TyVal}
    (ρ : Val M.ty δ) (ρ' : Val M'.ty δ) (hρ : ∀ x τ, T.wfTy τ → HEq (ρ' x τ) (ρ x τ)) :
    φ.Holds M' δ ρ' ↔ φ.Holds M δ ρ := by
  have := Term.eval_agrees' hM hM' h hφ.1 (δ := δ) (δ' := δ) (fun _ _ => rfl) ρ ρ'
    fun x τ hx => hρ x τ (Term.freeIn_wfTy hφ.1 hx)
  rw [hφ.2] at this
  exact iff_of_eq (eq_of_heq this)

theorem Agrees.valid_iff' {T : Decls} {M M' : Interp} (hM : Uniform T M)
    (hM' : Uniform T M') (h : Agrees T M M') {Γ : List Term} {φ : Term}
    (hφ : Decls.WT T φ ∧ φ.typeOf = .bool) (hΓ : ∀ h ∈ Γ, Decls.WT T h ∧ h.typeOf = .bool) :
    Valid M' Γ φ ↔ Valid M Γ φ := by
  constructor
  · intro H δ ρ hyp
    have e : ∀ x τ, T.wfTy τ → HEq (ρ.transport (J := M'.ty) x τ) (ρ x τ) :=
      fun x τ w => Val.transport_heq ρ x (h.ty τ δ w).symm
    exact (Term.holds_agrees hM hM' h hφ ρ _ e).1 <| H δ _ fun ψ hψ =>
      (Term.holds_agrees hM hM' h (hΓ ψ hψ) ρ _ e).2 (hyp ψ hψ)
  · intro H δ ρ' hyp
    have e : ∀ x τ, T.wfTy τ → HEq (ρ' x τ) (ρ'.transport (J := M.ty) x τ) :=
      fun x τ w => (Val.transport_heq ρ' x (h.ty τ δ w)).symm
    exact (Term.holds_agrees hM hM' h hφ _ ρ' e).2 <| H δ _ fun ψ hψ =>
      (Term.holds_agrees hM hM' h (hΓ ψ hψ) _ ρ' e).1 (hyp ψ hψ)

/-- Validity of formulas of `T` is preserved and reflected: semantic conservativity. -/
theorem Agrees.valid_iff {T : Decls} (_hT : Decls.Wf T) {M M' : Interp} (hM : Model T M)
    (hM' : Model T M') (h : Agrees T M M') {Γ : List Term} {φ : Term}
    (hφ : Decls.WT T φ ∧ φ.typeOf = .bool) (hΓ : ∀ h ∈ Γ, Decls.WT T h ∧ h.typeOf = .bool) :
    Valid M' Γ φ ↔ Valid M Γ φ :=
  h.valid_iff' hM.uniform hM'.uniform hφ hΓ

/-! ### Interpretations from generic values -/

/-- Equality, at every type of the form `a -> a -> bool`. -/
noncomputable def eqVal (I : TyInterp) (δ : TyVal) : (τ : Ty) → (τ.den I δ).carrier
  | .fn a (.fn b .bool) => fun (x : (a.den I δ).carrier) (y : (b.den I δ).carrier) => HEq x y
  | τ => (τ.den I δ).default

/-- `v` has a value for each generic type; `v c σ δ` depends on `δ` through `σ` only. -/
def Local {I : TyInterp} (v : String → (σ : Ty) → (δ : TyVal) → (σ.den I δ).carrier)
    (c : String) (σ : Ty) : Prop :=
  ∀ δ δ', (∀ a ∈ σ.vars, δ a = δ' a) → HEq (v c σ δ) (v c σ δ')

open Classical in
/-- The value of a constant at an instance of its generic type is the generic
value at the instantiated type valuation. -/
noncomputable def constOfGen (T : Decls) (I : TyInterp)
    (v : String → (σ : Ty) → (δ : TyVal) → (σ.den I δ).carrier)
    (c : String) (τ : Ty) (δ : TyVal) : (τ.den I δ).carrier :=
  if c = "=" then eqVal I δ τ else
  if h : ∃ p : Ty × TySubst, (c, p.1) ∈ T.tmConsts ∧ τ = p.1.subst p.2 then
    cast (congrArg HolType.carrier (((congrArg (Ty.den I δ) h.choose_spec.2).trans
      (Ty.den_subst I δ h.choose.2 h.choose.1)).symm)) (v c h.choose.1 (δ.subst I h.choose.2))
  else (τ.den I δ).default

theorem constOfGen_eq (T I v) (a : Ty) (δ : TyVal) :
    constOfGen T I v "=" (.fn a (.fn a .bool)) δ = fun x y => x = y := by
  simp only [constOfGen, ite_true, eqVal]
  funext x y; exact propext ⟨eq_of_heq, heq_of_eq⟩

theorem constOfGen_inst {T : Decls} (hT : Decls.Wf T) {I : TyInterp}
    {v : String → (σ : Ty) → (δ : TyVal) → (σ.den I δ).carrier} {c : String} {σ : Ty}
    (hc : (c, σ) ∈ T.tmConsts) (hne : c ≠ "=") (hv : Local v c σ) (i : TySubst) (δ δ' : TyVal)
    (hδ : ∀ a ∈ σ.vars, (Ty.lookup i a).den I δ = δ' a) :
    HEq (constOfGen T I v c (σ.subst i) δ) (v c σ δ') := by
  have h : ∃ p : Ty × TySubst, (c, p.1) ∈ T.tmConsts ∧ σ.subst i = p.1.subst p.2 :=
    ⟨(σ, i), hc, rfl⟩
  simp only [constOfGen, ite_eq_right hne, dite_eq_left h]
  refine (cast_heq _ _).trans ?_
  have hs := h.choose_spec
  generalize h.choose = p at hs
  obtain ⟨σ', j⟩ := p
  obtain ⟨h1, h2⟩ := hs
  simp only at h1 h2 ⊢
  cases hT.tmConst_unique hc h1
  exact hv _ _ fun a ha => by
    rw [← hδ a ha, Ty.subst_inj σ h2 a ha]; rfl

theorem constOfGen_gen {T : Decls} (hT : Decls.Wf T) {I : TyInterp}
    {v : String → (σ : Ty) → (δ : TyVal) → (σ.den I δ).carrier} {c : String} {σ : Ty}
    (hc : (c, σ) ∈ T.tmConsts) (hne : c ≠ "=") (hv : Local v c σ) (δ : TyVal) :
    constOfGen T I v c σ δ = v c σ δ := by
  have := constOfGen_inst hT hc hne hv [] δ δ fun _ _ => rfl
  rw [Ty.subst_nil] at this
  exact eq_of_heq this

theorem uniform_eq {T : Decls} (hT : Decls.Wf T) {M : Interp}
    (hM : ∀ (a : Ty) (δ : TyVal), M.const "=" (.fn a (.fn a .bool)) δ = fun x y => x = y)
    {σ : Ty} (hσ : ("=", σ) ∈ T.tmConsts) (i : TySubst) (δ δ' : TyVal)
    (h : ∀ a ∈ σ.vars, (Ty.lookup i a).den M.ty δ = δ' a) :
    HEq (M.const "=" (σ.subst i) δ) (M.const "=" σ δ') := by
  cases hT.tmConst_unique hσ T.eq_mem_tmConsts
  have h := h "A" (by simp [Ty.vars])
  simp only [Ty.subst]
  rw [hM, hM]
  have key : ∀ {A B : HolType}, A = B →
      HEq (fun x y : A.carrier => x = y) (fun x y : B.carrier => x = y) := by
    rintro A _ rfl; rfl
  exact key h

theorem constOfGen_uniform {T : Decls} (hT : Decls.Wf T) {I : TyInterp}
    {v : String → (σ : Ty) → (δ : TyVal) → (σ.den I δ).carrier}
    (hv : ∀ c σ, (c, σ) ∈ T.tmConsts → c ≠ "=" → Local v c σ) :
    Uniform T ⟨I, constOfGen T I v⟩ := by
  intro c σ hc i δ δ' h
  by_cases hne : c = "="
  · subst hne; exact uniform_eq hT (constOfGen_eq T I v) hc i δ δ' h
  · refine (constOfGen_inst hT hc hne (hv c σ hc hne) i δ δ' h).trans ?_
    exact (heq_of_eq (constOfGen_gen hT hc hne (hv c σ hc hne) δ')).symm

/-- In a uniform interpretation constants depend on the variables of their type only. -/
theorem Uniform.local {T : Decls} {M : Interp} (h : Uniform T M) {c : String} {σ : Ty}
    (hc : (c, σ) ∈ T.tmConsts) : Local (I := M.ty) M.const c σ := by
  intro δ δ' hδ
  have := h c σ hc [] δ δ' hδ
  rwa [Ty.subst_nil] at this

/-! ### The extension construction -/

/-- Declared constants are new. -/
theorem Decls.OkDecl.fresh {T : Decls} {d : Decl} (h : OkDecl T d) {c σ}
    (hc : (c, σ) ∈ d.tmConsts) {σ'} : (c, σ') ∉ T.tmConsts := by
  have aux : c ∉ T.tmConsts.map Prod.fst → (c, σ') ∉ T.tmConsts :=
    fun h h' => h (List.mem_map.2 ⟨_, h', rfl⟩)
  apply aux
  cases d with
  | newType => simp [Decl.tmConsts] at hc
  | newAxiom => simp [Decl.tmConsts] at hc
  | newConst => simp only [Decl.tmConsts, List.mem_singleton, Prod.mk.injEq] at hc; exact hc.1 ▸ h.2
  | constDef =>
    simp only [Decl.tmConsts, List.mem_singleton, Prod.mk.injEq] at hc; exact hc.1 ▸ h.2.1
  | typeDef =>
    simp only [Decl.tmConsts, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hc
    exact hc.elim (fun e => e.1 ▸ h.2.2.2.1) (fun e => e.1 ▸ h.2.2.2.2.1)

open Classical in
/-- Generic values for the extended theory: the old ones, then `new`. -/
noncomputable def extVal (T : Decls) (M : Interp) (I : TyInterp)
    (new : String → (σ : Ty) → (δ : TyVal) → (σ.den I δ).carrier)
    (c : String) (σ : Ty) (δ : TyVal) : (σ.den I δ).carrier :=
  if (c, σ) ∈ T.tmConsts then
    if h : σ.den M.ty δ = σ.den I δ then cast (congrArg HolType.carrier h) (M.const c σ δ)
    else (σ.den I δ).default
  else new c σ δ

/-- Given an interpretation of the types which keeps the old ones, and generic
values for the new constants, everything but the new axioms is taken care of. -/
theorem Model.extend_core {T : Decls} {d : Decl} (hT : Decls.Wf (d :: T)) {M : Interp}
    (hM : Model T M) (I : TyInterp)
    (hI : ∀ c k, (c, k) ∈ T.tyConsts → ∀ args, I c args = M.ty c args)
    (new : String → (σ : Ty) → (δ : TyVal) → (σ.den I δ).carrier)
    (hnew : ∀ c σ, (c, σ) ∈ d.tmConsts → Local new c σ) :
    ∃ const, Agrees T M ⟨I, const⟩ ∧
      (∀ (a : Ty) (δ : TyVal), const "=" (.fn a (.fn a .bool)) δ = fun x y => x = y) ∧
      Uniform (d :: T) ⟨I, const⟩ ∧
      (∀ φ ∈ T.axioms, Valid ⟨I, const⟩ [] φ) ∧
      (∀ c σ δ, (c, σ) ∈ d.tmConsts → const c σ δ = new c σ δ) := by
  cases hT with | cons hT0 hd =>
  have hT := Decls.Wf.cons hT0 hd
  have hden : ∀ τ δ, T.wfTy τ → τ.den I δ = τ.den M.ty δ := fun τ δ w => Ty.den_interp hI δ τ w
  -- the generic values
  have old : ∀ c σ, (c, σ) ∈ T.tmConsts → ∀ δ, HEq (extVal T M I new c σ δ) (M.const c σ δ) := by
    intro c σ hc δ
    simp only [extVal, ite_eq_left hc, dite_eq_left (hden σ δ (hT0.tmConst_wfTy hc)).symm]
    exact cast_heq _ _
  have fresh : ∀ c σ, (c, σ) ∈ d.tmConsts → ∀ δ, extVal T M I new c σ δ = new c σ δ := by
    intro c σ hc δ
    simp only [extVal, ite_eq_right (hd.fresh hc)]
  have loc : ∀ c σ, (c, σ) ∈ Decls.tmConsts (d :: T) → Local (extVal T M I new) c σ := by
    intro c σ hc δ δ' hδ
    rcases Decls.mem_tmConsts_cons.1 hc with hc | hc
    · rw [fresh c σ hc, fresh c σ hc]; exact hnew c σ hc δ δ' hδ
    · exact (old c σ hc δ).trans ((Uniform.local hM.uniform hc δ δ' hδ).trans (old c σ hc δ').symm)
  have unif := constOfGen_uniform hT (I := I) fun c σ hc _ => loc c σ hc
  have unif0 : Uniform T ⟨I, constOfGen (d :: T) I (extVal T M I new)⟩ :=
    fun c σ hc => unif c σ (Decls.mem_tmConsts_cons.2 (.inr hc))
  have agr : Agrees T M ⟨I, constOfGen (d :: T) I (extVal T M I new)⟩ := by
    refine ⟨hden, fun c σ δ hc => ?_⟩
    by_cases hne : c = "="
    · subst hne
      cases hT0.tmConst_unique hc T.eq_mem_tmConsts
      simp only [constOfGen_eq, hM.eq]
      rfl
    · have hc' := Decls.mem_tmConsts_cons (d := d).2 (.inr hc)
      simp only [constOfGen_gen hT hc' hne (loc c σ hc')]
      exact old c σ hc δ
  refine ⟨_, agr, constOfGen_eq _ _ _, unif, fun φ hφ => ?_, fun c σ δ hc => ?_⟩
  · exact (agr.valid_iff' hM.uniform unif0 (hT0.axioms_wt hφ) (by simp)).2 (hM.axioms φ hφ)
  · have hne : c ≠ "=" := by
      rintro rfl; exact hd.fresh hc T.eq_mem_tmConsts
    have hc' := Decls.mem_tmConsts_cons (T := T).2 (.inl hc)
    rw [constOfGen_gen hT hc' hne (loc c σ hc'), fresh c σ hc]

/-! ### The individual declarations -/

theorem Decls.Wf.tail {d : Decl} {T : Decls} (h : Wf (d :: T)) : Wf T := by cases h; assumption
theorem Decls.Wf.head {d : Decl} {T : Decls} (h : Wf (d :: T)) : OkDecl T d := by cases h; assumption

theorem Decls.tyConst_ne {T : Decls} {n : String} (h : n ∉ T.tyConsts.map Prod.fst) {c k}
    (hc : (c, k) ∈ T.tyConsts) : c ≠ n := by
  rintro rfl; exact h (List.mem_map.2 ⟨_, hc, rfl⟩)

/-- A new type may be interpreted by any family of nonempty types. -/
theorem Model.extend_newType {T : Decls} {n : String} {k : Nat} (hT : Decls.Wf (.newType n k :: T))
    {M : Interp} (hM : Model T M) (F : List HolType → HolType) :
    ∃ M', Model (.newType n k :: T) M' ∧ Agrees T M M' ∧ M'.ty n = F := by
  obtain ⟨const, agr, eq, unif, ax, _⟩ := Model.extend_core hT hM
    (fun c => if c = n then F else M.ty c)
    (fun c k hc args => by rw [ite_eq_right (Decls.tyConst_ne hT.head.2.2 hc)])
    (fun _ σ δ => (σ.den _ δ).default) (by simp [Decl.tmConsts])
  refine ⟨_, ⟨eq, unif, fun φ hφ => ?_⟩, agr, ite_eq_left rfl⟩
  exact (Decls.mem_axioms_cons.1 hφ).elim (by simp [Decl.axioms]) (ax φ)

/-- A new constant may be interpreted by any value depending only on the type
variables of its generic type. -/
theorem Model.extend_newConst {T : Decls} {c : String} {σ : Ty}
    (hT : Decls.Wf (.newConst c σ :: T)) {M : Interp} (hM : Model T M)
    (new : (σ : Ty) → (δ : TyVal) → (σ.den M.ty δ).carrier)
    (hnew : Local (fun _ => new) c σ) :
    ∃ const, Model (.newConst c σ :: T) ⟨M.ty, const⟩ ∧ Agrees T M ⟨M.ty, const⟩ ∧
      ∀ δ, const c σ δ = new σ δ := by
  obtain ⟨const, agr, eq, unif, ax, hc⟩ := Model.extend_core hT hM M.ty (fun _ _ _ _ => rfl)
    (fun _ => new) (by
      intro c' σ' h
      simp only [Decl.tmConsts, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact hnew)
  refine ⟨_, ⟨eq, unif, fun φ hφ => ?_⟩, agr, fun δ => hc c σ δ (by simp [Decl.tmConsts])⟩
  exact (Decls.mem_axioms_cons.1 hφ).elim (by simp [Decl.axioms]) (ax φ)

theorem Model.extend_constDef {T : Decls} {c : String} {r : Term}
    (hT : Decls.Wf (.constDef c r :: T)) {M : Interp} (hM : Model T M) :
    ∃ M', Model (.constDef c r :: T) M' ∧ Agrees T M M' := by
  obtain ⟨wr, _, closed, tv⟩ := hT.head
  obtain ⟨const, agr, eq, unif, ax, hc⟩ := Model.extend_core hT hM M.ty (fun _ _ _ _ => rfl)
    (fun _ σ δ => r.eval M δ (fun _ τ => (τ.den M.ty δ).default) σ) (by
      intro c' σ' h δ δ' hδ
      simp only [Decl.tmConsts, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Term.eval_agrees' hM.uniform hM.uniform (.refl T M) wr
        (fun a ha => hδ a (tv a ha)) _ _ fun x τ hx => by simp [closed] at hx)
  refine ⟨_, ⟨eq, unif, fun φ hφ => ?_⟩, agr⟩
  refine (Decls.mem_axioms_cons.1 hφ).elim (fun h => ?_) (ax φ)
  simp only [Decl.axioms, List.mem_singleton] at h
  subst h
  intro δ ρ _
  rw [Term.holds_mkEq eq (by simp [typeOf])]
  simp only [typeOf, Term.eval, ite_true]
  rw [hc c r.typeOf δ (by simp [Decl.tmConsts])]
  refine (eq_of_heq (Term.eval_agrees' hM.uniform (fun c σ hc => ?_) agr wr (fun _ _ => rfl) _ _
    fun x τ hx => by simp [closed] at hx)).symm
  exact unif c σ (Decls.mem_tmConsts_cons.2 (.inr hc))

/-! ### Type definitions -/

section Sub
/-- The subset of `A` carved out by `p`. -/
@[reducible] def Sub (A : HolType) (p : A.carrier → Prop) (h : ∃ x, p x) : HolType :=
  ⟨{x // p x}, h.elim fun x hx => ⟨⟨x, hx⟩⟩⟩

open Classical in
noncomputable def Sub.abs (A : HolType) (p : A.carrier → Prop) (h : ∃ x, p x) :
    A.carrier → (Sub A p h).carrier :=
  fun x => if hx : p x then ⟨x, hx⟩ else (Sub A p h).default

def Sub.rep (A : HolType) (p : A.carrier → Prop) (h : ∃ x, p x) :
    (Sub A p h).carrier → A.carrier := fun x => x.1

theorem Sub.congr {A B : HolType} {p : A.carrier → Prop} {q : B.carrier → Prop} (hp hq)
    (e : A = B) (h : HEq p q) : Sub A p hp = Sub B q hq ∧ HEq (Sub.abs A p hp) (Sub.abs B q hq) ∧
      HEq (Sub.rep A p hp) (Sub.rep B q hq) := by
  subst e; cases h; exact ⟨rfl, .rfl, .rfl⟩

/-- The two characteristic properties, stated up to equality of types. -/
theorem Sub.abs_rep {A A' N : HolType} {p : A.carrier → Prop} {h} (eA : A' = A)
    (eN : N = Sub A p h) {f : A'.carrier → N.carrier} {g : N.carrier → A'.carrier}
    (hf : HEq f (Sub.abs A p h)) (hg : HEq g (Sub.rep A p h)) (a : N.carrier) :
    f (g a) = a := by
  subst eA eN; cases hf; cases hg
  exact dite_eq_left a.2

theorem Sub.rep_abs {A A' N : HolType} {p : A.carrier → Prop} {h} (eA : A' = A)
    (eN : N = Sub A p h) {f : A'.carrier → N.carrier} {g : N.carrier → A'.carrier}
    {q : A'.carrier → Prop}
    (hf : HEq f (Sub.abs A p h)) (hg : HEq g (Sub.rep A p h)) (hq : HEq q p) (r : A'.carrier) :
    q r = (g (f r) = r) := by
  subst eA eN; cases hf; cases hg; cases hq
  apply propext
  constructor
  · intro hr; simp only [Sub.abs, Sub.rep, dite_eq_left hr]
  · intro e; rw [← e]; exact Subtype.property _
end Sub

/-- The type valuation sending the `k`-th variable to the `k`-th argument. -/
def TyVal.ofArgs : List String → List HolType → TyVal
  | v :: vs, A :: As => fun a => if a = v then A else TyVal.ofArgs vs As a
  | _, _ => fun _ => .prop

theorem TyVal.ofArgs_denList (I : TyInterp) (δ : TyVal) {a : String} : ∀ {vs : List String}, a ∈ vs →
    TyVal.ofArgs vs (Ty.denList I δ (vs.map .var)) a = δ a
  | v :: vs, h => by
    simp only [List.map_cons, Ty.denList, TyVal.ofArgs, Ty.den]
    split
    · next e => rw [e]
    · next e => exact TyVal.ofArgs_denList I δ (by simpa [e] using h)

theorem Ty.varsList_var : ∀ vs : List String, Ty.varsList (vs.map .var) = vs
  | [] => rfl
  | v :: vs => by simp [Ty.varsList, Ty.vars, Ty.varsList_var vs]

theorem Model.extend_typeDef {T : Decls} {n abs rep : String} {vs : List String} {P x : Term}
    (hT : Decls.Wf (.typeDef n abs rep vs P x :: T)) {M : Interp} (hM : Model T M) :
    ∃ M', Model (.typeDef n abs rep vs P x :: T) M' ∧ Agrees T M M' := by
  obtain ⟨_, _, hn, _, _, hne, closed, _, tv, der⟩ := hT.head
  have hT0 := hT.tail
  -- `P : a -> bool` and `x : a`
  obtain ⟨⟨wPx, tPx⟩, _⟩ := der.wt hT0
  obtain ⟨wP, tP, tx⟩ : Decls.WT T P ∧ P.typeOf = .fn (Decl.repTy P) .bool ∧
      x.typeOf = Decl.repTy P := by
    cases wPx with | comb wP wx e1 e2 =>
    simp only [typeOf, e1] at tPx
    subst tPx
    exact ⟨wP, by simp [Decl.repTy, e1], by simp [Decl.repTy, e1, e2]⟩
  have key := soundness hT0 hM der
  generalize hd : Decl.typeDef n abs rep vs P x = d at hT
  have hcs : d.tmConsts = [(abs, .fn (Decl.repTy P) (Decl.newTy n vs)),
      (rep, .fn (Decl.newTy n vs) (Decl.repTy P))] := by subst hd; rfl
  have hax : d.axioms = Decl.typeDefAxioms n abs rep vs P := by subst hd; rfl
  simp only [Decl.typeDefAxioms] at hax
  clear hd
  generalize Decl.repTy P = a at *
  have wa : T.wfTy a = true := by
    have := wP.wfTy; rw [tP] at this
    simp only [Decls.wfTy, Bool.and_eq_true] at this; exact this.1
  have av : ∀ b ∈ a.vars, b ∈ vs := fun b hb =>
    (tv b).2 (Term.vars_typeOf P b (by rw [tP]; simp [Ty.vars, hb]))
  -- the predicate, at each type valuation; it is inhabited by soundness
  let ρ0 : (δ : TyVal) → Val M.ty δ := fun δ _ τ => (τ.den M.ty δ).default
  let p : (δ : TyVal) → (a.den M.ty δ).carrier → Prop :=
    fun δ => P.eval M δ (ρ0 δ) (.fn a .bool)
  have hp : ∀ δ, ∃ y, p δ y := by
    intro δ
    have := key δ (ρ0 δ) (by simp)
    simp only [Term.Holds, Term.eval] at this
    rw [tx] at this
    exact ⟨_, this⟩
  have pcongr : ∀ δ δ', (∀ b ∈ vs, δ b = δ' b) → a.den M.ty δ = a.den M.ty δ' ∧ HEq (p δ) (p δ') := by
    intro δ δ' h
    refine ⟨Ty.den_congr _ a fun b hb => h b (av b hb), ?_⟩
    have := Term.eval_agrees' hM.uniform hM.uniform (.refl T M) wP
      (fun b hb => h b ((tv b).2 hb)) (ρ0 δ') (ρ0 δ) fun y τ hy => by simp [closed] at hy
    rwa [tP] at this
  let S : TyVal → HolType := fun δ => Sub (a.den M.ty δ) (p δ) (hp δ)
  let I : TyInterp := fun c args => if c = n then S (TyVal.ofArgs vs args) else M.ty c args
  have hI : ∀ c k, (c, k) ∈ T.tyConsts → ∀ args, I c args = M.ty c args :=
    fun c k hc args => ite_eq_right (Decls.tyConst_ne hn hc)
  have hN : ∀ δ, (Decl.newTy n vs).den I δ = S δ := by
    intro δ
    simp only [Decl.newTy, Ty.den, I, ite_true]
    have := pcongr (TyVal.ofArgs vs (Ty.denList I δ (vs.map .var))) δ
      fun b hb => TyVal.ofArgs_denList I δ hb
    exact (Sub.congr _ _ this.1 this.2).1
  have hA : ∀ δ, a.den I δ = a.den M.ty δ := fun δ => Ty.den_interp hI δ a wa
  have habs : ∀ δ, ((a.den M.ty δ).arrow (S δ)) = (Ty.fn a (Decl.newTy n vs)).den I δ := by
    intro δ; simp only [Ty.den]; rw [hA, hN]
  have hrep : ∀ δ, ((S δ).arrow (a.den M.ty δ)) = (Ty.fn (Decl.newTy n vs) a).den I δ := by
    intro δ; simp only [Ty.den]; rw [hA, hN]
  let new : String → (σ : Ty) → (δ : TyVal) → (σ.den I δ).carrier := fun c σ δ =>
    if h : c = abs ∧ σ = .fn a (Decl.newTy n vs) then
      cast (congrArg HolType.carrier (h.2 ▸ habs δ)) (Sub.abs (a.den M.ty δ) (p δ) (hp δ))
    else if h : c = rep ∧ σ = .fn (Decl.newTy n vs) a then
      cast (congrArg HolType.carrier (h.2 ▸ hrep δ)) (Sub.rep (a.den M.ty δ) (p δ) (hp δ))
    else (σ.den I δ).default
  have newAbs : ∀ δ, HEq (new abs (.fn a (Decl.newTy n vs)) δ)
      (Sub.abs (a.den M.ty δ) (p δ) (hp δ)) := by
    intro δ
    exact (heq_of_eq (dite_eq_left ⟨rfl, rfl⟩)).trans (cast_heq _ _)
  have newRep : ∀ δ, HEq (new rep (.fn (Decl.newTy n vs) a) δ)
      (Sub.rep (a.den M.ty δ) (p δ) (hp δ)) := by
    intro δ
    exact (heq_of_eq ((dite_eq_right fun h : rep = abs ∧ _ => hne h.1.symm).trans (dite_eq_left ⟨rfl, rfl⟩))).trans
      (cast_heq _ _)
  obtain ⟨const, agr, eq, unif, ax, hc⟩ := Model.extend_core hT hM I hI new (by
    intro c σ h δ δ' hδ
    simp only [hcs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    have go : (∀ b ∈ vs, δ b = δ' b) → HEq (new c σ δ) (new c σ δ') := by
      intro hv
      have := pcongr δ δ' hv
      have := Sub.congr (hp δ) (hp δ') this.1 this.2
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (newAbs δ).trans (this.2.1.trans (newAbs δ').symm)
      · exact (newRep δ).trans (this.2.2.trans (newRep δ').symm)
    refine go fun b hb => hδ b ?_
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [Decl.newTy, Ty.vars, Ty.varsList_var, hb])
  refine ⟨_, ⟨eq, unif, fun φ hφ => ?_⟩, agr⟩
  refine (Decls.mem_axioms_cons.1 hφ).elim (fun h => ?_) (ax φ)
  have hf := fun δ => (heq_of_eq (hc abs _ δ (by simp [hcs]))).trans (newAbs δ)
  have hg := fun δ => (heq_of_eq (hc rep _ δ (by simp [hcs]))).trans (newRep δ)
  simp only [hax, List.mem_cons, List.not_mem_nil, or_false] at h
  let N := Decl.newTy n vs
  rcases h with rfl | rfl <;> intro δ ρ _
  · -- `abs (rep a) = a`
    rw [Term.holds_mkEq eq (by simp only [typeOf])]
    show Term.eval _ δ (.const abs (.fn a N)) ρ (.fn a N) (Term.eval _ δ (.const rep (.fn N a)) ρ
      (.fn N a) (Term.eval _ δ (.var "a" N) ρ N)) = Term.eval _ δ (.var "a" N) ρ N
    rw [Term.eval_const_self, Term.eval_const_self, Term.eval_var_self]
    exact Sub.abs_rep (hA δ) (hN δ) (hf δ) (hg δ) _
  · -- `P r = (rep (abs r) = r)`
    have eP := Term.eval_agrees' hM.uniform
      (fun c σ hc => unif c σ (Decls.mem_tmConsts_cons.2 (.inr hc))) agr wP (fun _ _ => rfl)
      (ρ0 δ) ρ fun y τ hy => by simp [closed] at hy
    rw [tP] at eP
    rw [Term.holds_mkEq eq (by simp only [typeOf, tP, Term.typeOf_mkEq])]
    have e : (Term.comb P (.var "r" a)).typeOf = .bool := by simp only [typeOf, tP]
    rw [e, Term.eval_mkEq eq (by simp only [typeOf])]
    show P.eval _ δ ρ (.fn a .bool) (Term.eval _ δ (.var "r" a) ρ a) =
      (Term.eval _ δ (.const rep (.fn N a)) ρ (.fn N a) (Term.eval _ δ (.const abs (.fn a N)) ρ
        (.fn a N) (Term.eval _ δ (.var "r" a) ρ a)) = Term.eval _ δ (.var "r" a) ρ a)
    rw [Term.eval_const_self, Term.eval_const_self, Term.eval_var_self]
    exact Sub.rep_abs (hA δ) (hN δ) (hf δ) (hg δ) eP _

/-- Every declaration other than an axiom extends every model, without changing
the meaning of existing symbols. -/
theorem Model.extend {T : Decls} {d : Decl} (hT : Decls.Wf (d :: T)) (hd : ∀ φ, d ≠ .newAxiom φ)
    {M : Interp} (hM : Model T M) : ∃ M', Model (d :: T) M' ∧ Agrees T M M' := by
  cases d with
  | newType n k =>
    obtain ⟨M', h1, h2, _⟩ := Model.extend_newType hT hM fun _ => .prop
    exact ⟨M', h1, h2⟩
  | newConst c σ =>
    obtain ⟨c, h1, h2, _⟩ := Model.extend_newConst hT hM (fun σ δ => (σ.den M.ty δ).default)
      fun δ δ' h => heq_default (Ty.den_congr _ σ h)
    exact ⟨_, h1, h2⟩
  | newAxiom φ => exact absurd rfl (hd φ)
  | constDef c r => exact Model.extend_constDef hT hM
  | typeDef => exact Model.extend_typeDef hT hM

/-! ### Evaluation of terms with a syntactically evident type

The instances of `HasTy` compute the type of a term, so that the rewrite rules
below only ever mention types in normal form. -/

class Term.HasTy (t : Term) (a : outParam Ty) : Prop where
  eq : t.typeOf = a

namespace Term
variable {s t : Term} {a b : Ty}
instance {x} : HasTy (.var x a) a := ⟨rfl⟩
instance {c} : HasTy (.const c a) a := ⟨rfl⟩
instance [h : HasTy s (.fn a b)] : HasTy (.comb s t) b := ⟨by simp only [typeOf, h.eq]⟩
instance {x} [h : HasTy t b] : HasTy (.abs x a t) (.fn a b) := ⟨by simp only [typeOf, h.eq]⟩
instance : HasTy (mkEq s t) .bool := ⟨rfl⟩

variable {M : Interp} {δ : TyVal} (ρ : Val M.ty δ)

theorem eval_comb_at [h : HasTy t a] :
    (Term.comb s t).eval M δ ρ b = s.eval M δ ρ (.fn a b) (t.eval M δ ρ a) := by
  cases h.eq; rfl

theorem eval_abs_at (x : String) :
    (Term.abs x a t).eval M δ ρ (.fn a b) = fun v => t.eval M δ (ρ.update x a v) b := by
  simp only [Term.eval, ite_true]

theorem eval_mkEq_at (heq : ∀ (a : Ty) (δ : TyVal),
      M.const "=" (.fn a (.fn a .bool)) δ = fun x y => x = y) [h : HasTy s a] [h' : HasTy t a] :
    (mkEq s t).eval M δ ρ .bool = (s.eval M δ ρ a = t.eval M δ ρ a) := by
  cases h.eq; exact eval_mkEq heq h'.eq ρ
end Term

/-! ### The meaning of the standard constants -/

section Std
variable {T : Decls} {M : Interp}

/-- Some valuation: the definitions are closed, so any will do. -/
noncomputable def Val.any (I : TyInterp) (δ : TyVal) : Val I δ := fun _ τ => (τ.den I δ).default

/-- A defined constant has, at its generic type, the value of its definition. -/
theorem Model.const_def (hM : Model T M) {c : String} {r : Term} (h : Decl.constDef c r ∈ T)
    {σ : Ty} (hσ : r.typeOf = σ) (δ : TyVal) : M.const c σ δ = r.eval M δ (Val.any _ _) σ := by
  subst hσ
  have := hM.axioms (mkEq (.const c r.typeOf) r)
    (List.mem_flatMap.2 ⟨_, h, by simp [Decl.axioms]⟩) δ (Val.any _ _) (by simp)
  rw [Term.holds_mkEq hM.eq (by simp only [typeOf])] at this
  simpa only [typeOf, Term.eval, ite_true] using this

/-- … and at instances the value at the corresponding type valuation. -/
theorem Model.const_def_inst (hM : Model T M) {c : String} {r : Term} (h : Decl.constDef c r ∈ T)
    {σ τ : Ty} (hσ : r.typeOf = σ) (i : TySubst) (hτ : σ.subst i = τ) (δ δ' : TyVal)
    (hδ : ∀ a ∈ σ.vars, (Ty.lookup i a).den M.ty δ = δ' a) :
    HEq (M.const c τ δ) (M.const c σ δ') := by
  subst hσ hτ
  refine hM.uniform c _ ?_ i δ δ' hδ
  simp only [Decls.tmConsts, List.mem_append, List.mem_flatMap]
  exact .inl ⟨_, h, by simp [Decl.tmConsts]⟩

open HOL.Std in
theorem Model.val_T (hM : Model T M) (h : defT ∈ T) (δ) : M.const "T" .bool δ = True := by
  refine (hM.const_def h (σ := .bool) rfl δ).trans ?_
  simp [Term.eval_abs_at, Term.eval_var_self, Term.eval_mkEq_at _ hM.eq]

open HOL.Std in
theorem Model.val_and (hM : Model T M) (hT : defT ∈ T) (h : defAnd ∈ T) (δ) :
    M.const "/\\" bin δ = fun p q => p ∧ q := by
  refine (hM.const_def h (σ := bin) rfl δ).trans ?_
  funext p q
  simp [Term.eval_comb_at, Term.eval_abs_at, Term.eval_var_self,
    Term.eval_const_self, Term.eval_mkEq_at _ hM.eq, Val.update_same,
    Val.update_other, hM.val_T hT]
  constructor
  · intro e
    have := congrFun e fun a b => a ∧ b
    simpa using this
  · rintro ⟨hp, hq⟩; rw [eq_true hp, eq_true hq]

open HOL.Std in
theorem Model.val_imp (hM : Model T M) (hT : defT ∈ T) (hA : defAnd ∈ T) (h : defImp ∈ T) (δ) :
    M.const "==>" bin δ = fun p q => p → q := by
  refine (hM.const_def h (σ := bin) rfl δ).trans ?_
  funext p q
  simp [Term.eval_comb_at, Term.eval_abs_at, Term.eval_var_self,
    Term.eval_const_self, Term.eval_mkEq_at _ hM.eq, Val.update_same,
    Val.update_other, hM.val_and hT hA]

open HOL.Std in
theorem Model.val_all (hM : Model T M) (hT : defT ∈ T) (h : defAll ∈ T) (a : Ty) (δ) :
    M.const "!" (.fn (.fn a .bool) .bool) δ = fun P => ∀ x, P x := by
  -- the generic type at the valuation sending every variable to `a`
  have e := eq_of_heq (hM.const_def_inst h (σ := .fn (.fn A .bool) .bool) rfl [(a, "A")] rfl δ (fun _ => a.den M.ty δ) (by
    simp [Ty.vars, Ty.lookup]))
  refine e.trans ((hM.const_def h (σ := .fn (.fn A .bool) .bool) rfl _).trans ?_)
  funext P
  simp [Term.eval_abs_at, Term.eval_var_self,
    Term.eval_const_self, Term.eval_mkEq_at _ hM.eq, Val.update_same, hM.val_T hT]
  exact ⟨fun e x => by rw [e]; trivial, fun h => funext fun x => eq_true (h x)⟩

open HOL.Std in
theorem Model.val_ex (hM : Model T M) (hT : defT ∈ T) (hA : defAnd ∈ T) (hI : defImp ∈ T)
    (hall : defAll ∈ T) (h : defEx ∈ T) (a : Ty) (δ) :
    M.const "?" (.fn (.fn a .bool) .bool) δ = fun P => ∃ x, P x := by
  have e := eq_of_heq (hM.const_def_inst h (σ := .fn (.fn A .bool) .bool) rfl [(a, "A")] rfl δ (fun _ => a.den M.ty δ) (by
    simp [Ty.vars, Ty.lookup]))
  refine e.trans ((hM.const_def h (σ := .fn (.fn A .bool) .bool) rfl _).trans ?_)
  funext P
  simp [Term.eval_comb_at, Term.eval_abs_at, Term.eval_var_self,
    Term.eval_const_self, Val.update_same, Val.update_other, hM.val_imp hT hA hI,
    hM.val_all hT hall]
  exact ⟨fun h => h _ fun x hx => ⟨x, hx⟩, fun ⟨x, hx⟩ q h => h x hx⟩

open HOL.Std in
theorem Model.val_F (hM : Model T M) (hT : defT ∈ T) (hall : defAll ∈ T) (h : defF ∈ T) (δ) :
    M.const "F" .bool δ = False := by
  refine (hM.const_def h (σ := .bool) rfl δ).trans ?_
  simp [Term.eval_comb_at, Term.eval_abs_at, Term.eval_var_self,
    Term.eval_const_self, Val.update_same, hM.val_all hT hall]
  exact ⟨False, id⟩

open HOL.Std in
theorem Model.val_not (hM : Model T M) (hT : defT ∈ T) (hA : defAnd ∈ T) (hI : defImp ∈ T)
    (hall : defAll ∈ T) (hF : defF ∈ T) (h : defNot ∈ T) (δ) :
    M.const "~" (.fn .bool .bool) δ = fun p => ¬ p := by
  refine (hM.const_def h (σ := .fn .bool .bool) rfl δ).trans ?_
  funext p
  simp [Term.eval_comb_at, Term.eval_abs_at, Term.eval_var_self,
    Term.eval_const_self, Val.update_same, hM.val_imp hT hA hI, hM.val_F hT hall hF]

open HOL.Std in
theorem Model.val_oneOne (hM : Model T M) (hT : defT ∈ T) (hA : defAnd ∈ T) (hI : defImp ∈ T)
    (hall : defAll ∈ T) (h : defOneOne ∈ T) (a : Ty) (δ) :
    M.const "ONE_ONE" (.fn (.fn a a) .bool) δ = fun f => ∀ x y, f x = f y → x = y := by
  have e := eq_of_heq (hM.const_def_inst h (σ := .fn (.fn A B) .bool) rfl [(a, "A"), (a, "B")] rfl δ (fun _ => a.den M.ty δ) (by
    simp [Ty.vars, Ty.lookup]))
  refine e.trans ((hM.const_def h (σ := .fn (.fn A B) .bool) rfl _).trans ?_)
  funext f
  simp [Term.eval_comb_at, Term.eval_abs_at, Term.eval_var_self,
    Term.eval_const_self, Term.eval_mkEq_at _ hM.eq, Val.update_same,
    Val.update_other, hM.val_imp hT hA hI, hM.val_all hT hall]

open HOL.Std in
theorem Model.val_onto (hM : Model T M) (hT : defT ∈ T) (hA : defAnd ∈ T) (hI : defImp ∈ T)
    (hall : defAll ∈ T) (hE : defEx ∈ T) (h : defOnto ∈ T) (a : Ty) (δ) :
    M.const "ONTO" (.fn (.fn a a) .bool) δ = fun f => ∀ y, ∃ x, y = f x := by
  have e := eq_of_heq (hM.const_def_inst h (σ := .fn (.fn A B) .bool) rfl [(a, "A"), (a, "B")] rfl δ (fun _ => a.den M.ty δ) (by
    simp [Ty.vars, Ty.lookup]))
  refine e.trans ((hM.const_def h (σ := .fn (.fn A B) .bool) rfl _).trans ?_)
  funext f
  simp [Term.eval_comb_at, Term.eval_abs_at, Term.eval_var_self,
    Term.eval_const_self, Term.eval_mkEq_at _ hM.eq, Val.update_same,
    Val.update_other, hM.val_all hT hall, hM.val_ex hT hA hI hall hE]

/-! ### The three axioms -/

/-- The individuals. -/
def natType : HolType := ⟨Nat, ⟨0⟩⟩

/-- The intended meaning of the two primitives of the standard theory. -/
structure StdModel (T : Decls) (M : Interp) : Prop extends Model T M where
  ind : Std.declInd ∈ T → M.ty "ind" [] = natType
  select : Std.declSelect ∈ T → ∀ (δ : TyVal) (P : (δ "A").carrier → Prop) (x : (δ "A").carrier),
    P x → P (M.const "@" Std.selTy δ P)

open HOL.Std in
theorem Model.valid_eta (hM : Model T M) (hT : defT ∈ T) (hall : defAll ∈ T) :
    Valid M [] etaAx := by
  intro δ ρ _
  simp [etaAx, Term.Holds, Term.eval_comb_at, Term.eval_abs_at, Term.eval_var_self,
    Term.eval_const_self, Term.eval_mkEq_at _ hM.eq,
    Val.update_same, Val.update_other, hM.val_all hT hall]

open HOL.Std in
theorem StdModel.valid_select (hM : StdModel T M) (hT : defT ∈ T) (hA : defAnd ∈ T)
    (hI : defImp ∈ T) (hall : defAll ∈ T) (hs : declSelect ∈ T) : Valid M [] selectAx := by
  have hM' := hM.toModel
  intro δ ρ _
  simp [selectAx, Term.Holds, Term.eval_comb_at, Term.eval_abs_at, Term.eval_var_self,
    Term.eval_const_self, Val.update_same, Val.update_other,
    hM'.val_all hT hall, hM'.val_imp hT hA hI]
  exact hM.select hs δ

open HOL.Std in
theorem StdModel.valid_infinity (hM : StdModel T M) (hT : defT ∈ T) (hA : defAnd ∈ T)
    (hI : defImp ∈ T) (hall : defAll ∈ T) (hE : defEx ∈ T) (hF : defF ∈ T) (hN : defNot ∈ T)
    (h1 : defOneOne ∈ T) (h2 : defOnto ∈ T) (hi : declInd ∈ T) : Valid M [] infinityAx := by
  have hM' := hM.toModel
  intro δ ρ _
  simp [infinityAx, Term.Holds, Term.eval_comb_at, Term.eval_abs_at, Term.eval_var_self,
    Term.eval_const_self, Val.update_same,
    hM'.val_ex hT hA hI hall hE, hM'.val_and hT hA, hM'.val_not hT hA hI hall hF hN,
    hM'.val_oneOne hT hA hI hall h1, hM'.val_onto hT hA hI hall hE h2]
  -- successor is injective and not surjective
  have key : ∀ A : HolType, A = natType → ∃ f : A.carrier → A.carrier,
      (∀ x y, f x = f y → x = y) ∧ ∃ y, ∀ x, ¬ y = f x := by
    rintro _ rfl
    exact ⟨Nat.succ, fun _ _ => Nat.succ.inj, (0 : Nat), fun x => (Nat.succ_ne_zero x).symm⟩
  exact key _ (hM.ind hi)
end Std

/-- The invariant is inherited by extensions which keep the old symbols. -/
theorem StdModel.of_agrees {T : Decls} {d : Decl} {M M' : Interp}
    (h : StdModel T M) (h' : Model (d :: T) M') (a : Agrees T M M') (h1 : d ≠ Std.declInd)
    (h2 : d ≠ Std.declSelect) : StdModel (d :: T) M' where
  toModel := h'
  ind hm := by
    have hm := (List.mem_cons.1 hm).resolve_left (Ne.symm h1)
    refine Eq.trans ?_ (h.ind hm)
    refine a.ty Std.ind (fun _ => .prop) ?_
    simp only [Decls.wfTy, Decls.wfTyList, Bool.and_true, Decls.tyConsts]
    exact decide_eq_true (List.mem_flatMap.2 ⟨_, hm, List.mem_singleton.2 rfl⟩)
  select hm δ := by
    have hm := (List.mem_cons.1 hm).resolve_left (Ne.symm h2)
    have := a.const "@" Std.selTy δ (List.mem_append.2 (.inl
      (List.mem_flatMap.2 ⟨_, hm, by simp [Std.declSelect, Decl.tmConsts]⟩)))
    rw [eq_of_heq this]
    exact h.select hm δ

/-- The empty theory: only equality. -/
theorem Model.nil : ∃ M, Model [] M := by
  have only : ∀ c σ, (c, σ) ∈ Decls.tmConsts [] → c = "=" := by simp [Decls.tmConsts]
  let v : String → (σ : Ty) → (δ : TyVal) → (σ.den (fun _ _ => .prop) δ).carrier :=
    fun _ σ δ => (σ.den _ δ).default
  refine ⟨⟨_, constOfGen [] _ v⟩, constOfGen_eq [] _ v,
    constOfGen_uniform .nil fun c σ hc hne => absurd (only c σ hc) hne, by simp [Decls.axioms]⟩

theorem standard_has_stdModel {T : Decls} (hT : Decls.Wf T) (hs : T.standard = true) :
    ∃ M, StdModel T M := by
  induction T with
  | nil => exact Model.nil.imp fun M h => ⟨h, by simp, by simp⟩
  | cons d T ih =>
    simp only [Decls.standard, Bool.and_eq_true] at hs
    obtain ⟨M, hM⟩ := ih hT.tail hs.2
    by_cases h1 : d = Std.declInd
    · subst h1
      obtain ⟨M', h, a, e⟩ := Model.extend_newType hT hM.toModel fun _ => natType
      refine ⟨M', h, fun _ => by rw [e], fun hm δ => ?_⟩
      have hm := (List.mem_cons.1 hm).resolve_left (by simp [Std.declSelect, Std.declInd])
      have := a.const "@" Std.selTy δ (List.mem_append.2 (.inl
        (List.mem_flatMap.2 ⟨_, hm, by simp [Std.declSelect, Decl.tmConsts]⟩)))
      rw [eq_of_heq this]
      exact hM.select hm δ
    by_cases h2 : d = Std.declSelect
    · subst h2
      -- the value of `@` is Hilbert's choice operator
      obtain ⟨const, h, a, e⟩ := Model.extend_newConst hT hM.toModel
        (fun σ δ => match σ with
          | .fn (.fn (.var a) .bool) (.var b) =>
            if e : a = b then
              fun (P : (δ a).carrier → Prop) => e ▸ @Classical.epsilon _ (δ a).nonempty P
            else ((Ty.fn (.fn (.var a) .bool) (.var b)).den M.ty δ).default
          | σ => (σ.den M.ty δ).default) (by
        intro δ δ' h
        have key : ∀ {A B : HolType}, A = B → HEq (@Classical.epsilon _ A.nonempty)
            (@Classical.epsilon _ B.nonempty) := by rintro A _ rfl; rfl
        exact key (h "A" (by simp [Ty.vars])))
      refine ⟨_, h, fun hm => ?_, fun _ δ P x hx => ?_⟩
      · exact hM.ind ((List.mem_cons.1 hm).resolve_left (by simp [Std.declSelect, Std.declInd]))
      · have : const "@" Std.selTy δ P = @Classical.epsilon _ (δ "A").nonempty P :=
          congrFun (e δ) P
        exact (congrArg P this).mpr (@Classical.epsilon_spec _ P ⟨x, hx⟩)
    by_cases h3 : ∃ φ, d = .newAxiom φ
    · obtain ⟨φ, rfl⟩ := h3
      -- an axiom: the model stays, and the axiom is one of the three
      have valid : Valid M [] φ := by
        have := hs.1
        simp only [Std.okDecl, Std.allowed, List.any_cons, List.any_nil, List.all_cons,
          List.all_nil, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_false,
          Bool.and_true] at this
        rcases this with ⟨rfl, a, b⟩ | ⟨rfl, a, b, c, d, e⟩ | ⟨rfl, a, b, c, d, e, f, g, h, i, j⟩
        · exact hM.toModel.valid_eta a b
        · exact hM.valid_select a b c d e
        · exact hM.valid_infinity a b c d e f g h i j
      refine ⟨M, ⟨hM.eq, fun c σ hc => hM.uniform c σ ?_, fun ψ hψ => ?_⟩, fun hm => ?_, fun hm => ?_⟩
      · exact (Decls.mem_tmConsts_cons.1 hc).resolve_left (by simp [Decl.tmConsts])
      · rcases Decls.mem_axioms_cons.1 hψ with h | h
        · simp only [Decl.axioms, List.mem_singleton] at h; exact h ▸ valid
        · exact hM.axioms ψ h
      · exact hM.ind ((List.mem_cons.1 hm).resolve_left (by simp [Std.declInd]))
      · exact hM.select ((List.mem_cons.1 hm).resolve_left (by simp [Std.declSelect]))
    · obtain ⟨M', h, a⟩ := Model.extend hT (fun φ e => h3 ⟨φ, e⟩) hM.toModel
      exact ⟨M', hM.of_agrees h a h1 h2⟩

/-- The standard theories have a model.  No assumption, no axiom beyond Lean's. -/
theorem standard_has_model {T : Decls} (hT : Decls.Wf T) (hs : T.standard = true) :
    ∃ M, Model T M :=
  (standard_has_stdModel hT hs).imp fun _ h => h.toModel

/-- HOL Light is consistent: a propositional variable is not derivable. -/
theorem consistency {T : Decls} (hT : Decls.Wf T) (hs : T.standard = true) :
    ¬ Decls.Derives T [] (.var "p" .bool) := by
  intro d
  obtain ⟨M, hM⟩ := standard_has_model hT hs
  have := soundness hT hM d (fun _ => .prop) ((Val.any _ _).update "p" .bool False) (by simp)
  simp [Term.Holds, Term.eval, Val.update_same] at this

/-- HOL Light is consistent: the constant `F` is not derivable. -/
theorem consistency_F {T : Decls} (hT : Decls.Wf T) (hs : T.standard = true)
    (h1 : Std.defT ∈ T) (h2 : Std.defAll ∈ T) (h3 : Std.defF ∈ T) :
    ¬ Decls.Derives T [] Std.tF := by
  intro d
  obtain ⟨M, hM⟩ := standard_has_model hT hs
  have := soundness hT hM d (fun _ => .prop) (Val.any _ _) (by simp)
  simp [Term.Holds, Term.eval, hM.val_F h1 h2 h3] at this

end HOL
