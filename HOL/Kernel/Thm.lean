import HOL.Kernel.Theory
import HOL.Semantics.Extension
/-
The LCF kernel.  A theorem is a sequent together with a (computationally
irrelevant) proof that it is derivable in its theory; the ten primitive rules of
`fusion.ml` and its extension principles are the functions producing theorems.
Names, argument order, error messages and the resulting sequents follow
upstream.  In addition the rules that take terms or types from the caller check
them against a theory, since raw syntax is not an abstract type here.
-/
namespace HOL
open Term
open Decls (WT Wf Derives OkDecl OkSubst OkTySubst)

/-- Proof objects: one constructor for each primitive rule, with the data needed
to replay it.  They play no role for soundness. -/
inductive Prf where
  | refl (t : Term)
  | trans (p q : Prf)
  | mkComb (p q : Prf)
  | abs (x : String) (ty : Ty) (p : Prf)
  /-- the argument is the whole redex -/
  | beta (t : Term)
  | assume (t : Term)
  | eqMp (p q : Prf)
  | deductAntisym (p q : Prf)
  | instType (i : TySubst) (p : Prf)
  | inst (θ : TmSubst) (p : Prf)
  /-- an axiom of the theory (`axiom` is a keyword) -/
  | ax (φ : Term)
  /-- the defining equation of a constant -/
  | definition (name : String)
  /-- `abs (rep a) = a` for the given type constructor -/
  | typeDefAbsRep (tyname : String)
  /-- `P r = (rep (abs r) = r)` for the given type constructor -/
  | typeDefRepAbs (tyname : String)
  /-- a theorem stored under a name -/
  | stored (name : String)
  deriving Repr, Inhabited, DecidableEq

/-- A theorem `hyps ⊢ concl` of the theory `thy`. -/
structure Thm where
  thy : Theory
  hyps : List Term
  concl : Term
  prf : Prf
  valid : Derives thy.decls hyps concl

namespace Kernel

/-! ### Validity of the rules

The rules represent the hypotheses as lists sorted modulo α-equivalence; the
lemmas below connect them to `Derives`. -/

section Valid
variable {T : Decls} {Γ Δ : List Term}

/-- Weakening to a list drawn from the hypotheses that still covers them. -/
theorem weaken_sub (hT : Wf T) {φ : Term} (d : Derives T Γ φ) (hc : Covers Γ Δ)
    (hs : ∀ h ∈ Δ, h ∈ Γ) : Derives T Δ φ :=
  .weaken d hc fun h hh => (d.wt hT).2 h (hs h hh)

theorem weaken_union (hT : Wf T) {φ : Term} (d : Derives T (Γ ++ Δ) φ) :
    Derives T (termUnion Γ Δ) φ :=
  weaken_sub hT d (termUnion_covers Γ Δ) fun _ h => List.mem_append.2 (mem_termUnion h)

/-- Shape of well-typed equations. -/
theorem eq_shape (hT : Wf T) {ty : Ty} {l r : Term}
    (h : WT T (.comb (.comb (.const "=" ty) l) r)) :
    ty = .fn l.typeOf (.fn l.typeOf .bool) ∧ r.typeOf = l.typeOf ∧ WT T l ∧ WT T r := by
  cases h with | comb h1 hr e1 e2 =>
  cases h1 with | comb hc hl e3 e4 =>
  have hty : ∃ a, ty = .fn a (.fn a .bool) := by
    cases hc with | const i hc _ =>
    rw [hT.tmConst_unique hc (σ' := .fn (.var "A") (.fn (.var "A") .bool))
      (by simp [Decls.tmConsts])]
    exact ⟨Ty.lookup i "A", by simp only [Ty.subst]⟩
  obtain ⟨a, rfl⟩ := hty
  simp only [typeOf, Ty.fn.injEq] at e1 e3
  obtain ⟨rfl, rfl⟩ := e3
  obtain ⟨rfl, -⟩ := e1
  exact ⟨by rw [e4], by rw [e2, e4], hl, hr⟩

theorem eq_mkEq (hT : Wf T) {ty : Ty} {l r : Term} (d : Derives T Γ (.comb (.comb (.const "=" ty) l) r)) :
    Term.comb (.comb (.const "=" ty) l) r = mkEq l r := by
  rw [(eq_shape hT (d.wt hT).1.1).1]; rfl

theorem trans_valid (hT : Wf T) {ty ty' : Ty} {s t t' u : Term}
    (d₁ : Derives T Γ (.comb (.comb (.const "=" ty) s) t))
    (d₂ : Derives T Δ (.comb (.comb (.const "=" ty') t') u)) (h : Alpha t t') :
    Derives T (termUnion Γ Δ) (.comb (.comb (.const "=" ty) s) u) := by
  have e : Term.comb (.comb (.const "=" ty) s) u = mkEq s u := by
    rw [(eq_shape hT (d₁.wt hT).1.1).1]; rfl
  rw [eq_mkEq hT d₁] at d₁
  rw [eq_mkEq hT d₂] at d₂
  rw [e]
  exact weaken_union hT (.trans d₁ d₂ h)

theorem mkComb_valid (hT : Wf T) {a b c c' : Ty} {f g x y : Term}
    (d₁ : Derives T Γ (.comb (.comb (.const "=" (.fn (.fn a b) c)) f) g))
    (d₂ : Derives T Δ (.comb (.comb (.const "=" (.fn a c')) x) y)) :
    Derives T (termUnion Γ Δ) (.comb (.comb (eqConst b) (.comb f x)) (.comb g y)) := by
  have hf : f.typeOf = .fn a b := (Ty.fn.inj (eq_shape hT (d₁.wt hT).1.1).1).1.symm
  have hx : x.typeOf = a := (Ty.fn.inj (eq_shape hT (d₂.wt hT).1.1).1).1.symm
  rw [eq_mkEq hT d₁] at d₁
  rw [eq_mkEq hT d₂] at d₂
  have d := weaken_union hT (.mkComb d₁ d₂ hf hx)
  rwa [mkEq, typeOf, hf] at d

theorem abs_valid (hT : Wf T) {x : String} {ty a c : Ty} {l r : Term} (hty : T.wfTy ty)
    (d : Derives T Γ (.comb (.comb (.const "=" (.fn a c)) l) r))
    (h : Γ.any (vfreeIn (x, ty)) = false) :
    Derives T Γ (.comb (.comb (eqConst (.fn ty a)) (.abs x ty l)) (.abs x ty r)) := by
  have hl : l.typeOf = a := (Ty.fn.inj (eq_shape hT (d.wt hT).1.1).1).1.symm
  rw [eq_mkEq hT d] at d
  have d := Derives.abs x ty hty d fun h' hh => by
    have := List.any_eq_false.1 h h' hh
    rwa [vfreeIn_eq, Bool.not_eq_true] at this
  rwa [mkEq, typeOf, hl] at d

theorem eqMp_valid (hT : Wf T) {ty : Ty} {l r c : Term}
    (d₁ : Derives T Γ (.comb (.comb (.const "=" ty) l) r)) (d₂ : Derives T Δ c)
    (h : Alpha l c) : Derives T (termUnion Γ Δ) r := by
  rw [eq_mkEq hT d₁] at d₁
  exact weaken_union hT (.eqMp d₁ d₂ h)

theorem deduct_valid (hT : Wf T) {φ ψ : Term} (d₁ : Derives T Γ φ) (d₂ : Derives T Δ ψ) :
    Derives T (termUnion (termRemove ψ Γ) (termRemove φ Δ))
      (.comb (.comb (eqConst .bool) φ) ψ) := by
  have w₁ := d₁.wt hT
  have w₂ := d₂.wt hT
  have e₁ : Derives T (ψ :: termRemove ψ Γ) φ := .weaken d₁ (termRemove_covers _ _) fun h hh => by
    cases hh with
    | head => exact w₂.1
    | tail _ hh => exact w₁.2 h (mem_termRemove hh)
  have e₂ : Derives T (φ :: termRemove φ Δ) ψ := .weaken d₂ (termRemove_covers _ _) fun h hh => by
    cases hh with
    | head => exact w₁.1
    | tail _ hh => exact w₂.2 h (mem_termRemove hh)
  have d := weaken_union hT (.deductAntisym e₁ e₂)
  rwa [mkEq, w₁.1.2] at d

/-- If `inst` succeeds on every hypothesis then `instList` succeeds. -/
theorem instList_some {i : TySubst} : ∀ {Γ : List Term},
    (∀ x ∈ Γ, ∃ y, (inst i x).get? x = some y) →
    ∃ Γ', Term.instList i Γ = some Γ' ∧ ∀ y ∈ Γ', ∃ x ∈ Γ, (inst i x).get? x = some y
  | [], _ => ⟨[], rfl, by simp⟩
  | t :: Γ, h => by
    obtain ⟨t', ht⟩ := h t (by simp)
    obtain ⟨Γ', h1, h2⟩ := instList_some (Γ := Γ) fun x hx => h x (by simp [hx])
    refine ⟨t' :: Γ', by simp [Term.instList, inst_get? ht, h1], fun y hy => ?_⟩
    cases hy with
    | head => exact ⟨t, by simp, ht⟩
    | tail _ hy => have ⟨x, hx, e⟩ := h2 y hy; exact ⟨x, by simp [hx], e⟩

theorem instType_valid (hT : Wf T) {i : TySubst} (hi : OkTySubst T i) {φ φ' : Term}
    (d : Derives T Γ φ) (hΓ : (termImage (inst i) Γ).get? Γ = some Δ)
    (hφ : (inst i φ).get? φ = some φ') : Derives T Δ φ' := by
  obtain ⟨h1, h2⟩ := termImage_spec hΓ
  obtain ⟨Γ', e, h3⟩ := instList_some fun x hx => (h1 x hx).imp fun _ h => h.1
  have d' := Derives.instType i hi d e (inst_get? hφ)
  refine .weaken d' (fun y hy => ?_) fun y hy => ?_
  · obtain ⟨x, hx, ex⟩ := h3 y hy
    obtain ⟨y', ey, z, hz, ha⟩ := h1 x hx
    rw [ex] at ey; cases ey
    exact ⟨z, hz, ha⟩
  · obtain ⟨x, hx, ex⟩ := h2 y hy
    have w := (d.wt hT).2 x hx
    have w' := w.1.inst hi (inst_get? ex)
    exact ⟨w'.1, by rw [w'.2, w.2, Ty.subst]⟩

/-- `vsubst` in the form expected by `termImage`. -/
def substU (θ : TmSubst) (t : Term) : Upd Term :=
  match vsubst? θ t with
  | none => .same
  | some t' => .new t'

theorem substU_get? (θ : TmSubst) (t : Term) : (substU θ t).get? t = some (vsubst θ t) := by
  rw [← vsubst?_eq, substU]; cases vsubst? θ t <;> rfl

theorem inst_valid (hT : Wf T) {θ : TmSubst} (hθ : OkSubst T θ) {φ : Term} (d : Derives T Γ φ)
    (hΓ : (termImage (substU θ) Γ).get? Γ = some Δ) :
    Derives T Δ ((vsubst? θ φ).getD φ) := by
  obtain ⟨h1, h2⟩ := termImage_spec hΓ
  simp only [substU_get?, Option.some.injEq] at h1 h2
  rw [vsubst?_eq]
  have d' := Derives.inst θ hθ d
  refine .weaken d' (fun y hy => ?_) fun y hy => ?_
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    obtain ⟨_, rfl, h⟩ := h1 x hx
    exact h
  · obtain ⟨x, hx, rfl⟩ := h2 y hy
    exact (d'.wt hT).2 _ (List.mem_map_of_mem hx)

end Valid
end Kernel

open Kernel

/-! ### Operations on theorems -/

namespace Thm

/-- `dest_thm` -/
def dest (th : Thm) : List Term × Term := (th.hyps, th.concl)

/-- `equals_thm` -/
def equals (th th' : Thm) : Bool := decide (th.concl = th'.concl) && decide (th.hyps = th'.hyps)

theorem concl_wt (th : Thm) : WT th.thy.decls th.concl ∧ th.concl.typeOf = .bool :=
  (th.valid.wt th.thy.wf).1
theorem hyps_wt (th : Thm) : ∀ h ∈ th.hyps, WT th.thy.decls h ∧ h.typeOf = .bool :=
  (th.valid.wt th.thy.wf).2

/-- Move a theorem to a theory known to be larger. -/
def liftTo (th : Thm) (T : Theory) (h : th.thy.decls <:+ T.decls) : Thm :=
  { th with thy := T, valid := th.valid.mono h }

/-- Move a theorem to a larger theory. -/
def lift (th : Thm) (T : Theory) : Except String Thm :=
  match th.thy.isSuffix T with
  | isTrue h => .ok (th.liftTo T h)
  | isFalse _ => .error "lift: theorem of a different theory"

/-- Replace the proof object by a reference to a stored theorem. -/
def store (name : String) (th : Thm) : Thm := { th with prf := .stored name }

/-- **Soundness for users.**  A theorem holds in every model of its theory. -/
theorem sound' (th : Thm) {M : Interp} (hM : Model th.thy.decls M) :
    Valid M th.hyps th.concl := soundness th.thy.wf hM th.valid

/-- A theorem of a theory extending HOL Light only by definitions holds in a
model of that theory; that there is one needs no assumption. -/
theorem sound (th : Thm) (h : th.thy.decls.standard = true) :
    ∃ M, Model th.thy.decls M ∧ Valid M th.hyps th.concl :=
  have ⟨M, hM⟩ := standard_has_model th.thy.wf h
  ⟨M, hM, th.sound' hM⟩

/-- `REFL` for a term already known to be well typed, without any check. -/
def refl (T : Theory) (t : Term) (ty : Ty) (h : WT T.decls t ∧ t.typeOf = ty) : Thm where
  thy := T
  hyps := []
  concl := .comb (.comb (eqConst ty) t) t
  prf := .refl t
  valid := h.2 ▸ .refl h.1

/-- `ASSUME` for a term already known to be a proposition, without any check. -/
def assume (T : Theory) (t : Term) (h : WT T.decls t ∧ t.typeOf = .bool) : Thm where
  thy := T
  hyps := [t]
  concl := t
  prf := .assume t
  valid := .assume h.1 h.2

end Thm

/-! ### The primitive rules -/

namespace Kernel

/-- Find the common theory of the premises of a binary rule. -/
@[inline] def joinM (rule : String) (a b : Theory) :
    Except String { c : Theory // a.decls <:+ c.decls ∧ b.decls <:+ c.decls } :=
  match Theory.join a b with
  | some c => .ok c
  | none => .error (rule ++ ": theorems of different theories")

/-- `⊢ t = t` -/
def REFL (T : Theory) (tm : Term) : Except String Thm :=
  match T.checkTerm tm with
  | .error e => .error e
  | .ok ⟨ty, h⟩ => .ok (.refl T tm ty h)

/-- From `⊢ s = t` and `⊢ t' = u` with `t`, `t'` α-equivalent, infer `⊢ s = u`. -/
def TRANS (th₁ th₂ : Thm) : Except String Thm :=
  match th₁, th₂ with
  | ⟨T₁, asl₁, .comb (.comb (.const "=" ty) s) t, p₁, d₁⟩,
    ⟨T₂, asl₂, .comb (.comb (.const "=" _) t') u, p₂, d₂⟩ =>
    match joinM "TRANS" T₁ T₂ with
    | .error e => .error e
    | .ok ⟨T, h₁, h₂⟩ =>
      if h : aconv t t' = true then .ok {
        thy := T
        hyps := termUnion asl₁ asl₂
        concl := .comb (.comb (.const "=" ty) s) u
        prf := .trans p₁ p₂
        valid := trans_valid T.wf (d₁.mono h₁) (d₂.mono h₂) (aconv_iff.1 h) }
      else .error "TRANS"
  | _, _ => .error "TRANS"

/-- From `⊢ f = g` and `⊢ x = y` infer `⊢ f x = g y`.  The types are read off
the two equality constants. -/
def MK_COMB (th₁ th₂ : Thm) : Except String Thm :=
  match th₁, th₂ with
  | ⟨T₁, asl₁, .comb (.comb (.const "=" (.fn (.fn a b) _)) f) g, p₁, d₁⟩,
    ⟨T₂, asl₂, .comb (.comb (.const "=" (.fn a' _)) x) y, p₂, d₂⟩ =>
    match joinM "MK_COMB" T₁ T₂ with
    | .error e => .error e
    | .ok ⟨T, h₁, h₂⟩ => match Ty.fastEq a a' with
      | isTrue h => .ok {
        thy := T
        hyps := termUnion asl₁ asl₂
        concl := .comb (.comb (eqConst b) (.comb f x)) (.comb g y)
        prf := .mkComb p₁ p₂
        valid := mkComb_valid T.wf (d₁.mono h₁) (h ▸ d₂.mono h₂) }
      | isFalse _ => .error "MK_COMB: types do not agree"
  | ⟨_, _, .comb (.comb (.const "=" _) _) _, _, _⟩,
    ⟨_, _, .comb (.comb (.const "=" _) _) _, _, _⟩ => .error "MK_COMB: types do not agree"
  | _, _ => .error "MK_COMB: not both equations"

/-- From `Γ ⊢ l = r` infer `Γ ⊢ (\x. l) = (\x. r)`, if `x` is not free in `Γ`. -/
def ABS (v : String × Ty) (th : Thm) : Except String Thm :=
  match th with
  | ⟨T, asl, .comb (.comb (.const "=" (.fn a _)) l) r, p, d⟩ =>
    match T.checkTy v.2 with
    | .error e => .error e
    | .ok ⟨_, hty⟩ =>
      if h : asl.any (vfreeIn (v.1, v.2)) = false then .ok {
        thy := T
        hyps := asl
        concl := .comb (.comb (eqConst (.fn v.2 a)) (.abs v.1 v.2 l)) (.abs v.1 v.2 r)
        prf := .abs v.1 v.2 p
        valid := abs_valid T.wf hty d h }
      else .error "ABS"
  | _ => .error "ABS"

/-- `⊢ (\x. t) x = t` -/
def BETA (T : Theory) (tm : Term) : Except String Thm :=
  match tm with
  | .comb (.abs x ty bod) (.var y ty') =>
    if h : varEq (y, ty') (x, ty) = true then
      match T.checkTy ty, T.checkTerm bod with
      | .error e, _ => .error e
      | _, .error e => .error e
      | .ok ⟨_, hty⟩, .ok ⟨b, hb⟩ => .ok {
        thy := T
        hyps := []
        concl := .comb (.comb (eqConst b) (.comb (.abs x ty bod) (.var y ty'))) bod
        prf := .beta (.comb (.abs x ty bod) (.var y ty'))
        valid := by
          cases varEq_iff.1 h
          have d := Derives.beta (x := x) hty hb.1
          rwa [mkEq, typeOf, typeOf, hb.2] at d }
    else .error "BETA: not a trivial beta-redex"
  | _ => .error "BETA: not a trivial beta-redex"

/-- `p ⊢ p` -/
def ASSUME (T : Theory) (tm : Term) : Except String Thm :=
  match T.checkTerm tm with
  | .error e => .error e
  | .ok ⟨.bool, h⟩ => .ok (.assume T tm h)
  | .ok _ => .error "ASSUME: not a proposition"

/-- From `⊢ l = r` and `⊢ l'` with `l`, `l'` α-equivalent, infer `⊢ r`. -/
def EQ_MP (th₁ th₂ : Thm) : Except String Thm :=
  match th₁ with
  | ⟨T₁, asl₁, .comb (.comb (.const "=" _) l) r, p₁, d₁⟩ =>
    match joinM "EQ_MP" T₁ th₂.thy with
    | .error e => .error e
    | .ok ⟨T, h₁, h₂⟩ =>
      if h : aconv l th₂.concl = true then .ok {
        thy := T
        hyps := termUnion asl₁ th₂.hyps
        concl := r
        prf := .eqMp p₁ th₂.prf
        valid := eqMp_valid T.wf (d₁.mono h₁) (th₂.valid.mono h₂) (aconv_iff.1 h) }
      else .error "EQ_MP"
  | _ => .error "EQ_MP"

/-- From `Γ ⊢ p` and `Δ ⊢ q` infer `(Γ - {q}) ∪ (Δ - {p}) ⊢ p = q`. -/
def DEDUCT_ANTISYM_RULE (th₁ th₂ : Thm) : Except String Thm :=
  match joinM "DEDUCT_ANTISYM_RULE" th₁.thy th₂.thy with
  | .error e => .error e
  | .ok ⟨T, h₁, h₂⟩ => .ok {
    thy := T
    hyps := termUnion (termRemove th₂.concl th₁.hyps) (termRemove th₁.concl th₂.hyps)
    concl := .comb (.comb (eqConst .bool) th₁.concl) th₂.concl
    prf := .deductAntisym th₁.prf th₂.prf
    valid := deduct_valid T.wf (th₁.valid.mono h₁) (th₂.valid.mono h₂) }

/-- Check the types of a type substitution. -/
def checkTySubst (T : Theory) :
    (i : TySubst) → Except String { _u : Unit // OkTySubst T.decls i }
  | [] => .ok ⟨(), by simp [OkTySubst]⟩
  | (t, v) :: i => match T.checkTy t, checkTySubst T i with
    | .error e, _ => .error e
    | _, .error e => .error e
    | .ok ⟨_, h⟩, .ok ⟨_, h'⟩ => .ok ⟨(), by
        intro p hp
        cases hp with
        | head => exact h
        | tail _ hp => exact h' p hp⟩

/-- Check the terms of a substitution and that they have the right types. -/
def checkTmSubst (T : Theory) :
    (θ : TmSubst) → Except String { _u : Unit // OkSubst T.decls θ }
  | [] => .ok ⟨(), by simp [OkSubst]⟩
  | (t, (x, ty)) :: θ => match T.checkTerm t with
    | .error e => .error e
    | .ok ⟨ty', h⟩ => match Ty.fastEq ty' ty with
      | isFalse _ => .error "vsubst: Bad substitution list"
      | isTrue e => match checkTmSubst T θ with
        | .error e => .error e
        | .ok ⟨_, h'⟩ => .ok ⟨(), by
            intro p hp
            cases hp with
            | head => exact ⟨h.1, h.2.trans e⟩
            | tail _ hp => exact h' p hp⟩

/-- Instantiate type variables; the pairs are `(new type, name of the variable)`. -/
def INST_TYPE (theta : TySubst) (th : Thm) : Except String Thm :=
  if theta.isEmpty then .ok th else
  match checkTySubst th.thy theta with
  | .error e => .error e
  | .ok ⟨_, h⟩ =>
    match hΓ : (termImage (inst theta) th.hyps).get? th.hyps,
        hφ : (inst theta th.concl).get? th.concl with
    | some asl, some c => .ok {
      thy := th.thy
      hyps := asl
      concl := c
      prf := .instType theta th.prf
      valid := instType_valid th.thy.wf h th.valid hΓ hφ }
    -- cannot happen: clashes with binders are resolved inside `inst`
    | _, _ => .error "INST_TYPE: clash"

/-- Instantiate free variables; the pairs are `(new term, variable)`. -/
def INST (theta : TmSubst) (th : Thm) : Except String Thm :=
  if theta.isEmpty then .ok th else
  match checkTmSubst th.thy theta with
  | .error e => .error e
  | .ok ⟨_, h⟩ =>
    match hΓ : (termImage (substU theta) th.hyps).get? th.hyps with
    | some asl => .ok {
      thy := th.thy
      hyps := asl
      concl := (vsubst? theta th.concl).getD th.concl
      prf := .inst theta th.prf
      valid := inst_valid th.thy.wf h th.valid hΓ }
    -- cannot happen: `substU` never signals a clash
    | none => .error "INST"

/-! ### Declarations -/

/-- `new_type(name, arity)` -/
def newType (T : Theory) (name : String) (arity : Nat) : Except String Theory :=
  if h₁ : name = "bool" then .error s!"new_type: type {name} has already been declared"
  else if h₂ : name = "fun" then .error s!"new_type: type {name} has already been declared"
  else match h : T.types[name]? with
    | some _ => .error s!"new_type: type {name} has already been declared"
    | none => .ok (T.extend (.newType name arity) ⟨h₁, h₂, Theory.tyConsts_none h⟩)

/-- `new_constant(name, ty)` -/
def newConstant (T : Theory) (name : String) (ty : Ty) : Except String Theory :=
  match T.checkTy ty with
  | .error e => .error e
  | .ok ⟨_, hty⟩ => match h : T.consts[name]? with
    | some _ => .error s!"new_constant: constant {name} has already been declared"
    | none => .ok (T.extend (.newConst name ty) ⟨hty, Theory.tmConsts_none h⟩)

/-- `new_axiom tm` -/
def newAxiom (T : Theory) (tm : Term) : Except String (Theory × Thm) :=
  match T.checkTerm tm with
  | .error e => .error e
  | .ok ⟨.bool, h⟩ =>
    let T' := T.extend (.newAxiom tm) h
    .ok (T', {
      thy := T'
      hyps := []
      concl := tm
      prf := .ax tm
      valid := .ax (by simp [T', Theory.extend, Decls.axioms, Decl.axioms]) })
  | .ok _ => .error "new_axiom: Not a proposition"

/-- `new_basic_definition`: from `c = r`, with `c` a *variable*, define the
constant `c` and return `⊢ c = r`. -/
def newBasicDefinition (T : Theory) (tm : Term) : Except String (Theory × Thm) :=
  match tm with
  | .comb (.comb (.const "=" _) (.var cname ty)) r =>
    match T.checkTerm tm, T.checkTerm r with
    | .error e, _ => .error e
    | _, .error e => .error e
    | .ok _, .ok ⟨rty, hr⟩ =>
      match Ty.fastEq rty ty with
      | isFalse _ => .error "new_basic_definition" -- cannot happen: `tm` is well typed
      | isTrue ht =>
      if h₁ : freesin [] r = false then
        .error ("new_definition: term not closed: " ++
          String.intercalate ", " ((freesU r).map Prod.fst))
      else
      let tvs := ty.vars
      if h₂ : r.tyvars.all (fun a => decide (a ∈ tvs)) = false then
        .error "new_definition: Type variables not reflected in constant"
      else match h₃ : T.consts[cname]? with
      | some _ => .error s!"new_constant: constant {cname} has already been declared"
      | none =>
        have hrt : r.typeOf = ty := hr.2.trans ht
        let T' := T.extend (.constDef cname r) ⟨hr.1, Theory.tmConsts_none h₃,
          closed_of_freesin (Bool.not_eq_false _ ▸ h₁), fun a ha => by
            have := List.all_eq_true.1 ((Bool.not_eq_false _).mp h₂) a ha
            rw [hrt]; exact of_decide_eq_true this⟩
        .ok (T', {
          thy := T'
          hyps := []
          concl := .comb (.comb (eqConst ty) (.const cname ty)) r
          prf := .definition cname
          valid := .ax (by
            subst hrt
            simp [T', Theory.extend, Decls.axioms, Decl.axioms, mkEq, typeOf]) })
  | .comb (.comb (.const "=" _) (.const cname _)) _ =>
    .error s!"new_basic_definition: '{cname}' is already defined"
  | _ => .error "new_basic_definition"

/-- Insertion into a strictly sorted list of names. -/
def insertName (a : String) : List String → List String
  | [] => [a]
  | b :: l => match compare a b with
    | .lt => a :: b :: l
    | .eq => b :: l
    | .gt => b :: insertName a l

theorem mem_insertName {a c : String} {l : List String} :
    c ∈ insertName a l ↔ c = a ∨ c ∈ l := by
  induction l with
  | nil => simp [insertName]
  | cons b l ih =>
    unfold insertName
    split
    · simp
    · next h =>
      have e : a = b := Std.LawfulEqOrd.eq_of_compare h
      simp [e]
    · simp only [List.mem_cons, ih]
      exact ⟨by rintro (h | h | h) <;> simp [h], by rintro (h | h | h) <;> simp [h]⟩

/-- Strictly increasing lists of names. -/
abbrev Sorted (l : List String) : Prop := l.Pairwise fun a b => compare a b = .lt

theorem sorted_insertName {a : String} {l : List String} (h : Sorted l) :
    Sorted (insertName a l) := by
  induction l with
  | nil => simp [insertName]
  | cons b l ih =>
    have ⟨h1, h2⟩ := List.pairwise_cons.1 h
    unfold insertName
    split
    · next hab =>
      refine List.pairwise_cons.2 ⟨fun c hc => ?_, h⟩
      cases hc with
      | head => exact hab
      | tail _ hc => exact Std.TransCmp.lt_trans hab (h1 c hc)
    · exact h
    · next hab =>
      refine List.pairwise_cons.2 ⟨fun c hc => ?_, ih h2⟩
      rcases mem_insertName.1 hc with rfl | hc
      · exact Std.OrientedCmp.lt_of_gt hab
      · exact h1 c hc

/-- The type variables of a term, sorted and without repetitions:
`sort (<=) (type_vars_in_term tm)`. -/
def sortedTyvars (t : Term) : List String := t.tyvars.foldr insertName []

theorem sortedTyvars_nodup (t : Term) : (sortedTyvars t).Nodup := by
  have h : Sorted (sortedTyvars t) := by
    unfold sortedTyvars
    induction t.tyvars with
    | nil => exact .nil
    | cons a l ih => exact sorted_insertName ih
  exact h.imp fun h e => by subst e; simp at h

theorem mem_sortedTyvars {t : Term} {a : String} : a ∈ sortedTyvars t ↔ a ∈ t.tyvars := by
  unfold sortedTyvars
  induction t.tyvars with
  | nil => simp
  | cons b l ih => simp [mem_insertName, ih]

/-- `new_basic_type_definition tyname (absname, repname) th`: from `th : ⊢ P x`
define a type in bijection with `P`, and return
`⊢ abs (rep a) = a` and `⊢ P r = (rep (abs r) = r)`. -/
def newBasicTypeDefinition (T : Theory) (tyname : String) (absrep : String × String) (th : Thm) :
    Except String (Theory × Thm × Thm) :=
  let (absname, repname) := absrep
  match h₁ : T.consts[absname]?, h₂ : T.consts[repname]? with
  | none, none =>
    match th with
    | ⟨T₀, [], .comb P x, _, d⟩ =>
      match T₀.isSuffix T with
      | isFalse _ => .error "new_basic_type_definition: theorem of a different theory"
      | isTrue hT =>
      if h₃ : freesin [] P = false then
        .error "new_basic_type_definition: Predicate is not closed"
      else if h₄ : tyname = "bool" ∨ tyname = "fun" then
        .error "new_basic_type_definition: Type already defined"
      else match h₅ : T.types[tyname]? with
      | some _ => .error "new_basic_type_definition: Type already defined"
      | none =>
        if h₆ : absname = repname then
          .error s!"new_constant: constant {repname} has already been declared"
        else
        let vs := sortedTyvars P
        let T' := T.extend (.typeDef tyname absname repname vs P x)
          ⟨fun e => h₄ (.inl e), fun e => h₄ (.inr e), Theory.tyConsts_none h₅,
            Theory.tmConsts_none h₁, Theory.tmConsts_none h₂, h₆,
            closed_of_freesin (Bool.not_eq_false _ ▸ h₃), sortedTyvars_nodup P,
            fun _ => mem_sortedTyvars, d.mono hT⟩
        let axs := Decl.typeDefAxioms tyname absname repname vs P
        have hax : ∀ φ ∈ axs, φ ∈ T'.decls.axioms := fun φ h => by
          simp only [T', Theory.extend, Decls.axioms, List.flatMap_cons, List.mem_append]
          exact .inl h
        .ok (T', {
          thy := T'
          hyps := []
          concl := axs[0]'Nat.zero_lt_two
          prf := .typeDefAbsRep tyname
          valid := .ax (hax _ (List.getElem_mem _)) }, {
          thy := T'
          hyps := []
          concl := axs[1]'Nat.one_lt_two
          prf := .typeDefRepAbs tyname
          valid := .ax (hax _ (List.getElem_mem _)) })
    | ⟨_, _ :: _, _, _, _⟩ => .error "new_basic_type_definition: Assumptions in theorem"
    | ⟨_, [], _, _, _⟩ => .error "new_basic_type_definition: Not a combination"
  | _, _ => .error "new_basic_type_definition: Constant(s) already in use"

end Kernel
end HOL
