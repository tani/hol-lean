import HOL.Kernel.Thm
/-
Lemmas from which `HOL/Certify/Derivation.lean` builds proofs of `Derives` and `Wf`.  Compared
with the rules of `HOL/Kernel/Thm.lean`, results of computations are separate arguments, with an
equation that the kernel of Lean checks by evaluation.
-/
namespace HOL.Certify
open HOL.Term HOL.Kernel HOL.Decls

variable {T : Decls} {Γ Δ Θ : List Term}

/-! ### Primitive rules -/

theorem refl {t : Term} {a : Ty} (w : WT T t) (e : t.typeOf = a) :
    Derives T [] (.comb (.comb (eqConst a) t) t) := by
  subst e; exact .refl w

theorem assume {t : Term} (w : WT T t) (e : t.typeOf = .bool) : Derives T [t] t := .assume w e

theorem beta {x : String} {a b : Ty} {t : Term} (ha : T.wfTy a = true) (w : WT T t)
    (e : t.typeOf = b) :
    Derives T [] (.comb (.comb (eqConst b) (.comb (.abs x a t) (.var x a))) t) := by
  subst e; exact .beta ha w

theorem trans (hT : Wf T) {a b : Ty} {s t t' u : Term}
    (d₁ : Derives T Γ (.comb (.comb (.const "=" a) s) t))
    (d₂ : Derives T Δ (.comb (.comb (.const "=" b) t') u)) (h : Alpha t t')
    (e : termUnion Γ Δ = Θ) : Derives T Θ (.comb (.comb (.const "=" a) s) u) :=
  e ▸ trans_valid hT d₁ d₂ h

theorem mkComb (hT : Wf T) {a b c d : Ty} {f g x y : Term}
    (d₁ : Derives T Γ (.comb (.comb (.const "=" (.fn (.fn a b) c)) f) g))
    (d₂ : Derives T Δ (.comb (.comb (.const "=" (.fn a d)) x) y)) (e : termUnion Γ Δ = Θ) :
    Derives T Θ (.comb (.comb (eqConst b) (.comb f x)) (.comb g y)) :=
  e ▸ mkComb_valid hT d₁ d₂

theorem abs (hT : Wf T) {x : String} {ty a c : Ty} {l r : Term} (w : T.wfTy ty = true)
    (d : Derives T Γ (.comb (.comb (.const "=" (.fn a c)) l) r))
    (h : Γ.any (vfreeIn (x, ty)) = false) :
    Derives T Γ (.comb (.comb (eqConst (.fn ty a)) (.abs x ty l)) (.abs x ty r)) :=
  abs_valid hT w d h

theorem eqMp (hT : Wf T) {a : Ty} {l r c : Term}
    (d₁ : Derives T Γ (.comb (.comb (.const "=" a) l) r)) (d₂ : Derives T Δ c) (h : Alpha l c)
    (e : termUnion Γ Δ = Θ) : Derives T Θ r :=
  e ▸ eqMp_valid hT d₁ d₂ h

theorem deduct (hT : Wf T) {p q : Term} (d₁ : Derives T Γ p) (d₂ : Derives T Δ q)
    (e : termUnion (termRemove q Γ) (termRemove p Δ) = Θ) :
    Derives T Θ (.comb (.comb (eqConst .bool) p) q) :=
  e ▸ deduct_valid hT d₁ d₂

theorem instType (hT : Wf T) {i : TySubst} {p r : Term} (hi : OkTySubst T i) (d : Derives T Γ p)
    (g : (termImage (HOL.Kernel.inst i) Γ).get? Γ = some Δ)
    (h : (HOL.Kernel.inst i p).get? p = some r) : Derives T Δ r :=
  instType_valid hT hi d g h

theorem inst (hT : Wf T) {θ : TmSubst} {p r : Term} (hi : OkSubst T θ) (d : Derives T Γ p)
    (g : (termImage (substU θ) Γ).get? Γ = some Δ) (h : (vsubst? θ p).getD p = r) :
    Derives T Δ r :=
  h ▸ inst_valid hT hi d g

theorem alpha {s t : Term} (h : aconv s t = true) : Alpha s t := aconv_iff.1 h

/-! ### Side conditions of substitutions -/

theorem okTySubst_nil : OkTySubst T [] := by simp [OkTySubst]

theorem okTySubst_cons {a : Ty} {v : String} {i : TySubst} (h : T.wfTy a = true)
    (hi : OkTySubst T i) : OkTySubst T ((a, v) :: i) := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact h
  · exact hi p hp

theorem okSubst_nil : OkSubst T [] := by simp [OkSubst]

theorem okSubst_cons {t : Term} {x : String} {a : Ty} {θ : TmSubst} (w : WT T t)
    (e : t.typeOf = a) (h : OkSubst T θ) : OkSubst T ((t, (x, a)) :: θ) := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨w, e⟩
  · exact h p hp

/-! ### Types and terms -/

theorem wfTy_fn' {a b : Ty} (ha : T.wfTy a = true) (hb : T.wfTy b = true) :
    T.wfTy (.fn a b) = true := by
  simp [wfTy, ha, hb]

theorem wfTy_app {c : String} {l : List Ty} {n : Nat} (e : l.length = n)
    (h : (c, n) ∈ T.tyConsts) (hl : T.wfTyList l = true) : T.wfTy (.app c l) = true := by
  subst e; simp [wfTy, h, hl]

theorem wfTyList_nil : T.wfTyList [] = true := by simp [wfTyList]

theorem wfTyList_cons {a : Ty} {l : List Ty} (ha : T.wfTy a = true) (hl : T.wfTyList l = true) :
    T.wfTyList (a :: l) = true := by
  simp [wfTyList, ha, hl]

theorem wt_const {c : String} {σ τ : Ty} (i : TySubst) (h : (c, σ) ∈ T.tmConsts)
    (e : σ.subst i = τ) (w : T.wfTy τ = true) : WT T (.const c τ) := by
  subst e; exact .const i h w

theorem eq_mem : ("=", Ty.fn (.var "A") (.fn (.var "A") .bool)) ∈ T.tmConsts := by
  simp [tmConsts]

/-! ### What a declaration adds -/

variable {d : Decl}

theorem tyConst_mem {p : String × Nat} (h : p ∈ d.tyConsts) : p ∈ tyConsts (d :: T) :=
  List.mem_flatMap.2 ⟨d, .head _, h⟩

theorem tmConst_mem {p : String × Ty} (h : p ∈ d.tmConsts) : p ∈ tmConsts (d :: T) :=
  List.mem_append_left _ (List.mem_flatMap.2 ⟨d, .head _, h⟩)

/-- The first theorem a declaration makes derivable. -/
theorem axiom₀ {φ : Term} {l : List Term} (h : d.axioms = φ :: l) : Derives (d :: T) [] φ :=
  .ax (List.mem_flatMap.2 ⟨d, .head _, h ▸ .head _⟩)

/-- The second one, of a type definition. -/
theorem axiom₁ {φ ψ : Term} {l : List Term} (h : d.axioms = ψ :: φ :: l) :
    Derives (d :: T) [] φ :=
  .ax (List.mem_flatMap.2 ⟨d, .head _, h ▸ .tail _ (.head _)⟩)

/-! ### Well-formed theories -/

theorem wf_newType {n : String} {k : Nat} (hT : Wf T) (h₁ : n ≠ "bool") (h₂ : n ≠ "fun")
    (h : n ∉ T.tyConsts.map Prod.fst) : Wf (.newType n k :: T) :=
  .cons hT ⟨h₁, h₂, h⟩

theorem wf_newConst {c : String} {a : Ty} (hT : Wf T) (w : T.wfTy a = true)
    (h : c ∉ T.tmConsts.map Prod.fst) : Wf (.newConst c a :: T) :=
  .cons hT ⟨w, h⟩

theorem wf_newAxiom {φ : Term} (hT : Wf T) (w : WT T φ) (e : φ.typeOf = .bool) :
    Wf (.newAxiom φ :: T) :=
  .cons hT ⟨w, e⟩

theorem wf_constDef {c : String} {r : Term} (hT : Wf T) (w : WT T r)
    (h : c ∉ T.tmConsts.map Prod.fst) (hc : freesin [] r = true)
    (hv : r.tyvars.all (fun a => decide (a ∈ r.typeOf.vars)) = true) :
    Wf (.constDef c r :: T) :=
  .cons hT ⟨w, h, closed_of_freesin hc, fun a ha => of_decide_eq_true (List.all_eq_true.1 hv a ha)⟩

theorem wf_typeDef {n abs rep : String} {vs : List String} {P x : Term} (hT : Wf T)
    (h₁ : n ≠ "bool") (h₂ : n ≠ "fun") (h₃ : n ∉ T.tyConsts.map Prod.fst)
    (h₄ : abs ∉ T.tmConsts.map Prod.fst) (h₅ : rep ∉ T.tmConsts.map Prod.fst) (h₆ : abs ≠ rep)
    (hc : freesin [] P = true) (hn : vs.Nodup)
    (hv : (vs.all (fun a => decide (a ∈ P.tyvars)) &&
      P.tyvars.all (fun a => decide (a ∈ vs))) = true)
    (d : Derives T [] (.comb P x)) : Wf (.typeDef n abs rep vs P x :: T) := by
  rw [Bool.and_eq_true] at hv
  exact .cons hT ⟨h₁, h₂, h₃, h₄, h₅, h₆, closed_of_freesin hc, hn, fun a =>
    ⟨fun h => of_decide_eq_true (List.all_eq_true.1 hv.1 a h),
     fun h => of_decide_eq_true (List.all_eq_true.1 hv.2 a h)⟩, d⟩

end HOL.Certify
