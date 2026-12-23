import HOL.Embedding

namespace HOL.Embedding
open Decls

variable {I : TyInterp} {δ : TyVal} {i : TySubst}

/-- Exactly the identifications imposed on the source environment by INST_TYPE. -/
def Compatible (I : TyInterp) (δ : TyVal) (i : TySubst) (S : String → Ty → Prop)
    (η : Val I (δ.subst I i)) : Prop :=
  ∀ x a b, S x a → S x b → a.subst i = b.subst i → HEq (η x a) (η x b)

theorem compatible_iff (S : String → Ty → Prop) (η : Val I (δ.subst I i)) :
    Compatible I δ i S η ↔
    ∃ ρ : Val I δ, ∀ x a, S x a → HEq (ρ x (a.subst i)) (η x a) := by
  classical
  constructor
  · intro h
    have existsAt (x : String) (b : Ty) : ∃ v : (b.den I δ).carrier,
        ∀ a, S x a → a.subst i = b → HEq v (η x a) := by
      by_cases e : ∃ a, S x a ∧ a.subst i = b
      · obtain ⟨a, ha, rfl⟩ := e
        refine ⟨cast (congrArg HolType.carrier (Ty.den_subst I δ i a).symm) (η x a), ?_⟩
        intro c hc he
        exact (cast_heq _ _).trans (h x a c ha hc he.symm)
      · exact ⟨HolType.default _, fun a ha eq => False.elim (e ⟨a, ha, eq⟩)⟩
    exact ⟨fun x b => Classical.choose (existsAt x b),
      fun x a ha => Classical.choose_spec (existsAt x _) a ha rfl⟩
  · rintro ⟨ρ, h⟩ x a b ha hb eq
    have cross : HEq (ρ x (a.subst i)) (ρ x (b.subst i)) := by rw [eq]
    exact (h x a ha).symm.trans (cross.trans (h x b hb))

/-- Exact semantic image of a type instance at fixed type valuation. -/
theorem instance_truth {T : Decls} {M : Interp} (hM : Model T M)
    {φ ψ : Term} (wt : T.WT φ) (ty : φ.typeOf = .bool) (e : Term.inst i φ = .ok ψ)
    (δ : TyVal) :
    (∀ ρ, ψ.Holds M δ ρ) ↔
    (∀ η, Compatible M.ty δ i (fun x a => φ.freeIn (x,a) = true) η →
      φ.Holds M (δ.subst M.ty i) η) := by
  have transport (ρ : Val M.ty δ) (η : Val M.ty (δ.subst M.ty i))
      (agree : ∀ x a, φ.freeIn (x,a) = true → HEq (ρ x (a.subst i)) (η x a)) :
      ψ.Holds M δ ρ ↔ φ.Holds M (δ.subst M.ty i) η := by
    have v := Term.eval_inst hM wt e ρ η agree
    rw [ty] at v
    exact iff_of_eq (eq_of_heq v)
  constructor
  · intro h η ok
    obtain ⟨ρ, hρ⟩ := (compatible_iff _ η).mp ok
    exact (transport ρ η hρ).mp (h ρ)
  · intro h ρ
    let η := Code.pull M.ty δ i ρ
    have hh : ∀ x a, φ.freeIn (x,a) = true → HEq (ρ x (a.subst i)) (η x a) :=
      fun _ _ _ => (cast_heq _ _).symm
    exact (transport ρ η hh).mpr (h η ((compatible_iff _ η).mpr ⟨ρ, hh⟩))

end HOL.Embedding

namespace HOL.Embedding.Collision
open Decls

def equalAt (a : Ty) := Term.mkEq (.var "x" a) (.var "y" a)
abbrev A : Ty := .var "A"
def i : TySubst := [(.bool, "A")]

theorem wellTyped (a : Ty) (ha : Decls.wfTy [] a) : Decls.WT [] (equalAt a) :=
  WT.mkEq (.var "x" ha) (.var "y" ha) rfl

theorem before : ¬ Decls.Derives [] [equalAt A] (equalAt .bool) := by
  intro d
  obtain ⟨M, hM⟩ := Model.nil
  let δ : TyVal := fun _ => HolType.prop
  let ρ : Val M.ty δ := fun x τ => match τ with
    | .bool => x = "x"
    | .var _ => True
    | .fn a b => (Ty.den M.ty δ (.fn a b)).default
    | .app c args => (Ty.den M.ty δ (.app c args)).default
  have hh : (equalAt A).Holds M δ ρ := by
    unfold equalAt
    rw [Term.holds_mkEq (s := .var "x" A) (t := .var "y" A) hM.eq rfl, Term.typeOf, Term.eval_var, Term.eval_var]
  have bad := soundness .nil hM d δ ρ (by simp only [List.mem_singleton]; rintro t rfl; exact hh)
  unfold equalAt at bad
  rw [Term.holds_mkEq (s := .var "x" .bool) (t := .var "y" .bool) hM.eq rfl, Term.typeOf, Term.eval_var, Term.eval_var] at bad
  change ("x" = "x") = ("y" = "x") at bad
  exact (by decide : ("y" : String) ≠ "x") (bad.mp rfl)

/-- Specialization can turn a non-derivable sequent into an assumption. -/
theorem nonreflection :
    Decls.OkTySubst [] i ∧
    Decls.WT [] (equalAt A) ∧ Decls.WT [] (equalAt .bool) ∧
    Term.instList i [equalAt A] = some [equalAt .bool] ∧
    Term.inst i (equalAt .bool) = .ok (equalAt .bool) ∧
    Decls.Derives [] [equalAt .bool] (equalAt .bool) ∧
    ¬ Decls.Derives [] [equalAt A] (equalAt .bool) := by
  refine ⟨?_, wellTyped _ rfl, wellTyped _ rfl, ?_, ?_,
    .assume (wellTyped _ rfl) rfl, before⟩
  · simp [Decls.OkTySubst, i, Decls.wfTy]
  · rfl
  · rfl

end HOL.Embedding.Collision

namespace HOL.Embedding
open Decls

/-- One environment shared across the entire sequent, not one per formula. -/
def Support (Γ : List Term) (φ : Term) (x : String) (a : Ty) : Prop :=
  ∃ t ∈ φ :: Γ, t.freeIn (x,a) = true

def AtVal (M : Interp) (δ : TyVal) (Γ : List Term) (φ : Term) : Prop :=
  ∀ ρ, (∀ h ∈ Γ, Term.Holds M δ ρ h) → φ.Holds M δ ρ

variable {T : Decls} {M : Interp} {i : TySubst}
variable {Γ Γ' : List Term} {φ φ' : Term}

/-- At a fixed type valuation, validity after instantiation is equivalent to
    validity before instantiation on precisely the compatible environments. -/
theorem instance_sequent (hM : Model T M) (δ : TyVal)
    (wt : ∀ t ∈ φ :: Γ, T.WT t ∧ t.typeOf = .bool)
    (eg : Term.instList i Γ = some Γ') (ep : Term.inst i φ = .ok φ') :
    AtVal M δ Γ' φ' ↔
    ∀ η, Compatible M.ty δ i (Support Γ φ) η →
      (∀ h ∈ Γ, Term.Holds M (δ.subst M.ty i) η h) → φ.Holds M (δ.subst M.ty i) η := by
  have tr (ρ : Val M.ty δ) (η : Val M.ty (δ.subst M.ty i))
      (ha : ∀ x a, Support Γ φ x a → HEq (ρ x (a.subst i)) (η x a))
      {t u : Term} (mem : t ∈ φ :: Γ) (e : Term.inst i t = .ok u) :
      u.Holds M δ ρ ↔ t.Holds M (δ.subst M.ty i) η := by
    have v := Term.eval_inst hM (wt t mem).1 e ρ η (fun x a h => ha x a ⟨t,mem,h⟩)
    rw [(wt t mem).2] at v
    exact iff_of_eq (eq_of_heq v)
  constructor
  · intro h η ok hh
    obtain ⟨ρ, ha⟩ := (compatible_iff _ η).mp ok
    apply (tr ρ η ha List.mem_cons_self ep).mp
    apply h ρ
    intro u hu
    obtain ⟨t, ht, e⟩ := Term.mem_instList eg hu
    exact (tr ρ η ha (List.mem_cons_of_mem _ ht) e).mpr (hh t ht)
  · intro h ρ hh
    let η := Code.pull M.ty δ i ρ
    have ha : ∀ x a, Support Γ φ x a → HEq (ρ x (a.subst i)) (η x a) :=
      fun _ _ _ => (cast_heq _ _).symm
    apply (tr ρ η ha List.mem_cons_self ep).mpr
    apply h η ((compatible_iff _ η).mpr ⟨ρ, ha⟩)
    intro t ht
    obtain ⟨u, hu, e⟩ := Term.instList_mem eg t ht
    exact (tr ρ η ha (List.mem_cons_of_mem _ ht) e).mp (hh u hu)

/-- If no two free variables coalesce, the environment restriction disappears.
    The original type valuation remains specialized. -/
theorem no_merge (hM : Model T M) (δ : TyVal)
    (wt : ∀ t ∈ φ :: Γ, T.WT t ∧ t.typeOf = .bool)
    (eg : Term.instList i Γ = some Γ') (ep : Term.inst i φ = .ok φ')
    (inj : ∀ x a b, Support Γ φ x a → Support Γ φ x b → a.subst i = b.subst i → a = b) :
    AtVal M δ Γ' φ' ↔ AtVal M (δ.subst M.ty i) Γ φ := by
  rw [instance_sequent hM δ wt eg ep]
  constructor
  · intro h η
    apply h η
    intro x a b ha hb he
    cases inj x a b ha hb he
    rfl
  · exact fun h η _ => h η

end HOL.Embedding
