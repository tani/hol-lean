import HOL.ExportFaithful

namespace HOL.Export.Statement
open Lean

/-- A target type pair may denote an HOL type even when it was emitted from
    a different HOL type with the same denotation. -/
def CompatibleType (v : Vocabulary) (M : Interp) (Γ : Scope) (δ : TyVal)
    (a : Ty) (p : Pair) : Prop :=
  ∃ b, ty v Γ b = some p ∧ b.den M.ty δ = a.den M.ty δ

/-- Closure of the source readings under all the laws required of a target
    interpretation. In particular lambda is closed under semantic, not merely
    syntactic, equality of the binder type. -/
inductive TargetReads (v : Vocabulary) (M : Interp) (δ : TyVal) :
    Scope → Val M.ty δ → (a : Ty) → Expr → (a.den M.ty δ).carrier → Prop where
  | var {Γ ρ x a k} : Γ[k]? = some (.term x a) →
      (∀ j < k, Γ[j]? ≠ some (.term x a)) → TargetReads v M δ Γ ρ a (.bvar k) (ρ x a)
  | con {Γ ρ c a e} : constant v Γ c a = some e →
      TargetReads v M δ Γ ρ a e (M.const c a δ)
  | app {Γ ρ a b f x F X} : TargetReads v M δ Γ ρ (.fn a b) f F →
      TargetReads v M δ Γ ρ a x X → TargetReads v M δ Γ ρ b (.app f x) (F X)
  | lam {Γ ρ a b x A i e n F} : CompatibleType v M Γ δ a (A,i) →
      (∀ y, TargetReads v M δ (.term x a :: Γ) (ρ.update x a y) b e (F y)) →
      TargetReads v M δ Γ ρ (.fn a b) (.lam n A e .default) F

inductive TargetSatisfies (v : Vocabulary) (M : Interp) (δ : TyVal) :
    Scope → Val M.ty δ → Expr → Prop where
  | atom {Γ ρ e P} : TargetReads v M δ Γ ρ .bool e P → P → TargetSatisfies v M δ Γ ρ e
  | imp {Γ ρ e b P} : TargetReads v M δ Γ ρ .bool e P →
      (P → TargetSatisfies v M δ (.hyp :: Γ) ρ b) →
      TargetSatisfies v M δ Γ ρ (.forallE `h e b .default)
  | all {Γ ρ x a A i b} : CompatibleType v M Γ δ a (A,i) →
      (∀ y, TargetSatisfies v M δ (.term x a :: Γ) (ρ.update x a y) b) →
      TargetSatisfies v M δ Γ ρ (.forallE (.mkSimple x) A b .default)

inductive TargetUniversally (v : Vocabulary) (M : Interp) : Scope → TyVal → Expr → Prop where
  | body {Γ δ e} : (∀ ρ, TargetSatisfies v M δ Γ ρ e) → TargetUniversally v M Γ δ e
  | param {Γ δ x b} :
      (∀ A : HolType, TargetUniversally v M (.inst x :: .type x :: Γ)
        (fun y => if y = x then A else δ y) b) →
      TargetUniversally v M Γ δ (.forallE (.mkSimple x) (.sort 1)
        (.forallE instName (.app (.const ``Nonempty [1]) (.bvar 0)) b .instImplicit) .implicit)

/-- Sufficient consistency conditions, expressed without a target interpretation
    or a faithfulness hypothesis. The truth clauses rule out clashes between
    the different possible readings of a single expression. -/
structure ReadingCoherence (v : Vocabulary) (M : Interp) : Prop where
  types : ∀ Γ δ a b p, ty v Γ a = some p → ty v Γ b = some p →
    a.den M.ty δ = b.den M.ty δ
  values : ∀ Γ δ ρ a e (z w : (a.den M.ty δ).carrier),
    TargetReads v M δ Γ ρ a e z → TargetReads v M δ Γ ρ a e w → z = w
  atom : ∀ Γ δ ρ e P, TargetReads v M δ Γ ρ .bool e P →
    TargetSatisfies v M δ Γ ρ e → P
  imp : ∀ Γ δ ρ e b P, TargetReads v M δ Γ ρ .bool e P →
    TargetSatisfies v M δ Γ ρ (.forallE `h e b .default) →
    P → TargetSatisfies v M δ (.hyp :: Γ) ρ b

noncomputable section

private def readingCarrier (v : Vocabulary) (M : Interp) (Γ : Scope) (δ : TyVal)
    (p : Pair) : Option HolType := by
  classical
  exact if h : ∃ a, ty v Γ a = some p then some ((Classical.choose h).den M.ty δ) else none

private theorem readingCarrier_eq {v : Vocabulary} {M : Interp} (h : ReadingCoherence v M)
    {Γ δ a p} (ht : CompatibleType v M Γ δ a p) :
    readingCarrier v M Γ δ p = some (a.den M.ty δ) := by
  obtain ⟨b,hb,eq⟩ := ht
  have ex : ∃ a, ty v Γ a = some p := ⟨b, hb⟩
  simp only [readingCarrier, dite_eq_left ex, Option.some.injEq]
  exact (h.types Γ δ _ b p (Classical.choose_spec ex) hb).trans eq

private theorem readingCarrier_has {v : Vocabulary} {M : Interp} {Γ δ p a}
    (h : readingCarrier v M Γ δ p = some (a.den M.ty δ)) : CompatibleType v M Γ δ a p := by
  unfold readingCarrier at h
  split at h
  · rename_i ex
    exact ⟨_, Classical.choose_spec ex, Option.some.inj h⟩
  · contradiction

private def readingValue (v : Vocabulary) (M : Interp) (Γ : Scope) (δ : TyVal)
    (ρ : Val M.ty δ) (a : Ty) (e : Expr) : Option (a.den M.ty δ).carrier := by
  classical
  exact if h : ∃ z, TargetReads v M δ Γ ρ a e z then some (Classical.choose h) else none

private theorem readingValue_eq {v : Vocabulary} {M : Interp} (h : ReadingCoherence v M)
    {Γ δ ρ a e z} (r : TargetReads v M δ Γ ρ a e z) :
    readingValue v M Γ δ ρ a e = some z := by
  have ex : ∃ z, TargetReads v M δ Γ ρ a e z := ⟨z,r⟩
  simp only [readingValue, dite_eq_left ex, Option.some.injEq]
  exact h.values Γ δ ρ a e _ _ (Classical.choose_spec ex) r

private theorem readingValue_has {v : Vocabulary} {M : Interp} {Γ δ ρ a e z}
    (h : readingValue v M Γ δ ρ a e = some z) : TargetReads v M δ Γ ρ a e z := by
  unfold readingValue at h
  split at h
  · rename_i ex
    have eq := Option.some.inj h
    rw [← eq]
    exact Classical.choose_spec ex
  · contradiction

/-- Coherent source mappings construct a target interpretation; no pre-existing
    interpretation or faithfulness witness is used. -/
def ReadingCoherence.interpretation {v : Vocabulary} {M : Interp}
    (h : ReadingCoherence v M) : Interpretation M where
  carrier := readingCarrier v M
  value := readingValue v M
  holds := fun Γ δ ρ e => TargetSatisfies v M δ Γ ρ e
  closed := TargetUniversally v M
  var hs first := readingValue_eq h (.var hs first)
  app hf hx := readingValue_eq h (.app (readingValue_has hf) (readingValue_has hx))
  lam hc body := readingValue_eq h (.lam (readingCarrier_has hc) (fun y => readingValue_has (body y)))
  atom hv := ⟨h.atom _ _ _ _ _ (readingValue_has hv), TargetSatisfies.atom (readingValue_has hv)⟩
  imp hv := ⟨h.imp _ _ _ _ _ _ (readingValue_has hv), TargetSatisfies.imp (readingValue_has hv)⟩
  all hc body := .all (readingCarrier_has hc) body
  body h := .body h
  param h := .param h

theorem ReadingCoherence.faithful {v : Vocabulary} {M : Interp}
    (h : ReadingCoherence v M) (covers : Covers v) : Faithful v h.interpretation where
  toCovers := covers
  types_ok _ a _ ht _ := readingCarrier_eq h ⟨a,ht,rfl⟩
  constants_ok _ _ _ _ ht _ ρ := readingValue_eq h (ρ := ρ) (.con ht)

end

/-- The original source-indexed semantics embeds into the closure used above,
    independently of any coherence assumption. -/
theorem Reads.target {v : Vocabulary} {M : Interp} {δ Γ ρ a e z}
    (r : Reads v M δ Γ ρ a e z) : TargetReads v M δ Γ ρ a e z := by
  induction r with
  | var hs first => exact .var hs first
  | con ht => exact .con ht
  | app _ _ ih jh => exact .app ih jh
  | lam ht _ ih => exact .lam ⟨_,ht,rfl⟩ ih

theorem Satisfies.target {v : Vocabulary} {M : Interp} {δ Γ ρ e}
    (r : Satisfies v M δ Γ ρ e) : TargetSatisfies v M δ Γ ρ e := by
  induction r with
  | atom hr hp => exact .atom hr.target hp
  | imp hr _ ih => exact .imp hr.target ih
  | all ht _ ih => exact .all ⟨_,ht,rfl⟩ ih

theorem Universally.target {v : Vocabulary} {M : Interp} {Γ δ e}
    (r : Universally v M Γ δ e) : TargetUniversally v M Γ δ e := by
  induction r with
  | body h => exact .body fun ρ => Satisfies.target (h ρ)
  | param _ ih => exact .param ih

/-- A name-indexed valuation cannot retain two independent values for
    shadowed occurrences of the same HOL variable. Thus no value function of
    the present interface can implement the usual lexical reading of the
    outer slot after the inner slot has been updated. -/
theorem shadowed_slots_obstruction {M : Interp} {δ : TyVal} (x : String)
    (V : Val M.ty δ → Option Prop) :
    ¬ (∀ (ρ : Val M.ty δ) (inner : Prop),
      V (ρ.update x .bool inner) = some (ρ x .bool)) := by
  intro h
  let ρ : Val M.ty δ := fun _ a => (a.den M.ty δ).default
  have upd : (ρ.update x .bool True).update x .bool False =
      (ρ.update x .bool False).update x .bool False := by
    funext y a
    by_cases hx : x = y
    · subst y
      by_cases ha : Ty.bool = a
      · subst a; simp [Val.update]
      · simp [Val.update, ha]
    · simp [Val.update, hx]
  have ht := h (ρ.update x .bool True) False
  have hf := h (ρ.update x .bool False) False
  rw [upd] at ht
  simp only [Val.update, ↓reduceDIte, and_self] at ht hf
  have eq : True = False := Option.some.inj (ht.symm.trans hf)
  exact of_eq_true (Eq.symm eq)

end HOL.Export.Statement
