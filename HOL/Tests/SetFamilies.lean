import HOL

namespace SetFamiliesIntegration
open HOL.Native
variable {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ]
variable (s : Set α) (t : α → Set β) (f : α → β) (F G : Set (Set α))

example : (⋃ i ∈ s, t i) = {x | ∃ i ∈ s, x ∈ t i} := UNIONS_IMAGE t s
example : (⋂ i ∈ s, t i) = {x | ∀ i ∈ s, x ∈ t i} := INTERS_IMAGE t s
example : f '' ⋃₀ F = ⋃ u ∈ F, f '' u := IMAGE_UNIONS f F
example : f '' ⋂₀ F ⊆ ⋂ u ∈ F, f '' u := IMAGE_INTERS_SUBSET f F
example : F.Pairwise Disjoint ∧ G ⊆ F → ⋃₀ F \ ⋃₀ G = ⋃₀ (F \ G) :=
  DIFF_UNIONS_PAIRWISE_DISJOINT F G
example (U : Set (Set β)) : (⋃₀ F) ×ˢ (⋃₀ U) = ⋃ u ∈ F, ⋃ v ∈ U, u ×ˢ v :=
  CROSS_UNIONS_UNIONS F U
example (T : α → Set (Set β)) :
    (⋃ i ∈ s, ⋂₀ T i) = ⋂ g ∈ s.pi T, ⋃ i ∈ s, g i := UNIONS_OVER_INTERS T s
example (h : α → β → Set γ) :
    (⋃ i, ⋃ j ∈ t i, h i j) = {x | ∃ i, ∃ j ∈ t i, x ∈ h i j} :=
  (UNIONS_GSPEC (A := α) (B := β) (C := γ) (D := γ)).2.1 t h

example (u : Set β) : Set.InjOn f s ∧ u.Finite → (s ∩ f ⁻¹' u).Finite :=
  FINITE_IMAGE_INJ_GENERAL f u s
example : s.Infinite ∧ (f '' s).Finite → ∃ a ∈ s, (s ∩ f ⁻¹' {f a}).Infinite :=
  FINITE_IMAGE_INFINITE f s
example : (𝒫 s).Finite ↔ s.Finite := FINITE_POWERSET_EQ s
example (u : Finset α) (v : α → Finset β) (n : ℕ) (h : ∀ i ∈ u, (v i).card = n) :
    (u.sigma (α := fun _ => β) v).card = u.card * n := HAS_SIZE_PRODUCT_DEPENDENT u v n h
example (u : Finset α) (v : α → Finset β) :
    (u.sigma (α := fun _ => β) v).card = ∑ i ∈ u, (v i).card := by
  hol_light "REWRITE_TAC[ETA_AX]"

-- Predicates on sets and sets of sets can occur in the same statement.
example (P : Set (Set α) → Prop) : P (insert s ∅) ∧ s ∈ F → ∃ U, P U ∧ U ⊆ F ∧ ⋃₀ U = s :=
  UNION_OF_INC P F s
example (P : Set β → Prop) : (∃ u ⊆ f '' s, P u) ↔ ∃ u ⊆ s, P (f '' u) :=
  EXISTS_SUBSET_IMAGE P f s
example (P : Set α → Prop) : (P ∅ ∧ ∀ x u, P u → P (insert x u)) → ∀ u, u.Finite → P u :=
  FINITE_INDUCT P

example (x : β) : x ∈ (⋃ i ∈ s, t i) ↔ ∃ i ∈ s, x ∈ t i := by
  hol_light "REWRITE_TAC[UNIONS_IMAGE; IN; IN_ELIM_THM]"
example (x : β) : x ∈ (⋂ i ∈ s, t i) ↔ ∀ i ∈ s, x ∈ t i := by
  hol_light "REWRITE_TAC[INTERS_IMAGE; IN; IN_ELIM_THM]"
example : (⋃ i ∈ s, t i) = ⋃₀ (t '' s) := by hol_light "REWRITE_TAC[UNIONS_IMAGE; IN]"
example (u : Set β) : s ×ˢ u = ∅ ↔ s = ∅ ∨ u = ∅ := by hol_light "REWRITE_TAC[CROSS_EQ_EMPTY]"

end SetFamiliesIntegration
