import HOL

namespace IterationIntegration
open HOL.Native
variable {α β : Type} [Nonempty α] [CommMonoid β]

example (f g : α → β) (s : Finset α) :
    (∏ i ∈ s, f i * g i) = s.prod f * s.prod g := ITERATE_OP f g s
example (f : α → β) (s : Set α) (h : ∀ x ∈ s, f x = 1) :
    (∏ᶠ x ∈ s, f x) = 1 := ITERATE_EQ_NEUTRAL f s h
example (f : α → ℝ) (s : Set α) : (∑ᶠ x ∈ s ∩ Function.support f, f x) = ∑ᶠ x ∈ s, f x :=
  SUM_SUPPORT f s
hol_prove PRODUCT_SUPPORT : `!f:A->real s.
    product (support ( * ) f s) f = product s f` by REWRITE_TAC[product; ITERATE_SUPPORT]
hol_export PRODUCT_SUPPORT as productSupport
example (f : α → ℝ) (s : Set α) : (∏ᶠ x ∈ s ∩ Function.mulSupport f, f x) = ∏ᶠ x ∈ s, f x :=
  productSupport f s

example (P : Set (Set α)) (s : Set α) (h : s ∈ P) : ∃ F, F ⊆ P ∧ ⋃₀ F = s :=
  ARBITRARY_UNION_OF_INC P s h
example (P : Set (Set α)) (s t : Set α) :
    ((∃ F, F.Finite ∧ F ⊆ P ∧ ⋂₀ F = s) ∧ ∃ F, F.Finite ∧ F ⊆ P ∧ ⋂₀ F = t) →
      ∃ F, F.Finite ∧ F ⊆ P ∧ ⋂₀ F = s ∩ t := FINITE_INTERSECTION_OF_INTER P s t

end IterationIntegration
