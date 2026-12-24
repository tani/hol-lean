import HOL

namespace FiniteFamiliesIntegration
open HOL.Native
variable {α β γ : Type} [Nonempty α] [Nonempty β] [CommMonoid γ]

-- Concrete tests must use the executable decisions, not classical ones.
example (s t : Finset ℕ) (f : ℕ → ℝ) (h : t ⊆ s) :
    (s \ t).sum f = s.sum f - t.sum f := SUM_DIFF f s t h
example (s t : Finset ℕ) (f : ℕ → γ) (h : t ⊆ s) :
    (s \ t).prod f * t.prod f = s.prod f := ITERATE_DIFF f s t h
example (s t u : Finset ℕ) (f : ℕ → ℝ) (h : Disjoint s t) (e : s ∪ t = u) :
    s.sum f + t.sum f = u.sum f := SUM_UNION_EQ f s t u ⟨h, e⟩
example (s : Finset ℕ) (f g : ℕ → ℝ) :
    (∑ i ∈ s, if i < 3 then f i else g i) =
      (s.filter (· < 3)).sum f + (s.filter (fun i => ¬ i < 3)).sum g := SUM_CASES s (· < 3) f g
example (s : Finset α) (g : α → ℝ) (f : α → ℕ) :
    s.sum g = ∑ i ∈ s.image f, (s.filter fun x => f x = i).sum g := SUM_IMAGE_GEN f g s

-- The target may be infinite; only the fibres of this map are bounded by s.
example (s : Finset α) (g : α → ℝ) (f : α → ℕ) :
    (∑ᶠ i ∈ (Set.univ : Set ℕ), (s.filter fun x => f x = i).sum g) = s.sum g :=
  SUM_GROUP f g s Set.univ (Set.subset_univ _)
example (s : Finset α) (g : α → ℝ) (t : Set β) (r : α → β → Prop) [DecidableRel r]
    (h : ∀ i ∈ s, ∃! j, j ∈ t ∧ r i j) :
    (∑ᶠ j ∈ t, (s.filter fun i => r i j).sum g) = s.sum g := SUM_GROUP_RELATION r g s t h
example (f : α → ℝ) (s : Set α) (h : Function.support f ⊆ s) :
    (∑ᶠ i ∈ s, f i) = ∑ᶠ i, f i := SUM_UNIV f s h

example (s : Finset α) (t : α → Finset β) (x : α → β → ℝ) :
    (∑ i ∈ s, (t i).sum (x i)) = ∑ z ∈ s.sigma (α := fun _ => β) t, x z.1 z.2 :=
  SUM_SUM_PRODUCT s t x
example (s : Finset α) (t : α → Finset β) (x : α → β → γ) :
    (∏ i ∈ s, (t i).prod (x i)) = ∏ z ∈ s.sigma (α := fun _ => β) t, x z.1 z.2 :=
  ITERATE_ITERATE_PRODUCT s t x
example (s : Finset ℕ) (x : ℕ → ℕ → ℕ) :
    (∑ z ∈ s.sigma (α := fun _ => ℕ) (fun _ => ∅), x z.1 z.2) = 0 := by
  rw [← NSUM_NSUM_PRODUCT s (fun _ => ∅) x]
  simp

example [DecidableEq β] (s : Finset α) (t : α → Finset β) (h : (s : Set α).PairwiseDisjoint t) :
    (s.biUnion t).card = ∑ i ∈ s, (t i).card := CARD_UNIONS_IMAGE t s h
example [DecidableEq α] (s : Finset (Finset α)) (h : (s : Set (Finset α)).PairwiseDisjoint id) :
    (s.biUnion id).card = ∑ t ∈ s, t.card := CARD_UNIONS s h
-- Distinct members may overlap on zeros, so disjointness is only required on the support.
example (s : Finset (Finset ℕ)) (f : ℕ → ℕ)
    (h : (s : Set (Finset ℕ)).PairwiseDisjoint fun t => t.filter fun i => f i ≠ 0) :
    (s.biUnion id).sum f = ∑ t ∈ s, t.sum f := NSUM_UNIONS_NONZERO f s h

example (s : Set α) (f : α → ℝ) : Function.support f ⊆ s → (∑ᶠ i ∈ s, f i) = ∑ᶠ i, f i := by
  hol_light "REWRITE_TAC[ETA_AX] THEN MATCH_ACCEPT_TAC SUM_UNIV"
example (s : Set α) (f : α → ℕ) : Function.mulSupport f ⊆ s → (∏ᶠ i ∈ s, f i) = ∏ᶠ i, f i := by
  hol_light "REWRITE_TAC[nproduct; ETA_AX] THEN SIMP_TAC[ITERATE_UNIV; MONOIDAL_MUL]"
example (s : Finset α) (t : α → Finset β) (x : α → β → ℝ) :
    (∑ i ∈ s, (t i).sum (x i)) = ∑ z ∈ s.sigma (α := fun _ => β) t, x z.1 z.2 := by
  hol_light "REWRITE_TAC[ETA_AX]"
example [DecidableEq β] (s : Finset α) (t : α → Finset β) (x : β → ℝ) :
    (s.biUnion t).sum x = ∑ᶠ i ∈ ⋃ j ∈ (s : Set α), (t j : Set β), x i := by
  hol_light "REWRITE_TAC[ETA_AX]"
example (f : ℕ → ℝ) : ∀ s t : Finset ℕ, t ⊆ s → (s \ t).sum f = s.sum f - t.sum f := by
  hol_light "SIMP_TAC[SUM_DIFF]"
example (f : ℕ → ℝ) : ∀ s t : Finset ℕ, Disjoint s t → (s ∪ t).sum f = s.sum f + t.sum f := by
  hol_light "SIMP_TAC[SUM_UNION]"

end FiniteFamiliesIntegration
