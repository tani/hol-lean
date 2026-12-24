import HOL

namespace FiniteDomainsIntegration
open HOL.Native Classical
variable {α β γ : Type} [Nonempty α] [Nonempty β] [CommMonoid γ]

example (n : ℕ) : (↑(Finset.range n) : Set ℕ) =
    if n = 0 then ∅ else ↑(Finset.Icc 0 (n - 1)) := NUMSEG_LT n

example (s t : Finset α) (f : α → ℝ) (hd : Disjoint s t) :
    (s ∪ t).sum f = s.sum f + t.sum f := SUM_UNION f s t hd
example (s t : Finset α) (f : α → ℝ) :
    s.sum f + t.sum f = (s ∪ t).sum f + (s ∩ t).sum f := SUM_INCL_EXCL s t f
example (s : Finset α) (t : Finset β) (f : α → β → ℕ) :
    ∑ x ∈ s, ∑ y ∈ t, f x y = ∑ y ∈ t, ∑ x ∈ s, f x y := NSUM_SWAP f s t
example (s t : Finset α) (f : α → γ) (hd : Disjoint s t) :
    (s ∪ t).prod f = s.prod f * t.prod f := ITERATE_UNION f s t hd
example (s : Finset α) (t : Finset β) (f : α → β → γ) :
    ∏ x ∈ s, ∏ y ∈ t, f x y = ∏ y ∈ t, ∏ x ∈ s, f x y := ITERATE_SWAP f s t
example (s : Finset α) (P : α → Prop) (f g : α → ℝ) :
    (∑ x ∈ s, if P x then f x else g x) = (s.filter P).sum f + (s.filter fun x => ¬P x).sum g :=
  SUM_CASES s P f g
example (s : Finset α) (f : α → ℝ) (b : ℝ) (h : ∀ x ∈ s, f x ≤ b) :
    s.sum f ≤ s.card * b := SUM_BOUND s f b h
example (f : ℕ → ℝ) (k : ℕ) :
    (Finset.range (k + 1)).sum f = (Finset.range k).sum f + f k := (SUM_CLAUSES_NUMSEG_LT f).2 k
hol_prove RANGE_SET_LT : `!n:num. (\i:num. i < n) = {i | i < n}` by REWRITE_TAC[EXTENSION; IN_ELIM_THM]
example (f : ℕ → ℕ) (k : ℕ) :
    (Finset.range (k + 1)).sum f = (Finset.range k).sum f + f k := by
  hol_light "REWRITE_TAC[RANGE_SET_LT; GSYM ADD1; NSUM_CLAUSES_NUMSEG_LT]"

example (f g : α → β → β) (b : β) (s : Set α) (hs : s.Finite)
    (he : Set.EqOn f g s) (hf : LeftCommutative f) (hg : LeftCommutative g) :
    hs.toFinset.val.foldr f b = hs.toFinset.val.foldr g b := ITSET_EQ s f g b ⟨hs, he, hf, hg⟩
example (f : α → β → β) (b : β) (s : Set α) (hs : s.Finite) (hf : LeftCommutative f) (x : α) :
    (insert x hs.toFinset).val.foldr f b =
      if x ∈ s then hs.toFinset.val.foldr f b else f x (hs.toFinset.val.foldr f b) :=
  (FINITE_RECURSION f b hf).2 x s hs
example (f : α → β → β) (b : β) (s : Set α) (hs : s.Finite) (hf : LeftCommutative f) (x : α) :
    hs.toFinset.val.foldr f b = if x ∈ s then f x ((hs.toFinset.erase x).val.foldr f b)
      else (hs.toFinset.erase x).val.foldr f b := (FINITE_RECURSION_DELETE f b hf).2 x s hs

-- The representation does not require a choice of enumeration when
-- moving multiset goals back to HOL.
example (f : α → β → β) (b : β) (hf : LeftCommutative f) :
    (0 : Multiset α).foldr f b = b ∧ ∀ (x : α) (s : Set α) (h : s.Finite),
      (insert x h.toFinset).val.foldr f b =
        if x ∈ s then h.toFinset.val.foldr f b else f x (h.toFinset.val.foldr f b) := by
  revert f b
  hol_light "MATCH_ACCEPT_TAC (REWRITE_RULE[IN] FINITE_RECURSION)"
example : ∀ (f : α → β → β) (b : β) (_hf : LeftCommutative f),
    (0 : Multiset α).foldr f b = b ∧ ∀ (x : α) (s : Set α) (h : s.Finite),
      h.toFinset.val.foldr f b = if x ∈ s then f x ((h.toFinset.erase x).val.foldr f b)
        else (h.toFinset.erase x).val.foldr f b := by
  hol_light "REWRITE_TAC[DIFF; IN_SING] THEN REWRITE_TAC[IN] THEN
    MATCH_ACCEPT_TAC (REWRITE_RULE[IN] (REWRITE_RULE[DELETE; DIFF; IN_SING] FINITE_RECURSION_DELETE))"
example : ∀ (s : Set α) (f g : α → β → β) (b : β)
    (h : s.Finite ∧ Set.EqOn f g s ∧ LeftCommutative f ∧ LeftCommutative g),
    @Multiset.foldr _ _ f h.2.2.1 b h.1.toFinset.val =
      @Multiset.foldr _ _ g h.2.2.2 b h.1.toFinset.val := by
  hol_light "MATCH_ACCEPT_TAC (REWRITE_RULE[IN] ITSET_EQ)"

example (m n : ℕ) (f g : ℕ → ℝ) (h : ∀ i ∈ Finset.Icc m n, f i ≤ g i) :
    (Finset.Icc m n).sum f ≤ (Finset.Icc m n).sum g := SUM_LE_NUMSEG f g m n h
example (p : α → α) (s : Set α) (f : α → ℝ) (h : Set.BijOn p s s) :
    ∑ᶠ i ∈ s, f i = ∑ᶠ i ∈ s, (f ∘ p) i := SUM_BIJECTION f p s h
example (s : Set α) (t : Set β) (f : α → ℝ) (g : β → ℝ) (p : α → β)
    (h : Set.BijOn p s t) (he : Set.EqOn (g ∘ p) f s) :
    ∑ᶠ i ∈ s, f i = ∑ᶠ j ∈ t, g j := SUM_EQ_GENERAL s t f g p ⟨h, he⟩
example (s : Set α) (hs : s.Finite) (f : α → β → β) (b : β) :
    ∃ (a : β) (n : ℕ) (l : List α), l.Nodup ∧ l.length = n ∧
      (l.toFinset : Set α) = s ∧ l.foldr f b = a := FINREC_EXISTS_LEMMA f b s hs

end FiniteDomainsIntegration
