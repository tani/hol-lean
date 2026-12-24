import HOL

namespace FiniteCardIntegration
open HOL.Native Classical
variable {α β : Type} [Nonempty α] [Nonempty β]
variable (a : α) (s t : Set α) (u : Set β) (f : α → β)

example : s.Finite ∧ s.ncard ≤ 1 ↔ s.Subsingleton := CARD_LE_1 s
example : s.Finite ∧ s.ncard ≤ 1 ↔ s.Subsingleton := by
  hol_light "REWRITE_TAC[GSYM CARD_LE_1] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]"

example : ({a} : Set α).ncard = 1 := CARD_SING a
example : ({a} : Set α).ncard = 1 := by hol_light "REWRITE_TAC[CARD_SING]"
example : s.Finite → (insert a s).ncard = if a ∈ s then s.ncard else s.ncard + 1 :=
  CARD_CLAUSES.2 a s
example : s.Finite → (f '' s).ncard ≤ s.ncard := CARD_IMAGE_LE f s
example : s.Finite ∧ Set.BijOn f s u → u.ncard = s.ncard := CARD_IMAGE_INJ_EQ f s u
example : s.Finite ∧ u.Finite ∧ s.ncard ≤ u.ncard → Nonempty (s ↪ u) := CARD_LE_INJ s u
example : s.Finite ∧ u.Finite ∧ s.ncard = u.ncard → Nonempty (s ≃ u) := CARD_EQ_BIJECTION s u
example : s.Finite ∧ u.Finite ∧ s.ncard = u.ncard → Nonempty (s ≃ u) := CARD_EQ_BIJECTIONS s u
example (b : β) : s.Finite ∧ u.Finite ∧ s.ncard = u.ncard ∧ a ∈ s ∧ b ∈ u →
    ∃ e : s ≃ u, ∀ x : s, (e x : β) = b ↔ (x : α) = a := CARD_EQ_BIJECTIONS_SPECIAL s u a b
example {γ : Type} [Nonempty γ] (p : α → γ) (q : β → γ) :
    (s.Finite ∧ u.Finite ∧ ∀ z, (s ∩ p ⁻¹' {z}).ncard = (u ∩ q ⁻¹' {z}).ncard) →
    ∃ e : s ≃ u, ∀ x : s, q (e x) = p x := FINITE_FIBRES_BIJECTIONS s u p q
example : Cardinal.mk s ≤ Cardinal.mk u ↔ Nonempty (s ↪ u) := le_c u s
example : Cardinal.mk s = Cardinal.mk u ↔ Nonempty (s ≃ u) := eq_c u s
example (n : ℕ) : s.Finite ∧ s.ncard = n → Nonempty (Fin n ≃ s) := HAS_SIZE_INDEX s n
example : s.Finite ↔ Nonempty (Fin s.ncard ≃ s) := FINITE_INDEX_NUMSEG s
example : s.Finite ↔ ∃ n, Nonempty (Fin n ≃ s) := FINITE_INDEX_NUMBERS s
example : s.Infinite ↔ Nonempty (ℕ ↪ s) := INFINITE_ENUMERATE_SUBSET s

-- The ambient types are inhabited, but neither subtype need be.
example : Nonempty (Fin 0 ≃ (∅ : Set α)) := HAS_SIZE_INDEX ∅ 0 (by simp)
example : Nonempty ((∅ : Set α) ≃ (∅ : Set β)) := CARD_EQ_BIJECTIONS ∅ ∅ (by simp)

example (n : ℕ) : s.Finite ∧ s.ncard = n → Nonempty (Fin n ≃ s) := by
  hol_light "MATCH_ACCEPT_TAC (REWRITE_RULE[IN] HAS_SIZE_INDEX)"
example [Finite s] [Finite u] : s.Finite ∧ u.Finite ∧ s.ncard = u.ncard → Nonempty (s ≃ u) := by
  hol_light "MATCH_ACCEPT_TAC (REWRITE_RULE[IN] CARD_EQ_BIJECTION)"
example [Finite s] [Finite u] : s.Finite ∧ u.Finite ∧ s.ncard ≤ u.ncard → Nonempty (s ↪ u) := by
  hol_light "MATCH_ACCEPT_TAC (REWRITE_RULE[IN] CARD_LE_INJ)"
example : s.Infinite ↔ Nonempty (ℕ ↪ s) := by
  hol_light "MATCH_ACCEPT_TAC (REWRITE_RULE[IN] INFINITE_ENUMERATE_SUBSET)"
example : s.Finite ↔ ∃ n, Nonempty (Fin n ≃ s) := by
  hol_light "MATCH_ACCEPT_TAC (REWRITE_RULE[IN] FINITE_INDEX_NUMBERS)"
example : s.Finite ↔ Nonempty (Fin s.ncard ≃ s) := by
  hol_light "MATCH_ACCEPT_TAC FINITE_INDEX_NUMSEG"
example [Finite s] [Finite u] (b : β) :
    s.Finite ∧ u.Finite ∧ s.ncard = u.ncard ∧ a ∈ s ∧ b ∈ u →
    ∃ e : s ≃ u, ∀ x : s, (e x : β) = b ↔ (x : α) = a := by
  hol_light "MATCH_ACCEPT_TAC (REWRITE_RULE[IN] CARD_EQ_BIJECTIONS_SPECIAL)"

hol_prove HAS_SIZE_TYPE_INDEX : `!n. (:A) HAS_SIZE n ==> ?f:num->A. !x. ?!m. m < n /\ f m = x` by
  MESON_TAC[HAS_SIZE_INDEX; IN_UNIV]
hol_export HAS_SIZE_TYPE_INDEX as typeIndex
example (n : ℕ) : Finite α ∧ Nat.card α = n → Nonempty (Fin n ≃ α) := typeIndex n

example : s.Finite ∧ t.Finite → (s ∪ t).ncard = s.ncard + t.ncard - (s ∩ t).ncard :=
  CARD_UNION_GEN s t
example : s.Finite ∧ t ⊆ s → (s \ t).ncard = s.ncard - t.ncard := CARD_DIFF s t
example : t.Finite ∧ s ⊆ t ∧ t.ncard ≤ s.ncard → s = t := CARD_SUBSET_LE s t
example : s.Finite ∧ u.Finite → (s.prod u).ncard = s.ncard * u.ncard := CARD_CROSS s u
example : s.Finite → (𝒫 s).ncard = 2 ^ s.ncard := CARD_POWERSET s
example (d : β) : s.Finite ∧ u.Finite →
    {g : α → β | Set.MapsTo g s u ∧ ∀ x ∉ s, g x = d}.ncard = u.ncard ^ s.ncard :=
  CARD_FUNSPACE d s u
example [DecidableEq β] (u : Finset α) (v : α → Finset β) (n : ℕ) :
    (∀ i ∈ u, (v i).card ≤ n) → (u.biUnion v).card ≤ u.card * n := CARD_UNIONS_LE u v n
example [DecidableEq β] (u : Finset α) (v : α → Finset β) (n : ℕ)
    (hn : ∀ i ∈ u, (v i).card = n) (hd : (u : Set α).PairwiseDisjoint v) :
    (u.biUnion v).card = u.card * n := HAS_SIZE_UNIONS u v n hn hd
-- With repeated nonempty fibres only the bound applies.
example (v : Finset ℕ) : (({0, 1} : Finset ℕ).biUnion fun _ => v).card ≤ 2 * v.card := by
  simpa only [Finset.card_insert_of_notMem (show 0 ∉ ({1} : Finset ℕ) by decide),
    Finset.card_singleton] using CARD_UNIONS_LE ({0, 1} : Finset ℕ) (fun _ => v) v.card (fun _ _ => le_rfl)
example (m n : ℕ) : (Finset.Icc m n).card = n + 1 - m := by
  hol_light "REWRITE_TAC[CARD_NUMSEG; ADD_SYM]"
example (n : ℕ) : ∀ v : Finset ℕ, n ∈ v → 1 ≤ v.card := by
  hol_light "REPEAT STRIP_TAC THEN REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN ASM_SIMP_TAC[CARD_EQ_0] THEN ASM_MESON_TAC[REWRITE_RULE[IN] NOT_IN_EMPTY]"
example (u : Finset α) (v : α → Finset β) :
    (u : Set α).PairwiseDisjoint v → ∀ i j, i ∈ u ∧ j ∈ u ∧ ¬i = j → Disjoint (v j) (v i) := by
  hol_light "MESON_TAC[DISJOINT_SYM]"
example (g : β → α) :
    (s.Finite ∨ u.Finite) ∧ Set.MapsTo f s u ∧ Set.MapsTo g u s ∧ Set.InvOn g f s u →
      s.ncard = u.ncard := BIJECTIONS_CARD_EQ s u f g

hol_prove NESTED_CARD_IMAGE : `!s t:A->bool f:A->B.
    FINITE s ==> t SUBSET s ==> CARD (IMAGE f t) <= CARD t` by
  MESON_TAC[CARD_IMAGE_LE; FINITE_SUBSET]
hol_export NESTED_CARD_IMAGE as nestedCardImage
example : s.Finite → t ⊆ s → (f '' t).ncard ≤ t.ncard := nestedCardImage s t f

-- A subset relation alone is not a finiteness certificate.
example :
    let extend := epsilon fun g : (α → Prop) → ℕ => ∀ u : Finset α, g (· ∈ u) = u.card
    s ⊆ t ∧ (if s.Finite then s.ncard else extend s.Mem) ≠
      (if t.Finite then t.ncard else extend t.Mem) → s ⊂ t :=
  CARD_PSUBSET_IMP s t

example (n : ℕ) : (Finset.range n).card = n := CARD_NUMSEG_LT n
example (n : ℕ) : (Finset.range (n + 1)).card = n + 1 := HAS_SIZE_NUMSEG_LE n
example : (Finset.range 0).card = 0 := HAS_SIZE_NUMSEG_LT 0
example (s : Set ℕ) : s.Finite ↔ BddAbove s := num_FINITE s
example (s : Set ℕ) : s.Infinite ↔ IsCofinal s := num_INFINITE_EQ s
example (s : Set ℕ) : s.Finite ↔ BddAbove s := by hol_light "REWRITE_TAC[num_FINITE; IN]"
example (s : Set ℕ) : s.Infinite ↔ IsCofinal s := by hol_light "REWRITE_TAC[num_INFINITE_EQ; IN]"

run_meta HOL.Export.checkAxioms [``nestedCardImage, ``HOL.Mathlib.ncard, ``HOL.Mathlib.card_ite]

end FiniteCardIntegration
