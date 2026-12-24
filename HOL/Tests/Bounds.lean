import HOL

namespace BoundsIntegration
open HOL.Native

variable (s t : Set ℝ) (a b : ℝ)

example : IsLUB s a ↔ s.Nonempty ∧ BddAbove s ∧ sSup s = a := HAS_SUP_SUP s a
example : IsGLB s a ↔ s.Nonempty ∧ BddBelow s ∧ sInf s = a := HAS_INF_INF s a
example : (∃ l, IsLUB s l) ↔ s.Nonempty ∧ BddAbove s := by hol_light "REWRITE_TAC[SUP_EXISTS; IN]"
example : (∃ l, IsGLB s l) ↔ s.Nonempty ∧ BddBelow s := by hol_light "REWRITE_TAC[INF_EXISTS; IN]"

example : IsLUB s a ↔ ∀ b, b ∈ upperBounds s ↔ a ≤ b := has_sup s a
example : IsGLB s a ↔ ∀ b, b ∈ lowerBounds s ↔ b ≤ a := has_inf s a
example : IsLUB s a ↔ ∀ b, b ∈ upperBounds s ↔ a ≤ b := by hol_light "REWRITE_TAC[has_sup; IN]"
example : IsGLB s a ↔ ∀ b, b ∈ lowerBounds s ↔ b ≤ a := by hol_light "REWRITE_TAC[has_inf; IN]"

example : s.Nonempty ∧ BddAbove s → IsLUB s (sSup s) := SUP s
example : s.Nonempty ∧ BddBelow s → IsGLB s (sInf s) := INF s
example : s.Nonempty ∧ BddAbove s → IsLUB s (sSup s) := by hol_light "SIMP_TAC[HAS_SUP_SUP; IN]"
example : s.Nonempty ∧ BddBelow s → IsGLB s (sInf s) := by hol_light "SIMP_TAC[HAS_INF_INF; IN]"
example : s.Nonempty ∧ BddAbove s → (sSup s ≤ a ↔ a ∈ upperBounds s) := REAL_SUP_LE_EQ s a
example : s.Nonempty ∧ BddBelow s → (a ≤ sInf s ↔ a ∈ lowerBounds s) := REAL_LE_INF_EQ s a
example : s.Nonempty ∧ BddBelow s ∧ sInf s < a → ∃ x ∈ s, x < a := INF_APPROACH s a
example : BddAbove s ∧ a ∈ s → a ≤ sSup s := ELEMENT_LE_SUP s a
example : s.Nonempty ∧ s ⊆ Set.Icc a b → a ≤ sSup s ∧ sSup s ≤ b := REAL_SUP_BOUNDS s a b
example : s.Nonempty ∧ s ⊆ Set.Icc (-a) a → |sInf s| ≤ a := REAL_ABS_INF_LE s a
example : s.Nonempty ∧ s ⊆ Set.Icc (a - b) (a + b) → |sSup s - a| ≤ b := REAL_SUP_ASCLOSE s a b
example : s.Nonempty ∧ s ⊆ Set.Icc a b → a ≤ sSup s ∧ sSup s ≤ b := by
  hol_light "REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[REAL_SUP_BOUNDS; IN]"
example : s.Finite ∧ s.Nonempty → IsGreatest s (sSup s) := SUP_FINITE s
example : s.Finite ∧ s.Nonempty → IsLeast s (sInf s) := INF_FINITE s
example : s.Finite ∧ s.Nonempty → (sSup s = a ↔ IsGreatest s a) := SUP_UNIQUE_FINITE a s
example : s.Finite ∧ s.Nonempty → (sInf s = a ↔ IsLeast s a) := INF_UNIQUE_FINITE a s
example : s.Finite ∧ s.Nonempty → (sSup s < a ↔ s ⊆ Set.Iio a) := REAL_SUP_LT_FINITE s a
example : s.Finite ∧ s.Nonempty → (a < sInf s ↔ s ⊆ Set.Ioi a) := REAL_LT_INF_FINITE s a
example : s.Finite ∧ s.Nonempty → ∃ b, IsGreatest s b := by
  hol_light "MATCH_ACCEPT_TAC (REWRITE_RULE[IN] SUP_FINITE_LEMMA)"
example : s.Finite ∧ s.Nonempty → ∃ b, IsLeast s b := by
  hol_light "MATCH_ACCEPT_TAC (REWRITE_RULE[IN] INF_FINITE_LEMMA)"
example : IsLUB s a ∧ IsLUB t b ∧ IsCofinalFor t s → b ≤ a := HAS_SUP_LE s t a b
example : IsGLB s a ∧ IsGLB t b ∧ IsCoinitialFor t s → a ≤ b := HAS_INF_LE s t a b
example : IsLUB s a ∧ IsLUB t b ∧ IsCofinalFor t s → b ≤ a := by
  hol_light "MATCH_ACCEPT_TAC (REWRITE_RULE[IN] HAS_SUP_LE)"
example : IsGLB s a ∧ IsGLB t b ∧ IsCoinitialFor t s → a ≤ b := by
  hol_light "MATCH_ACCEPT_TAC (REWRITE_RULE[IN] HAS_INF_LE)"
example : s.Nonempty ∧ t.Nonempty ∧ BddAbove s ∧ BddAbove t →
    sSup (s ∪ t) = max (sSup s) (sSup t) := SUP_UNION s t
example : t.Nonempty ∧ t ⊆ s ∧ BddBelow s → sInf s ≤ sInf t := REAL_LE_INF_SUBSET s t
example : sSup ({a} : Set ℝ) = a := SUP_SING a
example : sInf ({a} : Set ℝ) = a := by hol_light "REWRITE_TAC[INF_SING]"
example : IsLUB s a → sSup s = a := SUP_UNIQUE s a

-- Equal sets of bounds also cover the case of two unbounded sets.
example : upperBounds s = upperBounds t → sSup s = sSup t := SUP_EQ s t
example : lowerBounds s = lowerBounds t → sInf s = sInf t := INF_EQ s t
example : max a b = sSup {a, b} := REAL_MAX_SUP a b
example : min a b = sInf {a, b} := REAL_MIN_INF a b
example : sInf (insert b (insert a s)) = sInf (insert (min a b) s) := INF_INSERT_INSERT a b s
example (y : ℝ) : y ∈ s ∧ a ≤ y ∧ b ∈ upperBounds s → a ≤ sSup s := REAL_LE_SUP s a b y
example : max a b = sSup {a, b} := by hol_light "REWRITE_TAC[REAL_MAX_SUP]"
example : min a b = sInf {a, b} := by hol_light "REWRITE_TAC[REAL_MIN_INF]"
open Classical in
example (hs : s.Finite) : sSup (insert a s) = if s = ∅ then a else max a (sSup s) :=
  SUP_INSERT_FINITE a s hs
example : sSup (insert a (∅ : Set ℝ)) = a :=
  (SUP_INSERT_FINITE a ∅ Set.finite_empty).trans (ite_eq_left rfl)

-- Outside the hypotheses of conditional completeness the choice remains
-- the default of the HOL interpretation, not Mathlib's value of sSup/sInf.
hol_export sup as supDef
hol_export inf as infDef
open Classical in
example : (if s.Nonempty ∧ BddAbove s then sSup s else ofNonempty) =
    epsilon (IsLUB s) := supDef s
open Classical in
example : (if s.Nonempty ∧ BddBelow s then sInf s else ofNonempty) =
    epsilon (IsGLB s) := infDef s

example : Classical.epsilon (IsLUB (∅ : Set ℝ)) = Classical.ofNonempty :=
  (supDef ∅).symm.trans (ite_eq_right (by simp))
example : Classical.epsilon (IsGLB (Set.univ : Set ℝ)) = Classical.ofNonempty :=
  (infDef Set.univ).symm.trans (ite_eq_right (by simp))
example : sSup (∅ : Set ℝ) = 0 := by hol_light "REWRITE_TAC[]"
example : sInf (∅ : Set ℝ) = 0 := by hol_light "REWRITE_TAC[]"
example : ¬BddAbove s → sSup s = 0 := by hol_light "SIMP_TAC[]"
example : ¬BddBelow s → sInf s = 0 := by hol_light "SIMP_TAC[]"

open Classical in
example : upperBounds s = upperBounds t →
    (if s.Nonempty ∧ BddAbove s then sSup s else ofNonempty) =
      (if t.Nonempty ∧ BddAbove t then sSup t else ofNonempty) := by
  hol_light "MATCH_ACCEPT_TAC (REWRITE_RULE[IN] SUP_EQ)"
open Classical in
example : lowerBounds s = lowerBounds t →
    (if s.Nonempty ∧ BddBelow s then sInf s else ofNonempty) =
      (if t.Nonempty ∧ BddBelow t then sInf t else ofNonempty) := by
  hol_light "MATCH_ACCEPT_TAC (REWRITE_RULE[IN] INF_EQ)"

hol_export REAL_SUP_EQ_INF as supEqInf
example : s.Nonempty ∧ BddAbove s ∧ BddBelow s → (sSup s = sInf s ↔ ∃ a, s = {a}) := by
  simpa only [insert_empty_eq] using supEqInf s

run_meta HOL.Export.checkAxioms [``HAS_SUP_SUP, ``HAS_INF_INF, ``SUP, ``INF, ``supEqInf,
  ``supDef, ``infDef, ``HOL.Mathlib.sSup_total, ``HOL.Mathlib.sInf_total]
end BoundsIntegration
