import HOL

namespace MathlibIntegration
open HOL.Native

example (x y : ℝ) : 0 ≤ x ∧ 0 ≤ y → 0 ≤ x * y := REAL_LE_MUL x y
example (x : Real) (hx : 0 ≤ x) : HOL.Const.sqrt x = Real.sqrt x := HOL.Mathlib.sqrt_eq x hx
example (x y : Real) : |x + y| ≤ |x| + |y| := REAL_ABS_TRIANGLE x y
example (i j : ℤ) : (i : ℝ) = j ↔ i = j := REAL_OF_INT_CLAUSES.1 i j

hol_prove REAL_DOUBLE : `!x:real. x + x = &2 * x` by REAL_ARITH_TAC
hol_export REAL_DOUBLE as realDouble
example (x : Real) : x + x = 2 * x := realDouble x
example (x y z : ℝ) : |x - z| ≤ |x - y| + |y - z| := by hol_light "REAL_ARITH_TAC"
example (x y : ℝ) : (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by hol_light "CONV_TAC REAL_RING"
example : ∀ x : ℝ, ∃ n : ℕ, x < n := by hol_light "MESON_TAC[REAL_ARCH_LT]"

variable {α : Type} [Nonempty α]
example (s t : Set α) : s ∩ t = t ∩ s := by hol_light "SET_TAC[]"
example (s t : Set α) (x : α) : x ∈ s \ t → x ∈ s := by hol_light "SET_TAC[]"
example (s t : Set α) : t.Finite ∧ s ⊆ t → s.Finite := by hol_light "MATCH_ACCEPT_TAC FINITE_SUBSET"
example (s t : Set α) : s.Finite ∧ t.Finite → (s ∪ t).Finite := by hol_light "SIMP_TAC[FINITE_UNION]"
example (s : Finset α) : (∑ _i ∈ s, (0 : ℕ)) = 0 := by hol_light "REWRITE_TAC[NSUM_0]"
example (s : Finset α) : (∑ _i ∈ s, (0 : ℝ)) = 0 := by hol_light "REWRITE_TAC[SUM_0]"
example (s : Finset α) (f : α → ℤ) : (∑ i ∈ s, f i) = ∑ᶠ i ∈ (s : Set α), f i := by
  hol_light "REWRITE_TAC[ETA_AX]"

example (s : Set α) : (∑ᶠ _i ∈ s, (0 : ℝ)) = 0 := by hol_light "REWRITE_TAC[SUM_0]"

-- Infinite domain, finite support, and infinite support respectively.
example : (∑ᶠ i ∈ (Set.univ : Set ℕ), if i = 3 then (7 : ℕ) else 0) = 7 := by
  have h := NSUM_DELTA 7 (Set.univ : Set ℕ) 3
  simp only [Set.mem_univ, ite_true] at h
  refine Eq.trans ?_ h
  congr 1
  funext i
  congr 1
  funext hi
  by_cases he : i = 3 <;> simp [he]
example : (∑ᶠ _i ∈ (Set.univ : Set ℕ), (1 : ℕ)) = 0 := by
  apply NSUM_DEGENERATE
  simpa using Set.infinite_univ (α := ℕ)

run_meta HOL.Export.checkAxioms [``REAL_LE_MUL, ``realDouble, ``HOL.Mathlib.sqrt_eq, ``HOL.Mathlib.finite,
  ``HOL.Mathlib.card_eq_ncard, ``HOL.Export.St.sum_def, ``HOL.Mathlib.finset_sum]
end MathlibIntegration
