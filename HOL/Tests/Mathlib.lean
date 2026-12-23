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
example (s : Finset α) (f : α → ℤ) : (∑ i ∈ s, f i) = HOL.Set.isum (fun i => i ∈ s) f := by
  hol_light "REWRITE_TAC[ETA_AX]"

run_meta HOL.Export.checkAxioms [``REAL_LE_MUL, ``realDouble, ``HOL.Mathlib.sqrt_eq, ``HOL.Mathlib.finite,
  ``HOL.Mathlib.nsum, ``HOL.Mathlib.isum, ``HOL.Mathlib.real_sum]
end MathlibIntegration
