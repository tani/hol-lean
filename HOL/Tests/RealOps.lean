import HOL

namespace RealOpsIntegration
open HOL.Native

example (n : ℕ) : Nat.dist n n = 0 := DIST_REFL n
example (x : ℝ) : (-x).sign = -x.sign := REAL_SGN_NEG x
example (x : ℝ) : (-x).sign * Real.sqrt |-x| = -(x.sign * Real.sqrt |x|) := SQRT_NEG x
example (x : ℝ) : 0 ≤ x → Real.sqrt x ^ 2 = x := SQRT_POW_2 x
example : Real.sqrt 0 = 0 := SQRT_0
example (x : ℝ) : x.sign * Real.sqrt |x| = HOL.Const.sqrt x := by
  simp only [hol_light_simp]

hol_prove DECIMAL_DENOM_ONE : `!n. DECIMAL n 1 = &n` by REWRITE_TAC[DECIMAL; REAL_DIV_1]
hol_export DECIMAL_DENOM_ONE as decimalOne
example (n : ℕ) : (n : ℝ) / 1 = n := decimalOne n

example (x : ℝ) : 0 ≤ x ↔ IsSquare x := REAL_POS_EQ_SQUARE x
example (x : ℝ) : 0 ≤ x ↔ IsSquare x := by hol_light "MATCH_ACCEPT_TAC REAL_POS_EQ_SQUARE"
example (x : ℤ) : 0 ≤ x ↔ IsSquare (x : ℝ) := INT_POS_EQ_SQUARE x
example : IsSquare ((2 : ℤ) : ℝ) := (INT_POS_EQ_SQUARE 2).mp (by decide)
example (x : ℤ) : (x : ℝ) ∈ (Int.castRingHom ℝ).range := INTEGER_REAL_OF_INT x
example (x : ℝ) (n : ℤ) : x ^ (-n) = (x ^ n)⁻¹ := REAL_ZPOW_NEG x n
example (i : ℤ) : 0 ≤ i ↔ (i.toNat : ℤ) = i := NUM_OF_INT i
example (i j : ℤ) : 0 ≤ i ∧ 0 ≤ j → (i + j).toNat = i.toNat + j.toNat := NUM_OF_INT_ADD i j

hol_export real_mod as realMod
example (n x y : ℝ) : AddCommGroup.ModEq n x y ↔
    ∃ q : ℝ, q ∈ (Int.castRingHom ℝ).range ∧ x - y = q * n := realMod x y n

end RealOpsIntegration
