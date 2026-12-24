import HOL

namespace DistancesIntegration
open HOL.Native

variable (x y r : ℝ)

example : 0 < r ∧ y ∈ Set.Ioo (x - r) (x + r) ↔ y ∈ Metric.ball x r := REAL_ABS_BETWEEN x y r
example : x < r ∧ y ∈ Metric.ball x (r - x) → y < r := REAL_ABS_BETWEEN1 x y r
example (a b : ℝ) :
    a < b ∧ x ∈ Metric.ball a ((b - a) / 2) ∧ y ∈ Metric.ball b ((b - a) / 2) → x < y :=
  REAL_ABS_BETWEEN2 a x b y
example : x ∈ Metric.ball y r → y < x + r := REAL_ABS_BOUND x y r
example : x ∈ Metric.ball y |y| → x ≠ 0 := REAL_ABS_STILLNZ x y
example : x ∈ Metric.ball y y → 0 < x := REAL_ABS_SIGN x y
example : x ∈ Metric.ball y (-y) → x < 0 := REAL_ABS_SIGN2 x y
example : x.sign = y.sign ↔ x = y ∨ x ∈ Metric.ball y (max |x| |y|) := REAL_SGN_EQ_INEQ x y
example : dist x y = dist y x := REAL_ABS_SUB x y
example : |x| + dist y x ≤ r → |y| ≤ r := REAL_ABS_TRIANGLE_LE x y r
example : |x| + dist y x < r → |y| < r := REAL_ABS_TRIANGLE_LT x y r
example : |x| - |y| ≤ dist x y := REAL_SUB_ABS x y
example : LipschitzWith 1 (abs : ℝ → ℝ) := REAL_ABS_SUB_ABS
example : |x| ≤ r ↔ x ∈ Set.Icc (-r) r := REAL_ABS_BOUNDS x r
example : x ∈ Set.Icc (-r) r ↔ |x| ≤ r := REAL_BOUNDS_LE x r
example : x ∈ Set.Ioo (-r) r ↔ |x| < r := REAL_BOUNDS_LT x r

example : 0 ≤ x ∧ 0 ≤ y → dist (Real.sqrt x) (Real.sqrt y) ≤ Real.sqrt (dist x y) :=
  REAL_ABS_LE_SQRT_POS x y
example : dist (x.sign * Real.sqrt |x|) (y.sign * Real.sqrt |y|) ≤ Real.sqrt (2 * dist x y) :=
  REAL_ABS_LE_SQRT x y

example : y ∉ Metric.ball x 0 := fun h => (lt_irrefl 0) ((REAL_ABS_BETWEEN x y 0).mpr h).1
example (hr : r < 0) : y ∉ Metric.ball x r :=
  fun h => hr.not_gt ((REAL_ABS_BETWEEN x y r).mpr h).1
example : (0 : ℝ) ∈ Set.Icc (-0) 0 := (REAL_ABS_BOUNDS 0 0).mp (by simp)

example : 0 < r ∧ y ∈ Set.Ioo (x - r) (x + r) ↔ y ∈ Metric.ball x r := by
  hol_light "MATCH_ACCEPT_TAC REAL_ABS_BETWEEN"
example (a b : ℝ) :
    a < b ∧ x ∈ Metric.ball a ((b - a) / 2) ∧ y ∈ Metric.ball b ((b - a) / 2) → x < y := by
  hol_light "MATCH_ACCEPT_TAC REAL_ABS_BETWEEN2"
example : dist x y = dist y x := by hol_light "MATCH_ACCEPT_TAC REAL_ABS_SUB"
example : LipschitzWith 1 (abs : ℝ → ℝ) := by hol_light "MATCH_ACCEPT_TAC REAL_ABS_SUB_ABS"
example : x ∈ Set.Icc (-r) r ↔ |x| ≤ r := by hol_light "MATCH_ACCEPT_TAC REAL_BOUNDS_LE"
example : 0 ≤ x ∧ 0 ≤ y → dist (Real.sqrt x) (Real.sqrt y) ≤ Real.sqrt (dist x y) := by
  hol_light "MATCH_ACCEPT_TAC REAL_ABS_LE_SQRT_POS"
example : dist (x.sign * Real.sqrt |x|) (y.sign * Real.sqrt |y|) ≤ Real.sqrt (2 * dist x y) := by
  hol_light "MATCH_ACCEPT_TAC REAL_ABS_LE_SQRT"

end DistancesIntegration
