import HOL.Mathlib.RealOps

namespace HOL.Mathlib.Distances
open _root_.Set (Ioo Icc)

variable (x y r : ℝ)

-- Recognize metric contexts, not arbitrary absolute values of differences.
-- In particular, weak bounds on sets still have their interval presentation.
@[hol_native] theorem ball : (|x - y| < r) = (x ∈ Metric.ball y r) := by
  rw [Metric.mem_ball, Real.dist_eq]

@[hol_native] theorem half_ball : (2 * |x - y| < r) = (x ∈ Metric.ball y (r / 2)) := by
  rw [Metric.mem_ball, Real.dist_eq, lt_div_iff₀' zero_lt_two]

section Intervals
variable {R : Type} [Preorder R] [AddGroup R] (a b d : R)

@[hol_native] theorem centered : (a - d < b ∧ b < a + d) = (b ∈ Ioo (a - d) (a + d)) := rfl
@[hol_native] theorem open_bounds : (-d < a ∧ a < d) = (a ∈ Ioo (-d) d) := rfl
@[hol_native] theorem closed_bounds : (-d ≤ a ∧ a ≤ d) = (a ∈ Icc (-d) d) := rfl
end Intervals

@[hol_native] theorem symmetry :
    (|x - y| = |y - x|) = (Dist.dist x y = Dist.dist y x) := by
  simp only [Real.dist_eq]

@[hol_native] theorem triangle : |x| + |y - x| = |x| + Dist.dist y x := by
  rw [Real.dist_eq]

@[hol_native] theorem reverse_triangle :
    (|x| - |y| ≤ |x - y|) = (|x| - |y| ≤ Dist.dist x y) := by
  rw [Real.dist_eq]

@[hol_native] theorem nonexpanding (f : ℝ → ℝ) :
    (∀ a b, |f a - f b| ≤ |a - b|) = LipschitzWith 1 f := by
  simp only [lipschitzWith_iff_dist_le_mul, NNReal.coe_one, one_mul, Real.dist_eq]

@[hol_native] theorem sqrt_bound (a b : ℝ) :
    (|a - b| ≤ Real.sqrt |x - y|) = (Dist.dist a b ≤ Real.sqrt (Dist.dist x y)) := by
  simp only [Real.dist_eq]

-- Only the radius is necessarily nonnegative; the two values on the left
-- of REAL_ABS_LE_SQRT use HOL's signed square root.
@[hol_native] theorem sqrt_bound_two (a b : ℝ) :
    (|a - b| ≤ (2 * |x - y|).sign * Real.sqrt |(2 * |x - y|)|) =
      (Dist.dist a b ≤ Real.sqrt (2 * Dist.dist x y)) := by
  simp only [Real.dist_eq, signed_sqrt_nonneg _ (mul_nonneg zero_le_two (abs_nonneg (x - y)))]

attribute [hol_light_simp] Real.dist_eq

private theorem hol_sqrt_bound :
    (0 ≤ x ∧ 0 ≤ y → Dist.dist (Real.sqrt x) (Real.sqrt y) ≤ r) =
      (0 ≤ x ∧ 0 ≤ y → |Const.sqrt x - Const.sqrt y| ≤ r) := by
  apply propext
  exact imp_congr_right fun h => by rw [sqrt_eq x h.1, sqrt_eq y h.2, Real.dist_eq]

private theorem hol_sqrt_dist :
    Real.sqrt (Dist.dist x y) = Const.sqrt |x - y| := by
  rw [Real.dist_eq, sqrt_eq _ (abs_nonneg _)]

private theorem hol_sqrt_two_dist :
    Real.sqrt (2 * Dist.dist x y) = Const.sqrt (2 * |x - y|) := by
  rw [Real.dist_eq, sqrt_eq _ (mul_nonneg zero_le_two (abs_nonneg _))]

-- Expand before generic membership and numeral rules obscure the patterns.
run_meta do
  Lean.Meta.addSimpTheorem Export.holLightSimpExt ``half_ball false true .global (eval_prio high)
  for thm in [``ball, ``centered, ``open_bounds, ``closed_bounds, ``nonexpanding] do
    Lean.Meta.addSimpTheorem Export.holLightSimpExt thm false true .global (eval_prio default)
  for thm in [``hol_sqrt_bound, ``hol_sqrt_dist, ``hol_sqrt_two_dist] do
    Lean.Meta.addSimpTheorem Export.holLightSimpExt thm false false .global (eval_prio high)

end HOL.Mathlib.Distances
