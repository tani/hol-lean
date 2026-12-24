import HOLLeanMathlib

namespace HOLLeanMathlib.Tests
hol_transfer ℝ : REAL_COMPLETE REAL_ABS_TRIANGLE SQRT_UNIQUE

/-- HOL's `sqrt` agrees with `Real.sqrt` on nonnegative numbers only. -/
theorem toHol_sqrt (x : ℝ) (h : 0 ≤ x) :
    HOL.RealPort.toHol (Real.sqrt x) = HOL.Const.sqrt (HOL.RealPort.toHol x) :=
  (SQRT_UNIQUE x (Real.sqrt x) ⟨Real.sqrt_nonneg x, Real.sq_sqrt h⟩).symm

example (x y z : ℝ) : |x - z| ≤ |x - y| + |y - z| := by hol_light "REAL_ARITH_TAC"
example (x y : ℝ) : (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by hol_light "CONV_TAC REAL_RING"
example : ∀ x : ℝ, ∃ n : ℕ, x < n := by hol_light "MESON_TAC[REAL_ARCH_LT]"
end HOLLeanMathlib.Tests
