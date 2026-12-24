import HOLLeanMathlib

namespace HOLLeanMathlib.Tests
hol_transfer ℝ : REAL_COMPLETE REAL_ABS_TRIANGLE SQRT_UNIQUE

/-- HOL's `sqrt` agrees with `Real.sqrt` on nonnegative numbers only. -/
theorem toHol_sqrt (x : ℝ) (h : 0 ≤ x) :
    HOL.RealPort.toHol (Real.sqrt x) = HOL.Const.sqrt (HOL.RealPort.toHol x) :=
  (SQRT_UNIQUE x (Real.sqrt x) ⟨Real.sqrt_nonneg x, Real.sq_sqrt h⟩).symm

theorem ofHol_sqrt (x : HOL.Types.real) (h : 0 ≤ (HOL.RealPort.ofHol x : ℝ)) :
    HOL.RealPort.ofHol (HOL.Const.sqrt x) = Real.sqrt (HOL.RealPort.ofHol x) := by
  have hx := toHol_sqrt (HOL.RealPort.ofHol x : ℝ) h
  rw [HOL.RealPort.toHol_ofHol] at hx
  rw [← hx, HOL.RealPort.ofHol_toHol]

example (x y : ℝ) : |x + y| ≤ |x| + |y| := REAL_ABS_TRIANGLE x y

example (P : ℝ → Prop) (h : (∃ x, P x) ∧ ∃ M, ∀ x, P x → x ≤ M) :
    ∃ M, (∀ x, P x → x ≤ M) ∧ ∀ M', (∀ x, P x → x ≤ M') → M ≤ M' :=
  REAL_COMPLETE P h

run_meta HOL.Export.checkAxioms [``REAL_COMPLETE, ``REAL_ABS_TRIANGLE, ``SQRT_UNIQUE, ``toHol_sqrt, ``ofHol_sqrt]

example (x y z : ℝ) : |x - z| ≤ |x - y| + |y - z| := by hol_light "REAL_ARITH_TAC"
example (x y : ℝ) : (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by hol_light "CONV_TAC REAL_RING"
example : ∀ x : ℝ, ∃ n : ℕ, x < n := by hol_light "MESON_TAC[REAL_ARCH_LT]"
end HOLLeanMathlib.Tests
