import HOL.Library.Export.Reals
/- The theorems of `real.ml` and `calc_rat.ml`, in Lean; see `Common.lean`. -/
set_option maxHeartbeats 0 in
run_meta HOL.Library.exportGroup "real"

/-- HOL's signed square root agrees with Mathlib's root on nonnegative arguments. -/
theorem HOL.Mathlib.sqrt_eq (x : ℝ) (h : 0 ≤ x) : HOL.Const.sqrt x = Real.sqrt x :=
  HOL.Native.SQRT_UNIQUE x (Real.sqrt x) ⟨Real.sqrt_nonneg x, Real.sq_sqrt h⟩
