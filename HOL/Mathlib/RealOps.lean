import HOL.Mathlib.Real
import HOL.Mathlib.Guarded

namespace HOL.Mathlib

@[hol_native] theorem native_dist (p : ℕ × ℕ) : Const.dist p = Nat.dist p.1 p.2 := rfl
@[hol_light_simp] theorem dist (m n : ℕ) : Nat.dist m n = Const.dist (m, n) := rfl

@[hol_native] theorem native_decimal (m n : ℕ) : Const.DECIMAL m n = (m : ℝ) / n := rfl

-- The witness in INT_POS_EQ_SQUARE is also real, not integer.
@[hol_native] theorem native_square (x : ℝ) : (∃ y : ℝ, y ^ 2 = x) ↔ IsSquare x :=
  (exists_congr fun _ => eq_comm).trans (isSquare_iff_exists_sq x).symm

@[hol_light_simp] theorem real_square (x : ℝ) : IsSquare x ↔ ∃ y : ℝ, y ^ 2 = x :=
  (native_square x).symm

@[hol_native] theorem native_sign : Const.real_sgn = Real.sign := by
  funext x
  change Export.Cond (((0 : ℕ) : ℝ) < x) ((1 : ℕ) : ℝ)
    (Export.Cond (x < ((0 : ℕ) : ℝ)) (-((1 : ℕ) : ℝ)) ((0 : ℕ) : ℝ)) = _
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [Export.Cond, h, not_lt.mpr h.le, Real.sign_of_neg h]
  · simp [Export.Cond]
  · simp [Export.Cond, h, Real.sign_of_pos h]

@[hol_light_simp] theorem sign : Real.sign = Const.real_sgn := native_sign.symm

private theorem sqrt_spec (x : ℝ) :
    (Const.sqrt x).sign = x.sign ∧ Const.sqrt x ^ 2 = |x| := by
  rw [← native_sign]
  refine Classical.epsilon_spec (p := fun y : ℝ => Const.real_sgn y = Const.real_sgn x ∧ y ^ 2 = |x|) ?_
  rw [native_sign]
  rcases lt_trichotomy x 0 with h | rfl | h
  · refine ⟨-Real.sqrt (-x), ?_, ?_⟩
    · rw [Real.sign_neg, Real.sign_of_pos (Real.sqrt_pos.2 (neg_pos.mpr h)), Real.sign_of_neg h]
    · rw [neg_sq, Real.sq_sqrt (neg_pos.mpr h).le, abs_of_neg h]
  · exact ⟨0, rfl, by simp⟩
  · exact ⟨Real.sqrt x, by rw [Real.sign_of_pos (Real.sqrt_pos.2 h), Real.sign_of_pos h],
      by rw [Real.sq_sqrt h.le, abs_of_pos h]⟩

@[hol_native] theorem native_sqrt (x : ℝ) : Const.sqrt x = x.sign * Real.sqrt |x| := by
  obtain ⟨hs, hsq⟩ := sqrt_spec x
  rw [← hs, ← hsq, Real.sqrt_sq_eq_abs]
  rcases lt_trichotomy (Const.sqrt x) 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h, neg_one_mul, neg_neg]
  · simp [h]
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

@[hol_light_simp] theorem signed_sqrt (x : ℝ) :
    Const.real_sgn x * Real.sqrt |x| = Const.sqrt x := by
  rw [native_sign, native_sqrt]

/-- HOL's signed square root agrees with Mathlib's root on nonnegative arguments. -/
theorem sqrt_eq (x : ℝ) (h : 0 ≤ x) : Const.sqrt x = Real.sqrt x := by
  rw [native_sqrt, abs_of_nonneg h]
  rcases h.eq_or_lt with h | h
  · simp [← h]
  · rw [Real.sign_of_pos h, one_mul]

@[hol_guarded] theorem signed_sqrt_nonneg (x : ℝ) (hx : 0 ≤ x) :
    x.sign * Real.sqrt |x| = Real.sqrt x :=
  (native_sqrt x).symm.trans (sqrt_eq x hx)

@[hol_guarded] theorem signed_sqrt_pos (x : ℝ) (hx : 0 < x) :
    x.sign * Real.sqrt |x| = Real.sqrt x :=
  signed_sqrt_nonneg x hx.le

@[hol_native] theorem native_sqrt_zero : Real.sign 0 * Real.sqrt |0| = Real.sqrt 0 :=
  signed_sqrt_nonneg _ le_rfl
@[hol_native] theorem native_sqrt_one : Real.sign 1 * Real.sqrt |1| = Real.sqrt 1 :=
  signed_sqrt_nonneg _ zero_le_one
@[hol_native] theorem native_sqrt_num (n : ℕ) [n.AtLeastTwo] :
    Real.sign (OfNat.ofNat n) * Real.sqrt |OfNat.ofNat n| = Real.sqrt (OfNat.ofNat n) :=
  signed_sqrt_nonneg _ (Nat.cast_nonneg n)
@[hol_native] theorem native_sqrt_abs (x : ℝ) :
    Real.sign |x| * Real.sqrt |(|x|)| = Real.sqrt |x| :=
  signed_sqrt_nonneg _ (abs_nonneg x)
@[hol_native] theorem native_sqrt_sq (x : ℝ) :
    Real.sign (x ^ 2) * Real.sqrt |x ^ 2| = Real.sqrt (x ^ 2) :=
  signed_sqrt_nonneg _ (sq_nonneg x)
@[hol_native] theorem native_sqrt_cast (n : ℕ) :
    Real.sign n * Real.sqrt |(n : ℝ)| = Real.sqrt n :=
  signed_sqrt_nonneg _ (Nat.cast_nonneg n)

end HOL.Mathlib
