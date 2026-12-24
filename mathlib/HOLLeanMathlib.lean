import HOL.Port
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Real.Sqrt

instance : HOL.CompleteField ℝ where
  add_comm := add_comm
  add_assoc := add_assoc
  zero_add := zero_add
  neg_add_cancel := neg_add_cancel
  sub_eq_add_neg := sub_eq_add_neg
  mul_comm := mul_comm
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_add := mul_add
  zero_ne_one := zero_ne_one
  inv_mul_cancel _ := inv_mul_cancel₀
  inv_zero := inv_zero
  div_eq_mul_inv := div_eq_mul_inv
  le_refl := le_refl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ := le_antisymm
  le_total := le_total
  lt_iff_not_le _ _ := not_le.symm
  add_le_add_left x _ _ h := add_le_add_right h x
  mul_nonneg _ _ := mul_nonneg
  exists_lub S h h' := (Real.exists_isLUB (s := {x | S x}) h h').imp fun _ h => ⟨fun _ hx => h.1 hx, fun _ hM => h.2 hM⟩

noncomputable instance : HOL.RealPort ℝ := .ofCompleteField
instance : HOL.RealPort.Lawful ℝ := HOL.RealPort.lawful_ofCompleteField
instance : HOL.LawfulCast ℝ := ⟨Nat.cast_zero, Nat.cast_succ⟩
instance (n : ℕ) [n.AtLeastTwo] : HOL.LawfulNumeral ℝ n := ⟨rfl⟩
instance : HOL.LawfulPow ℝ := ⟨pow_zero, pow_succ⟩
instance : HOL.LawfulMaxMin ℝ := ⟨fun _ _ => max_eq_right, fun _ _ => max_eq_left, fun _ _ => min_eq_left, fun _ _ => min_eq_right⟩

open HOL RealPort in
@[hol_port] theorem toHol_abs (x : ℝ) : toHol |x| = HOL.Const.real_abs (toHol x) := by
  have h := HOL.Native.real_abs (toHol x)
  rw [h]
  split <;> rename_i h <;> rw [show (0 : HOL.Types.real) = toHol (0 : ℝ) from Lawful.zero.symm, ← Lawful.le] at h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos (le_of_not_ge h), Lawful.neg]
