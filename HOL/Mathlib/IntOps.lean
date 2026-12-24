import HOL.Library.Counterparts.Ints
import HOL.Mathlib.Guarded
import HOL.Mathlib.Rings

namespace HOL.Mathlib

@[hol_native] theorem native_integer (x : ℝ) : Const.integer x ↔ x ∈ (Int.castRingHom ℝ).range :=
  Export.Itg.range x

@[hol_light_simp] theorem integer (x : ℝ) : x ∈ (Int.castRingHom ℝ).range ↔ Const.integer x :=
  (native_integer x).symm

-- The same cast fibre may occur explicitly rather than via `integer`.
@[hol_light_simp] theorem integer_witness (x : ℝ) : (∃ i : ℤ, (i : ℝ) = x) ↔ Const.integer x :=
  (Export.Itg.range x).symm

@[hol_native] theorem native_real_mod (n x y : ℝ) : Const.real_mod n x y ↔ AddCommGroup.ModEq n x y := by
  change (∃ q : ℝ, Const.integer q ∧ x - y = q * n) ↔ _
  rw [AddCommGroup.modEq_comm, AddCommGroup.modEq_iff_zsmul]
  simp only [Export.Itg.range, zsmul_eq_mul]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, h⟩
    exact ⟨i, h.symm⟩
  · rintro ⟨i, h⟩
    exact ⟨i, ⟨i, rfl⟩, h.symm⟩

@[hol_light_simp] theorem real_mod (n x y : ℝ) : AddCommGroup.ModEq n x y ↔ Const.real_mod n x y :=
  (native_real_mod n x y).symm

/-- The HOL choice is unspecified for negative integers. -/
@[hol_guarded] theorem native_num_of_int (i : ℤ) (hi : 0 ≤ i) : Const.num_of_int i = i.toNat := by
  have h := Export.Itg.num_of_int i.toNat
  rwa [Int.toNat_of_nonneg hi] at h

@[hol_native] theorem native_num_of_nat (n : ℕ) : Const.num_of_int n = (n : ℤ).toNat :=
  native_num_of_int _ (Int.natCast_nonneg n)

@[hol_guarded] theorem native_num_of_add (i j : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    Const.num_of_int (i + j) = (i + j).toNat :=
  native_num_of_int _ (add_nonneg hi hj)

@[hol_guarded] theorem native_num_of_mul (i j : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    Const.num_of_int (i * j) = (i * j).toNat :=
  native_num_of_int _ (mul_nonneg hi hj)

@[hol_guarded] theorem native_num_of_pow (i : ℤ) (n : ℕ) (hi : 0 ≤ i) :
    Const.num_of_int (i ^ n) = (i ^ n).toNat :=
  native_num_of_int _ (pow_nonneg hi n)

-- The cast back cannot equal a negative integer, whatever the choice.
@[hol_native] theorem native_num_of_int_eq (i : ℤ) :
    ((Const.num_of_int i : ℤ) = i) ↔ ((i.toNat : ℤ) = i) := by
  by_cases hi : 0 ≤ i
  · rw [native_num_of_int i hi]
  · exact iff_of_false (fun h => hi (h ▸ Int.natCast_nonneg _))
      (fun h => hi (h ▸ Int.natCast_nonneg _))

@[hol_light_simp] theorem toNat (i : ℤ) (hi : 0 ≤ i) : i.toNat = Const.num_of_int i :=
  (native_num_of_int i hi).symm

@[hol_native] theorem native_real_zpow (x : ℝ) (i : ℤ) : Const.real_zpow x i = x ^ i := by
  change Export.Cond (0 ≤ i) (x ^ Const.num_of_int i) (x ^ Const.num_of_int (-i))⁻¹ = _
  unfold Export.Cond
  split
  · rename_i hi
    rw [native_num_of_int i hi, ← zpow_natCast, Int.toNat_of_nonneg hi]
  · rename_i hi
    have h := neg_nonneg.mpr (le_of_not_ge hi)
    rw [native_num_of_int (-i) h, ← zpow_natCast, Int.toNat_of_nonneg h, zpow_neg, inv_inv]

@[hol_light_simp] theorem real_zpow (x : ℝ) (i : ℤ) : x ^ i = Const.real_zpow x i :=
  (native_real_zpow x i).symm

end HOL.Mathlib
