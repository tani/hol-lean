import HOL.Library.Counterparts.Lists
/-
The reals of `realax.ml` with the notation of Lean: `x + y`, `x * y⁻¹`, `x ≤ y`, `max x y`, `x ^ n`, `(n : ℝ)`, `2`.

Lean's core library has no reals, so the type stays `HOL.Types.real`, defined automatically with the
construction of `realax.ml`; `open scoped HOL.Reals` gives it the name `ℝ`.  Its operations are instances of
the classes of Lean, and the constants of HOL correspond to them.  An instance unfolds to the automatic definition,
such as `HOL.Const.real_add`.  `HOL/Port` connects other types of reals.
HOL Light is by John Harrison and others; see its LICENSE.
-/
set_option maxHeartbeats 0 in
run_meta HOL.Library.exportDeclsBefore "real_abs"

namespace HOL
namespace Reals
/-- the reals of HOL Light -/
scoped notation "ℝ" => HOL.Types.real

noncomputable instance : _root_.NatCast ℝ := ⟨HOL.Const.real_of_num⟩
noncomputable instance (n : Nat) : _root_.OfNat ℝ n := ⟨(n : ℝ)⟩
noncomputable instance : _root_.Zero ℝ := ⟨0⟩
noncomputable instance : _root_.One ℝ := ⟨1⟩
noncomputable instance : _root_.Neg ℝ := ⟨HOL.Const.real_neg⟩
noncomputable instance : _root_.Add ℝ := ⟨HOL.Const.real_add⟩
noncomputable instance : _root_.Sub ℝ := ⟨HOL.Const.real_sub⟩
noncomputable instance : _root_.Mul ℝ := ⟨HOL.Const.real_mul⟩
noncomputable instance : _root_.Inv ℝ := ⟨HOL.Const.real_inv⟩
instance : _root_.LE ℝ := ⟨HOL.Const.real_le⟩
instance : _root_.LT ℝ := ⟨HOL.Const.real_lt⟩

/-! Terms that are written with the constants of HOL are understood by `hol_light` as well. -/
@[hol_light_simp] theorem of_num_eq (n : Nat) : HOL.Const.real_of_num n = (n : ℝ) := rfl
@[hol_light_simp] theorem neg_eq (x : ℝ) : HOL.Const.real_neg x = -x := rfl
@[hol_light_simp] theorem add_eq (x y : ℝ) : HOL.Const.real_add x y = x + y := rfl
@[hol_light_simp] theorem sub_eq (x y : ℝ) : HOL.Const.real_sub x y = x - y := rfl
@[hol_light_simp] theorem mul_eq (x y : ℝ) : HOL.Const.real_mul x y = x * y := rfl
@[hol_light_simp] theorem inv_eq (x : ℝ) : HOL.Const.real_inv x = x⁻¹ := rfl
@[hol_light_simp] theorem le_eq (x y : ℝ) : HOL.Const.real_le x y = (x ≤ y) := rfl
@[hol_light_simp] theorem lt_eq (x y : ℝ) : HOL.Const.real_lt x y = (x < y) := rfl
@[hol_light_simp] theorem ge_eq (x y : ℝ) : HOL.Const.real_ge x y = (x ≥ y) := rfl
@[hol_light_simp] theorem gt_eq (x y : ℝ) : HOL.Const.real_gt x y = (x > y) := rfl

/-- Numerals of type `ℝ` instead of `((2 : Nat) : ℝ)` -/
@[hol_clean, hol_light_simp] theorem ofNat_cast (n : Nat) :
    ((no_index (OfNat.ofNat n) : Nat) : ℝ) = OfNat.ofNat n := rfl
end Reals

open scoped Reals
hol_map_const "real_of_num" := fun n : Nat => (n : ℝ) using (rfl : HOL.Const.real_of_num = _)
hol_map_const "real_neg" := fun x : ℝ => -x using (rfl : HOL.Const.real_neg = _)
hol_map_const "real_add" := fun x y : ℝ => x + y using (rfl : HOL.Const.real_add = _)
hol_map_const "real_sub" := fun x y : ℝ => x - y using (rfl : HOL.Const.real_sub = _)
hol_map_const "real_mul" := fun x y : ℝ => x * y using (rfl : HOL.Const.real_mul = _)
hol_map_const "real_inv" := fun x : ℝ => x⁻¹ using (rfl : HOL.Const.real_inv = _)
hol_map_const "real_le" := fun x y : ℝ => x ≤ y using (rfl : HOL.Const.real_le = _)
hol_map_const "real_lt" := fun x y : ℝ => x < y using (rfl : HOL.Const.real_lt = _)
hol_map_const "real_ge" := fun x y : ℝ => x ≥ y using (rfl : HOL.Const.real_ge = _)
hol_map_const "real_gt" := fun x y : ℝ => x > y using (rfl : HOL.Const.real_gt = _)
end HOL

-- the other operations are defined with those above
set_option maxHeartbeats 0 in
run_meta HOL.Library.exportDeclsBefore "real_sgn"

namespace HOL
namespace Reals
noncomputable instance : _root_.Div ℝ := ⟨HOL.Const.real_div⟩
noncomputable instance : _root_.Pow ℝ Nat := ⟨HOL.Const.real_pow⟩
noncomputable instance : _root_.Max ℝ := ⟨HOL.Const.real_max⟩
noncomputable instance : _root_.Min ℝ := ⟨HOL.Const.real_min⟩

@[hol_light_simp] theorem div_eq (x y : ℝ) : HOL.Const.real_div x y = x / y := rfl
@[hol_light_simp] theorem pow_eq (x : ℝ) (n : Nat) : HOL.Const.real_pow x n = x ^ n := rfl
@[hol_light_simp] theorem max_eq (x y : ℝ) : HOL.Const.real_max x y = max x y := rfl
@[hol_light_simp] theorem min_eq (x y : ℝ) : HOL.Const.real_min x y = min x y := rfl
end Reals

open scoped Reals
hol_map_const "real_div" := fun x y : ℝ => x / y using (rfl : HOL.Const.real_div = _)
hol_map_const "real_pow" := fun (x : ℝ) (n : Nat) => x ^ n using (rfl : HOL.Const.real_pow = _)
hol_map_const "real_max" := fun x y : ℝ => max x y using (rfl : HOL.Const.real_max = _)
hol_map_const "real_min" := fun x y : ℝ => min x y using (rfl : HOL.Const.real_min = _)
end HOL

set_option maxHeartbeats 0 in
run_meta HOL.Library.exportDeclsBefore "int"
