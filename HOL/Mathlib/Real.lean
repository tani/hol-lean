import HOL.Mathlib.Construction

/- Interpret realax.ml directly in Mathlib. The quotient equivalence occurs in
   mk_real/dest_real and the proofs of definitions, not in arithmetic terms. -/
namespace HOL.Mathlib
open HOL.Export
noncomputable section

hol_map_type "real" := ℝ
hol_map_const "mk_real" := Construction.mk using Construction.mk_dest
hol_map_const "dest_real" := Construction.dest using Construction.dest_mk
hol_map_const "real_of_num" := fun n : ℕ => (n : ℝ) using funext Construction.of_num
hol_map_const "real_neg" := fun x : ℝ => -x using funext Construction.neg
hol_map_const "real_add" := fun x y : ℝ => x + y using funext fun x => funext (Construction.add x)
hol_map_const "real_mul" := fun x y : ℝ => x * y using funext fun x => funext (Construction.mul x)
hol_map_const "real_le" := fun x y : ℝ => x ≤ y using funext fun x => funext (Construction.le x)
hol_map_const "real_inv" := fun x : ℝ => x⁻¹ using funext Construction.inv

private theorem sub_def : (fun x y : ℝ => x - y) = fun x y => x + -y :=
  funext fun x => funext fun y => sub_eq_add_neg x y
private theorem lt_def : (fun x y : ℝ => x < y) = fun x y => ¬y ≤ x :=
  funext fun _ => funext fun _ => propext not_le.symm
private theorem abs_def : (fun x : ℝ => |x|) = fun x => Cond (0 ≤ x) x (-x) := by
  funext x; unfold Cond; split
  · exact abs_of_nonneg ‹_›
  · exact abs_of_neg (not_le.mp ‹_›)
private theorem div_def : (fun x y : ℝ => x / y) = fun x y => x * y⁻¹ :=
  funext fun x => funext fun y => div_eq_mul_inv x y
private theorem max_def : (fun x y : ℝ => max x y) = fun x y => Cond (x ≤ y) y x := by
  funext x y; unfold Cond; split
  · exact max_eq_right ‹_›
  · exact max_eq_left (le_of_not_ge ‹_›)
private theorem min_def : (fun x y : ℝ => min x y) = fun x y => Cond (x ≤ y) x y := by
  funext x y; unfold Cond; split
  · exact min_eq_left ‹_›
  · exact min_eq_right (le_of_not_ge ‹_›)

hol_map_const "real_sub" := fun x y : ℝ => x - y using sub_def
hol_map_const "real_lt" := fun x y : ℝ => x < y using lt_def
hol_map_const "real_ge" := fun x y : ℝ => x ≥ y using rfl
hol_map_const "real_gt" := fun x y : ℝ => x > y using rfl
hol_map_const "real_abs" := fun x : ℝ => |x| using abs_def
hol_map_const "real_div" := fun x y : ℝ => x / y using div_def
hol_map_const "real_max" := fun x y : ℝ => max x y using max_def
hol_map_const "real_min" := fun x y : ℝ => min x y using min_def

-- Replay the recursive specification before replacing the chosen function by (^).
set_option maxHeartbeats 0 in
run_meta do
  let st ← HOL.Frontend.getHol
  let some th := st.stored? "real_pow" | throwError "Missing real_pow"
  exportThm th st.stored? `HOL.Mathlib.Construction.pow_spec

private theorem pow_def : (fun (x : ℝ) (n : ℕ) => x ^ n) = HOL.Const.real_pow := by
  funext x n
  obtain ⟨hz, hs⟩ := Construction.pow_spec x
  induction n with
  | zero => rw [pow_zero, hz]; rfl
  | succ n ih => rw [pow_succ', hs, ih]

hol_map_const "real_pow" := fun (x : ℝ) (n : ℕ) => x ^ n using pow_def

@[hol_clean] theorem cast_zero : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero
@[hol_clean] theorem cast_one : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
@[hol_clean] theorem cast_num (n : ℕ) [n.AtLeastTwo] :
    ((no_index (OfNat.ofNat n) : ℕ) : ℝ) = OfNat.ofNat n := rfl
@[hol_light_simp] theorem zero_cast : (0 : ℝ) = ((0 : ℕ) : ℝ) := cast_zero.symm
@[hol_light_simp] theorem one_cast : (1 : ℝ) = ((1 : ℕ) : ℝ) := cast_one.symm
@[hol_light_simp] theorem num_cast (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : ℝ) = ((OfNat.ofNat n : ℕ) : ℝ) := (cast_num n).symm

set_option maxHeartbeats 0 in
run_meta HOL.Library.exportDeclsBefore "int"
end
end HOL.Mathlib
