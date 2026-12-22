import HOL.Library.Export.Reals
import HOL.Frontend.Tactic
/-
The type `int` of `int.ml`, a subset of the reals, and the operations on it correspond to `Int` of Lean;
so do divisibility, congruences, `gcd` etc. of integers and natural numbers.

The reals themselves have no counterpart in Lean's core library: `real` and its operations are the
automatic definitions `HOL.Types.real`, `HOL.Const.real_add` etc., with the construction of
`realax.ml`.  The embedding of the integers is defined here, and shown to be compatible with the
operations; the few facts about reals that this needs are proved with HOL Light.
HOL Light is by John Harrison and others; see its LICENSE.
-/
open Classical (epsilon)
namespace HOL.Export
open Num (of_unique)

namespace Itg

local notation "ℝ" => HOL.Types.real
local notation "real" => HOL.Const.real_of_num
local notation "neg" => HOL.Const.real_neg
local notation "add" => HOL.Const.real_add
local notation "mul" => HOL.Const.real_mul
local notation "le" => HOL.Const.real_le

/-- `real_of_int` -/
noncomputable def toReal (i : Int) : ℝ := add (real i.toNat) (neg (real (-i).toNat))
/-- `int_of_real` -/
noncomputable def ofReal : ℝ → Int := Rep.mk toReal

/-! ### The embedding respects the operations -/

theorem sub_eq_sub (a b c d : ℝ) (h : add a d = add c b) : add a (neg b) = add c (neg d) := by
  hol_light "ASM_REAL_ARITH_TAC" using h

theorem toReal_sub (m n : Nat) : toReal (m - n) = add (real m) (neg (real n)) := by
  refine sub_eq_sub _ _ _ _ ?_
  rw [HOL.Native.REAL_OF_NUM_ADD, HOL.Native.REAL_OF_NUM_ADD]
  congr 1; omega

theorem exists_sub (i : Int) : ∃ m n : Nat, i = m - n := ⟨i.toNat, (-i).toNat, by omega⟩

theorem toReal_nat (n : Nat) : toReal n = real n := by
  have h := toReal_sub n 0
  rw [Int.natCast_zero, Int.sub_zero] at h
  rw [h]; generalize real n = x
  hol_light "REAL_ARITH_TAC"

theorem toReal_neg (i : Int) : toReal (-i) = neg (toReal i) := by
  obtain ⟨m, n, rfl⟩ := exists_sub i
  rw [Int.neg_sub, toReal_sub, toReal_sub]
  generalize real n = x; generalize real m = y
  hol_light "REAL_ARITH_TAC"

theorem toReal_add (i j : Int) : toReal (i + j) = add (toReal i) (toReal j) := by
  obtain ⟨m, n, rfl⟩ := exists_sub i
  obtain ⟨p, q, rfl⟩ := exists_sub j
  have h : ((m : Int) - n) + (p - q) = ((m + p : Nat) : Int) - (n + q : Nat) := by omega
  rw [h, toReal_sub, toReal_sub, toReal_sub, ← HOL.Native.REAL_OF_NUM_ADD, ← HOL.Native.REAL_OF_NUM_ADD]
  generalize real m = a; generalize real n = b; generalize real p = c; generalize real q = d
  hol_light "REAL_ARITH_TAC"

theorem toReal_mul (i j : Int) : toReal (i * j) = mul (toReal i) (toReal j) := by
  obtain ⟨m, n, rfl⟩ := exists_sub i
  obtain ⟨p, q, rfl⟩ := exists_sub j
  have h : ((m : Int) - n) * (p - q) = ((m * p + n * q : Nat) : Int) - (m * q + n * p : Nat) := by
    simp only [Int.sub_mul, Int.mul_sub, Int.natCast_add, Int.natCast_mul]; omega
  rw [h, toReal_sub, toReal_sub, toReal_sub]
  simp only [← HOL.Native.REAL_OF_NUM_ADD, ← HOL.Native.REAL_OF_NUM_MUL]
  generalize real m = a; generalize real n = b; generalize real p = c; generalize real q = d
  hol_light "REAL_ARITH_TAC"

theorem toReal_le (i j : Int) : le (toReal i) (toReal j) ↔ i ≤ j := by
  obtain ⟨m, n, rfl⟩ := exists_sub i
  obtain ⟨p, q, rfl⟩ := exists_sub j
  have h : ((m : Int) - n) ≤ (p - q) ↔ m + q ≤ p + n := by omega
  rw [h, toReal_sub, toReal_sub, ← HOL.Native.REAL_OF_NUM_LE]
  simp only [← HOL.Native.REAL_OF_NUM_ADD]
  generalize real m = a; generalize real n = b; generalize real p = c; generalize real q = d
  hol_light "REAL_ARITH_TAC"

theorem inj (i j : Int) (h : toReal i = toReal j) : i = j := by
  have h₁ := (toReal_le i j).mp (h ▸ (toReal_le i i).mpr (Int.le_refl i))
  have h₂ := (toReal_le j i).mp (h ▸ (toReal_le i i).mpr (Int.le_refl i))
  omega

theorem of_to (i : Int) : ofReal (toReal i) = i := Rep.mk_dest inj i
theorem eq_of {i : Int} {x : ℝ} (h : toReal i = x) : i = ofReal x := h ▸ (of_to i).symm

/-! ### Definitions -/

theorem toReal_abs (i : Int) : toReal (i.natAbs : Int) = HOL.Const.real_abs (toReal i) := by
  show _ = Cond (le (real 0) (toReal i)) (toReal i) (neg (toReal i))
  rw [← toReal_nat 0, toReal_le, ← toReal_neg]
  unfold Cond; split <;> congr 1 <;> omega

theorem range (x : ℝ) : HOL.Const.integer x ↔ ∃ i, toReal i = x := by
  show (∃ n, HOL.Const.real_abs x = real n) ↔ _
  constructor
  · rintro ⟨n, h⟩
    replace h : Cond (le (real 0) x) x (neg x) = real n := h
    unfold Cond at h
    split at h
    · exact ⟨n, by rw [toReal_nat, h]⟩
    · refine ⟨-n, ?_⟩
      rw [toReal_neg, toReal_nat, ← h]
      hol_light "REAL_ARITH_TAC"
  · rintro ⟨i, rfl⟩
    exact ⟨i.natAbs, by rw [← toReal_abs, toReal_nat]⟩

theorem le_def : (fun i j : Int => i ≤ j) = fun i j => le (toReal i) (toReal j) :=
  funext fun i => funext fun j => (propext (toReal_le i j)).symm
theorem toReal_lt (i j : Int) : HOL.Const.real_lt (toReal i) (toReal j) ↔ i < j := by
  show ¬ le _ _ ↔ _
  rw [toReal_le]; omega
theorem lt_def : (fun i j : Int => i < j) = fun i j => HOL.Const.real_lt (toReal i) (toReal j) :=
  funext fun i => funext fun j => (propext (toReal_lt i j)).symm
theorem ge_def : (fun i j : Int => i ≥ j) = fun i j => HOL.Const.real_ge (toReal i) (toReal j) :=
  funext fun i => funext fun j => (propext (toReal_le j i)).symm
theorem gt_def : (fun i j : Int => i > j) = fun i j => HOL.Const.real_gt (toReal i) (toReal j) :=
  funext fun i => funext fun j => (propext (toReal_lt j i)).symm
theorem of_num_def : (fun n : Nat => (n : Int)) = fun n => ofReal (real n) :=
  funext fun n => eq_of (toReal_nat n)
theorem neg_def : (fun i : Int => -i) = fun i => ofReal (neg (toReal i)) :=
  funext fun i => eq_of (toReal_neg i)
theorem add_def : (fun i j : Int => i + j) = fun i j => ofReal (add (toReal i) (toReal j)) :=
  funext fun i => funext fun j => eq_of (toReal_add i j)
theorem sub_def : (fun i j : Int => i - j) = fun i j => ofReal (HOL.Const.real_sub (toReal i) (toReal j)) :=
  funext fun i => funext fun j => eq_of <| by
    show _ = add _ (neg _)
    rw [Int.sub_eq_add_neg, toReal_add, toReal_neg]
theorem mul_def : (fun i j : Int => i * j) = fun i j => ofReal (mul (toReal i) (toReal j)) :=
  funext fun i => funext fun j => eq_of (toReal_mul i j)
theorem abs_def : (fun i : Int => (i.natAbs : Int)) = fun i => ofReal (HOL.Const.real_abs (toReal i)) :=
  funext fun i => eq_of (toReal_abs i)
theorem sgn_def : (fun i : Int => i.sign) = fun i => ofReal (HOL.Const.real_sgn (toReal i)) :=
  funext fun i => eq_of <| by
    show _ = Cond (HOL.Const.real_lt (real 0) (toReal i)) (real 1)
      (Cond (HOL.Const.real_lt (toReal i) (real 0)) (neg (real 1)) (real 0))
    rw [← toReal_nat 0, ← toReal_nat 1, ← toReal_neg, toReal_lt, toReal_lt]
    unfold Cond
    split
    · rw [Int.sign_eq_one_of_pos ‹_›]; rfl
    · split
      · rw [Int.sign_eq_neg_one_of_neg ‹_›]; rfl
      · rw [show i = 0 by omega]; rfl
theorem max_def : (fun i j : Int => max i j) = fun i j => ofReal (HOL.Const.real_max (toReal i) (toReal j)) :=
  funext fun i => funext fun j => eq_of <| by
    show _ = Cond (le (toReal i) (toReal j)) (toReal j) (toReal i)
    rw [toReal_le]; unfold Cond; split <;> congr 1 <;> omega
theorem min_def : (fun i j : Int => min i j) = fun i j => ofReal (HOL.Const.real_min (toReal i) (toReal j)) :=
  funext fun i => funext fun j => eq_of <| by
    show _ = Cond (le (toReal i) (toReal j)) (toReal i) (toReal j)
    rw [toReal_le]; unfold Cond; split <;> congr 1 <;> omega
theorem pow_def : (fun (i : Int) (n : Nat) => i ^ n) = fun i n => ofReal (HOL.Const.real_pow (toReal i) n) :=
  funext fun i => funext fun n => eq_of <| by
    have ⟨h₀, h₁⟩ := HOL.Native.real_pow (toReal i)
    induction n with
    | zero => rw [h₀, ← toReal_nat 1, Int.pow_zero]; rfl
    | succ n ih => rw [h₁, ← ih, ← toReal_mul, Int.pow_succ']

/-- Euclidean division determines quotient and remainder. -/
theorem div_unique {m n q r : Int} (hn : n ≠ 0) (h₀ : 0 ≤ r) (h₁ : r < (n.natAbs : Int)) (h : m = q * n + r) :
    q = m / n ∧ r = m % n := by
  have hq : m / n = q := by
    rw [h, Int.add_comm, Int.add_mul_ediv_right _ _ hn]
    have : r / n = 0 := by
      rcases Int.lt_or_gt_of_ne hn with hn | hn
      · have := Int.ediv_neg r (-n)
        rw [Int.neg_neg] at this
        rw [this, Int.ediv_eq_zero_of_lt h₀ (by omega)]; rfl
      · exact Int.ediv_eq_zero_of_lt h₀ (by omega)
    omega
  refine ⟨hq.symm, ?_⟩
  have := Int.mul_ediv_add_emod m n
  rw [hq, Int.mul_comm] at this
  omega

theorem div_spec (m n : Int) (hn : n ≠ 0) :
    0 ≤ m % n ∧ m % n < (n.natAbs : Int) ∧ m = m / n * n + m % n := by
  refine ⟨Int.emod_nonneg _ hn, ?_, ?_⟩
  · have := Int.emod_lt m hn; omega
  · have := Int.mul_ediv_add_emod m n
    rw [Int.mul_comm] at this; exact this.symm

theorem div_def : (fun m n : Int => m / n) = epsilon (fun q : Nat × Nat × Nat → Int → Int → Int =>
    ∀ t, ∃ r : Int → Int → Int, ∀ m n, Cond (n = ((0 : Nat) : Int)) (q t m n = ((0 : Nat) : Int) ∧ r m n = m)
      (((0 : Nat) : Int) ≤ r m n ∧ r m n < (n.natAbs : Int) ∧ m = q t m n * n + r m n)) (tag% "div") :=
  of_unique (P := fun q : Int → Int → Int => ∃ r : Int → Int → Int, ∀ m n,
      Cond (n = ((0 : Nat) : Int)) (q m n = ((0 : Nat) : Int) ∧ r m n = m)
      (((0 : Nat) : Int) ≤ r m n ∧ r m n < (n.natAbs : Int) ∧ m = q m n * n + r m n))
    ⟨fun m n => m % n, fun m n => Num.cond_iff.2 ⟨fun h => by simp [h], fun h => div_spec m n h⟩⟩
    (fun g ⟨r, h⟩ => funext fun m => funext fun n => by
      have ⟨h₀, h₁⟩ := Num.cond_iff.1 (h m n)
      by_cases hn : n = 0
      · rw [(h₀ hn).1, hn, Int.ediv_zero]; rfl
      · have ⟨a, b, c⟩ := h₁ hn
        exact (div_unique hn a b c).1) _

theorem rem_def : (fun m n : Int => m % n) = epsilon (fun r : Nat × Nat × Nat → Int → Int → Int =>
    ∀ t, ∀ m n, Cond (n = ((0 : Nat) : Int)) (m / n = ((0 : Nat) : Int) ∧ r t m n = m)
      (((0 : Nat) : Int) ≤ r t m n ∧ r t m n < (n.natAbs : Int) ∧ m = m / n * n + r t m n)) (tag% "rem") :=
  of_unique (P := fun r : Int → Int → Int => ∀ m n,
      Cond (n = ((0 : Nat) : Int)) (m / n = ((0 : Nat) : Int) ∧ r m n = m)
      (((0 : Nat) : Int) ≤ r m n ∧ r m n < (n.natAbs : Int) ∧ m = m / n * n + r m n))
    (fun m n => Num.cond_iff.2 ⟨fun h => by simp [h], fun h => div_spec m n h⟩)
    (fun g h => funext fun m => funext fun n => by
      have ⟨h₀, h₁⟩ := Num.cond_iff.1 (h m n)
      by_cases hn : n = 0
      · rw [(h₀ hn).2, hn, Int.emod_zero]
      · have ⟨a, b, c⟩ := h₁ hn
        exact (div_unique hn a b c).2) _

end Itg

hol_map_type "int" := Int
hol_map_const "int_of_real" := Itg.ofReal using Itg.of_to
hol_map_const "real_of_int" := Itg.toReal using Rep.dest_mk Itg.range
hol_map_const "int_le" := fun i j : Int => i ≤ j using Itg.le_def
hol_map_const "int_lt" := fun i j : Int => i < j using Itg.lt_def
hol_map_const "int_ge" := fun i j : Int => i ≥ j using Itg.ge_def
hol_map_const "int_gt" := fun i j : Int => i > j using Itg.gt_def
hol_map_const "int_of_num" := fun n : Nat => (n : Int) using Itg.of_num_def
hol_map_const "int_neg" := fun i : Int => -i using Itg.neg_def
hol_map_const "int_add" := fun i j : Int => i + j using Itg.add_def
hol_map_const "int_sub" := fun i j : Int => i - j using Itg.sub_def
hol_map_const "int_mul" := fun i j : Int => i * j using Itg.mul_def
hol_map_const "int_abs" := fun i : Int => (i.natAbs : Int) using Itg.abs_def
hol_map_const "int_sgn" := fun i : Int => i.sign using Itg.sgn_def
hol_map_const "int_max" := fun i j : Int => max i j using Itg.max_def
hol_map_const "int_min" := fun i j : Int => min i j using Itg.min_def
hol_map_const "int_pow" := fun (i : Int) (n : Nat) => i ^ n using Itg.pow_def
hol_map_const "div" := fun m n : Int => m / n using Itg.div_def
hol_map_const "rem" := fun m n : Int => m % n using Itg.rem_def

/-- Numerals of type `Int` instead of `((2 : Nat) : Int)` -/
@[hol_clean] theorem Itg.ofNat_cast (n : Nat) : ((no_index (OfNat.ofNat n) : Nat) : Int) = OfNat.ofNat n := rfl

/-! ### Divisibility, congruences, greatest common divisors

`(x == y) (mod n)` is `x % n = y % n`, and `gcd(a,b)`, for integers a non-negative integer, is that of Lean. -/

namespace Itg

theorem mod_iff (n x y : Int) : x % n = y % n ↔ n ∣ x - y := Int.emod_eq_emod_iff_emod_sub_eq_zero.trans
  (Int.dvd_iff_emod_eq_zero ..).symm

theorem mod_def : (fun n x y : Int => x % n = y % n) = fun n x y => n ∣ x - y :=
  funext fun n => funext fun x => funext fun y => propext (mod_iff n x y)

theorem bezout (a b : Int) : ∃ x y, (Int.gcd a b : Int) = a * x + b * y := by
  refine ⟨a.sign * (Nat.extendedGcd a.natAbs b.natAbs).coeffA,
    b.sign * (Nat.extendedGcd a.natAbs b.natAbs).coeffB, ?_⟩
  rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_sign_self, Int.mul_sign_self]
  exact Nat.extendedGcd_bezout ..

theorem coprime_def : (fun p : Int × Int => Int.gcd p.1 p.2 = 1) = fun p => ∃ x y, p.1 * x + p.2 * y = ((1 : Nat) : Int) :=
  funext fun ⟨a, b⟩ => propext ⟨fun h => by
    obtain ⟨x, y, e⟩ := bezout a b
    exact ⟨x, y, by rw [← e]; exact congrArg _ h⟩, fun ⟨x, y, h⟩ => by
    have h₁ : (Int.gcd a b : Int) ∣ 1 := by
      rw [← Int.natCast_one, ← h]
      exact Int.dvd_add (Int.dvd_mul_of_dvd_left (Int.gcd_dvd_left ..))
        (Int.dvd_mul_of_dvd_left (Int.gcd_dvd_right ..))
    exact Nat.dvd_one.mp (Int.ofNat_dvd.mp h₁)⟩

theorem gcd_def : (fun p : Int × Int => (Int.gcd p.1 p.2 : Int)) = epsilon
    (fun d : Nat × Nat × Nat × Nat × Nat × Nat × Nat → Int × Int → Int => ∀ t, ∀ a b,
      ((0 : Nat) : Int) ≤ d t (a, b) ∧ d t (a, b) ∣ a ∧ d t (a, b) ∣ b ∧ ∃ x y, d t (a, b) = a * x + b * y)
    (tag% "int_gcd") :=
  of_unique (P := fun d : Int × Int → Int => ∀ a b,
      ((0 : Nat) : Int) ≤ d (a, b) ∧ d (a, b) ∣ a ∧ d (a, b) ∣ b ∧ ∃ x y, d (a, b) = a * x + b * y)
    (fun a b => ⟨Int.natCast_nonneg _, Int.gcd_dvd_left .., Int.gcd_dvd_right .., bezout a b⟩)
    (fun g h => funext fun ⟨a, b⟩ => by
      obtain ⟨h₀, h₁, h₂, x, y, h₃⟩ := h a b
      refine Int.dvd_antisymm h₀ (Int.natCast_nonneg _) (Int.dvd_coe_gcd h₁ h₂) ?_
      rw [h₃]
      exact Int.dvd_add (Int.dvd_mul_of_dvd_left (Int.gcd_dvd_left ..))
        (Int.dvd_mul_of_dvd_left (Int.gcd_dvd_right ..))) _

theorem lcm_def : (fun p : Int × Int => (Int.lcm p.1 p.2 : Int)) = fun p => Cond (p.1 * p.2 = ((0 : Nat) : Int))
    ((0 : Nat) : Int) (((p.1 * p.2).natAbs : Int) / (Int.gcd p.1 p.2 : Int)) :=
  funext fun ⟨a, b⟩ => by
    simp only [Int.lcm_eq_mul_div, Int.natAbs_mul, ← Int.natCast_ediv]
    unfold Cond; split
    · rw [← Int.natAbs_mul, ‹a * b = _›]; simp
    · rfl

end Itg

hol_map_const "==" := fun (A : Type) [Nonempty A] => fun (x y : A) (rel : A → A → Prop) => rel x y
  using fun (A : Type) [Nonempty A] => (rfl : (fun (x y : A) (rel : A → A → Prop) => rel x y) = _)
hol_map_const "int_divides" := fun a b : Int => a ∣ b
  using (rfl : (fun a b : Int => a ∣ b) = fun a b => ∃ x, b = a * x)
hol_map_const "int_mod" := fun n x y : Int => x % n = y % n using Itg.mod_def
hol_map_const "int_coprime" := fun p : Int × Int => Int.gcd p.1 p.2 = 1 using Itg.coprime_def
hol_map_const "int_gcd" := fun p : Int × Int => (Int.gcd p.1 p.2 : Int) using Itg.gcd_def
hol_map_const "int_lcm" := fun p : Int × Int => (Int.lcm p.1 p.2 : Int) using Itg.lcm_def

set_option maxHeartbeats 0 in
run_meta HOL.Library.exportDeclsBefore "num_divides"

namespace Itg
/-- `num_of_int` is determined for non-negative integers only. -/
theorem num_of_int (n : Nat) : HOL.Const.num_of_int n = n :=
  Int.ofNat.inj (Classical.epsilon_spec (p := fun m : Nat => (m : Int) = n) ⟨n, rfl⟩)

theorem num_divides_def : (fun a b : Nat => a ∣ b) = fun a b : Nat => (a : Int) ∣ (b : Int) :=
  funext fun _ => funext fun _ => propext Int.ofNat_dvd.symm
theorem num_mod_def : (fun n x y : Nat => x % n = y % n) = fun n x y : Nat => (x : Int) % (n : Int) = y % (n : Int) :=
  funext fun n => funext fun x => funext fun y => propext <| by
    rw [← Int.natCast_emod, ← Int.natCast_emod]; exact Int.ofNat_inj.symm
end Itg

hol_map_const "num_divides" := fun a b : Nat => a ∣ b using Itg.num_divides_def
hol_map_const "num_mod" := fun n x y : Nat => x % n = y % n using Itg.num_mod_def
hol_map_const "num_coprime" := fun p : Nat × Nat => Nat.gcd p.1 p.2 = 1
  using (rfl : (fun p : Nat × Nat => Nat.gcd p.1 p.2 = 1) = fun p => Int.gcd p.1 p.2 = 1)
hol_map_const "num_gcd" := fun p : Nat × Nat => Nat.gcd p.1 p.2
  using funext fun p : Nat × Nat => (Itg.num_of_int (Nat.gcd p.1 p.2)).symm
hol_map_const "num_lcm" := fun p : Nat × Nat => Nat.lcm p.1 p.2
  using funext fun p : Nat × Nat => (Itg.num_of_int (Nat.lcm p.1 p.2)).symm

end HOL.Export

set_option maxHeartbeats 0 in
run_meta HOL.Library.exportDeclsBefore "IN"
