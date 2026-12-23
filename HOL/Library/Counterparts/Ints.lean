import HOL.Library.Export.Reals
import HOL.Frontend.Tactic
/-
The type `int` of `int.ml`, a subset of the reals, and the operations on it correspond to `Int` of Lean;
so do divisibility, congruences, `gcd` etc. of integers and natural numbers.

`real_of_int` is the Mathlib cast from ℤ to ℝ. Its inverse outside the range is unspecified.
HOL Light is by John Harrison and others; see its LICENSE.
-/
open Classical (epsilon)
namespace HOL.Export
open Num (of_unique)

namespace Itg

noncomputable def ofReal : ℝ → ℤ := Rep.mk (fun i : ℤ => (i : ℝ))

theorem of_to (i : ℤ) : ofReal i = i :=
  Rep.mk_dest (dest := fun j : ℤ => (j : ℝ)) (fun _ _ h => Int.cast_injective h) i

theorem eq_of {i : ℤ} {x : ℝ} (h : (i : ℝ) = x) : i = ofReal x := h ▸ (of_to i).symm

theorem range (x : ℝ) : HOL.Const.integer x ↔ ∃ i : ℤ, (i : ℝ) = x := by
  show (∃ n : ℕ, |x| = (n : ℝ)) ↔ _
  constructor
  · rintro ⟨n, h⟩
    rcases le_total 0 x with hx | hx
    · exact ⟨n, by rw [Int.cast_natCast, ← h, abs_of_nonneg hx]⟩
    · exact ⟨-↑n, by rw [Int.cast_neg, Int.cast_natCast, ← h, abs_of_nonpos hx, neg_neg]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i.natAbs, by simp⟩

theorem le_def : (fun i j : ℤ => i ≤ j) = fun i j : ℤ => (i : ℝ) ≤ j :=
  funext fun _ => funext fun _ => propext Int.cast_le.symm
theorem lt_def : (fun i j : ℤ => i < j) = fun i j : ℤ => (i : ℝ) < j :=
  funext fun _ => funext fun _ => propext Int.cast_lt.symm
theorem ge_def : (fun i j : ℤ => i ≥ j) = fun i j : ℤ => (i : ℝ) ≥ j :=
  funext fun _ => funext fun _ => propext Int.cast_le.symm
theorem gt_def : (fun i j : ℤ => i > j) = fun i j : ℤ => (i : ℝ) > j :=
  funext fun _ => funext fun _ => propext Int.cast_lt.symm
theorem of_num_def : (fun n : ℕ => (n : ℤ)) = fun n : ℕ => ofReal n :=
  funext fun n => eq_of (Int.cast_natCast n)
theorem neg_def : (fun i : ℤ => -i) = fun i : ℤ => ofReal (- (i : ℝ)) :=
  funext fun i => eq_of (Int.cast_neg i)
theorem add_def : (fun i j : ℤ => i + j) = fun i j : ℤ => ofReal ((i : ℝ) + j) :=
  funext fun i => funext fun j => eq_of (Int.cast_add i j)
theorem sub_def : (fun i j : ℤ => i - j) = fun i j : ℤ => ofReal ((i : ℝ) - j) :=
  funext fun i => funext fun j => eq_of (Int.cast_sub i j)
theorem mul_def : (fun i j : ℤ => i * j) = fun i j : ℤ => ofReal ((i : ℝ) * j) :=
  funext fun i => funext fun j => eq_of (Int.cast_mul i j)
theorem abs_def : (fun i : ℤ => (i.natAbs : ℤ)) = fun i : ℤ => ofReal |(i : ℝ)| :=
  funext fun _ => eq_of (by simp)
theorem sgn_def : (fun i : ℤ => i.sign) = fun i : ℤ => ofReal (HOL.Const.real_sgn i) :=
  funext fun i => eq_of <| by
    show _ = Cond (((0 : ℕ) : ℝ) < i) ((1 : ℕ) : ℝ)
      (Cond ((i : ℝ) < ((0 : ℕ) : ℝ)) (-((1 : ℕ) : ℝ)) ((0 : ℕ) : ℝ))
    simp only [Cond, Nat.cast_zero, Nat.cast_one, Int.cast_pos, Int.cast_lt_zero]
    split
    · rw [Int.sign_eq_one_of_pos ‹_›, Int.cast_one]
    · split
      · rw [Int.sign_eq_neg_one_of_neg ‹_›, Int.cast_neg, Int.cast_one]
      · simp [show i = 0 by omega]
theorem max_def : (fun i j : ℤ => max i j) = fun i j : ℤ => ofReal (max (i : ℝ) j) :=
  funext fun _ => funext fun _ => eq_of (by simp)
theorem min_def : (fun i j : ℤ => min i j) = fun i j : ℤ => ofReal (min (i : ℝ) j) :=
  funext fun _ => funext fun _ => eq_of (by simp)
theorem pow_def : (fun (i : ℤ) (n : ℕ) => i ^ n) = fun (i : ℤ) (n : ℕ) => ofReal ((i : ℝ) ^ n) :=
  funext fun i => funext fun n => eq_of (Int.cast_pow i n)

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
hol_map_const "real_of_int" := fun i : ℤ => (i : ℝ) using Rep.dest_mk Itg.range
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
