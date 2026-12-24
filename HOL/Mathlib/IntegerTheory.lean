import HOL.Mathlib.IntOps

namespace HOL.Mathlib

-- A negative integer has an empty cast fibre, not a specified value of zero.
@[hol_native_final] theorem total_num_of_int (i : ℤ) :
    Const.num_of_int i = if 0 ≤ i then i.toNat else Classical.ofNonempty := by
  split
  · exact native_num_of_int i ‹_›
  · rename_i hi
    exact epsilon_empty (fun n : ℕ => (n : ℤ) = i)
      (fun ⟨n, hn⟩ => hi (hn ▸ Int.natCast_nonneg _))

-- The two branches supply opposite proofs of nonnegativity. Neither
-- conversion would be valid on the corresponding exponent in isolation.
@[hol_native] theorem zpow_cases (x : ℝ) (i : ℤ) (d : Decidable (0 ≤ i)) :
    @ite ℝ (0 ≤ i) d (x ^ Const.num_of_int i) (x ^ Const.num_of_int (-i))⁻¹ =
      @ite ℝ (0 ≤ i) (Int.decLe 0 i) (x ^ i.natAbs) (x ^ i.natAbs)⁻¹ := by
  have h (j : ℤ) (hj : 0 ≤ j) : Const.num_of_int j = j.natAbs := by
    rw [native_num_of_int j hj]
    exact Int.ofNat_inj.mp ((Int.toNat_of_nonneg hj).trans (Int.natAbs_of_nonneg hj).symm)
  by_cases hi : 0 ≤ i
  · simp only [ite_eq_left hi, h i hi]
  · simp only [ite_eq_right hi, h (-i) (neg_nonneg.mpr (le_of_not_ge hi)), Int.natAbs_neg]

-- Distinguish the natural-valued gcd test from the integer-valued gcd itself.
@[hol_native] theorem native_int_coprime (a b : ℤ) : Int.gcd a b = 1 ↔ IsCoprime a b :=
  Int.isCoprime_iff_gcd_eq_one.symm

@[hol_light_simp] theorem int_coprime (a b : ℤ) : IsCoprime a b ↔ Int.gcd a b = 1 :=
  Int.isCoprime_iff_gcd_eq_one

/-- The HOL choice of an integer representing a real is only specified on the range of the cast. -/
@[hol_guarded] theorem native_ofReal (x : ℝ) (hx : x ∈ (Int.castRingHom ℝ).range) :
    Export.Itg.ofReal x = ⌊x⌋ := by
  obtain ⟨i, rfl⟩ : ∃ i : ℤ, (i : ℝ) = x := RingHom.mem_range.mp hx
  rw [Export.Itg.of_to, Int.floor_intCast]

-- The interpretation selects an integer in the cast fibre. If that fibre
-- is empty, flooring would invent a value not specified by HOL.
open Classical in
@[hol_native_final] theorem total_ofReal (x : ℝ) :
    Export.Itg.ofReal x = if (⌊x⌋ : ℝ) = x then ⌊x⌋ else ofNonempty := by
  split
  · exact native_ofReal x ⟨_, ‹_›⟩
  · rename_i h
    refine epsilon_empty (fun n : ℤ => (n : ℝ) = x) ?_
    rintro ⟨n, rfl⟩
    exact h (by rw [Int.floor_intCast])

-- Either cast-back equality supplies its own integrality witness.
@[hol_native] theorem native_ofReal_eq (x : ℝ) :
    (Export.Itg.ofReal x : ℝ) = x ↔ (⌊x⌋ : ℝ) = x := by
  constructor
  · intro h
    rwa [← native_ofReal x ⟨_, h⟩]
  · intro h
    rwa [native_ofReal x ⟨_, h⟩]

@[hol_light_simp] theorem cast_floor_eq (x : ℝ) :
    (⌊x⌋ : ℝ) = x ↔ (Export.Itg.ofReal x : ℝ) = x :=
  (native_ofReal_eq x).symm

-- Recognize integral expressions recursively, without normalizing casts in the
-- public statement or making any assumption about a free real variable.
private class IntegerValued (x : ℝ) : Prop where
  cast_floor : (⌊x⌋ : ℝ) = x

private theorem of_cast {x : ℝ} (i : ℤ) (h : (i : ℝ) = x) : IntegerValued x :=
  ⟨by subst x; rw [Int.floor_intCast]⟩

private instance (i : ℤ) : IntegerValued i := of_cast i rfl
private instance (n : ℕ) : IntegerValued n := of_cast n (Int.cast_natCast n)
private instance : IntegerValued 0 := of_cast 0 Int.cast_zero
private instance : IntegerValued 1 := of_cast 1 Int.cast_one
private instance (n : ℕ) [n.AtLeastTwo] : IntegerValued (OfNat.ofNat n) :=
  of_cast (OfNat.ofNat n) (Int.cast_ofNat n)

section
open IntegerValued
variable (x y : ℝ) [IntegerValued x] [IntegerValued y]

private instance : IntegerValued (-x) := of_cast (-⌊x⌋) (by simp only [Int.cast_neg, cast_floor])
private instance : IntegerValued |x| := of_cast |⌊x⌋| (by simp only [Int.cast_abs, cast_floor])
private instance : IntegerValued (x + y) :=
  of_cast (⌊x⌋ + ⌊y⌋) (by simp only [Int.cast_add, cast_floor])
private instance : IntegerValued (x - y) :=
  of_cast (⌊x⌋ - ⌊y⌋) (by simp only [Int.cast_sub, cast_floor])
private instance : IntegerValued (x * y) :=
  of_cast (⌊x⌋ * ⌊y⌋) (by simp only [Int.cast_mul, cast_floor])
private instance : IntegerValued (max x y) :=
  of_cast (max ⌊x⌋ ⌊y⌋) (by simp only [Int.cast_max, cast_floor])
private instance : IntegerValued (min x y) :=
  of_cast (min ⌊x⌋ ⌊y⌋) (by simp only [Int.cast_min, cast_floor])
private instance (n : ℕ) : IntegerValued (x ^ n) :=
  of_cast (⌊x⌋ ^ n) (by simp only [Int.cast_pow, cast_floor])
end

private instance (x : ℝ) : IntegerValued x.sign := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [Real.sign_of_neg h]; infer_instance
  · rw [Real.sign_zero]; infer_instance
  · rw [Real.sign_of_pos h]; infer_instance

private instance (x : ℝ) : IntegerValued (Const.real_sgn x) := by
  rw [native_sign]; infer_instance

@[hol_native] private theorem ofReal_val (x : ℝ) [IntegerValued x] : Export.Itg.ofReal x = ⌊x⌋ :=
  (Export.Itg.eq_of IntegerValued.cast_floor).symm

@[hol_light_simp] private theorem floor_val (x : ℝ) [IntegerValued x] : ⌊x⌋ = Export.Itg.ofReal x :=
  (ofReal_val x).symm

namespace IntOrder

@[hol_native] theorem nat_image {R : Type} [Semiring R] (x : R) :
    (∃ n : ℕ, x = ↑n) ↔ x ∈ (Nat.castRingHom R).rangeS :=
  exists_congr fun _ => eq_comm

@[hol_native] theorem neg_nat_image (x : ℤ) :
    (∃ n : ℕ, x = -↑n) ↔ -x ∈ (Nat.castRingHom ℤ).rangeS := by
  rw [← nat_image]
  exact exists_congr fun _ => neg_eq_iff_eq_neg.symm

-- is_int uses one witness for both signs, whereas INT_IMAGE uses two
-- separate existentials. Retain that distinction during HOL replay.
@[hol_native] theorem signed_image (x : ℝ) :
    (∃ n : ℕ, x = ↑n ∨ x = -↑n) ↔
      x ∈ (Nat.castRingHom ℝ).rangeS ∨ -x ∈ (Nat.castRingHom ℝ).rangeS := by
  rw [exists_or, ← nat_image, ← nat_image]
  exact or_congr Iff.rfl (exists_congr fun _ => neg_eq_iff_eq_neg.symm)

-- HOL's integer abs is interpreted through natAbs. Keep natAbs itself
-- for natural-valued indices and exponents, but remove the cast back to ℤ.
attribute [hol_native] Int.natCast_natAbs

@[hol_native] theorem remainder (r n : ℤ) :
    (0 ≤ r ∧ r < |n|) ↔ r ∈ _root_.Set.Ico 0 |n| := Iff.rfl

@[hol_native] theorem remainder_and (r n : ℤ) (p : Prop) :
    (0 ≤ r ∧ r < |n| ∧ p) ↔ r ∈ _root_.Set.Ico 0 |n| ∧ p := and_assoc.symm

@[hol_native] theorem even (x : ℤ) : 2 ∣ x ↔ Even x := even_iff_two_dvd.symm
@[hol_native] theorem odd (x : ℤ) : ¬Even x ↔ Odd x := Int.not_even_iff_odd

-- In the implication, the lower bound is part of the domain of minimization.
@[hol_native] theorem least (P : ℤ → Prop) (x : ℤ) :
    (0 ≤ x ∧ P x ∧ ∀ y, 0 ≤ y ∧ P y → x ≤ y) ↔ IsLeast {y | 0 ≤ y ∧ P y} x := by
  rw [← and_assoc]
  exact ⟨fun ⟨hx, h⟩ => ⟨hx, fun _ hy => h _ hy⟩, fun ⟨hx, h⟩ => ⟨hx, fun _ hy => h hy⟩⟩

run_meta
  for thm in [``neg_nat_image, ``signed_image] do
    Lean.Meta.addSimpTheorem Export.holLightSimpExt thm false true .global (eval_prio high)
  for thm in [``nat_image, ``Int.natCast_natAbs, ``remainder, ``remainder_and,
      ``even, ``odd, ``least] do
    Lean.Meta.addSimpTheorem Export.holLightSimpExt thm false true .global (eval_prio default)

end IntOrder

end HOL.Mathlib
