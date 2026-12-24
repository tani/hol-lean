import HOL

namespace IntegerTheoryIntegration
open HOL.Native

example (a b : ℕ) : a.Coprime b ↔ IsCoprime (a : ℤ) (b : ℤ) := num_coprime a b
example (a b c : ℤ) : IsCoprime a (b * c) ↔ IsCoprime a b ∧ IsCoprime a c := by
  hol_light "INTEGER_TAC"

example (x : ℝ) : x ∈ (Int.castRingHom ℝ).range ↔ (⌊x⌋ : ℝ) = x := int_rep x
example (x : ℝ) : x ∈ (Int.castRingHom ℝ).range ↔ (⌊x⌋ : ℝ) = x := by
  hol_light "MATCH_ACCEPT_TAC int_rep"
example (x : ℝ) : (∃ i : ℤ, (i : ℝ) = x) ↔ (⌊x⌋ : ℝ) = x := by
  hol_light "MATCH_ACCEPT_TAC int_rep"
example (i j : ℤ) : i + j = ⌊(i : ℝ) + j⌋ := int_add i j
example (i : ℤ) (n : ℕ) : i ^ n = ⌊(i : ℝ) ^ n⌋ := int_pow i n
example (i : ℤ) : i.sign = ⌊(i : ℝ).sign⌋ := int_sgn i
example (i : ℤ) : i.sign = ⌊(i : ℝ).sign⌋ := by hol_light "MATCH_ACCEPT_TAC int_sgn"

hol_prove INTEGER_NESTED_ADD : `!x y z:int.
    (x + y) + z = int_of_real ((real_of_int x + real_of_int y) + real_of_int z)` by
  REWRITE_TAC[GSYM int_add_th; int_abstr]
hol_export INTEGER_NESTED_ADD as nestedAdd
example (i j k : ℤ) : i + j + k = ⌊(i : ℝ) + j + k⌋ := nestedAdd i j k

hol_prove INTEGER_NEG_CAST : `!x:real. integer x ==> real_of_int (--(int_of_real x)) = --x` by
  MESON_TAC[int_rep; int_neg_th]
hol_export INTEGER_NEG_CAST as negCast
example (x : ℝ) : x ∈ (Int.castRingHom ℝ).range → ((-⌊x⌋ : ℤ) : ℝ) = -x := negCast x
example (x y : ℝ) (hx : x ∈ (Int.castRingHom ℝ).range) (hy : y ∈ (Int.castRingHom ℝ).range) :
    (⌊x - y⌋ : ℝ) = x - y := (int_rep _).mp (Subring.sub_mem _ hx hy)

-- The inner choice must not become floor on an arbitrary real.
hol_prove INT_RETRACT : `!x:real. int_of_real (real_of_int (int_of_real x)) = int_of_real x` by
  REWRITE_TAC[int_abstr]
hol_export INT_RETRACT as retract
open Classical in
example (x : ℝ) :
    let i : ℤ := if (⌊x⌋ : ℝ) = x then ⌊x⌋ else ofNonempty
    ⌊(i : ℝ)⌋ = i := retract x
example (x : ℝ) (hx : ∀ i : ℤ, (i : ℝ) ≠ x) :
    HOL.Export.Itg.ofReal x = Classical.ofNonempty := by
  rw [HOL.Mathlib.total_ofReal, ite_eq_right (hx _)]

example (a b : ℤ) : ∃ d : ℤ, 0 ≤ d ∧ Ideal.span {a, b} = Ideal.span {d} :=
  INT_GCD_EXISTS_POS a b
example (a b : ℤ) : Ideal.span {a, b} = Ideal.span {(a.gcd b : ℤ)} := by
  hol_light "MESON_TAC[int_gcd]"
example (a b : ℤ) : IsCoprime a b ↔ Ideal.span {a, b} = ⊤ := by
  hol_light "MATCH_ACCEPT_TAC int_coprime"
example (a b : ℤ) : (a.gcd b : ℤ) ∈ Ideal.span {a, b} := by
  hol_light "MESON_TAC[int_gcd]"
example : Ideal.span ({0, 0} : Set ℤ) = ⊥ := by
  rw [(int_gcd 0 0).2]
  simp

example (a b : ℤ) : Ideal.span {a} ⊓ Ideal.span {b} = Ideal.span {(a.lcm b : ℤ)} := INT_LCM a b
example (a b : ℤ) : Ideal.span {a} ⊓ Ideal.span {b} = Ideal.span {(a.lcm b : ℤ)} := by
  hol_light "MATCH_ACCEPT_TAC INT_LCM"
example (a : ℤ) : Ideal.span {a} ⊓ Ideal.span {(0 : ℤ)} = ⊥ := by
  rw [INT_LCM]
  simp

example (x : ℝ) : x ∈ (Int.castRingHom ℝ).range ↔
    x ∈ (Nat.castRingHom ℝ).rangeS ∨ -x ∈ (Nat.castRingHom ℝ).rangeS := by
  hol_light "MATCH_ACCEPT_TAC is_int"
example (x : ℤ) : x ∈ (Nat.castRingHom ℤ).rangeS ∨ -x ∈ (Nat.castRingHom ℤ).rangeS := by
  hol_light "MATCH_ACCEPT_TAC INT_IMAGE"
example (x : ℤ) : x ∈ (Nat.castRingHom ℤ).rangeS ↔ 0 ≤ x := INT_OF_NUM_EXISTS x
example (x : ℤ) : x ∈ (Nat.castRingHom ℤ).rangeS ↔ 0 ≤ x := by
  hol_light "MATCH_ACCEPT_TAC INT_OF_NUM_EXISTS"
example (P : ℤ → Prop) :
    (∃ x, 0 ≤ x ∧ P x) ↔ ∃ x, IsLeast {i | 0 ≤ i ∧ P i} x := INT_WOP P
example (P : ℤ → Prop) :
    (∃ x, 0 ≤ x ∧ P x) ↔ ∃ x, IsLeast {i | 0 ≤ i ∧ P i} x := by
  hol_light "MATCH_ACCEPT_TAC INT_WOP"
example (x : ℤ) : x % 2 = if Even x then 0 else 1 := INT_REM_2_EXPAND x
example (x : ℤ) : x % 2 = 1 ↔ Odd x := INT_REM_2_DIVIDES.2 x
example (x y : ℤ) : Even (x + y) ↔ (Even x ↔ Even y) := by
  hol_light "MATCH_ACCEPT_TAC INT_2_DIVIDES_ADD"
example (x y : ℤ) : |x + y| ≤ |x| + |y| := INT_ABS_TRIANGLE x y
example (x y : ℤ) : |x + y| ≤ |x| + |y| := by hol_light "MATCH_ACCEPT_TAC INT_ABS_TRIANGLE"
example (x k : ℤ) : x ∈ Set.Icc (-k) k ↔ |x| ≤ k := INT_BOUNDS_LE x k
example (x k : ℤ) : x ∈ Set.Ioo (-k) k ↔ |x| < k := by
  hol_light "MATCH_ACCEPT_TAC INT_BOUNDS_LT"

example (m : ℤ) : m % (-3) ∈ Set.Ico 0 |(-3 : ℤ)| := (INT_DIVISION m (-3) (by decide)).2
example (m n : ℤ) : n ≠ 0 → ∃ x ∈ Set.Ico 0 |n|, x ≡ m [ZMOD n] :=
  INT_CONG_SOLVE_BOUNDS m n
example (m n : ℤ) : n ≠ 0 → ∃ x ∈ Set.Ico 0 |n|, x ≡ m [ZMOD n] := by
  hol_light "MATCH_ACCEPT_TAC INT_CONG_SOLVE_BOUNDS"
example (m : ℤ) : m / 0 = 0 ∧ m % 0 = m := by
  have h := INT_DIVISION_0 m 0
  rw [ite_eq_left rfl] at h
  exact h

end IntegerTheoryIntegration
