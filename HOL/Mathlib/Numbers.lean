import HOL.Export.Num
import HOL.Mathlib.NumberTheory

namespace HOL.Mathlib

@[hol_native] theorem native_factorial : Export.Num.FACT = Nat.factorial := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [Export.Num.FACT, Nat.factorial_succ, ih]

@[hol_light_simp] theorem factorial : Nat.factorial = Export.Num.FACT := native_factorial.symm

-- Map the predicates themselves, not occurrences of `% 2 = 0` and `% 2 = 1`:
-- EVEN_MOD and ODD_MOD need to retain the distinction between the two sides.
private theorem even_eq : (Even : ℕ → Prop) = fun n => n % 2 = 0 :=
  funext fun _ => propext Nat.even_iff
private theorem odd_eq : (Odd : ℕ → Prop) = fun n => n % 2 = 1 :=
  funext fun _ => propext Nat.odd_iff

hol_map_const "EVEN" := (Even : ℕ → Prop) using even_eq.trans Export.Num.even_def
hol_map_const "ODD" := (Odd : ℕ → Prop) using odd_eq.trans Export.Num.odd_def

theorem prime_def : Nat.Prime = fun p => p ≠ 1 ∧ ∀ d, d ∣ p → d = 1 ∨ d = p := by
  funext p
  apply propext
  rw [Nat.prime_def]
  constructor
  · exact fun ⟨h, hd⟩ => ⟨by omega, hd⟩
  · rintro ⟨h, hd⟩
    have hp : p ≠ 0 := by
      rintro rfl
      have := hd 2 (dvd_zero _)
      omega
    exact ⟨by omega, hd⟩

-- `hol_light` can translate these equalities as `(x == y) (mod n)` for
-- number-theory tactics or as ordinary remainder equalities for arithmetic.
@[hol_light_simp] theorem nat_modEq (n x y : ℕ) : (x ≡ y [MOD n]) = (x % n = y % n) := rfl
@[hol_light_simp] theorem int_modEq (n x y : ℤ) : (x ≡ y [ZMOD n]) = (x % n = y % n) := rfl

end HOL.Mathlib
