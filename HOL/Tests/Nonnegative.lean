import HOL

namespace NonnegativeIntegration
open HOL.Native
open scoped NNReal

example (m n : ℕ) : (m : ℝ≥0) + n = ↑(m + n) := HREAL_OF_NUM_ADD m n
example (x y : ℝ≥0) : x ≤ y ↔ ∃ d, y = x + d := HREAL_LE_EXISTS_DEF x y
example (x : ℝ≥0) : Function.Injective (fun y => x + y) := HREAL_ADD_LCANCEL x
example (x y z : ℝ≥0) : x ≤ y → x * z ≤ y * z := HREAL_LE_MUL_RCANCEL_IMP x y z
example (x : ℝ≥0) : x ≠ 0 → x⁻¹ * x = 1 := HREAL_MUL_LINV x
example : (0 : ℝ≥0)⁻¹ = 0 := HREAL_INV_0
example (P : ℝ≥0 → Prop) (h : ∃ x, P x) (hb : ∃ M, ∀ x, P x → x ≤ M) :
    ∃ M, (∀ x, P x → x ≤ M) ∧ ∀ M', (∀ x, P x → x ≤ M') → M ≤ M' :=
  HREAL_COMPLETE P ⟨h, hb⟩
example : ∃ r : ℝ≥0 → ℝ, (∀ x, 0 ≤ x ↔ ∃ y, x = r y) ∧
    ∀ y z, y ≤ z ↔ r y ≤ r z := REAL_HREAL_LEMMA1

example (x y z : ℝ≥0) : (∀ n : ℕ, n * x ≤ n * y + z) → x ≤ y := NADD_ARCH_LEMMA x y z
example (x y : ℝ≥0) : x ≤ y → ∃ d, y = x + d := NADD_LE_EXISTS x y
example (x : ℝ) : x ≠ 0 → x⁻¹ * x = 1 := TREAL_MUL_LINV x
example (a b c d : ℝ≥0) : (a : ℝ) - b ≤ (c : ℝ) - d ↔ a + d ≤ c + b := treal_le a d c b
example (a b c d : ℝ≥0) : (a : ℝ) - b = (c : ℝ) - d ↔ a + d = c + b := treal_eq a d c b

-- Strong equality compares both coordinates, not just the difference.
example (p q : ℝ≥0 × ℝ≥0) : p + q = q + p := TREAL_ADD_SYM_EQ p q

open HOL.Mathlib.RealClasses
private noncomputable def difference (z : ℝ≥0 × ℝ≥0) : ℝ := z.1 - (z.2 : ℝ)
private noncomputable def classes (x : ℝ) := difference ⁻¹' {x}
example : Function.LeftInverse (Function.invFun classes) classes := real_tybij_1
example (s : Set (ℝ≥0 × ℝ≥0)) :
    s ∈ Set.range classes ↔ Function.IsFixedPt (classes ∘ Function.invFun classes) s := real_tybij_2 s
example : Function.LeftInverse (Function.invFun classes) classes := by
  unfold classes difference
  hol_light "MATCH_ACCEPT_TAC real_tybij_1"
example : ∀ s, s ∈ Set.range classes ↔ Function.IsFixedPt (classes ∘ Function.invFun classes) s := by
  unfold classes difference
  hol_light "MATCH_ACCEPT_TAC real_tybij_2"
example (x y : ℝ) : x + y = Function.invFun classes (difference ⁻¹' Set.image2 (· + ·) {x} {y}) :=
  real_add x y
example (x : ℝ) : x⁻¹ = Function.invFun classes (difference ⁻¹' (Inv.inv '' {x})) := real_inv x
example (x y : ℝ) : x ≤ y ↔ ∃ a ∈ classes x, ∃ b ∈ classes y, a.1 + b.2 ≤ b.1 + a.2 :=
  real_le x y
example : fiber (ofClass ∅) ≠ ∅ := (fiber_nonempty _).ne_empty
example : classes (Function.invFun classes ∅) ≠ ∅ := by
  intro he
  have h : ∅ ∈ Set.range classes := (real_tybij_2 ∅).mpr he
  rw [show classes = fiber from fiber_preimage.symm] at h
  obtain ⟨x, hx⟩ := h
  exact (fiber_nonempty x).ne_empty hx

example (x y : ℝ≥0) : x + y = y + x := by hol_light "MATCH_ACCEPT_TAC HREAL_ADD_SYM"
example : ∀ x : ℝ≥0, ∃ n : ℕ, x ≤ n := by hol_light "MATCH_ACCEPT_TAC HREAL_ARCH"
example : ∀ x : ℝ≥0, x ≠ 0 → x⁻¹ * x = 1 := by hol_light "MATCH_ACCEPT_TAC HREAL_MUL_LINV"

end NonnegativeIntegration
