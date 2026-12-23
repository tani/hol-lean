import HOL.Core

/- The paired examples exercise the shared export path of hol_light.
   Each pair must prove the same proposition, including all implicit arguments. -/

set_option maxHeartbeats 1200000

namespace PairedExportTests
section
variable {α β : Type} [Nonempty α] [Nonempty β]
set_option linter.unusedSectionVars false

theorem conj_H (P Q : Prop) : (P ∧ Q) → Q ∧ P := by hol_light "MESON_TAC[]"
theorem conj_L (P Q : Prop) : (P ∧ Q) → Q ∧ P := by grind

theorem peirce_H : ∀ P Q : Prop, ((P → Q) → P) → P := by hol_light "MESON_TAC[]"
theorem peirce_L : ∀ P Q : Prop, ((P → Q) → P) → P := by grind

theorem excl_H (P : Prop) : P ∨ ¬P := by hol_light "MESON_TAC[]"
theorem excl_L (P : Prop) : P ∨ ¬P := by grind

theorem contra_H (P Q R : Prop) : (P ↔ Q) → ((P → R) ↔ (¬R → ¬Q)) := by hol_light "CONV_TAC TAUT"
theorem contra_L (P Q R : Prop) : (P ↔ Q) → ((P → R) ↔ (¬R → ¬Q)) := by grind

theorem existsOr_H (P Q : α → Prop) : (∃ x, P x ∨ Q x) ↔ (∃ x, P x) ∨ ∃ x, Q x := by hol_light "MESON_TAC[]"
theorem existsOr_L (P Q : α → Prop) : (∃ x, P x ∨ Q x) ↔ (∃ x, P x) ∨ ∃ x, Q x := by grind

theorem witness_H (P Q : α → Prop) (a : α) : (∀ x, P x → Q x) → P a → ∃ x, Q x := by hol_light "MESON_TAC[]"
theorem witness_L (P Q : α → Prop) (a : α) : (∀ x, P x → Q x) → P a → ∃ x, Q x := by grind

theorem barber_H (S : α → α → Prop) : ¬ ∃ x, ∀ y, S x y ↔ ¬S y y := by hol_light "MESON_TAC[]"
theorem barber_L (S : α → α → Prop) : ¬ ∃ x, ∀ y, S x y ↔ ¬S y y := by rintro ⟨x,h⟩; exact iff_not_self (h x)

theorem drinker_H (P : α → Prop) : ∃ x, P x → ∀ y, P y := by hol_light "MESON_TAC[]"
theorem drinker_L (P : α → Prop) : ∃ x, P x → ∀ y, P y := by by_cases h : ∀ y, P y; exact ⟨Classical.ofNonempty, fun _ => h⟩; obtain ⟨x,hx⟩ := Classical.not_forall.mp h; exact ⟨x, fun p => (hx p).elim⟩

theorem choice_H (R : α → β → Prop) : (∀ x, ∃ y, R x y) ↔ ∃ f : α → β, ∀ x, R x (f x) := by hol_light "MESON_TAC[]"
theorem choice_L (R : α → β → Prop) : (∀ x, ∃ y, R x y) ↔ ∃ f : α → β, ∀ x, R x (f x) := Classical.skolem

theorem ext_H (f g : α → β) : (∀ x, f x = g x) → f = g := by hol_light "REWRITE_TAC[FUN_EQ_THM]"
theorem ext_L (f g : α → β) : (∀ x, f x = g x) → f = g := funext

theorem add_H (m n : Nat) : m + n = n + m := by hol_light "MATCH_ACCEPT_TAC ADD_SYM"
theorem add_L (m n : Nat) : m + n = n + m := by omega

theorem mul_H (m n : Nat) : m * n = n * m := by hol_light "MATCH_ACCEPT_TAC MULT_SYM"
theorem mul_L (m n : Nat) : m * n = n * m := by grind

theorem distrib_H (a b c : Nat) : a * (b + c) = a * b + a * c := by hol_light "REWRITE_TAC[LEFT_ADD_DISTRIB]"
theorem distrib_L (a b c : Nat) : a * (b + c) = a * b + a * c := by grind

theorem powadd_H (a m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by hol_light "REWRITE_TAC[EXP_ADD]"
theorem powadd_L (a m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := Nat.pow_add a m n

theorem powmul_H (a m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by hol_light "REWRITE_TAC[EXP_MULT]"
theorem powmul_L (a m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := Nat.pow_mul a m n

theorem reduction_H (d m : Nat) : (∀ a b c : Nat, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 → a ^ d + b ^ d ≠ c ^ d) → ∀ x y z : Nat, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 → x ^ (m*d) + y ^ (m*d) ≠ z ^ (m*d) := by hol_light "DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[EXP_MULT] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[EXP_EQ_0]"
theorem reduction_L (d m : Nat) : (∀ a b c : Nat, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 → a ^ d + b ^ d ≠ c ^ d) → ∀ x y z : Nat, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 → x ^ (m*d) + y ^ (m*d) ≠ z ^ (m*d) := by intro h x y z hx; simp only [Nat.pow_mul]; apply h; simp_all

end
open Lean in
run_meta do
  let env ← getEnv
  let mut names := []
  for stem in ["conj", "peirce", "excl", "contra", "existsOr", "witness", "barber",
               "drinker", "choice", "ext", "add", "mul", "distrib", "powadd", "powmul",
               "reduction"] do
    let n := `PairedExportTests ++ .mkSimple (stem ++ "_H")
    let m := `PairedExportTests ++ .mkSimple (stem ++ "_L")
    let ty := (← getConstInfo m).type
    unless HOL.Export.Statement.hasTheorem env n ty && HOL.Export.Statement.hasTheorem env m ty do
      throwError "statements disagree for {stem}"
    names := n :: m :: names
  HOL.Export.checkAxioms names

end PairedExportTests
