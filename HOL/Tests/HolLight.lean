import HOL.Library.Export
import HOL.Frontend.Tactic
/-
Tests of the tactic `hol_light`.
-/
namespace HOL.Tests.HolLight

/-! ### Propositional logic and quantifiers -/

example (P Q : Prop) : (P ∧ Q) → (Q ∧ P) := by hol_light "MESON_TAC[]"
example (P Q : Prop) : (P ∧ Q) → (Q ∧ P) := by hol_light MESON_TAC[]
example {P Q R : Prop} : (P ↔ Q) → ((P → R) ↔ (¬R → ¬Q)) := by hol_light "CONV_TAC TAUT"
example : ∀ P Q : Prop, ((P → Q) → P) → P := by hol_light "MESON_TAC[]"
example (P Q : Prop) (h : P) : Q → P := by hol_light "ASM_REWRITE_TAC[]" using h
example (P : Prop) : P ∨ ¬P := by hol_light "REWRITE_TAC[EXCLUDED_MIDDLE]"

section
variable {α β : Type} [Nonempty α] [Nonempty β]

example (P Q : α → Prop) : (∃ x, P x ∨ Q x) ↔ (∃ x, P x) ∨ ∃ x, Q x := by hol_light "MESON_TAC[]"
example (P Q : α → Prop) (a : α) : (∀ x, P x → Q x) → P a → ∃ x, Q x := by hol_light "MESON_TAC[]"
example (P : α → α → Prop) : ¬ ∃ x, ∀ y, P y x ↔ ¬ P y y := by hol_light "METIS_TAC[]"
example (P : α → α → Prop) : ¬ ∃ x, ∀ y, P y x ↔ ¬ P y y := by hol_light "LEANCOP_TAC[]"
example (P : α → α → Prop) : ¬ ∃ x, ∀ y, P y x ↔ ¬ P y y := by hol_light "NANOCOP_TAC[]"
example (m : α → α → α) (i : α → α) (e : α) (h1 : ∀ x y z, m x (m y z) = m (m x y) z)
    (h2 : ∀ x, m e x = x) (h3 : ∀ x, m (i x) x = e) : ∀ x, m x (i x) = e := by
  hol_light "ASM_METIS_TAC[]" using h1, h2, h3
/-- the drinker -/
example (P : α → Prop) : ∃ x, P x → ∀ y, P y := by hol_light "MESON_TAC[]"
/-- the barber -/
example (S : α → α → Prop) : ¬ ∃ x, ∀ y, S x y ↔ ¬S y y := by hol_light "MESON_TAC[]"
/-- Łoś -/
example (P Q : α → α → Prop) : (∀ x y z, P x y ∧ P y z → P x z) ∧ (∀ x y z, Q x y ∧ Q y z → Q x z) ∧
    (∀ x y, P x y → P y x) ∧ (∀ x y, P x y ∨ Q x y) → (∀ x y, P x y) ∨ ∀ x y, Q x y := by
  hol_light "MESON_TAC[]"
/-- the axiom of choice -/
example (R : α → β → Prop) : (∀ x, ∃ y, R x y) ↔ ∃ f : α → β, ∀ x, R x (f x) := by
  hol_light "MESON_TAC[]"
example (f : α → α) (a b : α) (h₁ : f a = b) (h₂ : f b = a) : f (f (f (f a))) = a := by
  hol_light "ASM_MESON_TAC[]" using h₁, h₂
example (f : α → β) (g : β → α) : (∃ y, y = g (f y) ∧ ∀ x, x = g (f x) → x = y) ↔
    ∃ y, y = f (g y) ∧ ∀ x, x = f (g x) → x = y := by
  hol_light "MESON_TAC[]"
example (f g : α → β) (h : ∀ x, f x = g x) : f = g := by
  hol_light "ASM_REWRITE_TAC[FUN_EQ_THM]" using h
example (p : α × β) : (p.1, p.2) = p := by hol_light "REWRITE_TAC[PAIR]"
example (P : α × β → Prop) : (∀ p, P p) ↔ ∀ x y, P (x, y) := by hol_light "REWRITE_TAC[FORALL_PAIR_THM]"
end

/-- a group with left unit and left inverses has right inverses -/
example (G : Type) (e : G) (i : G → G) (m : G → G → G)
    (assoc : ∀ x y z, m x (m y z) = m (m x y) z) (unit : ∀ x, m e x = x)
    (inv : ∀ x, m (i x) x = e) : ∀ x, m (i x) (m x e) = e := by
  hol_light "ASM_MESON_TAC[]" using assoc, unit, inv

/-! ### Natural numbers -/

theorem add_comm' (m n : Nat) : m + n = n + m := by hol_light "MATCH_ACCEPT_TAC ADD_SYM"
/-- info: 'HOL.Tests.HolLight.add_comm'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms add_comm'

example : ∀ n, 2 * (n + 1) = 2 * n + 2 := by hol_light "REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES]"
example : ∀ n : Nat, n = 0 ∨ ∃ m, n = m + 1 := by
  hol_light "REWRITE_TAC[GSYM ADD1; num_CASES]"
example (m n : Nat) (h : n ≠ 0) : m % n < n := by
  hol_light "ASM_MESON_TAC[DIVISION]" using h
example (n : Nat) : 0 < Nat.succ n := by hol_light REWRITE_TAC[LT_0]
example (m n p : Nat) (h : m ≤ n) (h' : n ≤ p) : m ≤ p :=  by
  hol_light "ASM_MESON_TAC[LE_TRANS]" using h, h'
example (P : Nat → Prop) (h₀ : P 0) (h : ∀ n, P n → P (n + 1)) : ∀ n, P n := by
  hol_light "INDUCT_TAC THEN ASM_SIMP_TAC[ADD1]" using h₀, h

/-! ### Other terms are variables -/

example (l : List Nat) : l.length = 0 ∨ ¬ l.length = 0 := by hol_light "MESON_TAC[]"
example (f : List Nat → Nat) (h : ∀ l, f (l ++ l) = 0) : ∃ l, f l = 0 := by
  hol_light "ASM_MESON_TAC[]" using h
example (n k : Nat) (h : ∀ m, k ∣ m → m = 5) : k ∣ n → n = 5 := by
  hol_light "ASM_REWRITE_TAC[]" using h
example (P : Prop) [Decidable P] (a b : Nat) : P → (if P then a else b) = a := by
  hol_light "SIMP_TAC[]"
example (x : Int) (P : Int → Prop) : P x → ∃ y, P y := by hol_light "MESON_TAC[]"
example (a b c : Nat) (h : a = b) : let d := b; d = c → a = c := by
  hol_light "ASM_MESON_TAC[]" using h
-- names that are the same up to macro scopes, and bound variables with the name of a free one
example (x : Nat) (_h : ∀ x : Nat, x = x) (P : Nat → Nat → Prop) (h' : ∀ y, P x y) :
    ∃ y, ∀ x, P y x := by
  hol_light "ASM_MESON_TAC[]" using h'

hol_define SQUARE : `square n = n * n`
example (n : Nat) (h : n = 1) : HOL.Const.square n = 1 := by
  hol_light "ASM_REWRITE_TAC[SQUARE; MULT_CLAUSES]" using h
example (n : Nat) : min n (max n 3) = n := by
  hol_light "REWRITE_TAC[MIN; MAX] THEN REPEAT COND_CASES_TAC THEN ASM_MESON_TAC[LE_REFL]"
example (f : Nat → Nat) (h : ∀ x y, f x = f y → x = y) : Function.Injective f := by
  unfold Function.Injective; hol_light "ASM_REWRITE_TAC[]" using h

/-! ### Errors -/

@[instance_reducible] def oddAdd : HAdd Nat Nat Nat := ⟨fun a _ => a⟩
/-- error: hol_light: the theorem proved in HOL
  x + y = y + x
does not agree with the goal
  x + y = y + x
Does the goal use unusual instances? -/
#guard_msgs in
example (x y : Nat) : @HAdd.hAdd Nat Nat Nat oddAdd x y = y + x := by
  hol_light MATCH_ACCEPT_TAC ADD_SYM

/-- @ +2:2...25
error: hol_light: out of scope: HOL types are not empty, but no instance of
  Nonempty α
was found -/
#guard_msgs (positions := true) in
example (α : Type) (P : α → Prop) : (∀ x, P x) → ∃ x, P x := by
  hol_light "MESON_TAC[]"
/-- @ +2:2...25
error: hol_light: out of scope: only types in `Type` are supported, but α is in Type 1 -/
#guard_msgs (positions := true) in
example (α : Type 1) (x y : α) : x = y → y = x := by
  hol_light "MESON_TAC[]"
/-- @ +2:28...36
error: hol_light: CONJ_TAC
The HOL goal is
`P ==> Q`
The tactic failed at the goal
  0 [`P`]

`Q` -/
#guard_msgs (positions := true) in
example (P Q : Prop) : P → Q := by
  hol_light "STRIP_TAC THEN CONJ_TAC"
/-- @ +2:12...23
error: hol_light: unsolved HOL goals (1)
  0 [`P`]

`Q` -/
#guard_msgs (positions := true) in
example (P Q : Prop) : P → Q := by
  hol_light "STRIP_TAC"
/-- @ +2:28...29
error: expected term -/
#guard_msgs (positions := true) in
example (P Q : Prop) : P → Q := by
  hol_light "STRIP_TAC THEN )"
/-- @ +2:28...35
error: Unknown identifier `FOO_TAC` -/
#guard_msgs (positions := true) in
example (P Q : Prop) : P → Q := by
  hol_light "STRIP_TAC THEN FOO_TAC[]"
/-- @ +2:12...19
error: hol_light: GEN_TAC
The HOL goal is
`P ==> Q` -/
#guard_msgs (positions := true) in
example (P Q : Prop) : P → Q := by
  hol_light GEN_TAC
/-- @ +2:2...21
error: hol_light: the goal is not a proposition -/
#guard_msgs (positions := true) in
example : Nat := by
  hol_light "ALL_TAC"
/-- @ +2:2...27
error: hol_light: out of scope: HOL types are not empty, but no instance of
  Nonempty (Fin n)
was found -/
#guard_msgs (positions := true) in
example (n : Nat) (v : Fin n → Nat) : (∃ i, v i = 0) → True := by
  hol_light "REWRITE_TAC[]"
/-- @ +2:2...27
error: hol_light: out of scope: the type Fin n depends on a bound variable -/
#guard_msgs (positions := true) in
example (v : (n : Nat) → Fin n → Nat) : (∀ n i, v n i = 0) → True := by
  hol_light "REWRITE_TAC[]"

end HOL.Tests.HolLight
