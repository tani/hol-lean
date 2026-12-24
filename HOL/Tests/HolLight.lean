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

/-! ### Lists, options and sums, the counterparts of `ind_types.ml` and `lists.ml` -/

section
variable {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ]

example (l m n : List α) : l ++ (m ++ n) = (l ++ m) ++ n := by hol_light "REWRITE_TAC[APPEND_ASSOC]"
example (l m : List α) : (l ++ m).length = l.length + m.length := by hol_light "MATCH_ACCEPT_TAC LENGTH_APPEND"
example (l m : List α) : (l ++ m).reverse = m.reverse ++ l.reverse := by hol_light "REWRITE_TAC[REVERSE_APPEND]"
/-- by induction in HOL Light -/
example (f : α → β) (g : β → γ) : ∀ l : List α, (l.map f).map g = l.map fun x => g (f x) := by
  hol_light "LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP]"
example : ∀ l : List α, l = [] ∨ ∃ h t, l = h :: t := by hol_light "MATCH_ACCEPT_TAC list_CASES"
example (x : α) (l m : List α) : x ∈ l ++ m ↔ x ∈ l ∨ x ∈ m := by hol_light "MATCH_ACCEPT_TAC MEM_APPEND"
example (x y : α) (l : List α) : x ∈ [y] ++ l → x = y ∨ x ∈ l := by hol_light "REWRITE_TAC[MEM; APPEND]"
example (p : α → Bool) (l : List α) (x : α) : x ∈ l.filter p ↔ p x = true ∧ x ∈ l := by
  hol_light "REWRITE_TAC[MEM_FILTER]"
example (n : Nat) (l : List Nat) : n ∈ l.filter (3 < ·) → 2 < n := by
  hol_light "REWRITE_TAC[MEM_FILTER] THEN ARITH_TAC"
example (l : List Nat) (h : l.length = 0) : l = [] := by hol_light "ASM_MESON_TAC[LENGTH_EQ_NIL]" using h
example : [1, 2, 3].map (· * 2) = [2, 4, 6] := by hol_light "REWRITE_TAC[MAP; CONS_11] THEN ARITH_TAC"
example (P : α → Prop) (l m : List α) : (∀ x ∈ l ++ m, P x) ↔ (∀ x ∈ l, P x) ∧ ∀ x ∈ m, P x := by
  hol_light "REWRITE_TAC[MEM_APPEND] THEN MESON_TAC[]"
example (f : α → β → β) (l m : List α) (b : β) : (l ++ m).foldr f b = l.foldr f (m.foldr f b) := by
  hol_light "REWRITE_TAC[ITLIST_APPEND]"

example (x y : α) : some x = some y ↔ x = y := by hol_light "MATCH_ACCEPT_TAC (injectivity \"option\")"
example (x : α) : some x ≠ none := by hol_light "REWRITE_TAC[distinctness \"option\"]"
example (P : Option α → Prop) : (∀ o, P o) ↔ P none ∧ ∀ x, P (some x) := by hol_light "MESON_TAC[cases \"option\"]"
example (P : α ⊕ β → Prop) : (∀ s, P s) ↔ (∀ x, P (.inl x)) ∧ ∀ y, P (.inr y) := by
  hol_light "MESON_TAC[cases \"sum\"]"
example (x : α) (y : β) : Sum.inl x ≠ Sum.inr y := by hol_light "REWRITE_TAC[distinctness \"sum\"]"
end

example (x y : Unit) : x = y := by hol_light "ONCE_REWRITE_TAC[one] THEN REFL_TAC"
example (l : List (List Nat)) : (l.map List.length).length = l.length := by hol_light "REWRITE_TAC[LENGTH_MAP]"
-- functions without all of their arguments
example (l : List Int) : l.map id = l := by hol_light "REWRITE_TAC[MAP_I; I_THM]"
example (f g : Int → Int → Int) (h : f = g) : f = g := by hol_light "ASM_REWRITE_TAC[]" using h

/-! ### Integers, the counterpart of `int.ml` -/

example (x y : Int) : x + y = y + x := by hol_light "MATCH_ACCEPT_TAC INT_ADD_SYM"
example (x y : Int) : (x + y) * (x - y) = x ^ 2 - y ^ 2 := by hol_light "CONV_TAC INT_RING"
example (x y : Int) : x < y ↔ x + 1 ≤ y := by hol_light "INT_ARITH_TAC"
example (x y : Int) (h : 2 * x + y = 7) (h' : x - y = 2) : x = 3 := by hol_light "ASM_INT_ARITH_TAC" using h, h'
example (x : Int) : 2 * x = 6 → x = 3 := by hol_light "INT_ARITH_TAC"
example (x y : Int) : 0 ≤ x → 0 ≤ y → x ≤ x + y := by hol_light "INT_ARITH_TAC"
example (x : Int) : x ≤ -3 → x < 0 := by hol_light "INT_ARITH_TAC"
example (x y : Int) : max x y + min x y = x + y := by hol_light "INT_ARITH_TAC"
example (x y : Int) : ((x + y).natAbs : Int) ≤ x.natAbs + y.natAbs := by hol_light "INT_ARITH_TAC"
example (x y z : Int) : x < y ∧ y < z → x + 2 ≤ z := by hol_light "INT_ARITH_TAC"
example (x y : Int) : x.sign * y = 0 ∨ x ≠ 0 → x = 0 ∨ x < 0 ∨ 0 < x := by hol_light "INT_ARITH_TAC"
example (x y z : Int) : min x y ≤ z → x ≤ z ∨ y ≤ z := by hol_light "INT_ARITH_TAC"
example (P : Int → Prop) (x : Int) : P (x + 1 - 1) → P x := by
  hol_light "REWRITE_TAC[INT_ARITH `(x + &1) - &1:int = x`]"
example (m n : Nat) : (m : Int) - n = 0 → n = m := by
  hol_light "REWRITE_TAC[INT_SUB_0; INT_OF_NUM_EQ; EQ_SYM_EQ]"
example (x y : Int) : ∃ z : Int, x < z ∧ y < z := by
  hol_light "EXISTS_TAC `abs x + abs y + &1:int` THEN INT_ARITH_TAC"
example (x y : Int) : (if x ≤ y then y else x) = max x y := by hol_light "INT_ARITH_TAC"
example (a b c : Int) : a ∣ b → a ∣ c → a ∣ b * 5 + c := by hol_light "CONV_TAC INTEGER_RULE"
example (n x y : Int) (h : x % n = y % n) : (3 * x) % n = (3 * y) % n := by
  hol_light "ONCE_REWRITE_TAC[GSYM INT_MUL_REM] THEN ASM_REWRITE_TAC[]" using h
example (x : Int) : x * x + 1 ≠ 0 := by
  hol_light "MP_TAC(SPEC `x:int` INT_LE_SQUARE) THEN INT_ARITH_TAC"
example (a b : Int) : (Int.gcd a b : Int) ∣ a := by hol_light "REWRITE_TAC[int_gcd]"
example (a : Nat) (b : Nat) : Nat.gcd a b = 1 → a ∣ b * 6 → a ∣ 6 := by hol_light "REWRITE_TAC[GSYM coprime] THEN CONV_TAC NUMBER_RULE"

/-! `Int.gcd`, `Int.lcm` and `Int.natAbs` with values in `Nat` -/

example (a b c : Int) (h : Int.gcd a b = 1) (d : a ∣ b * c) : a ∣ c := by
  hol_light "REPEAT(POP_ASSUM MP_TAC) THEN INTEGER_TAC" using h, d
example (a b c : Int) (h : (Int.gcd a b : Int) = 1) (d : a ∣ b * c) : a ∣ c := by
  hol_light "REPEAT(POP_ASSUM MP_TAC) THEN INTEGER_TAC" using h, d
example (a b c : Int) : Int.gcd a (b * c) = 1 ↔ Int.gcd a b = 1 ∧ Int.gcd a c = 1 := by hol_light "INTEGER_TAC"
-- the exported form of `int_coprime`, and theorems about `coprime`
example : ∀ a b : Int, Int.gcd a b = 1 ↔ ∃ x y, a * x + b * y = 1 := HOL.Native.int_coprime
example (a b : Int) : Int.gcd a b = 1 ↔ ∃ x y, a * x + b * y = 1 := by hol_light "MATCH_ACCEPT_TAC int_coprime"
example (a b : Int) : Int.gcd a b = 1 ↔ ∃ x y, a * x + b * y = 1 := by hol_light "INTEGER_TAC"
example (a b : Int) : Int.gcd a b ≠ 1 → ¬ ∃ x y, a * x + b * y = 1 := by hol_light "REWRITE_TAC[GSYM int_coprime]"
example (a b : Int) : (Int.gcd a b : Int) = 1 → Int.gcd b a = 1 := by hol_light "INTEGER_TAC"
example (a b : Int) (n : Nat) (h : Int.gcd a b ∣ n) : Int.gcd a b ∣ n * 3 := by
  hol_light "POP_ASSUM MP_TAC THEN INTEGER_TAC" using h
example (x y : Int) : (x + y).natAbs ≤ x.natAbs + y.natAbs := by hol_light "INT_ARITH_TAC"
example (x : Int) (n : Nat) : x.natAbs < n + 1 ↔ -n ≤ x ∧ x ≤ n := by hol_light "INT_ARITH_TAC"
example (x : Int) : x.natAbs ≠ 0 ↔ x ≠ 0 := by hol_light "INT_ARITH_TAC"
example (x : Int) : (x * x).natAbs = x.natAbs ^ 2 := by hol_light "REWRITE_TAC[INT_ABS_MUL; INT_POW_2]"
example (P : Nat → Prop) (x : Int) (h : ∀ n, P n → n < 5) : P x.natAbs → x.natAbs < 5 := by
  hol_light "ASM_MESON_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS; INT_OF_NUM_LT]" using h
example : Int.natAbs (-3) + 1 = 4 := by hol_light "CONV_TAC INT_REDUCE_CONV"
example (s : Int → Prop) (h : ∀ x, s x → x.natAbs % 2 = 1) : s 3 → Int.natAbs 3 % 2 = 1 := by
  hol_light "ASM_MESON_TAC[]" using h
example (f : Nat → Nat) (x : Int) : f x.natAbs = f (-x).natAbs := by hol_light "REWRITE_TAC[INT_ABS_NEG]"
example (P : Nat → Prop) (x y : Int) (h : ∀ n, P n) : P (x.natAbs - 1) ∧ P (Int.lcm x y) := by
  hol_light "ASM_REWRITE_TAC[]" using h
-- as natural numbers they are variables, which is enough for proofs about `Nat`
example (x : Int) : x.natAbs - 1 ≤ x.natAbs := by hol_light "ARITH_TAC"
example (x : Int) : x.natAbs % 3 < 3 := by hol_light "ARITH_TAC"
example (x : Int) : x.natAbs + 1 = Nat.succ x.natAbs := by hol_light "ARITH_TAC"
example (x : Int) : x.natAbs * 2 / 2 = x.natAbs := by hol_light "ARITH_TAC"
example (x : Int) (h : 2 ≤ x.natAbs) : x.natAbs - 1 + 1 = x.natAbs := by hol_light "ASM_ARITH_TAC" using h
example (s : Nat × Nat) (x : Int) (h : s = (x.natAbs, 1)) : s.1 = x.natAbs := by hol_light "ASM_REWRITE_TAC[]" using h
example (x : Int) (f : Nat → Nat) (h : ∀ n, f n < n + 1) : f x.natAbs < x.natAbs + 1 := by
  hol_light "ASM_REWRITE_TAC[]" using h
example (x : Int) (f : Nat → Nat) (h : ∀ n, f n < n + 1) : f x.natAbs < x.natAbs + 1 := by
  hol_light "ASM_MESON_TAC[]" using h
example (x : Int) (l : List Nat) (h : l.length = x.natAbs) : (l ++ l).length = 2 * x.natAbs := by
  hol_light "ASM_REWRITE_TAC[LENGTH_APPEND; MULT_2]" using h
example (x : Int) (l : List Nat) (h : ∀ m : Nat, m ∈ l → m < x.natAbs) (h2 : 5 ∈ l): 5 < x.natAbs := by
  hol_light "ASM_MESON_TAC[]" using h, h2
example (x : Int) (P : Nat → Prop) (h : ∀ n : Nat, x.natAbs ≤ n → P n) : P x.natAbs := by
  hol_light "ASM_MESON_TAC[LE_REFL]" using h
example (x : Int) (n : Nat) (P : Nat → Prop) (h : n = x.natAbs) (h2 : P n) : P x.natAbs := by
  hol_light "ASM_MESON_TAC[]" using h, h2
example (x : Int) (m n : Nat) (h : m < x.natAbs) (h2 : x.natAbs < n) : m < n := by
  hol_light "ASM_MESON_TAC[LT_TRANS]" using h, h2
example (a b : Int) : Int.gcd a b = 0 ∨ 1 ≤ Int.gcd a b := by hol_light "ARITH_TAC"
example (x : Int) : ∃ n : Nat, n = x.natAbs := by hol_light "MESON_TAC[]"
example (x : Int) : ∃ n : Nat, x.natAbs = n ∧ n + 0 = n := by hol_light "REWRITE_TAC[ADD_CLAUSES] THEN MESON_TAC[]"
example (x : Int) : x.natAbs = 0 ∨ ∃ n, x.natAbs = n + 1 := by hol_light "MESON_TAC[num_CASES; ADD1]"
example (x : Int) : x.natAbs = 0 ∨ 0 < x.natAbs := by hol_light "MESON_TAC[LT_NZ]"
example (d : Nat) (a b : Int) (h : d = Int.gcd a b) (h' : d = 1) : Int.gcd a b = 1 := by
  hol_light "ASM_MESON_TAC[]" using h, h'
example (f : Int → Nat) (x : Int) : f x + x.natAbs = x.natAbs + f x := by hol_light "ARITH_TAC"
-- a long search with variables, which has no proof, does not keep the goal with integers from being tried
example (a b : Int) : Int.gcd a b * Int.lcm a b = (a * b).natAbs := by hol_light "MESON_TAC[INT_MUL_GCD_LCM]"
example (a b c : Int) (h : ∀ x y : Int, (Int.gcd x y : Int) = Int.gcd y x) : Int.gcd a (b * c) = Int.gcd (b * c) a := by
  hol_light "POP_ASSUM MP_TAC THEN LEANCOP_TAC[]" using h
/-- @ +3:13...19
error: hol_light: NO_TAC
The HOL goal is
`t a b divides n /\ t' a b = 1 ==> P (t' a b)`
The tactic also failed for the goal
`lcm (a,b) divides &n /\ coprime (a,b) ==> P (num_of_int (gcd (a,b)))` -/
#guard_msgs (positions := true) in
example (P : Nat → Prop) (a b : Int) (n : Nat) :
    Int.lcm a b ∣ n ∧ Int.gcd a b = 1 → P (Int.gcd a b) := by
  hol_light "NO_TAC"

/-! Congruences: `x % n = y % n` is also tried as `(x == y) (mod n)`. -/

example (a b c n : Int) : a % n = b % n → (a * c) % n = (b * c) % n := by hol_light "INTEGER_TAC"
example (a b n : Int) (h : a % n = b % n) : n ∣ a - b := by hol_light "POP_ASSUM MP_TAC THEN INTEGER_TAC" using h
example (a b n : Int) (h : a % n = b % n) : n ∣ a - b := by
  hol_light "POP_ASSUM MP_TAC THEN REWRITE_TAC[INT_REM_EQ] THEN INTEGER_TAC" using h
example (a b c n : Nat) : a % n = b % n → (a * c) % n = (b * c) % n := by hol_light "NUMBER_TAC"
example (a b c n : Nat) : Nat.gcd c n = 1 → (a * c) % n = (b * c) % n → a % n = b % n := by hol_light "NUMBER_TAC"
-- other tactics see `%`
example (m n : Nat) : m % 3 = n % 3 → m % 3 < 3 := by hol_light "ARITH_TAC"
example (x y n : Int) (h : x % n = y % n) : y % n = x % n := by hol_light "ASM_REWRITE_TAC[]" using h
/-- @ +2:13...23
error: hol_light: tryfind
The HOL goal is
`a MOD n = b MOD n ==> a MOD n = c MOD n`
The tactic also failed for the goal
`(a == b) (mod n) ==> (a == c) (mod n)` -/
#guard_msgs (positions := true) in
example (a b c n : Nat) : a % n = b % n → a % n = c % n := by
  hol_light "NUMBER_TAC"

/-! ### Names of variables -/

example {α : Type} [Nonempty α] (l : List α) : l ++ [] = l := by
  hol_light "SPEC_TAC(`l:(α)list`,`l:(α)list`) THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND]"
example (n₁ : Nat) : n₁ + 0 = n₁ := by
  hol_light "SPEC_TAC(`n₁:num`,`n:num`) THEN INDUCT_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES]"
example (β₁ β₂ : Nat) (h : β₁ = β₂) : β₂ = β₁ := by hol_light MP_TAC (ASSUME `β₁:num = β₂`) THEN MESON_TAC[] using h
-- names that HOL reads in another way are changed
example (T n! : Nat) (h : T = n!) : n! = T := by hol_light "MP_TAC(ASSUME `T':num = n_`) THEN MESON_TAC[]" using h
/-- @ +2:13...19
error: hol_light: NO_TAC
The HOL goal is
`((n_ + T') + a_b) + _1 = 0 ==> when' /\ (exists I'. I' = β₁)` -/
#guard_msgs (positions := true) in
example (n! T «a b» «1» β₁ : Nat) (when : Prop) : n! + T + «a b» + «1» = 0 → when ∧ ∃ I : Nat, I = β₁ := by
  hol_light "NO_TAC"

-- names with primes can be those of constants too
hol_define PRIMED : `y' = 2`
hol_define T_ : `t = 3`
/-- @ +2:13...19
error: hol_light: NO_TAC
The HOL goal is
`exists y'' y'''. y''' = y''' + t' l` -/
#guard_msgs (positions := true) in
example (y : Nat) (l : Array Nat) : ∃ y : Nat, ∃ y : Nat, y = y + l.size := by
  hol_light "NO_TAC"

/-! ### `ARITH_TAC` -/

example (m n : Nat) : m < n ↔ m + 1 ≤ n := by hol_light "ARITH_TAC"
example (m n : Nat) (h : 2 * m = 2 * n) : m = n := by hol_light "ASM_ARITH_TAC" using h
example (n : Nat) : n % 3 < 3 := by hol_light "ARITH_TAC"
example (n : Nat) : n / 2 ≤ n := by hol_light "ARITH_TAC"
example (m n : Nat) : m - n + n = max m n := by hol_light "ARITH_TAC"
example (m n p : Nat) : m ≤ n ∧ n < p → m < p := by hol_light "ARITH_TAC"
example (n : Nat) : n ≠ 0 → n - 1 < n := by hol_light "ARITH_TAC"
example : ∀ n : Nat, 5 < n → 4 < n := by hol_light "ARITH_TAC"
example (a b : Nat) : 2 * a + 1 = 2 * b → a < b := by hol_light "ARITH_TAC"
example (m n : Nat) : m * n + m = m * (n + 1) := by hol_light "ARITH_TAC"
example (a b c : Nat) : a + b + c = c + b + a := by hol_light "ARITH_TAC"
example (m n : Nat) (h : m ≤ n) : ∃ d, n = m + d := by
  hol_light "EXISTS_TAC `n - m` THEN ASM_ARITH_TAC" using h
example (P : Nat → Prop) (n : Nat) : P (n + 1 + 1) → P (n + 2) := by
  hol_light "REWRITE_TAC[ARITH_RULE `(n + 1) + 1 = n + 2`]"
example (m n : Nat) (_ : List Nat) : min m n + max m n = m + n := by hol_light "ARITH_TAC"

/-! ### Sets, the counterpart of `sets.ml`, and sums -/

section
variable {α β : Type} [Nonempty α] [Nonempty β]

example (s t u : α → Prop) : Set.inter s (Set.union t u) = Set.union (Set.inter s t) (Set.inter s u) := by hol_light "SET_TAC[]"
example (s t : α → Prop) (h : Set.Subset s t) : Set.union s t = t := by hol_light "ASM SET_TAC[]" using h
example (s t : α → Prop) : Set.Finite s ∧ Set.Finite t → Set.Finite (Set.union s t) := by hol_light "SIMP_TAC[FINITE_UNION]"
example (x y : α) (s : α → Prop) : s x → Set.insert y s x := by hol_light "SET_TAC[]"
example (x : α) : Set.insert x Set.empty x := by hol_light "REWRITE_TAC[IN_SING]"
example (k m n : Nat) : Set.segment m n k ↔ m ≤ k ∧ k ≤ n := by hol_light "REWRITE_TAC[IN_NUMSEG]"
example (s : Nat → Prop) (h : Set.Finite s) : HOL.Const.CARD (Set.delete s 3) ≤ HOL.Const.CARD s := by
  hol_light "ASM_MESON_TAC[CARD_SUBSET; DELETE_SUBSET]" using h
example (f : α → β) (s : α → Prop) (h : Set.Finite s) : Set.Finite (Set.image f s) := by
  hol_light "ASM_SIMP_TAC[FINITE_IMAGE]" using h
example (n : Nat) : Set.nsum (Set.segment 1 n) (fun i => i) = n * (n + 1) / 2 := by
  hol_light "REWRITE_TAC[NSUM_CLAUSES_NUMSEG] THEN SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[NSUM_CLAUSES_NUMSEG] THEN ARITH_TAC"
end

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
