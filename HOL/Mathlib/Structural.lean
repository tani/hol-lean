import HOL.Mathlib.WellFounded
import HOL.Frontend.Commands

namespace HOL.Mathlib
variable {α β γ δ : Type}

-- Closed numerals have already been decoded by Export.clean. These are the
-- constructors on a variable argument, e.g. the lemmas in calc_num.ml.
@[hol_native] theorem native_numeral (n : ℕ) : Export.NUMERAL n = n := rfl
@[hol_native] theorem native_bit0 : Export.BIT0 = Nat.bit false := Nat.bit_false.symm
@[hol_native] theorem native_bit1 : Export.BIT1 = Nat.bit true := Nat.bit_true.symm
@[hol_light_simp] theorem bit0 : Nat.bit false = Export.BIT0 := native_bit0.symm
@[hol_light_simp] theorem bit1 : Nat.bit true = Export.BIT1 := native_bit1.symm

-- NUMSUM tags a natural by its low bit. NUMPAIR instead uses the unique
-- power-of-two / odd factorization, not Mathlib's diagonal pairing function.
open Classical in
@[hol_native] theorem native_numsum (p : Prop) (n : ℕ) :
    Const.NUMSUM p n = Nat.bit (decide p) n := by
  change (if p then 2 * n + 1 else 2 * n) = _
  by_cases h : p <;> simp [h, Nat.bit]

@[hol_native] theorem native_numpair (x y : ℕ) :
    Const.NUMPAIR x y = 2 ^ x * Nat.bit true y := rfl

hol_export NUMSUM_DEST as numsum_spec
private theorem numsum_decomp (n : ℕ) [Decidable (n.bodd = true)] :
    Nat.bit (decide (n.bodd = true)) n.div2 = n := by
  simp

@[hol_native] theorem native_numleft (n : ℕ) : Const.NUMLEFT n = (n.bodd = true) := by
  have h := (numsum_spec (n.bodd = true) n.div2).1
  rw [numsum_decomp] at h
  exact propext h
@[hol_native] theorem native_numright (n : ℕ) : Const.NUMRIGHT n = n.div2 := by
  have h := (numsum_spec (n.bodd = true) n.div2).2
  rwa [numsum_decomp] at h

@[hol_native] theorem native_unique (p : α → Prop) :
    (∃ x, p x ∧ ∀ y, p y → y = x) = (∃! x, p x) := rfl
@[hol_light_simp] theorem unique (p : α → Prop) : ExistsUnique p = Export.ExUnique p := rfl

@[hol_native] theorem native_injective (f : α → β) :
    (∀ x y, f x = f y → x = y) = Function.Injective f := rfl
@[hol_native] theorem native_surjective (f : α → β) :
    (∀ y, ∃ x, f x = y) = Function.Surjective f := rfl
@[hol_native] theorem native_bijective (f : α → β) :
    (Function.Injective f ∧ Function.Surjective f) = Function.Bijective f := rfl
-- Higher-order matching also factors a single application as g (id x).
-- Recognize two actual applications so that identities such as 0 + x = x
-- stay rewrite rules, rather than becoming LeftInverse (0 + ·) id.
open Lean Meta in
simproc_decl inverseLaw (∀ _, _) := fun e => do
  let some (_, lhs, rhs) := e.bindingBody!.eq? | return .continue
  unless rhs == mkBVar 0 && lhs.isApp && lhs.appArg!.isApp &&
      lhs.appArg!.appArg! == rhs do return .continue
  let g := lhs.appFn!
  let f := lhs.appArg!.appFn!
  -- A concrete identity such as subgcd (0, n) = n should remain a
  -- rewrite lemma, not expose Prod.mk 0 as a purported inverse.
  unless g.isFVar && f.isFVar do return .continue
  let result ← mkAppM ``Function.LeftInverse #[g, f]
  unless ← withTransparency .default (isDefEq e result) do return .continue
  return .visit { expr := result, proof? := some (← mkEqRefl result) }
attribute [hol_native_proc] inverseLaw

-- Use explicit quantifiers in the tactic direction: these hypotheses also
-- occur verbatim in the HOL library, without the ONE_ONE / ONTO abbreviations.
@[hol_light_simp] theorem injective (f : α → β) :
    Function.Injective f = (∀ x y, f x = f y → x = y) := rfl
@[hol_light_simp] theorem surjective (f : α → β) :
    Function.Surjective f = (∀ y, ∃ x, f x = y) := rfl
@[hol_light_simp] theorem bijective (f : α → β) :
    Function.Bijective f = (Function.Injective f ∧ Function.Surjective f) := rfl
@[hol_light_simp] theorem leftInverse (g : β → α) (f : α → β) :
    Function.LeftInverse g f = (∀ x, g (f x) = x) := rfl
@[hol_light_simp] theorem rightInverse (g : β → α) (f : α → β) :
    Function.RightInverse g f = Function.LeftInverse f g := rfl

@[hol_native] theorem native_strictMono (f : ℕ → ℕ) :
    (∀ m n, m < n → f m < f n) = StrictMono f := rfl
@[hol_light_simp] theorem strictMono (f : ℕ → ℕ) :
    StrictMono f = (∀ m n, m < n → f m < f n) := rfl

variable [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ]

@[hol_native] theorem native_passoc (f : (α × β) × γ → δ) :
    Const.PASSOC f = f ∘ (Equiv.prodAssoc α β γ).symm := rfl
@[hol_native] theorem native_let (f : α → β) (x : α) : Const.LET f x = f x := rfl
@[hol_native] theorem native_let_end (x : α) : Const.LET_END x = x := rfl

hol_export FCONS as fcons_spec
@[hol_native] theorem native_fcons (x : α) (f : ℕ → α) :
    Const.FCONS x f = fun n => Nat.casesOn (motive := fun _ => α) n x f := by
  funext n
  cases n with
  | zero => exact fcons_spec.1 x f
  | succ n => exact fcons_spec.2 x f n

section
open Classical

-- A relational pattern returns a value only on a unique match. Neither no
-- match nor an ambiguous match justifies selecting one of the candidates.
@[hol_native] theorem native_match (x : α) (r : α → β → Prop) :
    Const._MATCH x r = if ∃! y, r x y then epsilon (r x) else epsilon (fun _ => False) := rfl
@[hol_native] theorem native_function (r : α → β → Prop) :
    Const._FUNCTION r = fun x => Const._MATCH x r := rfl
@[hol_native] theorem native_seqPattern (r s : α → β → Prop) :
    Const._SEQPATTERN r s = fun x => if ∃ y, r x y then r x else s x := rfl
@[hol_native] theorem native_pattern (p q : Prop) : Const._UNGUARDED_PATTERN p q = (p ∧ q) := rfl
@[hol_native] theorem native_guardedPattern (p g q : Prop) :
    Const._GUARDED_PATTERN p g q = (p ∧ g ∧ q) := rfl
end
end HOL.Mathlib
