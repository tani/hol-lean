import HOL.Mathlib.Structural

namespace HOL.Mathlib

-- A retraction fixes the inverse on the range. Even off the range,
-- the round-trip test is independent of the choice of default.
theorem invFun_roundtrip {α β : Type} [Nonempty α] {f : α → β} {g : β → α}
    (h : Function.LeftInverse g f) (s : β) :
    (f (g s) = s) = (f (Function.invFun f s) = s) := by
  apply propext
  constructor
  · exact fun hs => Function.invFun_eq ⟨_, hs⟩
  · intro hs
    conv_lhs => arg 1; arg 1; rw [← hs]
    rw [h _, hs]

-- A left inverse is an operation on the entire subtype, while the
-- opposite composite tests membership in its image.
@[hol_native] theorem invFun_left {α β : Type} [Nonempty α] (f : α → β) :
    (∀ x, Function.invFun f (f x) = x) = Function.LeftInverse (Function.invFun f) f := rfl

@[hol_native] theorem invFun_fixed {α β : Type} [Nonempty α] (f : α → β) (y : β) :
    (f (Function.invFun f y) = y) = Function.IsFixedPt (f ∘ Function.invFun f) y := rfl

theorem hol_invFun_fixed {α β : Type} [Nonempty α] (f : α → β) (y : β) :
    Function.IsFixedPt (f ∘ Function.invFun f) y = (f (Function.invFun f y) = y) := rfl

run_meta
  Lean.Meta.addSimpTheorem Export.holLightSimpExt ``hol_invFun_fixed false false .global (eval_prio high)

-- The low odd factor is 2*y + 1. At zero neither projection is specified.
hol_export NUMPAIR_DEST as numpair_spec

private theorem factor_bit (x y : ℕ) : (2 ^ x * Nat.bit true y).factorization 2 = x := by
  rw [Nat.bit_true]
  have odd : ¬ 2 ∣ 2 * y + 1 := Nat.two_dvd_ne_zero.mpr (by omega)
  rw [Nat.factorization_mul (pow_ne_zero _ (by decide : 2 ≠ (0 : ℕ))) (Nat.succ_ne_zero _), add_apply,
    Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd odd, add_zero]

@[hol_native] theorem numfst_pair (x y : ℕ) :
    Const.NUMFST (2 ^ x * Nat.bit true y) = (2 ^ x * Nat.bit true y).factorization 2 :=
  (numpair_spec x y).1.trans (factor_bit x y).symm

@[hol_native] theorem numsnd_pair (x y : ℕ) :
    Const.NUMSND (2 ^ x * Nat.bit true y) =
      (2 ^ x * Nat.bit true y / 2 ^ (2 ^ x * Nat.bit true y).factorization 2).div2 := by
  rw [(numpair_spec x y).2, factor_bit, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide)),
    Nat.div2_val, Nat.bit_true]
  change y = (2 * y + 1) / 2
  omega

@[hol_guarded] theorem numfst (n : ℕ) (hn : ¬ n = 0) : Const.NUMFST n = n.factorization 2 := by
  obtain ⟨x, _, ⟨y, rfl⟩, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  exact numfst_pair x y

@[hol_guarded] theorem numsnd (n : ℕ) (hn : ¬ n = 0) :
    Const.NUMSND n = (n / 2 ^ n.factorization 2).div2 := by
  obtain ⟨x, _, ⟨y, rfl⟩, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  exact numsnd_pair x y

/-- HOL's pairing is a bijection onto the *positive* naturals. Its inverse
uses Mathlib factorization and binary shift, with no choice at zero. -/
def numPairEquiv : (ℕ × ℕ) ≃ ℕ+ where
  toFun p := ⟨2 ^ p.1 * Nat.bit true p.2,
    Nat.mul_pos (Nat.pow_pos (by decide)) (by rw [Nat.bit_true]; exact Nat.succ_pos _)⟩
  invFun n := ((n : ℕ).factorization 2, ((n : ℕ) / 2 ^ (n : ℕ).factorization 2).div2)
  left_inv := by
    rintro ⟨x, y⟩
    exact Prod.ext ((numfst_pair x y).symm.trans (numpair_spec x y).1)
      ((numsnd_pair x y).symm.trans (numpair_spec x y).2)
  right_inv := by
    rintro ⟨n, hn⟩
    apply Subtype.ext
    change 2 ^ n.factorization 2 * Nat.bit true (n / 2 ^ n.factorization 2).div2 = n
    obtain ⟨x, _, ⟨y, rfl⟩, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
    rw [← congrFun Nat.bit_true y, ← numsnd_pair, ← numfst_pair, (numpair_spec x y).1,
      (numpair_spec x y).2]

-- `Nat.find` can use a computable DecidablePred, unlike the HOL selection.
@[hol_light_simp] theorem find_minimal (p : ℕ → Prop) [d : DecidablePred p] (h : ∃ i, p i) :
    Nat.find h = Const.minimal p := by
  rw [Subsingleton.elim d (fun n => Classical.propDecidable (p n)), minimal_eq_find p h]

open Classical

-- A monotone weakening of a predicate inherits its existence witness.
@[hol_native] theorem minimal_mono (p q : ℕ → Prop) :
    ((∃ i, p i) ∧ (∀ i, p i → q i) → Const.minimal q ≤ Const.minimal p) =
      (∀ h : (∃ i, p i) ∧ (∀ i, p i → q i),
        Nat.find (h.1.imp h.2) ≤ Nat.find h.1) := by
  apply forall_congr
  intro h
  rw [minimal_eq_find p h.1, minimal_eq_find q (h.1.imp h.2)]

-- Use the membership proof directly, without transporting a Nat.find
-- witness through the simplifier's equality of the two specifications.
@[hol_guarded] theorem minimal_of_least (p : ℕ → Prop) (n : ℕ) (h : IsLeast {i | p i} n) :
    (Const.minimal p = n) = (Nat.find (show ∃ i, p i from ⟨n, h.1⟩) = n) :=
  minimal_eq p n h.1

-- The least witness law works also for the empty predicate: in that case
-- the right side explicitly has no witness, not a distinguished natural.
@[hol_native] theorem minimal_spec (p : ℕ → Prop) :
    IsLeast {i | p i} (Const.minimal p) =
      (∃ h : ∃ i, p i, IsLeast {i | p i} (Nat.find h)) := by
  apply propext
  constructor
  · intro h
    refine ⟨⟨_, h.1⟩, ?_⟩
    rwa [← minimal_eq_find]
  · rintro ⟨h, hp⟩
    rwa [minimal_eq_find p h]

variable {α β γ δ ε : Type}

@[hol_native] theorem native_quad_lambda [Nonempty (α × β × γ × δ → ε)] (g : α → β → γ → δ → ε) :
    Const.GABS (fun f : α × β × γ × δ → ε => ∀ x y z w, f (x, y, z, w) = g x y z w) =
      fun p => g p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have ex : ∃ f : α × β × γ × δ → ε, ∀ x y z w, f (x, y, z, w) = g x y z w :=
    ⟨fun p => g p.1 p.2.1 p.2.2.1 p.2.2.2, fun _ _ _ _ => rfl⟩
  funext p
  exact Classical.epsilon_spec ex p.1 p.2.1 p.2.2.1 p.2.2.2

end HOL.Mathlib
