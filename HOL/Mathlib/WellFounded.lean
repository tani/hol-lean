import HOL.Library.Counterparts.Arith
import HOL.Mathlib.Guarded

namespace HOL.Mathlib
variable {α β γ : Type}

@[hol_native] theorem native_wf [Nonempty α] (r : α → α → Prop) :
    Const.WF r = WellFounded r := by
  apply propext
  rw [WellFounded.wellFounded_iff_has_min]
  constructor
  · intro h s hs
    obtain ⟨m, hm, hmin⟩ := h (· ∈ s) hs
    exact ⟨m, hm, fun x hx hxm => hmin x hxm hx⟩
  · intro h P hp
    obtain ⟨m, hm, hmin⟩ := h {x | P x} hp
    exact ⟨m, hm, fun x hxm hx => hmin x hx hxm⟩

@[hol_light_simp] theorem wf [Nonempty α] (r : α → α → Prop) :
    WellFounded r = Const.WF r := (native_wf r).symm

@[hol_native] theorem native_measure [Nonempty α] (m : α → ℕ) :
    Const.MEASURE m = (measure m).rel := rfl
@[hol_light_simp] theorem measure_rel [Nonempty α] (m : α → ℕ) :
    (measure m).rel = Const.MEASURE m := rfl

-- A generalized abstraction on a pair is an ordinary uncurried function.
@[hol_native] theorem native_geq [Nonempty α] (a b : α) : Const.GEQ a b = (a = b) := rfl
@[hol_native] theorem native_pair_lambda [Nonempty (α × β → γ)] (g : α → β → γ) :
    Const.GABS (fun f : α × β → γ => ∀ x y, f (x, y) = g x y) = fun p => g p.1 p.2 := by
  have ex : ∃ f : α × β → γ, ∀ x y, f (x, y) = g x y := ⟨fun p => g p.1 p.2, fun _ _ => rfl⟩
  funext p
  exact Classical.epsilon_spec ex p.1 p.2

@[hol_native] theorem native_triple_lambda {δ : Type} [Nonempty (α × β × γ → δ)] (g : α → β → γ → δ) :
    Const.GABS (fun f : α × β × γ → δ => ∀ x y z, f (x, y, z) = g x y z) =
      fun p => g p.1 p.2.1 p.2.2 := by
  have ex : ∃ f : α × β × γ → δ, ∀ x y z, f (x, y, z) = g x y z :=
    ⟨fun p => g p.1 p.2.1 p.2.2, fun _ _ _ => rfl⟩
  funext p
  exact Classical.epsilon_spec ex p.1 p.2.1 p.2.2

@[hol_native] theorem native_lex (r : α → α → Prop) (s : β → β → Prop) :
    WellFounded (fun p q : α × β => r p.1 q.1 ∨ p.1 = q.1 ∧ s p.2 q.2) =
      WellFounded (Prod.Lex r s) := by
  exact congrArg WellFounded (funext fun _ => funext fun _ => propext Prod.lex_def.symm)

-- HOL's functional takes a total function, but may inspect it only at
-- predecessors. Extensionality makes the default outside that domain irrelevant.
open Classical in
noncomputable def recStep [Nonempty β] (r : α → α → Prop) (H : (α → β) → α → β)
    (x : α) (prev : ∀ y, r y x → β) : β :=
  H (fun y => if h : r y x then prev y h else Classical.ofNonempty) x

theorem fix_eq [Nonempty β] {r : α → α → Prop} (wf : WellFounded r) (H : (α → β) → α → β)
    (locality : ∀ f g x, (∀ y, r y x → f y = g y) → H f x = H g x) (x : α) :
    wf.fix (C := fun _ => β) (recStep r H) x = H (wf.fix (C := fun _ => β) (recStep r H)) x := by
  rw [WellFounded.fix_eq]
  apply locality
  intro y h
  exact dite_eq_left h

-- For a predicate with no witness HOL's choice is intentionally left alone.
open Classical in
@[hol_guarded] theorem minimal_eq_find (P : ℕ → Prop) (h : ∃ n, P n) :
    Const.minimal P = Nat.find h := by
  have ex : ∃ n, P n ∧ ∀ m < n, ¬ P m :=
    ⟨Nat.find h, Nat.find_spec h, fun _ hm => Nat.find_min h hm⟩
  have spec : P (Const.minimal P) ∧ ∀ m < Const.minimal P, ¬P m := Classical.epsilon_spec ex
  exact le_antisymm (le_of_not_gt fun hlt => spec.2 _ hlt (Nat.find_spec h)) (Nat.find_min' h spec.1)

open Classical in
@[hol_guarded] theorem minimal_le (P : ℕ → Prop) (n : ℕ) (h : P n) :
    (Const.minimal P ≤ n) = (Nat.find (show ∃ i, P i from ⟨n, h⟩) ≤ n) :=
  congrArg (· ≤ n) (minimal_eq_find P ⟨n, h⟩)

open Classical in
@[hol_guarded] theorem minimal_eq (P : ℕ → Prop) (n : ℕ) (h : P n) :
    (Const.minimal P = n) = (Nat.find (show ∃ i, P i from ⟨n, h⟩) = n) :=
  congrArg (· = n) (minimal_eq_find P ⟨n, h⟩)

end HOL.Mathlib
