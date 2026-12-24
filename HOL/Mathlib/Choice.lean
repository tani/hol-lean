import HOL.Mathlib.Functions

namespace HOL.Mathlib
open Classical
variable {α β : Type} [Nonempty α] [Nonempty β]

-- This is the default of the actual HOL interpretation, not an arbitrary
-- Inhabited.default (which could differ even for ℕ).
@[hol_native] theorem native_arb : (Const.ARB : β) = ofNonempty := by
  exact epsilon_empty (fun _ => False) (by simp)

@[hol_light_simp] theorem arb : (ofNonempty : β) = Const.ARB := native_arb.symm

variable (s : _root_.Set α)

omit [Nonempty α] in
@[hol_native] theorem eqOn_compl (f : α → β) :
    (∀ x ∉ s, f x = ofNonempty) = _root_.Set.EqOn f (fun _ => ofNonempty) sᶜ := rfl

-- Once EqOn and membership are expanded, the usual EXTENSIONAL and
-- cartesian_product rules recognize the complement in predicate form.
omit [Nonempty α] in
@[hol_light_simp] theorem pred_compl (x : α) : pred sᶜ x = (¬pred s x) := rfl

end HOL.Mathlib
