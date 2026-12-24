import HOL.Mathlib.Nonnegative

namespace HOL.Mathlib.RealClasses
noncomputable section
open Nonnegative
open scoped NNReal
local notation "Pair" => ℝ≥0 × ℝ≥0

/-- All representatives of a real, rather than one particular decomposition. -/
def fiber (r : ℝ) : _root_.Set (Pair) := {p | r = (p.1 : ℝ) - p.2}

@[hol_native] theorem add_injective (x : Types.hreal) :
    Function.Injective (Const.hreal_add x) = Function.Injective (fun y => equiv x + y) := by
  apply propext
  rw [Function.Injective, Function.Injective]
  constructor
  · intro h y z e
    obtain ⟨a, rfl⟩ := equiv.surjective y
    obtain ⟨b, rfl⟩ := equiv.surjective z
    rw [← native_add, ← native_add] at e
    exact congrArg equiv (h (equiv.injective e))
  · intro h y z e
    apply equiv.injective
    apply h
    rw [← native_add, ← native_add, e]

private def classes : Construction.RepSet ≃ _root_.Set (Pair) where
  toFun p := {z | p (equiv.symm z.1, equiv.symm z.2)}
  invFun s := fun p => (equiv p.1, equiv p.2) ∈ s
  left_inv p := by funext x; simp
  right_inv s := by ext x; simp

private theorem dest_fiber (r : ℝ) : classes (Construction.dest r) = fiber r := by
  ext x
  change Construction.dest r (equiv.symm x.1, equiv.symm x.2) ↔ _
  rw [native_dest, native_pair, equiv.apply_symm_apply, equiv.apply_symm_apply]
  rfl

theorem fiber_injective : Function.Injective fiber := by
  intro x y h
  rw [← dest_fiber, ← dest_fiber] at h
  exact (Construction.mk_dest x).symm.trans
    ((congrArg Construction.mk (classes.injective h)).trans (Construction.mk_dest y))

-- As in the underlying subtype abstraction, a non-class gets the original
-- arbitrary inhabitant transported through the real order isomorphism.
def ofClass : _root_.Set (Pair) → ℝ := Function.extend fiber id
  (fun _ => Construction.equiv (Classical.choice Construction.Types.real.nonempty))

theorem ofClass_fiber (x : ℝ) : ofClass (fiber x) = x := fiber_injective.extend_apply id _ x

theorem native_class (p : Construction.RepSet) :
    Construction.mk p = ofClass {z : Pair | p (equiv.symm z.1, equiv.symm z.2)} := by
  change _ = ofClass (classes p)
  by_cases h : ∃ r, fiber r = classes p
  · obtain ⟨r, hr⟩ := h
    rw [← hr, ofClass_fiber]
    rw [← dest_fiber] at hr
    rw [← classes.injective hr, Construction.mk_dest]
  · have hp : ¬ ∃ x, p = Const.treal_eq x := by
      intro he
      exact h ⟨Construction.mk p, by rw [← dest_fiber, (Construction.dest_mk p).mp he]⟩
    rw [ofClass, Function.extend_apply' _ _ _ h, Construction.mk, Construction.Const.mk_real,
      Export.absSub, dite_eq_right hp]
    rfl

-- For an explicit representative the quotient arithmetic rules are more
-- informative: retain `difference` until those rules have fired.
open Lean Meta in
simproc_decl mkClass (Construction.mk _) := fun e => do
  if e.appArg!.isAppOf ``Const.treal_eq then return .continue
  let pf := mkApp (mkConst ``native_class) e.appArg!
  let some (_, _, out) := (← inferType pf).eq? | return .continue
  return .visit { expr := out, proof? := some pf }
attribute [hol_native_proc] mkClass

@[hol_native] theorem forall_classes (P : Construction.RepSet → Prop) :
    (∀ r, P r) = (∀ s : _root_.Set (Pair), P (fun p => (equiv p.1, equiv p.2) ∈ s)) :=
  propext classes.forall_congr_left

@[hol_native] theorem class_eq (p q : Construction.RepSet) :
    (p = q) = ({z : Pair | p (equiv.symm z.1, equiv.symm z.2)} =
      {z : Pair | q (equiv.symm z.1, equiv.symm z.2)}) := propext classes.injective.eq_iff.symm

@[hol_native] theorem class_eta (s : _root_.Set (Pair)) : {z : Pair | z ∈ s} = s := rfl
@[hol_native] theorem class_fiber (x : ℝ) :
    {z : Pair | x = (z.1 : ℝ) - z.2} = fiber x := rfl

@[hol_native] theorem fiber_range (s : _root_.Set (Pair)) :
    (∃ x, s = fiber x) = (s ∈ _root_.Set.range fiber) :=
  propext (exists_congr fun _ => eq_comm)

-- For a genuine class the retraction is Mathlib's inverse on the range.
-- For a malformed class only the round-trip test is invariant under a
-- change of default; do not replace the decoder itself there.
@[hol_native] theorem retract_fiber (x : ℝ) :
    ofClass (fiber x) = Function.invFun fiber (fiber x) :=
  (ofClass_fiber x).trans (Function.leftInverse_invFun fiber_injective x).symm

@[hol_native] theorem class_roundtrip (s : _root_.Set (Pair)) :
    (fiber (ofClass s) = s) = (fiber (Function.invFun fiber s) = s) :=
  invFun_roundtrip (f := fiber) (g := ofClass) ofClass_fiber s

-- A lifted operation takes the preimage of its possible outputs. In the
-- quotient definition both input sets are singletons, so the resulting
-- class is in the range and may be decoded with the ordinary inverse.
local notation "diff" => (fun z : Pair => NNReal.toReal (Prod.fst z) - NNReal.toReal (Prod.snd z))
@[hol_native_final] theorem fiber_preimage : fiber = fun r : ℝ => diff ⁻¹' {r} := by
  funext r
  ext z
  exact eq_comm (a := r) (b := (z.1 : ℝ) - z.2)

@[hol_native] theorem lift_unary (f : ℝ → ℝ) (x : ℝ) :
    ofClass {z : Pair | ∃ u, f u = (z.1 : ℝ) - z.2 ∧ x = u} =
      Function.invFun fiber (diff ⁻¹' (f '' {x})) := by
  rw [_root_.Set.image_singleton]
  suffices {z : Pair | ∃ u, f u = (z.1 : ℝ) - z.2 ∧ x = u} = fiber (f x) by
    rw [this, retract_fiber, fiber_preimage]
  ext z
  simp [fiber]

@[hol_native] theorem lift_binary (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    ofClass {z : Pair | ∃ u v, f u v = (z.1 : ℝ) - z.2 ∧ x = u ∧ y = v} =
      Function.invFun fiber (diff ⁻¹' _root_.Set.image2 f {x} {y}) := by
  rw [_root_.Set.image2_singleton]
  suffices {z : Pair | ∃ u v, f u v = (z.1 : ℝ) - z.2 ∧ x = u ∧ y = v} = fiber (f x y) by
    rw [this, retract_fiber, fiber_preimage]
  ext z
  simp [fiber, and_comm]

theorem fiber_nonempty (x : ℝ) : (fiber x).Nonempty := by
  refine ⟨(x.toNNReal, (-x).toNNReal), ?_⟩
  change x = (x.toNNReal : ℝ) - (-x).toNNReal
  rcases le_total 0 x with h | h
  · rw [Real.coe_toNNReal x h, Real.toNNReal_of_nonpos (neg_nonpos.mpr h)]
    simp
  · rw [Real.coe_toNNReal _ (neg_nonneg.mpr h), Real.toNNReal_of_nonpos h]
    simp

-- The order between two classes can be checked on any representatives.
theorem le_of_representatives {x y : ℝ} {a b : Pair} (ha : a ∈ fiber x) (hb : b ∈ fiber y) :
    x ≤ y ↔ a.1 + b.2 ≤ b.1 + a.2 := by
  change x = (a.1 : ℝ) - a.2 at ha
  change y = (b.1 : ℝ) - b.2 at hb
  rw [ha, hb, ← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_add,
    le_sub_iff_add_le, sub_add_eq_add_sub, sub_le_iff_le_add]

@[hol_native] theorem lift_le (x y : ℝ) :
    (Classical.epsilon fun u : Prop => ∃ a b : ℝ, (a ≤ b ↔ u) ∧ x = a ∧ y = b) =
      (∃ a ∈ fiber x, ∃ b ∈ fiber y, a.1 + b.2 ≤ b.1 + a.2) := by
  have ex : ∃ u : Prop, ∃ a b : ℝ, (a ≤ b ↔ u) ∧ x = a ∧ y = b :=
    ⟨x ≤ y, x, y, Iff.rfl, rfl, rfl⟩
  obtain ⟨a, b, h, rfl, rfl⟩ := Classical.epsilon_spec ex
  apply propext
  refine h.symm.trans ⟨fun hab => ?_, ?_⟩
  · obtain ⟨p, hp⟩ := fiber_nonempty x
    obtain ⟨q, hq⟩ := fiber_nonempty y
    exact ⟨p, hp, q, hq, (le_of_representatives hp hq).mp hab⟩
  · rintro ⟨_, hp, _, hq, hle⟩
    exact (le_of_representatives hp hq).mpr hle

-- The two branches of the signed reciprocal choose a difference in
-- opposite directions. Each branch supplies its own existence proof.
private theorem choose_difference (x y : ℝ≥0) (h : y ≤ x) :
    equiv (Classical.epsilon fun d => x = y + equiv d) = x - y := by
  have ex : ∃ d, x = y + equiv d :=
    ⟨equiv.symm (x - y), by rw [equiv.apply_symm_apply, add_comm, tsub_add_cancel_of_le h]⟩
  exact (tsub_eq_of_eq_add_rev (Classical.epsilon_spec ex)).symm

@[hol_native] theorem inverse_cases (x y : ℝ≥0) (d : Decidable (y ≤ x)) :
    @ite (Pair) (y ≤ x) d
      ((equiv (Classical.epsilon fun a => x = y + equiv a))⁻¹, 0)
      (0, (equiv (Classical.epsilon fun a => y = x + equiv a))⁻¹) =
    (if y ≤ x then ((x - y)⁻¹, 0) else (0, (y - x)⁻¹)) := by
  by_cases h : y ≤ x
  · simp only [ite_eq_left h, choose_difference _ _ h]
  · simp only [ite_eq_right h, choose_difference _ _ (le_of_not_ge h)]

local notation "diffClasses" => (fun r : ℝ => diff ⁻¹' (Singleton.singleton r))

private theorem hol_classes_left :
    Function.LeftInverse (Function.invFun diffClasses) diffClasses =
      (∀ x : ℝ, Construction.mk (Construction.dest x) = x) := by
  simp only [hol_native]
  simp only [fiber_preimage]

private theorem hol_classes_fixed :
    (∀ s, s ∈ _root_.Set.range diffClasses ↔
      Function.IsFixedPt (diffClasses ∘ Function.invFun diffClasses) s) =
      (∀ p, (∃ x, p = Const.treal_eq x) ↔ Construction.dest (Construction.mk p) = p) := by
  simp only [hol_native]
  simp only [fiber_preimage]

run_meta
  for thm in [``hol_classes_left, ``hol_classes_fixed] do
    Lean.Meta.addSimpTheorem Export.holLightSimpExt thm false false .global (eval_prio high)

end
end HOL.Mathlib.RealClasses
