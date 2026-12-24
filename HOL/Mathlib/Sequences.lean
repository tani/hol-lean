import HOL.Mathlib.Nonnegative

namespace HOL.Mathlib.Sequences
noncomputable section
open Nonnegative Filter Topology
open scoped NNReal
local notation "N" => HOL.Types.nadd

/-- The uniform cross-multiplication bound on nearly additive sequences. -/
def IsNadd (f : ℕ → ℕ) : Prop :=
  ∃ B, ∀ m n, Nat.dist (m * f n) (n * f m) ≤ B * (m + n)

abbrev Sequence := { f : ℕ → ℕ // IsNadd f }

def equiv : N ≃ Sequence := Equiv.refl _

/-- The slope of a representative. No choice of representative is involved. -/
def value (x : Sequence) : ℝ≥0 := limUnder atTop (fun n : ℕ => (x.val n : ℝ≥0) / n)

namespace Raw
hol_export NADD_OF_NUM as num
hol_export NADD_ADD as add
hol_export NADD_MUL as mul
hol_export NADD_MUL_LINV_LEMMA8 as reciprocal
hol_export NADD_INV as inv
hol_export nadd_le as le
end Raw

-- Fixing one index in the cross-multiplication bound and passing to the
-- quotient order gives bounds on the slope with error at most B / n.
private theorem slope_bounds (x : N) : ∃ B : ℕ, ∀ n : ℕ,
    naddValue x * n ≤ (Const.dest_nadd x n : ℝ≥0) + B ∧
    (Const.dest_nadd x n : ℝ≥0) ≤ naddValue x * n + B := by
  let f := Const.dest_nadd x
  obtain ⟨B, h⟩ := (show IsNadd f from x.property)
  refine ⟨B, fun n => ?_⟩
  have h₁ : Const.nadd_le (Const.nadd_mul (Const.nadd_of_num n) x)
      (Const.nadd_of_num (f n + B)) := by
    refine ⟨B * n, fun m => ?_⟩
    simp only [Raw.mul, Raw.num]
    change n * f m ≤ (f n + B) * m + B * n
    have hm := h n m
    rw [Nat.dist, Nat.mul_add, Nat.mul_comm m (f n)] at hm
    rw [Nat.add_mul]
    omega
  have h₂ : Const.nadd_le (Const.nadd_of_num (f n))
      (Const.nadd_add (Const.nadd_mul (Const.nadd_of_num n) x) (Const.nadd_of_num B)) := by
    refine ⟨B * n, fun m => ?_⟩
    simp only [Raw.add, Raw.mul, Raw.num]
    change f n * m ≤ n * f m + B * m + B * n
    have hm := h n m
    rw [Nat.dist, Nat.mul_add, Nat.mul_comm m (f n)] at hm
    omega
  rw [native_nadd_le, native_nadd_mul, native_nadd_cast, native_nadd_cast,
    Nat.cast_add, mul_comm] at h₁
  rw [native_nadd_le, native_nadd_add, native_nadd_mul, native_nadd_cast,
    native_nadd_cast, native_nadd_cast, mul_comm] at h₂
  exact ⟨h₁, h₂⟩

private theorem bounded_slope (x : N) :
    BddAbove (_root_.Set.range fun n : ℕ =>
      Dist.dist (Const.dest_nadd x n : ℝ≥0) (naddValue x * n)) := by
  obtain ⟨B, h⟩ := slope_bounds x
  refine ⟨B, ?_⟩
  rintro _ ⟨n, rfl⟩
  simp only [NNReal.dist_eq, abs_sub_le_iff, sub_le_iff_le_add']
  simpa only [NNReal.coe_add, NNReal.coe_natCast] using
    And.intro (NNReal.coe_le_coe.mpr (h n).2) (NNReal.coe_le_coe.mpr (h n).1)

/-- Bounded distance from a line determines the slope, including for
    functions not already packaged as HOL representatives. -/
theorem tendsto_of_bounded_deviation {f : ℕ → ℕ} {r : ℝ≥0}
    (h : BddAbove (_root_.Set.range fun n : ℕ => Dist.dist (f n : ℝ≥0) (r * n))) :
    Tendsto (fun n : ℕ => (f n : ℝ≥0) / n) atTop (𝓝 r) := by
  obtain ⟨B, h⟩ := h
  have htop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt b
    exact (eventually_ge_atTop n).mono fun _ hm => hn.le.trans (Nat.cast_le.mpr hm)
  have herr : Tendsto (fun n : ℕ => B / n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop htop
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr
    (.of_forall fun _ => dist_nonneg) ((eventually_gt_atTop 0).mono fun n hn => ?_)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hb := h (_root_.Set.mem_range_self n)
  simp only [NNReal.dist_eq, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast] at hb ⊢
  have eq : (f n : ℝ) / n - r = ((f n : ℝ) - r * n) / n := by
    rw [sub_div, mul_div_cancel_right₀ _ hn'.ne']
  rw [eq, abs_div, abs_of_pos hn']
  exact div_le_div_of_nonneg_right hb hn'.le

theorem tendsto_slope (x : N) :
    Tendsto (fun n : ℕ => (Const.dest_nadd x n : ℝ≥0) / n) atTop (𝓝 (naddValue x)) :=
  tendsto_of_bounded_deviation (bounded_slope x)

theorem IsNadd.linear (k : ℕ) : IsNadd (fun n => k * n) := by
  rw [← Raw.num]
  exact (Const.nadd_of_num k).property

theorem IsNadd.add {f g : ℕ → ℕ} (hf : IsNadd f) (hg : IsNadd g) : IsNadd (f + g) := by
  let x := equiv.symm ⟨f, hf⟩
  let y := equiv.symm ⟨g, hg⟩
  change IsNadd (fun n => Const.dest_nadd x n + Const.dest_nadd y n)
  rw [← Raw.add]
  exact (Const.nadd_add x y).property

theorem IsNadd.comp {f g : ℕ → ℕ} (hf : IsNadd f) (hg : IsNadd g) : IsNadd (f ∘ g) := by
  let x := equiv.symm ⟨f, hf⟩
  let y := equiv.symm ⟨g, hg⟩
  change IsNadd (fun n => Const.dest_nadd x (Const.dest_nadd y n))
  rw [← Raw.mul]
  exact (Const.nadd_mul x y).property

-- Representatives add pointwise but multiply by composition. Only their
-- slopes have commutative multiplication and a two-sided absorbing zero.
def additive : AddSubmonoid (ℕ → ℕ) where
  carrier := {f | IsNadd f}
  zero_mem' := by simpa only [Nat.zero_mul] using! IsNadd.linear 0
  add_mem' := IsNadd.add

def composition : Submonoid (Function.End ℕ) where
  carrier := {f | IsNadd f}
  one_mem' := by simpa only [Nat.one_mul] using! IsNadd.linear 1
  mul_mem' := IsNadd.comp

instance : Monoid Sequence := inferInstanceAs (Monoid ↥composition)
instance : AddCommMonoidWithOne Sequence where
  toAddCommMonoid := inferInstanceAs (AddCommMonoid ↥additive)
  natCast k := ⟨fun n => k * n, IsNadd.linear k⟩
  natCast_zero := Subtype.ext (funext Nat.zero_mul)
  natCast_succ k := Subtype.ext (funext (Nat.succ_mul k))

theorem value_equiv (x : N) : value (equiv x) = naddValue x := (tendsto_slope x).limUnder_eq

theorem bounded_deviation (x : Sequence) :
    BddAbove (_root_.Set.range fun n : ℕ => Dist.dist (x.val n : ℝ≥0) (value x * n)) := by
  change BddAbove (_root_.Set.range fun n : ℕ =>
    Dist.dist (x.val n : ℝ≥0) (value (equiv (equiv.symm x)) * n))
  rw [value_equiv]
  exact bounded_slope (equiv.symm x)

theorem isNadd_reciprocal (x : Sequence) (hx : value x ≠ 0) :
    IsNadd (fun n => n * n / x.val n) := by
  apply Raw.reciprocal (equiv.symm x)
  exact fun h => hx ((value_equiv _).trans h)

instance : Inv Sequence where
  inv x := if h : value x = 0 then 0 else ⟨_, isNadd_reciprocal x h⟩

@[hol_native] theorem native_is (f : ℕ → ℕ) : Const.is_nadd f = IsNadd f := rfl
@[hol_native] theorem native_dest (x : N) : Const.dest_nadd x = (equiv x).val := rfl
@[hol_native] theorem native_rinv (x : N) : Const.nadd_rinv x = (id * id) / (equiv x).val := rfl
@[hol_native] theorem native_eq (x y : N) : (x = y) = (equiv x = equiv y) := rfl

-- The inverse of the subtype projection uses exactly HOL's default
-- outside the image, not the zero representative.
@[hol_native] theorem native_mk (f : ℕ → ℕ) :
    equiv (Const.mk_nadd f) = Function.invFun (Subtype.val : Sequence → ℕ → ℕ) f := by
  by_cases h : IsNadd f
  · apply Subtype.ext
    rw [Function.invFun_eq (f := (Subtype.val : Sequence → ℕ → ℕ)) ⟨⟨f, h⟩, rfl⟩]
    exact (Export.rep_abs_sub Types.nadd.ex f).mp h
  · have hm : ¬∃ x : Sequence, x.val = f := by
      rintro ⟨x, rfl⟩
      exact h x.property
    rw [Function.invFun_neg hm, Const.mk_nadd, Export.absSub,
      dite_eq_right (show ¬Const.is_nadd f from h)]
    rfl

@[hol_native] theorem native_num (k : ℕ) : equiv (Const.nadd_of_num k) = k :=
  Subtype.ext (Raw.num k)
@[hol_native] theorem native_zero : ((0 : ℕ) : Sequence) = 0 := Nat.cast_zero
@[hol_native] theorem native_one : ((1 : ℕ) : Sequence) = 1 := Nat.cast_one
@[hol_native] theorem native_add (x y : N) : equiv (Const.nadd_add x y) = equiv x + equiv y :=
  Subtype.ext (Raw.add x y)
@[hol_native] theorem native_mul (x y : N) : equiv (Const.nadd_mul x y) = equiv x * equiv y :=
  Subtype.ext (Raw.mul x y)
@[hol_native] theorem native_inv (x : N) : equiv (Const.nadd_inv x) = (equiv x)⁻¹ := by
  apply Subtype.ext
  change Const.dest_nadd (Const.nadd_inv x) = (if h : value (equiv x) = 0 then (0 : Sequence)
    else ⟨_, isNadd_reciprocal _ h⟩).val
  rw [Raw.inv, ← value_equiv]
  split <;> rfl
@[hol_native] theorem native_ite (p : Prop) [Decidable p] (x y : N) :
    equiv (if p then x else y) = if p then equiv x else equiv y := apply_ite equiv p x y
@[hol_native] theorem native_symm (x : Sequence) : equiv (equiv.symm x) = x := rfl
@[hol_native] theorem native_value (x : Sequence) : naddValue (equiv.symm x) =
    limUnder atTop (fun n : ℕ => (x.val n : ℝ≥0) / n) :=
  (value_equiv (equiv.symm x)).symm

private def classes : (N → Prop) ≃ _root_.Set Sequence where
  toFun p := {x | p (equiv.symm x)}
  invFun s := fun x => equiv x ∈ s
  left_inv _ := rfl
  right_inv _ := rfl

@[hol_native] theorem native_predicate (P : (N → Prop) → Prop) :
    (∀ p, P p) = (∀ p : _root_.Set Sequence, P (fun x => equiv x ∈ p)) :=
  propext classes.forall_congr_left
@[hol_native] theorem native_predicate_eq (P Q : N → Prop) :
    (P = Q) = ({x | P (equiv.symm x)} = {x | Q (equiv.symm x)}) :=
  propext classes.injective.eq_iff.symm

theorem tendsto_value (x : Sequence) :
    Tendsto (fun n : ℕ => (x.val n : ℝ≥0) / n) atTop (𝓝 (value x)) := by
  unfold value
  rw [← native_value]
  exact tendsto_slope (equiv.symm x)

-- Match the surrounding equality or abstraction, not arbitrary lambdas.
@[hol_native] theorem pointwise (f : ℕ → ℕ) (x y : Sequence) :
    (f = fun n => x.val n + y.val n) = (f = x.val + y.val) := rfl
@[hol_native] theorem compose (f : ℕ → ℕ) (x y : Sequence) :
    (f = fun n => x.val (y.val n)) = (f = x.val ∘ y.val) := rfl

local notation "project" => Function.invFun (Subtype.val : Sequence → ℕ → ℕ)
@[hol_native] theorem project_add (x y : Sequence) :
    project (fun n => x.val n + y.val n) = project (x.val + y.val) := rfl
@[hol_native] theorem project_comp (x y : Sequence) :
    project (fun n => x.val (y.val n)) = project (x.val ∘ y.val) := rfl

-- Keep the exact equations on representatives available independently of
-- the bounded-deviation closure laws on ordinary functions.
theorem val_natCast (k : ℕ) : (k : Sequence).val = fun n => k * n := rfl
theorem val_add (x y : Sequence) : (x + y).val = x.val + y.val := rfl
theorem val_mul (x y : Sequence) : (x * y).val = x.val ∘ y.val := rfl
theorem val_inv (x : Sequence) :
    (x⁻¹).val = if value x = 0 then 0 else id * id / x.val := by
  change (if h : value x = 0 then (0 : Sequence) else ⟨_, isNadd_reciprocal x h⟩).val = _
  split <;> rfl

@[simp] theorem value_natCast (k : ℕ) : value k = k := by
  rw [← native_num, value_equiv, native_nadd_cast]

@[simp] theorem value_zero : value 0 = 0 := by simpa only [Nat.cast_zero] using value_natCast 0
@[simp] theorem value_one : value 1 = 1 := by simpa only [Nat.cast_one] using value_natCast 1

@[simp] theorem value_add (x y : Sequence) : value (x + y) = value x + value y := by
  obtain ⟨a, rfl⟩ := equiv.surjective x
  obtain ⟨b, rfl⟩ := equiv.surjective y
  rw [← native_add, value_equiv, native_nadd_add, value_equiv, value_equiv]

@[simp] theorem value_mul (x y : Sequence) : value (x * y) = value x * value y := by
  obtain ⟨a, rfl⟩ := equiv.surjective x
  obtain ⟨b, rfl⟩ := equiv.surjective y
  rw [← native_mul, value_equiv, native_nadd_mul, value_equiv, value_equiv]

@[simp] theorem value_inv (x : Sequence) : value x⁻¹ = (value x)⁻¹ := by
  obtain ⟨a, rfl⟩ := equiv.surjective x
  rw [← native_inv, value_equiv, native_nadd_inv, value_equiv]

/-- Addition of representatives is pointwise. -/
def valueAddHom : Sequence →+ ℝ≥0 where
  toFun := value
  map_zero' := value_zero
  map_add' := value_add

/-- Composition, not pointwise multiplication, multiplies slopes. -/
def valueMonoidHom : Sequence →* ℝ≥0 where
  toFun := value
  map_one' := value_one
  map_mul' := value_mul

theorem value_surjective : Function.Surjective value := by
  intro y
  obtain ⟨⟨s, x, rfl⟩, rfl⟩ := Nonnegative.equiv.surjective y
  refine ⟨equiv x, ?_⟩
  rw [value_equiv]
  exact congrArg Nonnegative.equiv (Export.abs_rep_sub Types.hreal.ex ⟨_, x, rfl⟩)

-- A class of representatives determines its common slope. For a predicate
-- which is not a whole class, preserve the original unspecified inhabitant.
def fiber (r : ℝ≥0) : _root_.Set Sequence := {x | r = value x}

private theorem fiber_eq (r : ℝ≥0) :
    fiber r = classes (Const.dest_hreal (Nonnegative.equiv.symm r)) := by
  ext x
  change r = value x ↔ Const.dest_hreal (Nonnegative.equiv.symm r) (equiv.symm x)
  rw [value, native_dest_hreal, native_apply_symm, native_value]

theorem fiber_injective : Function.Injective fiber := by
  intro r s h
  rw [fiber_eq, fiber_eq] at h
  exact Nonnegative.equiv.symm.injective (Subtype.ext (classes.injective h))

def ofClass : _root_.Set Sequence → ℝ≥0 :=
  Function.extend fiber id (fun _ => Nonnegative.equiv (Classical.choice Types.hreal.nonempty))

theorem ofClass_fiber (r : ℝ≥0) : ofClass (fiber r) = r :=
  fiber_injective.extend_apply id _ r

@[hol_native] theorem native_class (P : N → Prop) :
    Nonnegative.equiv (Const.mk_hreal P) = ofClass {x | P (equiv.symm x)} := by
  change _ = ofClass (classes P)
  by_cases h : ∃ r, fiber r = classes P
  · obtain ⟨r, hr⟩ := h
    rw [← hr, ofClass_fiber]
    rw [fiber_eq] at hr
    rw [← classes.injective hr]
    exact (congrArg Nonnegative.equiv
      (Export.abs_rep_sub Types.hreal.ex (Nonnegative.equiv.symm r))).trans (native_apply_symm r)
  · have h' : ¬ ∃ x, P = Const.nadd_eq x := by
      rintro ⟨x, rfl⟩
      apply h
      refine ⟨naddValue x, ?_⟩
      ext y
      change naddValue x = value y ↔ Const.nadd_eq x (equiv.symm y)
      rw [value, native_nadd_eq, native_value]
    rw [ofClass, Function.extend_apply' _ _ _ h, Const.mk_hreal, Export.absSub, dite_eq_right h']
    rfl

@[hol_native] theorem class_eta (s : _root_.Set Sequence) : {x | x ∈ s} = s := rfl
@[hol_native] theorem class_fiber (r : ℝ≥0) :
    {x : Sequence | r = limUnder atTop (fun n : ℕ => (x.val n : ℝ≥0) / n)} = fiber r := rfl
@[hol_native] theorem fiber_range (s : _root_.Set Sequence) :
    (∃ r, s = fiber r) = (s ∈ _root_.Set.range fiber) :=
  propext (exists_congr fun _ => eq_comm)

@[hol_native] theorem retract_fiber (r : ℝ≥0) :
    ofClass (fiber r) = Function.invFun fiber (fiber r) :=
  (ofClass_fiber r).trans (Function.leftInverse_invFun fiber_injective r).symm

@[hol_native] theorem class_roundtrip (s : _root_.Set Sequence) :
    (fiber (ofClass s) = s) = (fiber (Function.invFun fiber s) = s) :=
  invFun_roundtrip (f := fiber) (g := ofClass) ofClass_fiber s

@[hol_native_final] theorem fiber_preimage : fiber = fun r : ℝ≥0 => value ⁻¹' {r} := by
  funext r
  ext x
  exact eq_comm (a := r) (b := value x)

@[hol_native_final] theorem value_limit :
    value = fun x : Sequence => limUnder atTop (fun n : ℕ => (x.val n : ℝ≥0) / n) := rfl

-- The witnesses in the lifted operations are uniquely determined by
-- their slopes. Contract them before forming the resulting fiber.
@[hol_native] theorem lift_unary (P : ℝ≥0 → Prop) (x : ℝ≥0) :
    (∃ a, P a ∧ x = a) = P x := by simp
@[hol_native] theorem lift_binary (P : ℝ≥0 → ℝ≥0 → Prop) (x y : ℝ≥0) :
    (∃ a b, P a b ∧ x = a ∧ y = b) = P x y := by simp

-- The choice in the lifted order is unique. Express its witness using
-- representatives of the two fibers, without selecting either one.
@[hol_native] theorem lift_order (x y : ℝ≥0) :
    (Classical.epsilon fun p => x ≤ y ↔ p) =
      (∃ a ∈ fiber x, ∃ b ∈ fiber y, ∃ B, ∀ n, a.val n ≤ b.val n + B) := by
  have spec := Classical.epsilon_spec (show ∃ p : Prop, x ≤ y ↔ p from ⟨_, Iff.rfl⟩)
  apply propext
  refine spec.symm.trans ?_
  have bounds (a b : Sequence) : value a ≤ value b ↔ ∃ B, ∀ n, a.val n ≤ b.val n + B := by
    rw [value, value, ← native_value, ← native_value]
    exact Raw.le (equiv.symm a) (equiv.symm b)
  constructor
  · intro h
    obtain ⟨a, rfl⟩ := value_surjective x
    obtain ⟨b, rfl⟩ := value_surjective y
    exact ⟨a, rfl, b, rfl, (bounds a b).mp h⟩
  · rintro ⟨a, ha, b, hb, h⟩
    rw [show x = value a from ha, show y = value b from hb]
    exact (bounds a b).mpr h

@[hol_native] theorem native_upper (s : _root_.Set Sequence) (r : ℝ≥0) :
    (∀ x ∈ s, limUnder atTop (fun n : ℕ => (x.val n : ℝ≥0) / n) ≤ r) =
      (r ∈ upperBounds (value '' s)) := by
  apply propext
  simp only [mem_upperBounds, _root_.Set.forall_mem_image, value]

@[hol_native] theorem native_nonempty (s : _root_.Set Sequence) :
    (∃ x, x ∈ s) = s.Nonempty := rfl
@[hol_native] theorem native_bounded (s : _root_.Set ℝ≥0) :
    (∃ r, r ∈ upperBounds s) = BddAbove s := rfl
@[hol_native] theorem native_lub (s : _root_.Set ℝ≥0) (r : ℝ≥0) :
    (r ∈ upperBounds s ∧ ∀ t ∈ upperBounds s, r ≤ t) = IsLUB s r := by
  simp only [IsLUB, IsLeast, mem_lowerBounds]

private theorem native_forall (P : N → Prop) :
    (∀ x, P x) = (∀ x : Sequence, P (equiv.symm x)) := propext equiv.forall_congr_left
private theorem native_exists (P : N → Prop) :
    (∃ x, P x) = (∃ x : Sequence, P (equiv.symm x)) := propext equiv.exists_congr_left

open Lean Meta

-- Give quotient descent priority. Only bind a sequence when the body still
-- examines a particular representative (e.g. a pointwise estimate).
private def sequenceBinder (e : Expr) (ex : Bool) : SimpM Simp.Step := do
  let b := if ex then e.appArg! else e
  unless b.isLambda || b.isForall do return .continue
  unless b.bindingDomain!.isConstOf ``Types.nadd do return .continue
  let step ← if ex then quotientExistsProc e else quotientForallProc e
  let .continue none := step | return step
  let n := b.bindingName!
  let p := Expr.lam n b.bindingDomain! b.bindingBody! .default
  let pf := mkApp (mkConst (if ex then ``native_exists else ``native_forall)) p
  let some (_, _, out) := (← inferType pf).eq? | return .continue
  let b := if ex then out.appArg! else out
  let u := b.bindingDomain!
  let body := b.bindingBody!.headBeta
  let out := if ex then mkApp2 (.const ``Exists [1]) u (.lam n u body .default)
    else Expr.forallE n u body .default
  return .visit { expr := out, proof? := some pf }

simproc_decl sequenceForallProc (∀ _ : Types.nadd, _) := fun e => sequenceBinder e false
simproc_decl sequenceExistsProc (@Exists Types.nadd _) := fun e => sequenceBinder e true
attribute [hol_native_proc] sequenceForallProc sequenceExistsProc

hol_export nadd_of_num as natCast_project
hol_export nadd_add as add_project
hol_export nadd_mul as mul_project
hol_export nadd_inv as inv_project

end
end HOL.Mathlib.Sequences
