import HOL.Library.Export.Reals
import HOL.Port.Unique
/-
The port for other reals.

HOLLight4 depends on no library that has real numbers, and its theorems are about `HOL.Types.real`, the reals
constructed in `realax.ml`.  A type `R` from elsewhere is connected to them by an instance of `HOL.RealPort R`,
a bijection that respects the operations.  To get it, prove that `R` is a complete ordered field:

    instance : HOL.CompleteField R where
      add_comm := …
    noncomputable instance : HOL.RealPort R := .ofCompleteField

The isomorphism is constructed here once and for all, from the uniqueness of such fields (`HOL/Port/Unique.lean`).
Then `hol_light` proves goals about `R`, and `hol_transfer R : NAME …` states theorems of HOL Light for `R`
(`HOL/Port/Command.lean`).

The classes `LawfulCast`, `LawfulNumeral`, `LawfulPow` and `LawfulMaxMin` are for further notation; for functions
that have no class in Lean's core library, such as an absolute value, prove a theorem and tag it `hol_port`:

    @[hol_port] theorem toHol_abs (x : R) : toHol |x| = HOL.Const.real_abs (toHol x)
-/
namespace HOL
open scoped Reals

/-- `R` with its operations is a complete ordered field. -/
class CompleteField (R : Type) [_root_.Zero R] [_root_.One R] [_root_.Add R] [_root_.Mul R] [_root_.Neg R]
    [_root_.Sub R] [_root_.Inv R] [_root_.Div R] [_root_.LE R] [_root_.LT R] : Prop where
  add_comm (x y : R) : x + y = y + x
  add_assoc (x y z : R) : x + y + z = x + (y + z)
  zero_add (x : R) : 0 + x = x
  neg_add_cancel (x : R) : -x + x = 0
  sub_eq_add_neg (x y : R) : x - y = x + -y
  mul_comm (x y : R) : x * y = y * x
  mul_assoc (x y z : R) : x * y * z = x * (y * z)
  one_mul (x : R) : 1 * x = x
  mul_add (x y z : R) : x * (y + z) = x * y + x * z
  zero_ne_one : (0 : R) ≠ 1
  inv_mul_cancel (x : R) : x ≠ 0 → x⁻¹ * x = 1
  inv_zero : (0 : R)⁻¹ = 0
  div_eq_mul_inv (x y : R) : x / y = x * y⁻¹
  le_refl (x : R) : x ≤ x
  le_trans (x y z : R) : x ≤ y → y ≤ z → x ≤ z
  le_antisymm (x y : R) : x ≤ y → y ≤ x → x = y
  le_total (x y : R) : x ≤ y ∨ y ≤ x
  lt_iff_not_le (x y : R) : x < y ↔ ¬ y ≤ x
  add_le_add_left (x y z : R) : y ≤ z → x + y ≤ x + z
  mul_nonneg (x y : R) : 0 ≤ x → 0 ≤ y → 0 ≤ x * y
  /-- every nonempty bounded set has a least upper bound -/
  exists_lub (S : R → Prop) : (∃ x, S x) → (∃ M, ∀ x, S x → x ≤ M) →
    ∃ M, (∀ x, S x → x ≤ M) ∧ ∀ M', (∀ x, S x → x ≤ M') → M ≤ M'

/-- The reals of HOL Light are one. -/
instance : CompleteField ℝ where
  add_comm := HOL.Native.REAL_ADD_SYM
  add_assoc x y z := (HOL.Native.REAL_ADD_ASSOC x y z).symm
  zero_add := HOL.Native.REAL_ADD_LID
  neg_add_cancel := HOL.Native.REAL_ADD_LINV
  sub_eq_add_neg := HOL.Native.real_sub
  mul_comm := HOL.Native.REAL_MUL_SYM
  mul_assoc x y z := (HOL.Native.REAL_MUL_ASSOC x y z).symm
  one_mul := HOL.Native.REAL_MUL_LID
  mul_add := HOL.Native.REAL_ADD_LDISTRIB
  zero_ne_one h := by have := (HOL.Native.REAL_OF_NUM_EQ 0 1).1 h; omega
  inv_mul_cancel := HOL.Native.REAL_MUL_LINV
  inv_zero := HOL.Native.REAL_INV_0
  div_eq_mul_inv := HOL.Native.real_div
  le_refl := HOL.Native.REAL_LE_REFL
  le_trans x y z h h' := HOL.Native.REAL_LE_TRANS x y z ⟨h, h'⟩
  le_antisymm x y h h' := (HOL.Native.REAL_LE_ANTISYM x y).1 ⟨h, h'⟩
  le_total := HOL.Native.REAL_LE_TOTAL
  lt_iff_not_le _ _ := Iff.rfl
  add_le_add_left := HOL.Native.REAL_LE_LADD_IMP
  mul_nonneg x y h h' := HOL.Native.REAL_LE_MUL x y ⟨h, h'⟩
  exists_lub S h h' := HOL.Native.REAL_COMPLETE S ⟨h, h'⟩

namespace CompleteField
variable {R : Type} [_root_.Zero R] [_root_.One R] [_root_.Add R] [_root_.Mul R] [_root_.Neg R]
    [_root_.Sub R] [_root_.Inv R] [_root_.Div R] [_root_.LE R] [_root_.LT R] [CompleteField R]

/-! The classes with which `grind` calculates.  They are not global instances: `R` can have its own. -/

/-- `0`, `1`, `1 + 1`, … -/
def num : Nat → R
  | 0 => 0
  | 1 => 1
  | n + 2 => num (n + 1) + 1
theorem num_succ (n : Nat) : num (n + 1) = (num n + 1 : R) := by
  cases n with
  | zero => exact (zero_add 1).symm
  | succ n => rfl
def npow (x : R) : Nat → R
  | 0 => 1
  | n + 1 => npow x n * x
def int : Int → R
  | .ofNat n => num n
  | .negSucc n => -num (n + 1)
def zpow (x : R) : Int → R
  | .ofNat n => npow x n
  | .negSucc n => (npow x (n + 1))⁻¹

theorem add_zero (x : R) : x + 0 = x := (add_comm x 0).trans (zero_add x)
theorem add_neg_cancel (x : R) : x + -x = 0 := (add_comm x (-x)).trans (neg_add_cancel x)
theorem add_left_cancel {x y z : R} (h : x + y = x + z) : y = z := by
  rw [← zero_add y, ← neg_add_cancel x, add_assoc, h, ← add_assoc, neg_add_cancel, zero_add]
theorem mul_zero (x : R) : x * 0 = 0 := by
  apply add_left_cancel (x := x * 0); rw [← mul_add, add_zero, add_zero]
theorem neg_zero : -(0 : R) = 0 := by rw [← add_zero (-0), neg_add_cancel]
theorem neg_neg (x : R) : - -x = x := add_left_cancel (x := -x) (by rw [add_neg_cancel, neg_add_cancel])
theorem neg_mul (x y : R) : -x * y = -(x * y) := by
  apply add_left_cancel (x := x * y)
  rw [add_neg_cancel, mul_comm x, mul_comm (-x), ← mul_add, add_neg_cancel, mul_zero]
theorem one_ne_zero : (1 : R) ≠ 0 := fun h => zero_ne_one h.symm
theorem inv_one : (1 : R)⁻¹ = 1 := by
  have := inv_mul_cancel (1 : R) one_ne_zero; rwa [mul_comm, one_mul] at this
theorem inv_inv (x : R) : x⁻¹⁻¹ = x := by
  rcases Classical.em (x = 0) with rfl | h
  · rw [inv_zero, inv_zero]
  · have h1 := inv_mul_cancel x h
    have h2 : x⁻¹ ≠ 0 := by intro h0; rw [h0, mul_comm, mul_zero] at h1; exact zero_ne_one h1
    have h3 := inv_mul_cancel _ h2
    rw [← one_mul (x⁻¹⁻¹), mul_comm, ← h1, ← mul_assoc, h3, one_mul]
theorem int_neg (i : Int) : int (-i) = (-int i : R) := by
  match i with
  | .ofNat 0 => exact neg_zero.symm
  | .ofNat (n + 1) => rfl
  | .negSucc n => exact (neg_neg _).symm

@[reducible] def field : Lean.Grind.Field R where
  natCast := ⟨num⟩
  ofNat n := ⟨num n⟩
  nsmul := ⟨fun n x => num n * x⟩
  npow := ⟨npow⟩
  intCast := ⟨int⟩
  zsmul := ⟨fun i x => int i * x⟩
  zpow := ⟨zpow⟩
  add_zero := add_zero
  add_comm := add_comm
  add_assoc := add_assoc
  mul_assoc := mul_assoc
  mul_one x := (mul_comm x 1).trans (one_mul x)
  one_mul := one_mul
  left_distrib := mul_add
  right_distrib x y z := by rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]
  mul_zero := mul_zero
  zero_mul x := (mul_comm 0 x).trans (mul_zero x)
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := num_succ n
  neg_add_cancel := neg_add_cancel
  sub_eq_add_neg := sub_eq_add_neg
  neg_zsmul i x := by
    show int (-i) * x = -(int i * x)
    rw [int_neg, neg_mul]
  intCast_neg := int_neg
  mul_comm := mul_comm
  div_eq_mul_inv := div_eq_mul_inv
  zero_ne_one := zero_ne_one
  inv_zero := inv_zero
  mul_inv_cancel {x} h := (mul_comm _ _).trans (inv_mul_cancel x h)
  zpow_zero _ := rfl
  zpow_succ _ _ := rfl
  zpow_neg x i := by
    match i with
    | .ofNat 0 => exact inv_one.symm
    | .ofNat (n + 1) => rfl
    | .negSucc n => exact (inv_inv _).symm

theorem linearOrder : Std.IsLinearOrder R where
  le_refl := le_refl
  le_trans := le_trans
  le_antisymm := le_antisymm
  le_total := le_total
theorem lawfulLT : Std.LawfulOrderLT R where
  lt_iff x y := by
    rw [lt_iff_not_le]
    exact ⟨fun h => ⟨(le_total x y).resolve_right h, h⟩, fun h => h.2⟩

theorem nonneg_sub {x y : R} : 0 ≤ y + -x ↔ x ≤ y := by
  constructor <;> intro h
  · have := add_le_add_left x _ _ h
    rwa [add_zero, add_comm, add_assoc, neg_add_cancel, add_zero] at this
  · have := add_le_add_left (-x) _ _ h
    rwa [neg_add_cancel, add_comm] at this
theorem zero_le_one : (0 : R) ≤ 1 := by
  rcases le_total (0 : R) 1 with h | h
  · exact h
  · have h' : (0 : R) ≤ -1 := by have := nonneg_sub.2 h; rwa [zero_add] at this
    have := mul_nonneg _ _ h' h'
    rwa [neg_mul, one_mul, neg_neg] at this
theorem mul_pos {x y : R} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  rw [lt_iff_not_le] at *
  intro h
  have hx' := (le_total 0 x).resolve_right hx
  have hy' := (le_total 0 y).resolve_right hy
  have h0 := le_antisymm _ _ h (mul_nonneg x y hx' hy')
  have : y = 0 := by
    have hn : x ≠ 0 := fun h => hx (h ▸ le_refl _)
    rw [← one_mul y, ← inv_mul_cancel x hn, mul_assoc, h0, mul_zero]
  exact hy (this ▸ le_refl _)
theorem pos_sub {x y : R} : 0 < y + -x ↔ x < y := by
  rw [lt_iff_not_le, lt_iff_not_le]
  have : y ≤ x ↔ y + -x ≤ 0 := by
    constructor <;> intro h
    · have := add_le_add_left (-x) _ _ h; rwa [neg_add_cancel, add_comm] at this
    · have := add_le_add_left x _ _ h; rwa [add_zero, add_comm, add_assoc, neg_add_cancel, add_zero] at this
  rw [this]

theorem mul_lt_mul_left {x y z : R} (h : x < y) (hz : 0 < z) : z * x < z * y := by
  have := mul_pos hz (pos_sub.2 h)
  rw [mul_add, mul_comm z (-x), neg_mul, mul_comm x z] at this
  exact pos_sub.1 this
theorem mul_lt_mul_right {x y z : R} (h : x < y) (hz : 0 < z) : x * z < y * z := by
  rw [mul_comm x, mul_comm y]; exact mul_lt_mul_left h hz
theorem zero_lt_one : (0 : R) < 1 :=
  (lt_iff_not_le (0 : R) 1).2 fun h => zero_ne_one (le_antisymm _ _ zero_le_one h)
theorem add_le_right {x y : R} (z : R) : x ≤ y ↔ x + z ≤ y + z := by
  rw [add_comm x, add_comm y]
  refine ⟨add_le_add_left z x y, fun h => ?_⟩
  have := add_le_add_left (-z) _ _ h
  rwa [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at this

theorem orderedRing :
    letI := field (R := R); haveI := linearOrder (R := R)
    Lean.Grind.OrderedRing R :=
  -- these are about the operations of `R`, not those of `field`
  have h₁ := @add_le_right R _ _ _ _ _ _ _ _ _ _ _
  have h₂ := @mul_lt_mul_left R _ _ _ _ _ _ _ _ _ _ _
  have h₃ := @mul_lt_mul_right R _ _ _ _ _ _ _ _ _ _ _
  have h₄ := @zero_lt_one R _ _ _ _ _ _ _ _ _ _ _
  letI := field (R := R); haveI := linearOrder (R := R)
  { add_le_left_iff := h₁, zero_lt_one := h₄, mul_lt_mul_of_pos_left := h₂, mul_lt_mul_of_pos_right := h₃ }
end CompleteField

namespace Reals
/-! `grind` can calculate with the reals of HOL. -/
/-- integers in `ℝ`, for `grind` -/
noncomputable def ofInt : Int → ℝ
  | .ofNat n => n
  | .negSucc n => -((n + 1 : Nat) : ℝ)
theorem ofInt_neg (i : Int) : ofInt (-i) = -ofInt i := by
  match i with
  | .ofNat 0 => exact CompleteField.neg_zero.symm
  | .ofNat (n + 1) => rfl
  | .negSucc n => exact (CompleteField.neg_neg _).symm
/-- integer powers in `ℝ`, for `grind` -/
noncomputable def powInt (x : ℝ) : Int → ℝ
  | .ofNat n => x ^ n
  | .negSucc n => (x ^ (n + 1))⁻¹
theorem pow_zero (x : ℝ) : x ^ 0 = 1 := (HOL.Native.real_pow x).1
theorem pow_succ (x : ℝ) (n : Nat) : x ^ (n + 1) = x ^ n * x :=
  ((HOL.Native.real_pow x).2 n).trans (CompleteField.mul_comm ..)

-- the operations are those of `HOL/Library/Counterparts/Reals.lean`, as `grind` requires
noncomputable instance : Lean.Grind.Field ℝ where
  natCast := inferInstance
  ofNat := inferInstance
  nsmul := ⟨fun n x => (n : ℝ) * x⟩
  npow := inferInstance
  intCast := ⟨ofInt⟩
  zsmul := ⟨fun i x => ofInt i * x⟩
  zpow := ⟨powInt⟩
  add_zero := CompleteField.add_zero
  add_comm := CompleteField.add_comm
  add_assoc := CompleteField.add_assoc
  mul_assoc := CompleteField.mul_assoc
  mul_one x := (CompleteField.mul_comm x 1).trans (CompleteField.one_mul x)
  one_mul := CompleteField.one_mul
  left_distrib := CompleteField.mul_add
  right_distrib x y z := by
    rw [CompleteField.mul_comm, CompleteField.mul_add, CompleteField.mul_comm z x, CompleteField.mul_comm z y]
  mul_zero := CompleteField.mul_zero
  zero_mul x := (CompleteField.mul_comm 0 x).trans (CompleteField.mul_zero x)
  pow_zero := pow_zero
  pow_succ := pow_succ
  ofNat_succ n := (HOL.Native.REAL_OF_NUM_ADD n 1).symm
  neg_add_cancel := CompleteField.neg_add_cancel
  sub_eq_add_neg := CompleteField.sub_eq_add_neg
  neg_zsmul i x := by
    show ofInt (-i) * x = -(ofInt i * x)
    rw [ofInt_neg, CompleteField.neg_mul]
  intCast_neg := ofInt_neg
  mul_comm := CompleteField.mul_comm
  div_eq_mul_inv := CompleteField.div_eq_mul_inv
  zero_ne_one := CompleteField.zero_ne_one
  inv_zero := CompleteField.inv_zero
  mul_inv_cancel {x} h := (CompleteField.mul_comm _ _).trans (CompleteField.inv_mul_cancel x h)
  zpow_zero := pow_zero
  zpow_succ := pow_succ
  zpow_neg x i := by
    match i with
    | .ofNat 0 =>
      show x ^ (0 : Nat) = (x ^ (0 : Nat))⁻¹
      rw [pow_zero, CompleteField.inv_one]
    | .ofNat (n + 1) => rfl
    | .negSucc n => exact (CompleteField.inv_inv _).symm
instance : Std.IsLinearOrder ℝ := CompleteField.linearOrder
instance : Std.LawfulOrderLT ℝ := CompleteField.lawfulLT
instance : Lean.Grind.OrderedRing ℝ where
  add_le_left_iff := CompleteField.add_le_right
  zero_lt_one := CompleteField.zero_lt_one
  mul_lt_mul_of_pos_left := CompleteField.mul_lt_mul_left
  mul_lt_mul_of_pos_right := CompleteField.mul_lt_mul_right
end Reals

/-! ### The port -/

/-- A bijection between `R` and the reals of HOL Light.  Use `RealPort.ofCompleteField` to define it. -/
class RealPort (R : Type) where
  toHol : R → ℝ
  ofHol : ℝ → R
  ofHol_toHol (x : R) : ofHol (toHol x) = x
  toHol_ofHol (x : ℝ) : toHol (ofHol x) = x

/-- The bijection respects the operations. -/
class RealPort.Lawful (R : Type) [_root_.Zero R] [_root_.One R] [_root_.Add R] [_root_.Mul R] [_root_.Neg R]
    [_root_.Sub R] [_root_.Inv R] [_root_.Div R] [_root_.LE R] [_root_.LT R] [RealPort R] : Prop where
  zero : toHol (0 : R) = 0
  one : toHol (1 : R) = 1
  add (x y : R) : toHol (x + y) = toHol x + toHol y
  mul (x y : R) : toHol (x * y) = toHol x * toHol y
  neg (x : R) : toHol (-x) = -toHol x
  sub (x y : R) : toHol (x - y) = toHol x - toHol y
  inv (x : R) : toHol x⁻¹ = (toHol x)⁻¹
  div (x y : R) : toHol (x / y) = toHol x / toHol y
  le (x y : R) : (x ≤ y) = (toHol x ≤ toHol y)
  lt (x y : R) : (x < y) = (toHol x < toHol y)

namespace RealPort
variable {R : Type} [_root_.Zero R] [_root_.One R] [_root_.Add R] [_root_.Mul R] [_root_.Neg R]
    [_root_.Sub R] [_root_.Inv R] [_root_.Div R] [_root_.LE R] [_root_.LT R]
section
variable [CompleteField R]

section
attribute [local instance] CompleteField.field CompleteField.linearOrder CompleteField.lawfulLT CompleteField.orderedRing
theorem isoTo : ∃ f : R → ℝ, ∃ g : ℝ → R, (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) ∧ f 0 = 0 ∧ f 1 = 1 ∧
    (∀ x y, f (x + y) = f x + f y) ∧ (∀ x y, f (x * y) = f x * f y) ∧ (∀ x, f (-x) = -f x) ∧
    (∀ x, f x⁻¹ = (f x)⁻¹) ∧ (∀ x y, f x ≤ f y ↔ x ≤ y) := by
  have hR : Port.Unique.Complete R := CompleteField.exists_lub
  have hH : Port.Unique.Complete ℝ := CompleteField.exists_lub
  exact ⟨Port.Unique.iso hR hH, Port.Unique.iso hH hR, Port.Unique.iso_iso hR hH, Port.Unique.iso_iso hH hR,
    Port.Unique.iso_zero hR hH, Port.Unique.iso_one hR hH, Port.Unique.iso_add hR hH, Port.Unique.iso_mul hR hH,
    Port.Unique.iso_neg hR hH, Port.Unique.iso_inv hR hH, Port.Unique.iso_le hR hH⟩
end

/-- The isomorphism between a complete ordered field and the reals of HOL Light -/
@[reducible] noncomputable def ofCompleteField : RealPort R where
  toHol := Classical.choose (isoTo (R := R))
  ofHol := Classical.choose (Classical.choose_spec (isoTo (R := R)))
  ofHol_toHol := (Classical.choose_spec (Classical.choose_spec (isoTo (R := R)))).1
  toHol_ofHol := (Classical.choose_spec (Classical.choose_spec (isoTo (R := R)))).2.1

theorem lawful_ofCompleteField : @Lawful R _ _ _ _ _ _ _ _ _ _ ofCompleteField := by
  letI : RealPort R := ofCompleteField
  obtain ⟨-, -, zero, one, add, mul, neg, inv, le⟩ :=
    Classical.choose_spec (Classical.choose_spec (isoTo (R := R)))
  exact { zero, one, add, mul, neg, inv
          sub := fun x y => by
            rw [CompleteField.sub_eq_add_neg, CompleteField.sub_eq_add_neg]; exact (add _ _).trans (by rw [neg]; rfl)
          div := fun x y => by
            rw [CompleteField.div_eq_mul_inv, CompleteField.div_eq_mul_inv]; exact (mul _ _).trans (by rw [inv]; rfl)
          le := fun x y => propext (le x y).symm
          lt := fun x y => by
            rw [propext (CompleteField.lt_iff_not_le _ _), propext (CompleteField.lt_iff_not_le _ _)]
            exact congrArg Not (propext (le y x)).symm }

omit [_root_.Zero R] [_root_.One R] [_root_.Add R] [_root_.Mul R] [_root_.Neg R] [_root_.Sub R] [_root_.Inv R]
  [_root_.Div R] [_root_.LE R] [_root_.LT R] [CompleteField R] in
theorem toHol_inj [RealPort R] {x y : R} (h : toHol x = toHol y) : x = y := by
  rw [← ofHol_toHol x, h, ofHol_toHol]
/-- Two ports of a complete ordered field are the same function. -/
theorem eq_of_lawful [p : RealPort R] [Lawful R] : p.toHol = (ofCompleteField : RealPort R).toHol := by
  letI := CompleteField.field (R := R); haveI := CompleteField.linearOrder (R := R)
  haveI := CompleteField.lawfulLT (R := R); haveI := CompleteField.orderedRing (R := R)
  have hR : Port.Unique.Complete R := CompleteField.exists_lub
  have hH : Port.Unique.Complete ℝ := CompleteField.exists_lub
  have h := lawful_ofCompleteField (R := R)
  funext x
  exact (Port.Unique.eq_iso hR hH p.toHol Lawful.add Lawful.one (fun x y h => Lawful.lt x y ▸ h) x).trans
    (Port.Unique.eq_iso hR hH (ofCompleteField : RealPort R).toHol h.add h.one (fun x y h' => h.lt x y ▸ h') x).symm
end

attribute [hol_port] toHol_ofHol ofHol_toHol Lawful.zero Lawful.one Lawful.add Lawful.mul Lawful.neg Lawful.sub
  Lawful.inv Lawful.div Lawful.le Lawful.lt
variable [RealPort R] [Lawful R]
@[hol_port] theorem ge (x y : R) : (x ≥ y) = (toHol x ≥ toHol y) := Lawful.le y x
@[hol_port] theorem gt (x y : R) : (x > y) = (toHol x > toHol y) := Lawful.lt y x
end RealPort

/-! ### Further notation -/

/-- The cast from `Nat` is the usual one. -/
class LawfulCast (R : Type) [_root_.Zero R] [_root_.One R] [_root_.Add R] [NatCast R] : Prop where
  cast_zero : ((0 : Nat) : R) = 0
  cast_succ (n : Nat) : ((n + 1 : Nat) : R) = (n : R) + 1
/-- The numeral `n` is the cast of `n`.  This is not needed for `0` and `1`. -/
class LawfulNumeral (R : Type) (n : Nat) [OfNat R n] [NatCast R] : Prop where
  ofNat_eq_cast : (OfNat.ofNat n : R) = (n : R)
/-- `x ^ n` for natural numbers `n` is the usual power. -/
class LawfulPow (R : Type) [_root_.One R] [_root_.Mul R] [Pow R Nat] : Prop where
  pow_zero (x : R) : x ^ 0 = 1
  pow_succ (x : R) (n : Nat) : x ^ (n + 1) = x ^ n * x
/-- `max` and `min` are the larger and the smaller number. -/
class LawfulMaxMin (R : Type) [_root_.LE R] [_root_.Max R] [_root_.Min R] : Prop where
  max_of_le (x y : R) : x ≤ y → max x y = y
  max_of_ge (x y : R) : y ≤ x → max x y = x
  min_of_le (x y : R) : x ≤ y → min x y = x
  min_of_ge (x y : R) : y ≤ x → min x y = y

namespace RealPort
variable {R : Type} [_root_.Zero R] [_root_.One R] [_root_.Add R] [_root_.Mul R] [_root_.Neg R]
    [_root_.Sub R] [_root_.Inv R] [_root_.Div R] [_root_.LE R] [_root_.LT R] [RealPort R] [Lawful R]

@[hol_port] theorem cast [NatCast R] [LawfulCast R] (n : Nat) : toHol (n : R) = (n : ℝ) := by
  induction n with
  | zero => rw [LawfulCast.cast_zero, Lawful.zero]; rfl
  | succ n ih => rw [LawfulCast.cast_succ, Lawful.add, ih, Lawful.one]; exact HOL.Native.REAL_OF_NUM_ADD n 1
@[hol_port] theorem numeral [NatCast R] [LawfulCast R] (n : Nat) [OfNat R n] [LawfulNumeral R n] :
    toHol (no_index (OfNat.ofNat n) : R) = OfNat.ofNat n := by
  rw [LawfulNumeral.ofNat_eq_cast, cast]; rfl
@[hol_port] theorem pow [Pow R Nat] [LawfulPow R] (x : R) (n : Nat) : toHol (x ^ n) = toHol x ^ n := by
  have h := HOL.Native.real_pow (toHol x)
  induction n with
  | zero => rw [LawfulPow.pow_zero, Lawful.one, h.1]
  | succ n ih => rw [LawfulPow.pow_succ, Lawful.mul, ih, h.2, HOL.Native.REAL_MUL_SYM]
open Classical in
theorem hol_max (x y : ℝ) : max x y = if x ≤ y then y else x := HOL.Native.real_max y x
open Classical in
theorem hol_min (x y : ℝ) : min x y = if x ≤ y then x else y := HOL.Native.real_min x y
@[hol_port] theorem max [_root_.Max R] [_root_.Min R] [LawfulMaxMin R] (x y : R) :
    toHol (Max.max x y) = Max.max (toHol x) (toHol y) := by
  rw [hol_max]; split <;> rename_i h <;> rw [← Lawful.le] at h
  · rw [LawfulMaxMin.max_of_le _ _ h]
  · rw [Lawful.le] at h
    rw [LawfulMaxMin.max_of_ge _ _ (Lawful.le y x ▸ (CompleteField.le_total _ _).resolve_left h)]
@[hol_port] theorem min [_root_.Max R] [_root_.Min R] [LawfulMaxMin R] (x y : R) :
    toHol (Min.min x y) = Min.min (toHol x) (toHol y) := by
  rw [hol_min]; split <;> rename_i h <;> rw [← Lawful.le] at h
  · rw [LawfulMaxMin.min_of_le _ _ h]
  · rw [Lawful.le] at h
    rw [LawfulMaxMin.min_of_ge _ _ (Lawful.le y x ▸ (CompleteField.le_total _ _).resolve_left h)]
end RealPort

/-! ### Types made of reals -/

/-- `B` is `A` with the reals of HOL in the place of other reals: `R → Nat → Prop` corresponds to `ℝ → Nat → Prop`.
The tactic `hol_light` and the command `hol_transfer` replace bound variables of the type `A` by ones of the type `B`.
It is the last instance, `Transfer.same`, that stands for types without reals. -/
class Transfer (A : Type) (B : outParam Type) where
  to : A → B
  of : B → A
  of_to (a : A) : of (to a) = a
  to_of (b : B) : to (of b) = b

namespace Transfer
@[reducible] instance (priority := low) same (A : Type) : Transfer A A := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
@[reducible] instance real (R : Type) [RealPort R] : Transfer R ℝ :=
  ⟨RealPort.toHol, RealPort.ofHol, RealPort.ofHol_toHol, RealPort.toHol_ofHol⟩
@[reducible] instance arrow (A B C D : Type) [s : Transfer A B] [t : Transfer C D] : Transfer (A → C) (B → D) where
  to f := fun x => t.to (f (s.of x))
  of f := fun x => t.of (f (s.to x))
  of_to f := funext fun x => by
    show t.of (t.to (f (s.of (s.to x)))) = f x; rw [s.of_to, t.of_to]
  to_of f := funext fun x => by
    show t.to (t.of (f (s.to (s.of x)))) = f x; rw [s.to_of, t.to_of]
@[reducible] instance prod (A B C D : Type) [s : Transfer A B] [t : Transfer C D] : Transfer (A × C) (B × D) where
  to p := (s.to p.1, t.to p.2)
  of p := (s.of p.1, t.of p.2)
  of_to p := by rw [s.of_to, t.of_to]
  to_of p := by rw [s.to_of, t.to_of]

variable {A B C D : Type}
theorem forall_eq (t : Transfer A B) (P : A → Prop) : (∀ x, P x) = ∀ y, P (t.of y) :=
  propext ⟨fun h _ => h _, fun h x => t.of_to x ▸ h (t.to x)⟩
theorem exists_eq (t : Transfer A B) (P : A → Prop) : (∃ x, P x) = ∃ y, P (t.of y) :=
  propext ⟨fun ⟨x, h⟩ => ⟨t.to x, (t.of_to x).symm ▸ h⟩, fun ⟨_, h⟩ => ⟨_, h⟩⟩
theorem eq_eq (t : Transfer A B) (a b : A) : (a = b) = (t.to a = t.to b) :=
  propext ⟨fun h => h ▸ rfl, fun h => by rw [← t.of_to a, h, t.of_to]⟩
theorem app_eq (s : Transfer A B) (t : Transfer C D) (f : A → C) (a : A) :
    t.to (f a) = (arrow A B C D).to f (s.to a) := by
  show _ = t.to (f (s.of (s.to a))); rw [s.of_to]
theorem cond_eq (t : Transfer A B) (c : Prop) (a b : A) :
    t.to (Export.Cond c a b) = Export.Cond c (t.to a) (t.to b) := by
  unfold Export.Cond; split <;> rfl

/-! The same from the reals of HOL to others -/
theorem forall_eq' (t : Transfer A B) (P : B → Prop) : (∀ y, P y) = ∀ x, P (t.to x) :=
  propext ⟨fun h _ => h _, fun h x => t.to_of x ▸ h (t.of x)⟩
theorem exists_eq' (t : Transfer A B) (P : B → Prop) : (∃ y, P y) = ∃ x, P (t.to x) :=
  propext ⟨fun ⟨x, h⟩ => ⟨t.of x, (t.to_of x).symm ▸ h⟩, fun ⟨_, h⟩ => ⟨_, h⟩⟩
end Transfer
end HOL
