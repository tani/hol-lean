import HOL.Port
/- The port for other reals, see `HOL/Port/Real.lean`: goals about a type that is only known to be a complete ordered
field, and a type of its own that takes the place of the reals of another library. -/
namespace HOL.Tests.Port
variable {R : Type} [_root_.Zero R] [_root_.One R] [_root_.Add R] [_root_.Mul R] [_root_.Neg R]
    [_root_.Sub R] [_root_.Inv R] [_root_.Div R] [_root_.LE R] [_root_.LT R] [RealPort R] [RealPort.Lawful R]

example (x y : R) : x + y = y + x := by hol_light "REAL_ARITH_TAC"
example (x y z : R) (h : x ≤ y) : x + z ≤ y + z := by hol_light "ASM_REAL_ARITH_TAC" using h
example : ∀ x y : R, 0 < x → 0 < y → 0 < x * y := by hol_light "MESON_TAC[REAL_LT_MUL]"
example (a b c : R) (h : a ≠ 0) : a * b = a * c → b = c := by hol_light "ASM_MESON_TAC[REAL_EQ_MUL_LCANCEL]" using h
example : ∀ x : R, ∃ y, x < y := by hol_light "GEN_TAC THEN EXISTS_TAC `x + &1` THEN REAL_ARITH_TAC"
example (f : R → R) (h : ∀ x, f x = x + 1) : f (f 0) = 1 + 1 := by
  hol_light "ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC" using h
example : ∀ P : R → Prop, (∃ x, P x) ∧ (∃ M, ∀ x, P x → x ≤ M) →
    ∃ M, (∀ x, P x → x ≤ M) ∧ ∀ M', (∀ x, P x → x ≤ M') → M ≤ M' := by
  hol_light "MATCH_ACCEPT_TAC REAL_COMPLETE"
example : (fun x : R => x + 1) = fun x => 1 + x := by hol_light "REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC"
example (g : R → Nat) (x y : R) (h : x - y = 0) : g x = g y := by
  hol_light "ASM_MESON_TAC[REAL_SUB_0]" using h
example (x : R) (p : Prop) [Decidable p] : (if p then x else x) = x := by hol_light "REWRITE_TAC[COND_ID]"
/-- error: hol_light: REAL_ARITH `x <= y`: linear_ineqs: no contradiction
The HOL goal is
`x <= y`
The tactic also failed for the goal
`t x y` -/
#guard_msgs in
example (x y : R) : x ≤ y := by hol_light "REAL_ARITH_TAC"

-- an operation that nothing is known about, on a type with elements
example {A : Type} [_root_.Add A] (x y : A) : x + y = x + y := by hol_light "REFL_TAC"

open scoped Reals
/-! ### The notation for the reals of HOL -/
example (x y : ℝ) (h : 0 < x) : x * 2 + y / 1 ≥ y - x := by hol_light "ASM_REAL_ARITH_TAC" using h
example (x y : ℝ) : HOL.Const.real_add x y = y + x := by hol_light "REAL_ARITH_TAC"
example (x y : ℝ) : (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by grind
example (x : ℝ) (h : x ≠ 0) : x⁻¹ * x = 1 := by grind
example (x y : ℝ) (h : x < y) : 2 * x < x + y := by grind
example (x y : ℝ) : x + y = y + x := HOL.Native.REAL_ADD_SYM x y

/-! ### Another type of reals -/
structure Num where
  val : ℝ
namespace Num
theorem ext {x y : Num} (h : x.val = y.val) : x = y := by cases x; cases y; exact congrArg _ h
noncomputable instance : _root_.Zero Num := ⟨⟨0⟩⟩
noncomputable instance : _root_.One Num := ⟨⟨1⟩⟩
noncomputable instance : NatCast Num := ⟨fun n => ⟨n⟩⟩
noncomputable instance (n : Nat) : OfNat Num (n + 2) := ⟨⟨OfNat.ofNat (n + 2)⟩⟩
noncomputable instance : _root_.Add Num := ⟨fun x y => ⟨x.val + y.val⟩⟩
noncomputable instance : _root_.Mul Num := ⟨fun x y => ⟨x.val * y.val⟩⟩
noncomputable instance : _root_.Neg Num := ⟨fun x => ⟨-x.val⟩⟩
noncomputable instance : _root_.Sub Num := ⟨fun x y => ⟨x.val - y.val⟩⟩
noncomputable instance : _root_.Inv Num := ⟨fun x => ⟨x.val⁻¹⟩⟩
noncomputable instance : _root_.Div Num := ⟨fun x y => ⟨x.val / y.val⟩⟩
noncomputable instance : Pow Num Nat := ⟨fun x n => ⟨x.val ^ n⟩⟩
noncomputable instance : _root_.Max Num := ⟨fun x y => ⟨max x.val y.val⟩⟩
noncomputable instance : _root_.Min Num := ⟨fun x y => ⟨min x.val y.val⟩⟩
instance : _root_.LE Num := ⟨fun x y => x.val ≤ y.val⟩
instance : _root_.LT Num := ⟨fun x y => x.val < y.val⟩

instance : CompleteField Num where
  add_comm _ _ := ext (CompleteField.add_comm (R := ℝ) ..)
  add_assoc _ _ _ := ext (CompleteField.add_assoc (R := ℝ) ..)
  zero_add _ := ext (CompleteField.zero_add (R := ℝ) _)
  neg_add_cancel _ := ext (CompleteField.neg_add_cancel (R := ℝ) _)
  sub_eq_add_neg _ _ := ext (CompleteField.sub_eq_add_neg (R := ℝ) ..)
  mul_comm _ _ := ext (CompleteField.mul_comm (R := ℝ) ..)
  mul_assoc _ _ _ := ext (CompleteField.mul_assoc (R := ℝ) ..)
  one_mul _ := ext (CompleteField.one_mul (R := ℝ) _)
  mul_add _ _ _ := ext (CompleteField.mul_add (R := ℝ) ..)
  zero_ne_one h := CompleteField.zero_ne_one (R := ℝ) (congrArg val h)
  inv_mul_cancel _ h := ext (CompleteField.inv_mul_cancel (R := ℝ) _ fun e => h (ext e))
  inv_zero := ext (CompleteField.inv_zero (R := ℝ))
  div_eq_mul_inv _ _ := ext (CompleteField.div_eq_mul_inv (R := ℝ) ..)
  le_refl _ := CompleteField.le_refl (R := ℝ) _
  le_trans _ _ _ := CompleteField.le_trans (R := ℝ) _ _ _
  le_antisymm _ _ h h' := ext (CompleteField.le_antisymm (R := ℝ) _ _ h h')
  le_total _ _ := CompleteField.le_total (R := ℝ) ..
  lt_iff_not_le _ _ := CompleteField.lt_iff_not_le (R := ℝ) ..
  add_le_add_left _ _ _ := CompleteField.add_le_add_left (R := ℝ) _ _ _
  mul_nonneg _ _ := CompleteField.mul_nonneg (R := ℝ) _ _
  exists_lub S := fun ⟨x, h⟩ ⟨M, h'⟩ => by
    obtain ⟨L, h₁, h₂⟩ := CompleteField.exists_lub (R := ℝ) (fun x => S ⟨x⟩) ⟨x.val, h⟩ ⟨M.val, fun x h => h' ⟨x⟩ h⟩
    exact ⟨⟨L⟩, fun x h => h₁ x.val h, fun M h => h₂ M.val fun x h' => h ⟨x⟩ h'⟩

noncomputable instance : RealPort Num := .ofCompleteField
instance : RealPort.Lawful Num := RealPort.lawful_ofCompleteField
instance : LawfulCast Num := ⟨rfl, fun n => ext (HOL.Native.REAL_OF_NUM_ADD n 1).symm⟩
instance (n : Nat) : LawfulNumeral Num (n + 2) := ⟨rfl⟩
instance : LawfulPow Num :=
  ⟨fun x => ext (HOL.Native.real_pow x.val).1,
   fun x n => ext (((HOL.Native.real_pow x.val).2 n).trans (CompleteField.mul_comm ..))⟩
instance : LawfulMaxMin Num where
  max_of_le _ _ h := ext ((RealPort.hol_max _ _).trans (ite_eq_left h))
  max_of_ge x y h := ext <| by
    show max x.val y.val = x.val
    rw [RealPort.hol_max]; split
    · exact CompleteField.le_antisymm _ _ h ‹_›
    · rfl
  min_of_le _ _ h := ext ((RealPort.hol_min _ _).trans (ite_eq_left h))
  min_of_ge x y h := ext <| by
    show min x.val y.val = y.val
    rw [RealPort.hol_min]; split
    · exact CompleteField.le_antisymm _ _ ‹_› h
    · rfl

/-- a function without a class of its own -/
noncomputable def abs (x : Num) : Num := ⟨HOL.Const.real_abs x.val⟩
@[hol_port] theorem toHol_abs (x : Num) : RealPort.toHol x.abs = HOL.Const.real_abs (RealPort.toHol x) := by
  have h := HOL.Native.real_abs (RealPort.toHol x)
  rw [h]
  split <;> rename_i h <;>
    rw [show (0 : ℝ) = RealPort.toHol (0 : Num) from RealPort.Lawful.zero.symm, ← RealPort.Lawful.le] at h
  · exact congrArg _ (ext ((HOL.Native.real_abs x.val).trans (ite_eq_left h)))
  · rw [← RealPort.Lawful.neg]
    exact congrArg _ (ext ((HOL.Native.real_abs x.val).trans (ite_eq_right h)))
end Num

example (x y : Num) (h : 0 < x) : x * 2 + y / 1 ≥ y - x := by hol_light "ASM_REAL_ARITH_TAC" using h
example (x y : Num) : (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by hol_light "CONV_TAC REAL_RING"
example (x y : Num) : max x y + min x y = x + y := by hol_light "REAL_ARITH_TAC"
example (x y z : Num) : (x - z).abs ≤ (x - y).abs + (y - z).abs := by hol_light "REAL_ARITH_TAC"
example : ∀ x : Num, ∃ n : Nat, x < n := by hol_light "MESON_TAC[REAL_ARCH_LT]"

-- types made of the reals with `→` and `×`
example (f : Num × Num → Num) (h : ∀ x y, f (x, y) = x + y) : f (1, 2) = f (2, 1) := by
  hol_light "ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC" using h
example (p : Num × Num) : ∃ x y, p = (x, y) := by hol_light "MESON_TAC[PAIR_SURJECTIVE]"

hol_transfer Num : REAL_LE_MUL REAL_COMPLETE REAL_ABS_TRIANGLE REAL_BOUNDS_LT REAL_WLOG_LE real_max real_sgn
  REAL_LE_POW2

/-- info: REAL_COMPLETE : ∀ (P : Num → Prop),
  ((∃ x, P x) ∧ ∃ M, ∀ (x : Num), P x → x ≤ M) →
    ∃ M, (∀ (x : Num), P x → x ≤ M) ∧ ∀ (M' : Num), (∀ (x : Num), P x → x ≤ M') → M ≤ M' -/
#guard_msgs in #check @REAL_COMPLETE
/-- info: REAL_ABS_TRIANGLE : ∀ (x y : Num), (x + y).abs ≤ x.abs + y.abs -/
#guard_msgs in #check @REAL_ABS_TRIANGLE
/-- info: REAL_BOUNDS_LT : ∀ (x k : Num), -k < x ∧ x < k ↔ x.abs < k -/
#guard_msgs in #check @REAL_BOUNDS_LT
/-- info: REAL_WLOG_LE : ∀ (P : Num → Num → Prop),
  ((∀ (x y : Num), P x y ↔ P y x) ∧ ∀ (x y : Num), x ≤ y → P x y) → ∀ (x y : Num), P x y -/
#guard_msgs in #check @REAL_WLOG_LE
/-- info: real_max : ∀ (n m : Num), max m n = if m ≤ n then n else m -/
#guard_msgs in #check @Port.real_max
/-- info: REAL_LE_POW2 : ∀ (n : Nat), 1 ≤ 2 ^ n -/
#guard_msgs in #check @REAL_LE_POW2
-- a function without a counterpart
/-- info: real_sgn : ∀ (x : Num),
  Const.real_sgn (RealPort.toHol x) = RealPort.toHol (if 0 < x then 1 else if x < 0 then -1 else 0) -/
#guard_msgs in #check @Port.real_sgn
/-- info: 'HOL.Tests.Port.REAL_COMPLETE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms REAL_COMPLETE

/-- error: hol_transfer: there is no theorem HOL.Native.NO_SUCH_THEOREM -/
#guard_msgs in hol_transfer Num : NO_SUCH_THEOREM
-- a command that fails declares nothing
/-- error: hol_transfer: there is no theorem HOL.Native.NO_SUCH_THEOREM -/
#guard_msgs in hol_transfer Num : REAL_LT_MUL NO_SUCH_THEOREM
/-- error: Unknown identifier `HOL.Tests.Port.REAL_LT_MUL` -/
#guard_msgs in #check HOL.Tests.Port.REAL_LT_MUL
/-- error: hol_transfer: no instance of `HOL.RealPort` for Nat -/
#guard_msgs in hol_transfer Nat : REAL_LE_MUL
/-- error: hol_transfer: no instance of `HOL.RealPort` for Num × Num -/
#guard_msgs in hol_transfer (Num × Num) : REAL_LE_MUL

-- A bijection alone does not provide any order laws.
structure Bare where
  val : ℝ
instance : RealPort Bare where
  toHol := Bare.val
  ofHol := Bare.mk
  ofHol_toHol := by intro x; cases x; rfl
  toHol_ofHol := by intro x; rfl

namespace Bare
hol_transfer Bare : REAL_LE_TOTAL REAL_ABS_TRIANGLE
example (x y : Bare) : RealPort.toHol x ≤ RealPort.toHol y ∨ RealPort.toHol y ≤ RealPort.toHol x :=
  REAL_LE_TOTAL x y
example (x y : Bare) :
    HOL.Const.real_abs (RealPort.toHol x + RealPort.toHol y) ≤
      HOL.Const.real_abs (RealPort.toHol x) + HOL.Const.real_abs (RealPort.toHol y) :=
  REAL_ABS_TRIANGLE x y

noncomputable def neg (x : Bare) : Bare := ⟨-x.val⟩
@[hol_port] axiom bad_neg (x : Bare) : RealPort.toHol x.neg = -RealPort.toHol x

/-- error: HOL Light cannot use code that depends on the Lean axiom 'HOL.Tests.Port.Bare.bad_neg' -/
#guard_msgs in hol_transfer Bare : REAL_LT_TOTAL REAL_NEG_NEG
/-- error: Unknown constant `HOL.Tests.Port.Bare.REAL_LT_TOTAL` -/
#guard_msgs in #check HOL.Tests.Port.Bare.REAL_LT_TOTAL
-- so the theorem can still be transferred
hol_transfer Bare : REAL_LT_TOTAL
end Bare
end HOL.Tests.Port
