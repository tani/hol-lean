import HOL.Library.Counterparts.Lists
import HOL.Mathlib.Imports

/- The definition of `real` in realax.ml is a quotient, not a new axiom. Replay just
   the field and completeness proofs on that quotient to justify interpreting its
   abstraction and representation functions on Mathlib's ℝ. No theorem in
   HOL.Native is exported until the final interpretation is installed. -/
namespace HOL.Mathlib.Construction
noncomputable section

open HOL.Export in
set_option maxHeartbeats 0 in
run_meta do
  HOL.Library.exportDeclsBefore "real"
  let st ← HOL.Frontend.getHol
  runTrans st.theory st.stored? (fun n => st.stored? (tyWitnessName n)) `HOL.Mathlib.Construction do
    withReader (fun c => { c with autoRoot := `HOL.Mathlib.Construction }) do
      for c in ["real_of_num", "real_neg", "real_add", "real_mul", "real_le", "real_inv", "real_sub"] do
        discard <| constMap c
  let names := ["REAL_ADD_ASSOC", "REAL_ADD_LID", "REAL_ADD_LINV", "REAL_MUL_ASSOC", "REAL_MUL_SYM",
    "REAL_MUL_LID", "REAL_MUL_LINV", "REAL_INV_0", "REAL_ADD_LDISTRIB", "REAL_OF_NUM_EQ",
    "REAL_OF_NUM_ADD", "REAL_OF_NUM_LE", "REAL_LE_REFL", "REAL_LE_TRANS", "REAL_LE_ANTISYM",
    "REAL_LE_TOTAL", "REAL_LE_LADD_IMP", "REAL_LE_MUL", "REAL_COMPLETE"]
  let ths ← names.mapM fun n => do
    let some th := st.stored? n | throwError "Missing realax theorem {n}"
    return (th.store n, `HOL.Mathlib.Construction ++ Lean.Name.mkSimple n)
  exportThms st.theory ths st.stored?

local notation "Q" => Types.real
local instance : _root_.Zero Q := ⟨Const.real_of_num 0⟩
local instance : _root_.One Q := ⟨Const.real_of_num 1⟩
local instance : _root_.Add Q := ⟨Const.real_add⟩
local instance : _root_.Neg Q := ⟨Const.real_neg⟩
local instance : _root_.Mul Q := ⟨Const.real_mul⟩
local instance : _root_.Inv Q := ⟨Const.real_inv⟩
local instance : _root_.LE Q := ⟨Const.real_le⟩

local instance : Field Q := Field.ofMinimalAxioms Q
  (fun x y z => (REAL_ADD_ASSOC x y z).symm) REAL_ADD_LID REAL_ADD_LINV
  (fun x y z => (REAL_MUL_ASSOC x y z).symm) REAL_MUL_SYM REAL_MUL_LID
  (fun x hx => (REAL_MUL_SYM _ _).trans (REAL_MUL_LINV x hx)) REAL_INV_0 REAL_ADD_LDISTRIB
  ⟨0, 1, fun h => Nat.zero_ne_one ((REAL_OF_NUM_EQ 0 1).mp h)⟩

open Classical in
local instance : LinearOrder Q where
  le_refl := REAL_LE_REFL
  le_trans x y z h k := REAL_LE_TRANS x y z ⟨h, k⟩
  le_antisymm x y h k := (REAL_LE_ANTISYM x y).mp ⟨h, k⟩
  le_total := REAL_LE_TOTAL
  toDecidableLE := fun _ _ => propDecidable _

local instance : IsOrderedAddMonoid Q where
  add_le_add_left a b h x := by
    rw [add_comm a, add_comm b]
    exact REAL_LE_LADD_IMP x a b h
local instance : ZeroLEOneClass Q := ⟨(REAL_OF_NUM_LE 0 1).mpr (by decide)⟩
local instance : IsStrictOrderedRing Q := .of_mul_pos fun x y hx hy =>
  lt_of_le_of_ne (REAL_LE_MUL x y ⟨hx.le, hy.le⟩) (mul_ne_zero hx.ne' hy.ne').symm

private theorem lub (s : _root_.Set Q) (hn : s.Nonempty) (hb : BddAbove s) : ∃ x, IsLUB s x := by
  obtain ⟨x, h, k⟩ := REAL_COMPLETE (fun a => a ∈ s) ⟨hn, ⟨hb.choose, fun _ ha => hb.choose_spec ha⟩⟩
  exact ⟨x, fun {_} ha => h _ ha, fun {_} h' => k _ fun _ ha => h' ha⟩

open Classical in
local instance : SupSet Q := ⟨fun s => epsilon (IsLUB s)⟩

private theorem unbounded (s : _root_.Set Q) (h : ¬ BddAbove s) : sSup s = sSup (∅ : _root_.Set Q) := by
  apply congrArg (fun p : Q → Prop => Classical.epsilon p)
  funext x
  apply propext
  exact ⟨fun hx => (h hx.bddAbove).elim, fun hx =>
    (not_le_of_gt (sub_lt_self x zero_lt_one) (isLUB_empty_iff.mp hx _)).elim⟩

local instance : ConditionallyCompleteLinearOrder Q where
  __ := (inferInstance : LinearOrder Q)
  __ := conditionallyCompleteLatticeOfLatticeOfsSup Q
    (fun s hb hn => Classical.epsilon_spec (lub s hn hb))
    (fun ⟨x, hx⟩ => False.elim ((not_le_of_gt (sub_lt_self x zero_lt_one)) (hx _)))
  csSup_of_not_bddAbove := unbounded
  csInf_of_not_bddBelow s h := by
    change sSup (lowerBounds s) = sSup (lowerBounds (∅ : _root_.Set Q))
    rw [show lowerBounds s = ∅ from _root_.Set.not_nonempty_iff_eq_empty.mp h, lowerBounds_empty]
    exact (unbounded _root_.Set.univ (fun ⟨x, hx⟩ => not_le_of_gt (lt_add_one x) (hx trivial))).symm

/-- Used only to interpret the quotient definition and its six lifted operations. -/
def equiv : Q ≃+*o ℝ := ConditionallyCompleteLinearOrderedField.inducedOrderRingIso Q ℝ

theorem of_num (n : ℕ) : (n : ℝ) = equiv (Const.real_of_num n) := by
  induction n with
  | zero => exact (map_zero equiv).symm
  | succ n ih =>
    rw [Nat.cast_succ, ih, ← REAL_OF_NUM_ADD, show Const.real_add = (· + · : Q → Q → Q) from rfl,
      map_add, show Const.real_of_num 1 = (1 : Q) from rfl, map_one]

theorem neg (x : ℝ) : -x = equiv (Const.real_neg (equiv.symm x)) :=
  (congrArg Neg.neg (equiv.apply_symm_apply x)).symm.trans (map_neg equiv _).symm
theorem inv (x : ℝ) : x⁻¹ = equiv (Const.real_inv (equiv.symm x)) :=
  (congrArg Inv.inv (equiv.apply_symm_apply x)).symm.trans (map_inv₀ equiv _).symm
theorem add (x y : ℝ) : x + y = equiv (Const.real_add (equiv.symm x) (equiv.symm y)) := by
  change x + y = equiv (equiv.symm x + equiv.symm y)
  rw [map_add, equiv.apply_symm_apply, equiv.apply_symm_apply]
theorem mul (x y : ℝ) : x * y = equiv (Const.real_mul (equiv.symm x) (equiv.symm y)) := by
  change x * y = equiv (equiv.symm x * equiv.symm y)
  rw [map_mul, equiv.apply_symm_apply, equiv.apply_symm_apply]
theorem le (x y : ℝ) : (x ≤ y) = Const.real_le (equiv.symm x) (equiv.symm y) :=
  propext equiv.symm.map_le_map_iff'.symm

open HOL.Export
abbrev RepSet := HOL.Types.hreal × HOL.Types.hreal → Prop
def mk (r : RepSet) : ℝ := equiv (Const.mk_real r)
def dest (x : ℝ) : RepSet := Const.dest_real (equiv.symm x)

theorem mk_dest (x : ℝ) : mk (dest x) = x := by
  unfold mk dest
  exact (congrArg equiv (abs_rep_sub Types.real.ex (equiv.symm x))).trans
    (equiv.apply_symm_apply x)

theorem dest_mk (r : RepSet) : (∃ x, r = HOL.Const.treal_eq x) = (dest (mk r) = r) := by
  unfold dest mk
  rw [equiv.symm_apply_apply]
  exact rep_abs_sub Types.real.ex r


end
end HOL.Mathlib.Construction
