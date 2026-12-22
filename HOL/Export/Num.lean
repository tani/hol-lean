import HOL.Export.Builtin
/-
The type `num` of `nums.ml` and the first constants of `arith.ml` correspond to `Nat`
and its operations.

Up to `BIT1`, the *definitions* of upstream are proved for the Lean counterparts.  The
constants defined by recursion on `num` from `PRE` on have definitions made up by
`new_recursive_definition`; for them the theorems stored under the names of upstream
(`ADD`, `MULT`, …), which are all that is known about them, are proved instead.
HOL Light is by John Harrison and others; see its LICENSE.
-/
namespace HOL.Export.Num
open Classical (epsilon)

/-! ### Individuals

`IND_SUC` and `IND_0` are chosen by `ε` as in `nums.ml`. -/

noncomputable def IND_SUC : Nat → Nat := epsilon fun f : Nat → Nat =>
  ∃ z, (∀ x1 x2, (f x1 = f x2) = (x1 = x2)) ∧ ∀ x, ¬ f x = z
noncomputable def IND_0 : Nat := epsilon fun z =>
  (∀ x1 x2, (IND_SUC x1 = IND_SUC x2) = (x1 = x2)) ∧ ∀ x, ¬ IND_SUC x = z

theorem ind_spec : (∀ x1 x2, (IND_SUC x1 = IND_SUC x2) = (x1 = x2)) ∧ ∀ x, ¬ IND_SUC x = IND_0 := by
  have h : ∃ z, (∀ x1 x2, (IND_SUC x1 = IND_SUC x2) = (x1 = x2)) ∧ ∀ x, ¬ IND_SUC x = z :=
    Classical.epsilon_spec (p := fun f : Nat → Nat =>
      ∃ z, (∀ x1 x2, (f x1 = f x2) = (x1 = x2)) ∧ ∀ x, ¬ f x = z)
      ⟨Nat.succ, 0, fun _ _ => propext ⟨Nat.succ.inj, congrArg _⟩, Nat.succ_ne_zero⟩
  exact Classical.epsilon_spec h

/-- The inductive predicate `NUM_REP`, as defined by `new_inductive_definition`. -/
def NUM_REP (a : Nat) : Prop := ∀ NUM_REP' : Nat → Prop,
  (∀ a, (a = IND_0 ∨ ∃ i, a = IND_SUC i ∧ NUM_REP' i) → NUM_REP' a) → NUM_REP' a

/-! ### The bijections between `num` and `NUM_REP` -/

noncomputable def dest_num : Nat → Nat
  | 0 => IND_0
  | n + 1 => IND_SUC (dest_num n)
noncomputable def mk_num (r : Nat) : Nat := epsilon fun n => dest_num n = r

theorem dest_num_inj : ∀ {m n : Nat}, dest_num m = dest_num n → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => (ind_spec.2 _ h.symm).elim
  | _ + 1, 0, h => (ind_spec.2 _ h).elim
  | _ + 1, _ + 1, h => congrArg (· + 1) (dest_num_inj ((ind_spec.1 _ _).mp h))

theorem mk_dest (a : Nat) : mk_num (dest_num a) = a :=
  dest_num_inj (Classical.epsilon_spec (p := fun n => dest_num n = dest_num a) ⟨a, rfl⟩)

theorem num_rep_iff (r : Nat) : NUM_REP r ↔ ∃ n, dest_num n = r := by
  refine ⟨fun h => h (fun r => ∃ n, dest_num n = r) fun a ha => ?_, ?_⟩
  · rcases ha with rfl | ⟨i, rfl, n, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨n + 1, rfl⟩
  · rintro ⟨n, rfl⟩ R hR
    induction n with
    | zero => exact hR _ (.inl rfl)
    | succ n ih => exact hR _ (.inr ⟨_, rfl, ih⟩)

theorem dest_mk (r : Nat) : NUM_REP r = (dest_num (mk_num r) = r) :=
  propext <| (num_rep_iff r).trans ⟨fun h => Classical.epsilon_spec h, fun h => ⟨_, h⟩⟩

theorem zero_def : 0 = mk_num IND_0 := (mk_dest 0).symm
theorem suc_def : (fun n => n + 1) = fun n => mk_num (IND_SUC (dest_num n)) :=
  funext fun n => (mk_dest (n + 1)).symm

theorem bit0_def : BIT0 = epsilon fun fn : Nat → Nat =>
    fn (NUMERAL 0) = NUMERAL 0 ∧ ∀ n, fn (n + 1) = fn n + 1 + 1 := by
  have h := Classical.epsilon_spec (p := fun fn : Nat → Nat =>
    fn (NUMERAL 0) = NUMERAL 0 ∧ ∀ n, fn (n + 1) = fn n + 1 + 1)
    ⟨BIT0, rfl, fun n => by simp only [BIT0]; omega⟩
  funext n
  induction n with
  | zero => exact h.1.symm
  | succ n ih => rw [h.2, ← ih]; simp only [BIT0]; omega

end Num

hol_map_type "num" := Nat
hol_map_const "IND_SUC" := Num.IND_SUC using rfl
hol_map_const "IND_0" := Num.IND_0 using rfl
hol_map_const "NUM_REP" := Num.NUM_REP using rfl
hol_map_const "mk_num" := Num.mk_num using Num.mk_dest
hol_map_const "dest_num" := Num.dest_num using Num.dest_mk
hol_map_const "_0" := (0 : Nat) using Num.zero_def
hol_map_const "SUC" := fun n : Nat => n + 1 using Num.suc_def
hol_map_const "NUMERAL" := NUMERAL using (rfl : NUMERAL = fun n => n)
hol_map_const "BIT0" := BIT0 using Num.bit0_def
hol_map_const "BIT1" := BIT1 using (rfl : BIT1 = fun n => BIT0 n + 1)

/-! ### Functions defined by recursion -/

hol_map_const "PRE" := fun n : Nat => n - 1
hol_map_const "+" := fun m n : Nat => m + n
hol_map_const "*" := fun m n : Nat => m * n
hol_map_const "EXP" := fun m n : Nat => m ^ n
hol_map_const "<=" := fun m n : Nat => m ≤ n
hol_map_const "<" := fun m n : Nat => m < n
hol_map_const ">=" := fun m n : Nat => m ≥ n using (rfl : (fun m n : Nat => m ≥ n) = fun m n => n ≤ m)
hol_map_const ">" := fun m n : Nat => m > n using (rfl : (fun m n : Nat => m > n) = fun m n => n < m)
hol_map_const "-" := fun m n : Nat => m - n

namespace Num
theorem PRE : 0 - 1 = 0 ∧ ∀ n : Nat, n + 1 - 1 = n := ⟨rfl, fun _ => rfl⟩
theorem ADD : (∀ n : Nat, 0 + n = n) ∧ ∀ m n : Nat, m + 1 + n = m + n + 1 :=
  ⟨Nat.zero_add, Nat.succ_add⟩
theorem MULT : (∀ n : Nat, 0 * n = 0) ∧ ∀ m n : Nat, (m + 1) * n = m * n + n :=
  ⟨Nat.zero_mul, Nat.succ_mul⟩
theorem EXP : (∀ m : Nat, m ^ 0 = 1) ∧ ∀ m n : Nat, m ^ (n + 1) = m * m ^ n :=
  ⟨Nat.pow_zero, fun _ _ => Nat.pow_succ'⟩
theorem LE : (∀ m : Nat, m ≤ 0 ↔ m = 0) ∧ ∀ m n : Nat, m ≤ n + 1 ↔ m = n + 1 ∨ m ≤ n :=
  ⟨fun _ => Nat.le_zero, fun _ _ => by omega⟩
theorem LT : (∀ m : Nat, m < 0 ↔ False) ∧ ∀ m n : Nat, m < n + 1 ↔ m = n ∨ m < n :=
  ⟨fun _ => ⟨Nat.not_lt_zero _, False.elim⟩, fun _ _ => by omega⟩
theorem SUB : (∀ m : Nat, m - 0 = m) ∧ ∀ m n : Nat, m - (n + 1) = m - n - 1 :=
  ⟨Nat.sub_zero, fun _ _ => rfl⟩
end Num

hol_map_thm "PRE" := Num.PRE
hol_map_thm "ADD" := Num.ADD
hol_map_thm "MULT" := Num.MULT
hol_map_thm "EXP" := Num.EXP
hol_map_thm "LE" := Num.LE
hol_map_thm "LT" := Num.LT
hol_map_thm "SUB" := Num.SUB

end HOL.Export
