import HOL.Semantics.Extension
import HOL.Kernel.CTerm
import HOL.Library.Export
import HOL.Frontend.Tactic
/-
Audit of the axioms.  The build fails if one of the results or rules below depends
on anything but Lean's three standard axioms `propext`, `Classical.choice` and
`Quot.sound`; in particular if it depends on `sorry` or `native_decide`.
-/

/-! ### The metatheory -/

/-- info: 'HOL.soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.soundness

/-- info: 'HOL.Model.extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Model.extend

/-- info: 'HOL.Agrees.valid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Agrees.valid_iff

/-- info: 'HOL.standard_has_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.standard_has_model

/-- info: 'HOL.consistency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.consistency

/-- info: 'HOL.consistency_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.consistency_F

/-- info: 'HOL.Theory.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Theory.sound

/-! ### Theorems of the kernel, and the functions making them outside the rules -/

/-- info: 'HOL.Thm.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Thm.sound

/-- info: 'HOL.Thm.sound'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Thm.sound'

/-- info: 'HOL.Thm.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Thm.refl

/-- info: 'HOL.Thm.assume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Thm.assume

/-- info: 'HOL.Thm.liftTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Thm.liftTo

/-- info: 'HOL.Thm.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Thm.lift

/-- info: 'HOL.Thm.store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Thm.store

/-- info: 'HOL.Thm.beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Thm.beta

/-- info: 'HOL.Thm.abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Thm.abs

/-- info: 'HOL.Thm.inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Thm.inst

/-- info: 'HOL.Thm.instType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Thm.instType

/-! ### The ten primitive rules, and their variants for a later theory -/

/-- info: 'HOL.Kernel.REFL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Kernel.REFL

/-- info: 'HOL.Kernel.TRANS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Kernel.TRANS

/-- info: 'HOL.Kernel.MK_COMB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Kernel.MK_COMB

/-- info: 'HOL.Kernel.ABS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Kernel.ABS

/-- info: 'HOL.Kernel.BETA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Kernel.BETA

/-- info: 'HOL.Kernel.ASSUME' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Kernel.ASSUME

/-- info: 'HOL.Kernel.EQ_MP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Kernel.EQ_MP

/-- info: 'HOL.Kernel.DEDUCT_ANTISYM_RULE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Kernel.DEDUCT_ANTISYM_RULE

/-- info: 'HOL.Kernel.INST_TYPE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Kernel.INST_TYPE

/-- info: 'HOL.Kernel.INST' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Kernel.INST

/-- info: 'HOL.Kernel.INST_IN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Kernel.INST_IN

/-- info: 'HOL.Kernel.INST_TYPE_IN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Kernel.INST_TYPE_IN

/-- info: 'HOL.Kernel.ABS_IN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Kernel.ABS_IN

/-! ### Certified terms -/

/-- info: 'HOL.CTerm.REFL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.CTerm.REFL

/-- info: 'HOL.CTerm.ASSUME' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.CTerm.ASSUME

/-- info: 'HOL.CTerm.BETA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.CTerm.BETA

/-- info: 'HOL.CTerm.INST' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.CTerm.INST

/-! ### Extending a theory -/

/-- info: 'HOL.Kernel.newType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Kernel.newType

/-- info: 'HOL.Kernel.newConstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Kernel.newConstant

/-- info: 'HOL.Kernel.newAxiom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Kernel.newAxiom

/-- info: 'HOL.Kernel.newBasicDefinition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Kernel.newBasicDefinition

/-- info: 'HOL.Kernel.newBasicTypeDefinition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Kernel.newBasicTypeDefinition

/-! ### Theories -/

/-- info: 'HOL.Theory.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Theory.initial

/-- info: 'HOL.Theory.extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Theory.extend

/-- info: 'HOL.Theory.join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Theory.join

/-! ### Exported theorems

The command `hol_export` and the tactic `hol_light` make this check for each theorem.  For the
theorems of the library it is made here, for some of them, and for all at once. -/

/-- info: HOL.ADD_COMM (m n : Nat) : m + n = n + m -/
#guard_msgs in #check HOL.ADD_COMM
example : ∀ m n : Nat, m + n = n + m := HOL.ADD_COMM

/-- info: 'HOL.ADD_COMM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.ADD_COMM

open HOL.Native in
section
-- theorems.ml
example {A : Type} [Nonempty A] (P Q : A → Prop) : (∀ x, P x ∧ Q x) ↔ (∀ x, P x) ∧ ∀ x, Q x :=
  FORALL_AND_THM P Q
example (p q r : Prop) : (p ∧ q) ∧ r ↔ p ∧ q ∧ r := (CONJ_ASSOC p q r).symm
-- class.ml
example (p : Prop) : p ∨ ¬p := EXCLUDED_MIDDLE p
example {A B : Type} [Nonempty A] [Nonempty B] (P : A → B → Prop) :
    (∀ x, ∃ y, P x y) ↔ ∃ f : A → B, ∀ x, P x (f x) := SKOLEM_THM P
-- pair.ml, nums.ml
example {A B : Type} [Nonempty A] [Nonempty B] (p : A × B) : ∃ x y, p = (x, y) := PAIR_SURJECTIVE p
example (P : Nat → Prop) : (P 0 ∧ ∀ n, P n → P (n + 1)) → ∀ n, P n := num_INDUCTION P
-- arith.ml
example (m n p : Nat) : m * (n + p) = m * n + m * p := LEFT_ADD_DISTRIB m n p
example (m n : Nat) : ¬ n = 0 → m = m / n * n + m % n ∧ m % n < n := DIVISION m n
example (P : Nat → Prop) : (∃ n, P n) ↔ ∃ n, P n ∧ ∀ m, m < n → ¬ P m := num_WOP P
end

/-- info: 'HOL.Native.FORALL_AND_THM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Native.FORALL_AND_THM

/-- info: 'HOL.Native.SKOLEM_THM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Native.SKOLEM_THM

/-- info: 'HOL.Native.DIVISION' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Native.DIVISION

-- all theorems of the library
open Lean in
run_meta do
  let names := (← getEnv).constants.fold (init := []) fun l n _ =>
    if (`HOL.Native).isPrefixOf n then n :: l else l
  if names.length < 5000 then throwError "{names.length}"
  HOL.Export.checkAxioms names
