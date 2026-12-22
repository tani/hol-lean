import HOL.Semantics.Extension
import HOL.Kernel.CTerm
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
