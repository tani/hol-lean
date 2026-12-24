import HOL.Core
/-
`hol_certify`: derivations checked by the kernel of Lean, and proof objects it has to reject.
-/
namespace HOL.Tests.Certify
open Lean Elab Command HOL.Decls

/-! ### Accepted -/

hol_certify TRUTH
example : Derives TRUTH.theory [] (.const "T" .bool) := TRUTH.derivation

-- The theory has the declarations up to the last one used, not the whole library.
example : TRUTH.theory = [.constDef "T"
    (.mkEq (.abs "p" .bool (.var "p" .bool)) (.abs "p" .bool (.var "p" .bool)))] := rfl

hol_certify CONJ_ASSOC as conj
/-- info: 'HOL.Tests.Certify.conj.derivation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms conj.derivation

-- `one` is about a defined type: that the type is not empty is derived as well.
hol_certify one
example : one.theory.tyConsts.contains ("1", 0) = true := by decide +kernel
/-- info: 'HOL.Tests.Certify.one.theory_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one.theory_wf

/-- With soundness, a statement about all models that does not rely on compiled code. -/
theorem one_valid : ∃ φ, ∀ M : Interp, Model one.theory M → Valid M [] φ :=
  ⟨_, fun _ hM => soundness one.theory_wf hM one.derivation⟩

theorem one_model : ∃ M, Model one.theory M :=
  standard_has_model one.theory_wf (by decide +kernel)

-- Hypotheses, and all primitive rules: both substitutions rename bound variables here.
hol_let HYPS := CONJUNCT1 (ASSUME `p /\ q`)
hol_certify HYPS
example : ∃ h, Derives HYPS.theory [h] (.var "p" .bool) := ⟨_, HYPS.derivation⟩

hol_let CAPTURE := INST [`y:A`, `x:A`] (REFL `\y:A. (x:A)`)
hol_certify CAPTURE
example : Derives CAPTURE.theory []
    (.mkEq (.abs "y'" (.var "A") (.var "y" (.var "A"))) (.abs "y'" (.var "A") (.var "y" (.var "A")))) :=
  CAPTURE.derivation

hol_let CLASH := INST_TYPE [`:bool`, `:A`] 
  (REFL (return .abs "x" (.var "A") (.var "x" .bool)))
hol_certify CLASH
example : Derives CLASH.theory []
    (.mkEq (.abs "x'" .bool (.var "x" .bool)) (.abs "x'" .bool (.var "x" .bool))) :=
  CLASH.derivation

/-- error: 'HOL.Tests.Certify.one.theory' has already been declared -/
#guard_msgs in hol_certify one
/-- error: there is no theorem NOPE in HOL Light -/
#guard_msgs in hol_certify NOPE

/-! ### Rejected

The field `prf` of a theorem is data that nothing checks, so it can be replaced. -/

/-- Certify `name` after changing the stored theorems. -/
def tryCertify (name : String) (change : (String → Option Thm) → String → Option Thm) :
    CommandElabM Unit := do
  let st ← HOL.Frontend.getHol
  let before := (← getEnv).constants.map₂.toList.length
  let failed ← liftTermElabM do
    try
      Certify.certify st.theory (change st.stored?) name `HOL.Tests.Certify.forged
      return false
    catch _ => return true
  unless failed do throwError "accepted"
  -- a failure leaves nothing behind
  unless (← getEnv).constants.map₂.toList.length == before do throwError "declarations are left"

/-- Give the theorem `name` another proof. -/
def withProof (name : String) (prf : (String → Option Thm) → Prf) (stored : String → Option Thm) :
    String → Option Thm := fun n =>
  if n == name then (stored n).map fun th => { th with prf := prf stored } else stored n

def prfOf (stored : String → Option Thm) (n : String) : Prf :=
  ((stored n).map (·.prf)).getD (.stored n)

-- the control: the unchanged theorem is accepted
/-- error: accepted -/
#guard_msgs in run_cmd tryCertify "EQ_SYM" id
-- a proof of another theorem
run_cmd tryCertify "EQ_SYM" (withProof "EQ_SYM" fun s => prfOf s "TRUTH")
-- the definition of falsity as a proof of truth: the right theory, a wrong statement
run_cmd tryCertify "TRUTH" (withProof "TRUTH" fun _ => .definition "F")
-- premises that do not fit
run_cmd tryCertify "TRUTH" (withProof "TRUTH" fun s => .trans (prfOf s "TRUTH") (prfOf s "TRUTH"))
-- an ill-typed term, an undeclared constant, an undeclared axiom
run_cmd tryCertify "TRUTH" (withProof "TRUTH" fun _ => .refl (.comb (.var "p" .bool) (.var "p" .bool)))
run_cmd tryCertify "TRUTH" (withProof "TRUTH" fun _ => .refl (.const "nope" .bool))
run_cmd tryCertify "TRUTH" (withProof "TRUTH" fun _ => .ax (.const "T" .bool))
-- a theorem that is not stored, and one that proves itself
run_cmd tryCertify "TRUTH" (withProof "TRUTH" fun _ => .stored "nope")
run_cmd tryCertify "TRUTH" (withProof "TRUTH" fun _ => .stored "TRUTH")
-- abstraction over a variable that is free in a hypothesis
run_cmd tryCertify "HYPS" (withProof "HYPS" fun _ =>
  .abs "p" .bool (.assume (.mkEq (.var "p" .bool) (.var "p" .bool))))
-- the witness of a type definition is missing, or is another theorem
run_cmd tryCertify "one_axiom" fun s n => if n == "new_basic_type_definition:1" then none else s n
run_cmd tryCertify "one_axiom" fun s n => if n == "new_basic_type_definition:1" then s "TRUTH" else s n

/-! ### Axioms

A derivation is relative to the axioms of the theory; `standard` tells whether they are those
of HOL Light.  The theory here has only this axiom. -/

run_cmd do
  let .ok (T, th) := Kernel.newAxiom .initial (.var "p" .bool) | throwError "new_axiom"
  liftTermElabM <|
    Certify.certify T (fun n => if n == "AX" then some th else none) "AX" `HOL.Tests.Certify.AX
example : Derives AX.theory [] (.var "p" .bool) := AX.derivation
example : AX.theory.standard = false := by decide +kernel

end HOL.Tests.Certify
