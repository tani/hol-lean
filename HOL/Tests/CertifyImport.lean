import HOL.Tests.Certify
import HOL.Tests.CertifyOther
/-
Modules that certify the same theorems independently can be imported together, and what they
have proved is used again.
-/
namespace HOL.Tests.CertifyImport

example : Decls.Derives Certify.TRUTH.theory [] (.const "T" .bool) := CertifyOther.TRUTH.derivation

hol_certify CONJ_ASSOC
-- the derivation is that of the imported module
open Lean in
run_cmd do
  let value (n : Name) := do return (← getConstInfo n).value? (allowOpaque := true)
  unless (← value ``CONJ_ASSOC.derivation) == (← value ``Certify.conj.derivation) do
    throwError "the theorem has been certified again"

end HOL.Tests.CertifyImport
