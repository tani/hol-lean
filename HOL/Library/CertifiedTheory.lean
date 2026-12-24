import HOL.Core
/-
The theory of the library is well formed: `HOL.Library.theory_wf : Wf HOL.Library.theory`, checked
by the kernel of Lean, with derivations of the theorems from which the types are defined.

Compiling this module takes about ten minutes, so nothing imports it.  Import it before
`hol_certify` is used for theorems about new constants or types: these come after all declarations
of the library, and would otherwise require this proof in each module.
-/
open Lean Elab Command in
run_cmd do
  let st ← HOL.Frontend.getHol
  liftTermElabM <| HOL.Certify.certifyTheory st.theory st.stored? `HOL.Library
