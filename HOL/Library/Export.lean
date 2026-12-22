import HOL.Library.Core
import HOL.Frontend.Commands
/-
The theorems of `HOL/Library/Core.lean` up to `realarith.ml` as Lean theorems: `ADD_SYM` becomes
`HOL.Native.ADD_SYM (m n : Nat) : m + n = n + m`, and so on.  They are proved by the
translation of their HOL proofs, down to HOL Light's axioms and definitions, for which
`HOL/Export` has Lean proofs.

Constants without a counterpart in Lean are defined here as `HOL.Const.«name»`.

The theorems of `real.ml`, `calc_rat.ml` and `int.ml` are left out for now: the proofs by `REAL_ARITH`
contain formulas so large that the translation of all of them takes more than 13 GB of memory.  Single
ones can be exported with `hol_export`.

Exports in later files, and the tactic `hol_light`, use the theorems translated here.
-/
namespace HOL.Library
open Lean Elab Export

/-- Is this the name of an ML toplevel value?  Others, such as `TAUT.pth`, belong to a rule. -/
def isPublic (n : String) : Bool := n.all fun c => c.isAlphanum || c == '_' || c == '\''

/-- The modules whose theorems are not exported here -/
def notExported : List Name :=
  [`HOL.Proof.Real, `HOL.Proof.Calc_rat, `HOL.Proof.Smt_arith,
   `HOL.Proof.Int, `HOL.Proof.Int_divides, `HOL.Proof.Int_num]

set_option maxHeartbeats 0 in
run_meta do
  let st ← Frontend.getHol
  let env ← getEnv
  let fromModule (n : String) : Name :=
    ((env.getModuleIdxFor? (`HOL ++ .mkSimple n)).bind (env.header.moduleNames[·]?)).getD .anonymous
  let stored := st.stored?
  exportDecls st.theory stored
  let l := st.theorems.toList.filter fun (n, th) => isPublic n && (hyp th).isEmpty &&
    !notExported.contains (fromModule n)
  exportThms st.theory (l.map fun (n, th) => (th.store n, `HOL.Native ++ .mkSimple n)) stored

end HOL.Library

/-- Addition is commutative: the theorem `ADD_SYM` of `arith.ml`, proved there from the axioms
of HOL Light, here about the natural numbers of Lean. -/
hol_export ADD_SYM as HOL.ADD_COMM
