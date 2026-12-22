import HOL.Frontend.State
import HOL.Proof.Grobner
/-
The theories of HOL Light up to `grobner.ml`.  They are loaded once, when this file is built;
the resulting state is in its `.olean` file.
-/
namespace HOL.Library
open Lean

run_cmd do
  let st ← Lean.ofExcept loadGrobner.exec
  -- the only axioms are those of HOL Light, literally as in `HOL/Spec/Standard.lean`
  let axs := st.theory.decls.reverse.filterMap fun
    | .newAxiom φ => some φ
    | _ => none
  unless axs = [Std.etaAx, Std.selectAx, Std.infinityAx] && st.theory.decls.standard do
    throwError "the theory is not standard"
  Frontend.setHol st

end HOL.Library
