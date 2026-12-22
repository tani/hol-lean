import HOL.Frontend.State
import HOL.Proof.Sets_sup
/-
The theories of HOL Light up to `sets.ml`.  They are loaded once, when this file is built;
the resulting state is in its `.olean` file.  The operators of arithmetic are for natural
numbers unless types say otherwise, since `int.ml` ends with `prioritize_num`.
-/
namespace HOL.Library
open Lean

run_cmd do
  let st ← Lean.ofExcept loadSets.exec
  -- the only axioms are those of HOL Light, literally as in `HOL/Spec/Standard.lean`
  let axs := st.theory.decls.reverse.filterMap fun
    | .newAxiom φ => some φ
    | _ => none
  unless axs = [Std.etaAx, Std.selectAx, Std.infinityAx] && st.theory.decls.standard do
    throwError "the theory is not standard"
  Frontend.setHol st

end HOL.Library
