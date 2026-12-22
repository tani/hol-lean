import HOL.Frontend.State
import HOL.Proof.Realarith
/-
The theories of HOL Light up to `realarith.ml`.  They are loaded once, when this file is built;
the resulting state is in its `.olean` file.  The operators of arithmetic are for natural
numbers unless types say otherwise, as they are when HOL Light has loaded all of its files.
-/
namespace HOL.Library
open Lean

run_cmd do
  let load : HolM Unit := do
    loadRealarith
    prioritize_num
  let st ← Lean.ofExcept load.exec
  -- the only axioms are those of HOL Light, literally as in `HOL/Spec/Standard.lean`
  let axs := st.theory.decls.reverse.filterMap fun
    | .newAxiom φ => some φ
    | _ => none
  unless axs = [Std.etaAx, Std.selectAx, Std.infinityAx] && st.theory.decls.standard do
    throwError "the theory is not standard"
  Frontend.setHol st

end HOL.Library
