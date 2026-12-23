import HOL.Frontend.State
import HOL.Proof.Define
/-
All theories of the core of HOL Light, i.e. all files that its `hol_lib.ml` loads, in that order; the
last is `define.ml`.  They are loaded once, when this file is built; the
resulting state is in its `.olean` file.  The operators of arithmetic are for natural
numbers unless types say otherwise, since `iterate.ml` ends with `prioritize_num`.

One setting differs from upstream: `unicode_identifiers`, so that quotations can mention variables of Lean
such as `α` and `n₁`.
-/
namespace HOL.Library
open Lean

run_cmd do
  let st ← Lean.ofExcept loadDefine.exec
  -- the only axioms are those of HOL Light, literally as in `HOL/Spec/Standard.lean`
  let axs := st.theory.decls.reverse.filterMap fun
    | .newAxiom φ => some φ
    | _ => none
  unless axs = [Std.etaAx, Std.selectAx, Std.infinityAx] && st.theory.decls.standard do
    throwError "the theory is not standard"
  Frontend.setHol { st with unicode_identifiers := true }

end HOL.Library
