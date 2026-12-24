import HOL.ExportEligible
import HOL.Library.Export
import HOL.Frontend.Commands

/- Check the dictionary, the dependencies and all stored proofs of the library when this module is
   compiled: `lake build LibraryAudit`. It is not a default target. -/
namespace HOL.Export
open Lean Elab Command Schedule

run_cmd do
  let st ← HOL.Frontend.getHol
  let store := st.stored?
  let mut keys : List String := []
  for (n, _) in st.theorems do
    keys := n :: keys
  for (n, t) in st.thm_tables do
    for i in [0:t.full.size] do
      keys := s!"{n}#{i}" :: keys
  let roots := st.theorems.keys.filter HOL.Library.isPublic
  let mut deps : Std.HashMap String (List String) := {}
  let mut positions : Std.HashMap String Nat := {}
  for (k, i) in keys.zipIdx do
    let some th := store k | throwError "missing stored theorem {k}"
    deps := deps.insert k (storedNames (linearize th.prf))
    positions := positions.insert k i
  -- Each layer contains the nodes whose dependencies are in earlier ones.
  let mut ranking : Std.HashMap String Nat := {}
  let mut pending := keys
  let mut layer := 0
  while !pending.isEmpty do
    let (ready, rest) := pending.partition fun n => (deps[n]?.getD []).all ranking.contains
    if ready.isEmpty then
      throwError "source proof dependency graph is cyclic or incomplete ({pending.length} nodes)"
    layer := layer + 1
    for n in ready do
      ranking := ranking.insert n layer
    pending := rest
  let env ← getEnv
  match ← liftTermElabM <| checkLibrary env st.theory store keys.toArray roots
      (fun n => ranking[n]?.getD 0) (positions[·]?) with
  | .error e => throwError "library audit failed: {e}"
  | .ok c => logInfo m!"validated {roots.length} public proofs and {c.dag.vertices.length} stored theorems"

end HOL.Export
