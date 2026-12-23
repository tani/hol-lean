import HOL.Library.Export.Common
import HOL.Mathlib.Numbers
/- The types and constants up to `recspace.ml`, and the theorems up to there, in Lean; see
`Common.lean`. -/
set_option maxHeartbeats 0 in
open HOL.Library in
run_meta do
  exportDeclsBefore "sum"
  exportGroup ""
