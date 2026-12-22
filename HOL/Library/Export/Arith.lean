import HOL.Library.Export.Common
/- The types and constants of `HOL/Library/Core.lean`, and its theorems up to `grobner.ml`, in Lean; see
`Common.lean`. -/
set_option maxHeartbeats 0 in
open HOL.Library in
run_meta do
  exportAllDecls
  exportGroup ""
  exportShared
