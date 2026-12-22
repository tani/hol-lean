import HOL.Library.Export.Arith
/- The theorems of `realax.ml`, `calc_int.ml` and `realarith.ml` in Lean; see `Common.lean`. -/
set_option maxHeartbeats 0 in
open HOL.Library in
run_meta exportGroup "reals"
