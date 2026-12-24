import HOL.Mathlib.RealClasses
import HOL.Mathlib.Growth
/- The reals of `realax.ml` with the theorems of `realax.ml`, `calc_int.ml` and `realarith.ml`, in Lean;
see `Common.lean`. -/
set_option maxHeartbeats 0 in
run_meta HOL.Library.exportGroup "reals"
