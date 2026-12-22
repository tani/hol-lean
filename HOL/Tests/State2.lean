import HOL.Tests.State.C
import HOL.Tests.State.E
/- Two theorems with the same name from modules that do not know each other. -/

/-- error: incompatible HOL Light states: different theorems with the name SHARED are in the imported modules HOL.Tests.State.C and HOL.Tests.State.E -/
#guard_msgs in hol_thm ADD_SYM
