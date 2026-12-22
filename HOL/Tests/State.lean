import HOL.Tests.State.D
import HOL.Tests.State.B
/-
Importing modules that extend the state in different ways, which is an error when the state
is used.  `HOL/Tests/State/D.lean` and `HOL/Tests/State2.lean` have other cases.
-/

/-- error: incompatible HOL Light states: the modules HOL.Tests.State.A and HOL.Tests.State.B are imported, both of them make declarations, and neither imports the other -/
#guard_msgs in hol_thm ADD_SYM

-- everything else works
example : ∀ n, HOL.Const.twice (n + 0) = HOL.Const.twice (0 + n) := HOL.Tests.State.twice_shared
example : ∀ n, n + 0 = 0 + n := HOL.Tests.State.shared_c
/-- info: 'HOL.Tests.State.twice_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HOL.Tests.State.twice_shared
