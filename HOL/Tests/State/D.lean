import HOL.Tests.State.A
import HOL.Tests.State.C
/-
For `HOL/Tests/State.lean`: the declarations of one module, a theorem of another one, and a
theorem that uses both.
-/
hol_prove TWICE_SHARED : `!n. twice (n + 0) = twice (0 + n)` by REWRITE_TAC[SHARED]
hol_export TWICE_SHARED as HOL.Tests.State.twice_shared
-- `SHARED` has been translated in the other module too, under the same name
example : ∀ n, HOL.Const.twice (n + 0) = HOL.Const.twice (0 + n) := HOL.Tests.State.twice_shared
/-- info: |- forall m n. twice (m + n) = twice m + twice n -/
#guard_msgs in hol_thm TWICE_ADD
/-- info: `a <+> b <+> c` : num -/
#guard_msgs in hol_check `a <+> b <+> c`

-- all theorems belong to the present theory, as one object
open Lean in
run_cmd do
  let st ← HOL.Frontend.getHol
  unless st.theory.decls.standard do throwError "standard"
  unless st.theorems.size = 3189 do throwError "{st.theorems.size}"
  for (n, th) in st.theorems do
    unless th.thy.size = st.theory.size do throwError n
