import HOL.Tests.Export
/- Translations and automatic definitions made in another module are used again. -/
namespace HOL.Tests.Export2
open Lean Elab Command
open HOL.Std HOL.Kernel HOL.Term HOL.Export HOL.Tests.Rules HOL.Tests.Export

run_cmd do
  let some th := st "TWICE" | throwError "TWICE"
  exportM (pure (th.store "TWICE")) `twice st
example (p q : Prop) : (p → p) ∧ (q → q) := twice p q
run_cmd exportM (do defn (← T₂') "K-I") `KI_def
run_cmd exportM (do return (← T₂).2.2.2) `rep_abs stored₂

-- nothing has been translated or defined twice
#guard_msgs in run_cmd do
  let env ← getEnv
  for n in [`HOL.Theorem.TWICE_1, `HOL.Theorem.IMP_REFL_1, `HOL.Const.dest_pr_1, `HOL.Types.pr_1,
      `HOL.Const ++ .mkSimple "K-I_1"] do
    if env.contains n then throwError "{n} is declared"
  unless env.contains (`HOL.Const ++ .mkSimple "K-I") do throwError "K-I"

end HOL.Tests.Export2
