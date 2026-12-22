import HOL.Proof.Fusion
import Lean.Elab.Command
/-
Commands for files that are transcribed from theory files of HOL Light, i.e. files
whose toplevel phrases change the state or prove theorems.

  hol_thm AND_DEF := new_basic_definition hol!`...`
  hol_thm CONJ_ASSOC := prove (hol!`...`, ...)
  hol_thm (th1, th2) := new_basic_type_definition ...
  hol_thm (th1, th2, th3) := new_inductive_definition ...
  hol_thms [th1, th2, th3, th4] := (CONJUNCTS ∘ prove) (hol!`...`, ...)
  hol_step parse_as_infix ("+", (16, "right"))
  hol_load loadArith

`hol_thm NAME := e` stands for `let NAME = e;;`.  It defines the Lean function
`NAME : HolM Thm`, which fetches the theorem from the state, so that later proofs can
refer to it as upstream.  `hol_thms [A, B, ...] := e`, for `let [A; B; ...] = e;;`, takes a
list of theorems of that length, `HolM (List Thm)`.  `hol_step e` stands for a phrase `e;;` without a value that
is needed later.  Neither runs anything: `hol_load f` defines `f : HolM Unit`, which
runs, in their order, all steps since the last `hol_load` or the beginning of the file.
The single steps with their names are in the list `f.steps`.
-/
namespace HOL.Script
open Lean Elab Command

/-- The functions for the steps of the current file that are not yet loaded. -/
initialize stepsExt : EnvExtension (Array Name) ← registerEnvExtension (pure #[])

/-- Add a step, the function `n` in the current namespace. -/
def addStep (n : Name) : CommandElabM Unit := do
  let n := (← getCurrNamespace) ++ n
  modifyEnv fun env => stepsExt.modifyState env (·.push n)

/-- `let NAME = e;;` -/
syntax (name := holThm) (docComment)? "hol_thm " ident " := " term : command
/-- `let NAME1,NAME2 = e;;` -/
syntax (name := holThm2) (docComment)? "hol_thm " "(" ident ", " ident ")" " := " term : command
/-- `let NAME1,NAME2,NAME3 = e;;` -/
syntax (name := holThm3) (docComment)?
  "hol_thm " "(" ident ", " ident ", " ident ")" " := " term : command
/-- `let [NAME1; ...; NAMEn] = e;;` -/
syntax (name := holThms) (docComment)? "hol_thms " "[" ident,+ "]" " := " term : command
/-- `e;;` -/
syntax (name := holStep) "hol_step " term : command
/-- Define the function that runs the preceding steps. -/
syntax (name := holLoad) (docComment)? "hol_load " ident : command

/-- `let [name1; ...] = ...;;` at toplevel. -/
def define_thms (names : List String) (ths : HolM (List Thm)) : HolM Unit := do
  let ths ← tryCatch ths fun e => failwith s!"{names.headD ""}: {e}"
  unless ths.length = names.length do failwith s!"{names.headD ""}: Match_failure"
  for (n, th) in names.zip ths do save_thm n th

private def nameLit (n : Ident) : TSyntax `term := quote n.getId.toString

elab_rules : command
  | `($[$doc:docComment]? hol_thm $n:ident := $e:term) => do
    let step := mkIdentFrom n (n.getId ++ `load)
    elabCommand (← `($[$doc:docComment]? def $n : HolM Thm := thm $(nameLit n)))
    elabCommand (← `(def $step : HolM Unit := define_thm $(nameLit n) $e))
    addStep step.getId
  | `($[$doc:docComment]? hol_thm ($n:ident, $m:ident) := $e:term) => do
    let step := mkIdentFrom n (n.getId ++ `load)
    elabCommand (← `($[$doc:docComment]? def $n : HolM Thm := thm $(nameLit n)))
    elabCommand (← `($[$doc:docComment]? def $m : HolM Thm := thm $(nameLit m)))
    elabCommand (← `(def $step : HolM Unit := define_thm2 $(nameLit n) $(nameLit m) $e))
    addStep step.getId
  | `($[$doc:docComment]? hol_thm ($n:ident, $m:ident, $k:ident) := $e:term) => do
    let step := mkIdentFrom n (n.getId ++ `load)
    for n in [n, m, k] do
      elabCommand (← `($[$doc:docComment]? def $n : HolM Thm := thm $(nameLit n)))
    elabCommand (← `(def $step : HolM Unit :=
      define_thm3 $(nameLit n) $(nameLit m) $(nameLit k) $e))
    addStep step.getId
  | `($[$doc:docComment]? hol_thms [$ns:ident,*] := $e:term) => do
    let ns := ns.getElems
    let n := ns[0]!
    let step := mkIdentFrom n (n.getId ++ `load)
    for n in ns do
      elabCommand (← `($[$doc:docComment]? def $n : HolM Thm := thm $(nameLit n)))
    elabCommand (← `(def $step : HolM Unit := define_thms [$(ns.map nameLit),*] $e))
    addStep step.getId
  | `(hol_step $e:term) => do
    let n := Name.mkSimple s!"step{(← getRef).getPos?.getD 0 |>.byteIdx}" ++ `load
    elabCommand (← `(def $(mkIdent n) : HolM Unit := $e))
    addStep n
  | `($[$doc:docComment]? hol_load $n:ident) => do
    let steps := stepsExt.getState (← getEnv)
    modifyEnv fun env => stepsExt.setState env #[]
    let pairs ← steps.mapM fun s => do
      let label := s.getPrefix.replacePrefix (← getCurrNamespace) .anonymous
      `(($(quote label.toString), $(mkIdent (`_root_ ++ s))))
    let stepsName := mkIdentFrom n (n.getId ++ `steps)
    elabCommand (← `(def $stepsName : List (String × HolM Unit) := [$pairs,*]))
    elabCommand (← `($[$doc:docComment]? def $n : HolM Unit := List.forM $stepsName Prod.snd))

end HOL.Script
