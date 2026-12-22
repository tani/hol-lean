import HOL.Export.Translate
import HOL.Export.Num
/-
Export of HOL theorems as native Lean theorems.

    run_cmd exportThmCmd th (fun n => state.theorems[n]?) `add_comm

declares the Lean theorem `add_comm`.  HOL types and constants with a counterpart in
Lean are registered with `hol_map_type` and `hol_map_const` (`HOL/Export/Ext.lean`,
examples in `Builtin.lean` and `Num.lean`); with `hol_map_thm` a stored theorem is
replaced by a Lean proof, so that its HOL proof is not translated.  Constants and types
without a counterpart are defined as `HOL.Const.«name»` and `HOL.Types.«name»`, and the
stored theorems used become `HOL.Theorem.«name»`.

Limits.  A stored theorem is found by its name only: if a name has been used again for
another theorem, proofs referring to the older one fail to translate.  Modules that
define the same `HOL.Const`, `HOL.Types` or `HOL.Theorem` independently cannot be
imported together; make one import the other.
-/
namespace HOL.Export
open Lean Meta Elab
open _root_.Std (HashMap)

/-- The name under which `exportThm` looks for the theorem `⊢ P x` from which the
type `tyname` was defined, unless told otherwise.  The proof object of a type
definition does not contain it. -/
def tyWitnessName (tyname : String) : String := "new_basic_type_definition:" ++ tyname

def mkContext' (T : Theory) (stored tyWitness : String → Option Thm) : Context := Id.run do
  let mut consts := {}
  let mut types := {}
  for d in T.decls do
    for (c, σ) in d.tmConsts do consts := consts.insert c (d, σ)
    for (c, _) in d.tyConsts do types := types.insert c d
  return { consts, types, stored, tyWitness }

/-- Run a translation in the theory `T`. -/
def runTrans {α : Type} (T : Theory) (stored tyWitness : String → Option Thm) (auxPrefix : Name)
    (x : TransM α) : MetaM α :=
  withOptions (fun o => maxHeartbeats.set (maxRecDepth.set o 100000) 0) <|
  withTheReader Core.Context (fun c => { c with maxHeartbeats := 0, maxRecDepth := 100000 }) do
    (x.run (mkContext' T stored tyWitness)).run' { auxPrefix }

/-- Set the names and kinds of the binders for the type variables. -/
partial def fixBinders : Expr → Expr
  | .forallE n t b bi =>
    if t == .sort 1 then .forallE n t (fixBinders b) .implicit
    else if t.isAppOf ``Nonempty then .forallE instName t (fixBinders b) .instImplicit
    else .forallE n t b bi
  | e => e

/-- Fail if a theorem depends on other axioms than the three of Lean. -/
def checkAxioms (declName : Name) : MetaM Unit := do
  for a in ← collectAxioms declName do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
      throwError "hol export: '{declName}' depends on the axiom '{a}'"

/-- Translate the theorem `th` and declare it as the Lean theorem `declName`.

Its statement is the native form of `th`: `∀ x, …`, `p → q`, `p ↔ q`, …, preceded by
the type variables, the free variables and the hypotheses.  `stored` gives the
theorems referred to by `Prf.stored`, with their own proofs; each is translated
once and remembered in the environment.  `tyWitness` gives the theorems that
justified the type definitions (only needed for types without a Lean counterpart).

The unprocessed translation is `declName.raw`.  If the export fails, the environment is
left unchanged. -/
def exportThm (th : Thm) (stored : String → Option Thm) (declName : Name)
    (tyWitness : String → Option Thm := fun n => stored (tyWitnessName n)) : MetaM Unit := do
  let env ← getEnv
  try main catch e => setEnv env; throw e
where main : MetaM Unit := do
  let rawName := declName ++ `raw
  let (s, raw) ← runTrans th.thy stored tyWitness declName do
    let r ← trPrf th.prf
    let concl ← trTm [] th.concl
    unless concl == r.concl do
      throwError "hol export: the proof object proves{indentExpr r.concl}\ninstead of{indentExpr concl}"
    let hyps ← th.hyps.mapM (trTm [] · >>= hypVar)
    -- the proof must not use more hypotheses than the theorem has
    for h in (← collect {} r.proof).hyps do
      unless hyps.contains (.fvar h) do throwError "hol export: undischarged hypothesis"
    let mut vs ← collect {} concl
    for h in hyps do vs ← collect vs h
    let xs ← vs.sorted
    -- hypotheses in the order of the theorem
    let xs := xs.extract 0 (xs.size - vs.hyps.size) ++ hyps.toArray
    let s ← abstractVars true xs concl
    addThm rawName s (← abstractVars false xs (← closeProof xs r.proof))
    return (s, .const rawName [])
  let (s', e) ← clean s
  let value ← mkEqMP e raw
  addDecl <| .thmDecl { name := declName, levelParams := [], type := fixBinders s', value }
  checkAxioms declName

/-- `exportThm` as a command. -/
def exportThmCmd (th : Thm) (stored : String → Option Thm) (declName : Name)
    (tyWitness : String → Option Thm := fun n => stored (tyWitnessName n)) :
    Command.CommandElabM Unit :=
  Command.liftTermElabM (exportThm th stored declName tyWitness)

/-- The native form of the statement of `th`, without proving it. -/
def nativeStatement (th : Thm) (stored : String → Option Thm := fun _ => none)
    (tyWitness : String → Option Thm := fun n => stored (tyWitnessName n)) : MetaM Expr := do
  let s ← runTrans th.thy stored tyWitness `HOL.Theorem do
    let concl ← trTm [] th.concl
    let hyps ← th.hyps.mapM (trTm [] · >>= hypVar)
    let mut vs ← collect {} concl
    for h in hyps do vs ← collect vs h
    abstractVars true (← vs.sorted) concl
  return fixBinders (← clean s).1

end HOL.Export
