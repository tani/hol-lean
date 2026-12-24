import HOL.Export.Validation
import HOL.Export.Num
/-
Export of HOL theorems as native Lean theorems.

    run_cmd exportThmCmd th state.stored? `add_comm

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
  let mut signature : Replay.Signature := {}
  for d in T.decls do
    for (c, σ) in d.tmConsts do
      consts := consts.insert c (d, σ)
      signature := signature.insert (false,c)
    for (c, _) in d.tyConsts do
      types := types.insert c d
      signature := signature.insert (true,c)
  return { consts, types, signature, stored, tyWitness }

/-- Run a translation in the theory `T`. -/
def runTrans {α : Type} (T : Theory) (stored tyWitness : String → Option Thm) (auxPrefix : Name)
    (x : TransM α) : MetaM α :=
  withOptions (fun o => maxHeartbeats.set o 0) <|
  withTheReader Core.Context (fun c => { c with maxHeartbeats := 0 }) do
    (x.run (mkContext' T stored tyWitness)).run' { auxPrefix }

/-- Set the names and kinds of the binders for the type variables. -/
def fixBinders : Expr → Expr
  | .forallE n t b bi =>
    if t == .sort 1 then .forallE n t (fixBinders b) .implicit
    else if t.isAppOf ``Nonempty then .forallE instName t (fixBinders b) .instImplicit
    else .forallE n t b bi
  | e => e

/-- Fail if one of the theorems depends on other axioms than the three of Lean. -/
def checkAxioms (declNames : List Name) : MetaM Unit :=
  for names in chunks declNames do withoutModifyingEnv do
    -- a theorem using all of them, so that common dependencies are visited once
    let tmp ← freshName (`HOL.Export ++ `_allTheorems)
    let value ← names.foldlM (init := .const ``True.intro []) fun e n => do
      return .app (.lam `h (← getConstInfo n).type e .default) (.const n [])
    addDecl <| .thmDecl { name := tmp, levelParams := [], type := .const ``True [], value }
    for a in ← collectAxioms tmp do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "hol export: the axiom '{a}' is used by one of {names}"
where
  /-- at most 200 each, so that the term is not too deep -/
  chunks (l : List Name) : List (List Name) :=
    (List.range ((l.length + 199) / 200)).map fun i => (l.drop (200 * i)).take 200

/-- Determine the public telescope from the HOL syntax. A template may
erase a parameter, and distinct HOL types may have the same Lean type. -/
def sourceBinders (th : Thm) (hyps : List Expr) : TransM (Array Expr) := do
  let mut xs := #[]
  for a in Statement.typeNames th do
    let (t, i) ← tyVar a
    xs := (xs.push t).push i
  for v in Statement.freeNames th do
    xs := xs.push (← trTm [] (.var v.1 v.2))
  return xs ++ hyps.toArray

/-- Translate `th` as the theorem `rawName`; return the statement and the variables
abstracted in it. -/
def exportRaw (th : Thm) (rawName : Name) : TransM (Statement.Raw th × Array Expr) := do
  let r ← trPrf th.prf
  let concl ← trTm [] th.concl
  unless concl == r.concl do
    throwError "hol export: the proof object proves{indentExpr r.concl}\ninstead of{indentExpr concl}"
  let hyps ← th.hyps.mapM (trTm [] · >>= hypVar)
  -- the proof must not use more hypotheses than the theorem has
  for h in (← collect {} r.proof).hyps do
    unless hyps.contains (.fvar h) do throwError "hol export: undischarged hypothesis"
  let xs ← sourceBinders th hyps
  let s ← abstractVars true xs concl
  let maps ← getMaps
  let some ⟨ref, cert⟩ := Statement.checked maps th
    | throwError "hol export: cannot reconstruct the sequent from the registered vocabulary"
  unless s == ref do
    throwError "hol export: replay statement{indentExpr s}does not match the HOL sequent{indentExpr ref}"
  let raw : Statement.Raw th := ⟨maps, rawName, ref, cert⟩
  let proof ← abstractVars false xs (← closeProof xs r.proof)
  addDecl (raw.declaration (ShareCommon.shareCommon' proof))
  return (raw, xs)

/-- Keep the raw theorem available for replay, and prove the public presentation. -/
def publicStatement (s : Expr) : MetaM (Expr × Expr) := do
  let (t, h) ← clean s
  let thms ← nativeExt.getTheorems
  let finalThms ← nativeFinalExt.getTheorems
  if thms.lemmaNames.isEmpty && finalThms.lemmaNames.isEmpty then return (t, h)
  let congrThms ← getSimpCongrTheorems
  let ctx ← Simp.mkContext (config := { failIfUnchanged := false })
    (simpTheorems := #[thms]) (congrTheorems := congrThms)
  let methods := Simp.mkDefaultMethodsCore #[← nativeProcs.getSimprocs]
  let (r, _) ← Simp.main t ctx (methods := methods)
  -- Only residual applications need a second pass. Include the normal
  -- rules so that newly exposed set predicates also get native binders.
  let r ← if !finalThms.lemmaNames.isEmpty && (r.expr.find? fun e =>
      match e.getAppFn.constName? with
      | some n => finalThms.post.root.contains (.const n e.getAppNumArgs)
      | none => false).isSome then do
    let finalCtx ← Simp.mkContext (config := { failIfUnchanged := false })
      (simpTheorems := #[thms, finalThms]) (congrTheorems := congrThms)
    let (s, _) ← Simp.main r.expr finalCtx (methods := methods)
    r.mkEqTrans s
  else pure r
  return (r.expr, ← match r.proof? with
    | some p => mkEqTrans h p
    | none => pure h)

/-- Register an explicit kernel-checked equation and the transported theorem. -/
def exportNative {th : Thm} (raw : Statement.Raw th) (declName : Name) :
    MetaM (Statement.Receipt th declName) := do
  let (s', e) ← publicStatement raw.type
  let (bridge, native) := Statement.publish raw declName (fixBinders s') e
  addDecl bridge
  addDecl native
  let some receipt := Statement.validated (← getEnv) th declName
    | throwError "hol export: kernel validation failed for {declName}"
  return receipt

/-- Leave the environment unchanged by a failing computation. -/
def restoringEnv {α : Type} (x : MetaM α) : MetaM α := do
  let env ← getEnv
  try withOptions (fun opts => Lean.debug.skipKernelTC.set opts false) x
  catch e => setEnv env; throw e

/-- Translate the theorem `th` and declare it as the Lean theorem `declName`.

Its statement is the native form of `th`: `∀ x, …`, `p → q`, `p ↔ q`, …, preceded by
the type variables, the free variables and the hypotheses.  `stored` gives the
theorems referred to by `Prf.stored`, with their own proofs; each is translated
once and remembered in the environment.  `tyWitness` gives the theorems that
justified the type definitions (only needed for types without a Lean counterpart).

The unprocessed translation is `declName.raw`.  If the export fails, the environment is
left unchanged. -/
def exportCertified (th : Thm) (stored : String → Option Thm) (declName : Name)
    (tyWitness : String → Option Thm := fun n => stored (tyWitnessName n)) :
    MetaM (Statement.Receipt th declName) :=
  restoringEnv do
    let rawName := declName ++ `raw
    let (raw, _) ← runTrans th.thy stored tyWitness declName (exportRaw th rawName)
    let receipt ← exportNative raw declName
    checkAxioms [declName]
    return receipt

/-- Backwards-compatible API for callers that only want the declaration. -/
def exportThm (th : Thm) (stored : String → Option Thm) (declName : Name)
    (tyWitness : String → Option Thm := fun n => stored (tyWitnessName n)) : MetaM Unit :=
  discard <| exportCertified th stored declName tyWitness

/-- Export many theorems of the theory `T`; faster than one after the other. -/
def exportThms (T : Theory) (ths : List (Thm × Name)) (stored : String → Option Thm)
    (tyWitness : String → Option Thm := fun n => stored (tyWitnessName n)) (check : Bool := true) :
    MetaM Unit :=
  restoringEnv do
    let l ← runTrans T stored tyWitness `HOL.Theorem do
      ths.mapM fun (th, declName) => do
        let rawName := declName ++ `raw
        modify fun s => { s with auxPrefix := declName, auxIdx := 0 }
        return ((⟨th, (← exportRaw th rawName).1⟩ : (t : Thm) × Statement.Raw t), declName)
    for (⟨_, raw⟩, declName) in l do discard <| exportNative raw declName
    if check then checkAxioms (ths.map (·.2))

/-- Define Lean counterparts for the constants and types of `T` that have none.  Done right
after a declaration, this prevents that two modules define the same counterpart.  Only the
declarations before that of the constant or type `stop` count, if there is one. -/
def exportDecls (T : Theory) (stored : String → Option Thm)
    (tyWitness : String → Option Thm := fun n => stored (tyWitnessName n)) (stop : String := "") :
    MetaM Unit :=
  restoringEnv do
    runTrans T stored tyWitness `HOL.Theorem do
      for d in T.decls.reverse do
        if d.tmConsts.any (·.1 == stop) || d.tyConsts.any (·.1 == stop) then break
        let maps ← getMaps
        match d with
        | .constDef c _ => unless maps.consts.contains c do discard <| constMap c
        | .typeDef n .. => unless maps.types.contains n do discard <| typeMap n
        | _ => pure ()

/-- Check the registered proofs of the definitions of `T` before that of the constant or type `stop`.
Otherwise a wrong one is only noticed when a proof uses it. -/
def checkMaps (T : Theory) (stored : String → Option Thm) (stop : String := "") : MetaM Unit :=
  runTrans T stored (fun n => stored (tyWitnessName n)) `HOL.Theorem do
    for d in T.decls.reverse do
      if d.tmConsts.any (·.1 == stop) || d.tyConsts.any (·.1 == stop) then break
      let maps ← getMaps
      let check (c : String) : Bool := (maps.consts[c]?.map fun m => !m.auto && m.proof?.isSome).getD false
      match d with
      | .constDef c _ => if check c then discard <| trDefinition c
      | .typeDef n abs rep .. =>
        if check abs then discard <| trTypeDef n false
        if check rep then discard <| trTypeDef n true
      | _ => pure ()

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
    abstractVars true (← sourceBinders th hyps) concl
  return fixBinders (← publicStatement s).1

end HOL.Export
