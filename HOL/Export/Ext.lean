import Lean
import HOL.Export.Lemmas
/-
Registration of the Lean counterparts of HOL types, constants, theorems and
axioms, kept in a persistent environment extension.

A *template* is a closed Lean term abstracted over the type variables of the HOL
object, in alphabetical order, each followed by its `Nonempty` instance:
`fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] => …`.
-/
namespace HOL.Export
open Lean Meta Elab Command Term

/-- Lean counterpart of a HOL type constructor; the parameters of the templates
are the arguments of the type constructor, in order. -/
structure TypeMap where
  type : Expr
  /-- template for the proof of `Nonempty` -/
  inst : Expr
  deriving Inhabited

/-- Lean counterpart of a HOL constant. -/
structure ConstMap where
  value : Expr
  /-- Template for a proof of the theorem returned by the HOL definition: the
  defining equation; for the two constants of a type definition,
  `∀ a, abs (rep a) = a` and `∀ r, P r = (rep (abs r) = r)` respectively. -/
  proof? : Option Expr := none
  /-- the definition was made by the translation itself -/
  auto : Bool := false
  deriving Inhabited

inductive Entry where
  | type (name : String) (m : TypeMap)
  | const (name : String) (m : ConstMap)
  /-- a Lean proof to be used for a stored theorem -/
  | thm (name : String) (proof : Expr)
  /-- a Lean proof of an axiom -/
  | ax (proof : Expr)
  /-- the unprocessed translation of a stored theorem -/
  | exported (name : String) (decl : Name)
  /-- a definition to be unfolded in final statements -/
  | unfold (decl : Name)
  deriving Inhabited

structure Maps where
  types : Std.HashMap String TypeMap := {}
  consts : Std.HashMap String ConstMap := {}
  thms : Std.HashMap String Expr := {}
  axs : Array Expr := #[]
  exported : Std.HashMap String Name := {}
  unfolds : NameSet := {}
  deriving Inhabited

def Maps.add (m : Maps) : Entry → Maps
  | .type n t => { m with types := m.types.insert n t }
  | .const n c => { m with consts := m.consts.insert n c }
  | .thm n p => { m with thms := m.thms.insert n p }
  | .ax p => { m with axs := m.axs.push p }
  | .exported n d => { m with exported := m.exported.insert n d }
  | .unfold d => { m with unfolds := m.unfolds.insert d }

initialize mapExt : SimplePersistentEnvExtension Entry Maps ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Maps.add
    addImportedFn := fun as => as.foldl (fun m a => a.foldl Maps.add m) {} }

def getMaps : CoreM Maps := return mapExt.getState (← getEnv)

def addEntry (e : Entry) : CoreM Unit := modifyEnv fun env => mapExt.addEntry env e

/-- Definitions tagged `hol_unfold` are unfolded in the statements of exported theorems. -/
initialize registerBuiltinAttribute {
  name := `hol_unfold
  descr := "unfold this definition in the statements of exported HOL theorems"
  add := fun decl _ _ => addEntry (.unfold decl)
  applicationTime := .afterTypeChecking }

/-- Rewrite rules tagged `hol_clean` are applied to the statements of exported theorems. -/
initialize holCleanExt : SimpExtension ←
  registerSimpAttr `hol_clean "rewrite rule for the statements of exported HOL theorems"

/-- Rewrite goals before `hol_light` matches counterpart templates. -/
initialize holLightSimpExt : SimpExtension ←
  registerSimpAttr `hol_light_simp "rewrite rule for goals that are translated to HOL"

/-- Presentation rules for public declarations only. Unlike `hol_clean`, they may
change binder types, so they must not run when certifying definitions or tactics. -/
initialize nativeExt : SimpExtension ← registerSimpAttr `hol_native "public HOL statements"
/-- Total forms for operations that have no unconditional native counterpart.
Apply only after the stronger premise-sensitive rules have had their chance. -/
initialize nativeFinalExt : SimpExtension ← registerSimpAttr `hol_native_final "total HOL operations"
initialize nativeProcs : Simp.SimprocExtension ←
  Simp.registerSimprocAttr `hol_native_proc "public HOL binders" none

/-! ### Registration functions -/

/-- Elaborate a closed term; a single identifier `c` means `@c`. -/
def elabClosed (stx : Syntax) : TermElabM Expr := do
  let e ← if stx.isIdent then elabTerm (← `(@$(⟨stx⟩))) none else elabTerm stx none
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let e ← levelMVarToZero e
  if e.hasMVar then throwErrorAt stx "the term contains unresolved holes{indentExpr e}"
  if e.hasFVar then throwErrorAt stx "the term is not closed{indentExpr e}"
  return e
where
  /-- Universe parameters of theorems about `Type u` are set to `0`. -/
  levelMVarToZero (e : Expr) : TermElabM Expr := do
    let ms := (collectLevelMVars {} e).result
    for m in ms do assignLevelMVar m .zero
    instantiateMVars e

/-- Map the HOL type constructor `name` to the template `type`; the proof that it
is nonempty is found by type class inference unless given. -/
def mapType (name : String) (type : Expr) (inst? : Option Expr := none) : MetaM Unit := do
  let inst ← match inst? with
    | some i => pure i
    | none => lambdaTelescope type fun xs t => do
      unless (← whnf (← inferType t)) == .sort 1 do
        throwError "hol_map_type: not a type in `Type`{indentExpr t}"
      mkLambdaFVars xs (← synthInstance (mkApp (.const ``Nonempty [1]) t))
  addEntry (.type name { type, inst })

/-- Map the HOL constant `name` to the template `value`. -/
def mapConst (name : String) (value : Expr) (proof? : Option Expr := none) : CoreM Unit :=
  addEntry (.const name { value, proof? })

/-- Use the Lean theorem `proof` wherever a HOL proof refers to the stored theorem
`name`.  Its statement may be the exported or the cleaned one. -/
def mapThm (name : String) (proof : Expr) : CoreM Unit := addEntry (.thm name proof)

/-- Register a Lean proof of an axiom. -/
def mapAxiom (proof : Expr) : CoreM Unit := addEntry (.ax proof)

/-- `hol_map_type "list" := fun (A : Type) [Nonempty A] => List A`.  If type class inference does not
prove that the type is nonempty, a template for the proof follows after `using`. -/
syntax (name := holMapType) "hol_map_type " str " := " term (" using " term)? : command

elab_rules : command
  | `(hol_map_type $n:str := $t:term $[using $p:term]?) => liftTermElabM do
    let type ← elabClosed t
    let inst? ← p.mapM fun p => do
      let expected ← lambdaTelescope type fun xs t => mkForallFVars xs (mkApp (.const ``Nonempty [1]) t)
      let e ← elabTermEnsuringType p expected
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    mapType n.getString type inst?

/-- `hol_map_const "SUC" := Nat.succ using suc_def`; the proof after `using` proves
the HOL definition of the constant and is only needed for proofs referring to it. -/
syntax (name := holMapConst) "hol_map_const " str " := " term (" using " term)? : command

elab_rules : command
  | `(hol_map_const $n:str := $t:term $[using $p:term]?) => liftTermElabM do
    let v ← elabClosed t
    mapConst n.getString v (← p.mapM fun p => elabClosed p)

/-- `hol_map_thm "NOT_SUC" := Nat.succ_ne_zero` -/
elab "hol_map_thm " n:str " := " t:term : command => liftTermElabM do
  mapThm n.getString (← elabClosed t)

/-- `hol_map_axiom proof` -/
elab "hol_map_axiom " t:term : command => liftTermElabM do mapAxiom (← elabClosed t)

end HOL.Export
