import HOL.Proof.Fusion
import HOL.Frontend.Same
import Lean.Elab.Command
/-
The state of HOL Light as a part of Lean's environment.

Every Lean file continues with the state of the modules it imports: declarations,
theorems, parse status, sets of rewrite rules and so on.  A module stores in its
`.olean` file what it adds, in an `Entry`: the theorems it proved and, if it changed
anything else, the rest of the state.

Theorems refer to the theory in which they were proved, and the theories in different
`.olean` files are different objects in memory.  When states are put together, all
theorems are moved to the theory of the resulting state, so that later comparisons of
theories only compare pointers.  This happens when the state is first used.
-/
namespace HOL.Frontend
open Lean

/-- What a module adds to the state of HOL Light. -/
structure Entry where
  module : Name
  /-- the modules with an entry that this one imports, directly or not -/
  ancestors : Array Name
  /-- the theory at the end of the module; all `theorems` are theorems of it -/
  theory : Theory
  /-- new theorems by name -/
  theorems : Array (String × Thm)
  /-- new or changed tables of lemmas (`ThmTable`) -/
  tables : Array (String × ThmTable) := #[]
  /-- The state at the end of the module, without the theorems and tables, if anything else
  changed. -/
  rest : Option HolState
  deriving Inhabited

/-- The state of a file. -/
structure Session where
  /-- the modules with an entry that are imported -/
  ancestors : Array Name := #[]
  /-- the state of the imported modules, or why there is none -/
  imported : Thunk (Except String HolState) := .pure (.ok {})
  /-- the present state, if it is another one -/
  current : Option HolState := none
  /-- whether the present state differs in more than theorems -/
  changed : Bool := false
  deriving Inhabited

/-- Put the states of modules together, which are sorted so that modules come after the
modules they import. -/
def merge (es : Array Entry) : Except String HolState := do
  -- the last module that changed more than theorems must know all the others
  let mut base : HolState := {}
  if let some last := es.findRev? (·.rest.isSome) then
    for e in es do
      if e.rest.isSome && e.module != last.module && !last.ancestors.contains e.module then
        throw s!"incompatible HOL Light states: the modules {e.module} and {last.module} are {
          ""}imported, both of them make declarations, and neither imports the other"
    base := last.rest.getD {}
  let T := base.theory
  let mut thms : Std.TreeMap String (Thm × Entry) := {}
  for e in es do
    match e.theory.isSuffix T with
    | isFalse _ => throw s!"incompatible HOL Light states: the theory of the module {e.module} is {
        ""}not a part of that of the other imported modules"
    | isTrue h =>
      for (n, th) in e.theorems do
        match th.thy.isSuffix e.theory with
        | isFalse _ => throw s!"the theorem {n} in {e.module} has another theory"
        | isTrue h' =>
          if let some (old, e') := thms[n]? then
            unless e.ancestors.contains e'.module || old.equals th do
              throw s!"incompatible HOL Light states: different theorems with the name {n} {
                ""}are in the imported modules {e'.module} and {e.module}"
          thms := thms.insert n (th.liftTo T (h'.trans h), e)
  let mut tables : Std.TreeMap String ThmTable := {}
  for e in es do
    for (n, t) in e.tables do
      tables := tables.insert n { t with ths := ← t.ths.mapM (·.lift T) }
  return { base with
    theorems := thms.foldl (fun m n (th, _) => m.insert n th) {}
    thm_tables := tables }

/-- The entry of a finished module. -/
def Session.toEntry (s : Session) (module : Name) : Option Entry := do
  let st ← s.current
  let .ok old := s.imported.get | none
  let new := st.theorems.foldl (init := #[]) fun new n th =>
    if (old.theorems[n]?.map th.equals).getD false then new else
    match th.lift st.theory with
    | .ok th => new.push (n, th)
    | .error _ => new
  let tables := if s.changed then
      st.thm_tables.toArray.filter fun (n, t) => old.thm_tables[n]? != some t
    else #[]
  if new.isEmpty && !s.changed then none else
  return {
    module, ancestors := s.ancestors, theory := st.theory, theorems := new, tables
    rest := if s.changed then some { st with theorems := {}, thm_tables := {} } else none }

initialize sessionExt : PersistentEnvExtension Entry Session Session ←
  registerPersistentEnvExtension {
    mkInitial := return {}
    addImportedFn := fun es =>
      let es := es.flatten
      return { ancestors := es.map (·.module), imported := Thunk.mk fun _ => merge es }
    addEntryFn := fun _ s => s
    exportEntriesFnEx := fun env s => .uniform (s.toEntry env.mainModule).toArray }

section
variable {m : Type → Type} [Monad m] [MonadEnv m] [MonadError m]

/-- The present state of HOL Light. -/
def getHol : m HolState := do
  let s := sessionExt.getState (← getEnv)
  match s.current with
  | some st => return st
  | none => match s.imported.get with
    | .ok st => return st
    | .error e => throwError e

/-- Continue with the state `st`, which came from the present one.  If it only adds
theorems, the module can later be imported together with others that do so. -/
def setHol (st : HolState) : m Unit := do
  let same := (← getHol).sameButTheorems st
  modifyEnv fun env => sessionExt.modifyState env fun s =>
    { s with current := some { st with messages := [] }, changed := s.changed || !same }

/-- Add theorems and leave everything else as it is.  A theorem whose name is in use stays:
`checkFresh` makes sure that the new one is equal, and proofs refer to it by name. -/
def addHolThms (l : List (String × Thm)) : m Unit := do
  let st ← getHol
  let st := { st with
    theorems := l.foldl (fun m (n, th) => if m.contains n then m else m.insert n th) st.theorems }
  modifyEnv fun env => sessionExt.modifyState env fun s => { s with current := some st }
end

end HOL.Frontend
