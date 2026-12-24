import HOL.Export.Schedule
import HOL.Export.Clean
/-
Translation of HOL proofs to Lean proofs, to be checked by Lean's kernel.

Type variables become variables `A : Type` with an instance `Nonempty A`, `bool`
becomes `Prop`, `fun` the function type and `=` equality; other types and
constants are looked up among the registered counterparts (`HOL/Export/Ext.lean`)
or defined automatically.

The translation is untyped symbol pushing on Lean expressions with free
variables: a step computes its conclusion from the conclusions of its premises,
so that no intermediate statement is ever translated twice, and expressions keep
the sharing of the proof.  Hypotheses are free variables too, one for each
proposition; which hypotheses a proof has is recorded by its free variables only.

To avoid repeated copying (binders and instantiations copy the proof below them)
and deep terms, larger proofs that are shared, instantiated or very long are cut
off and become auxiliary Lean theorems; see `cut`.
-/
namespace HOL.Export
open Lean Meta
open _root_.Std (HashMap HashSet)

/-! ### Free variables -/

inductive VarKind where | tyvar | tyinst | term | hyp
  deriving BEq, Inhabited

/-- What a free variable stands for. -/
structure VarInfo where
  kind : VarKind
  /-- name in HOL -/
  name : String
  type : Expr
  /-- for a term variable, a proof that its type is nonempty; for a type variable
  and its instance, the other one of the two -/
  other : Expr
  /-- HOL distinguishes variables by (name, source type). A counterpart
      may identify two types or erase a type argument. -/
  source : Ty := .bool
  deriving Inhabited

/-- A translated theorem. -/
structure Res where
  concl : Expr
  proof : Expr
  /-- number of steps, up to auxiliary theorems -/
  size : Nat := 1
  depth : Nat := 1
  deriving Inhabited

/-- Parameters of the translation. -/
structure Context where
  /-- the declaration introducing a constant, and its generic type -/
  consts : HashMap String (Decl × Ty)
  /-- the declaration introducing a type constructor -/
  types : HashMap String Decl
  /-- The finite signature. The tag separates type and term names. -/
  signature : HashSet (Bool × String) := {}
  stored : String → Option Thm
  /-- the theorem `⊢ P x` from which a type was defined -/
  tyWitness : String → Option Thm
  /-- Namespace for automatic definitions, including intermediate models. -/
  autoRoot : Name := `HOL

structure State where
  vars : HashMap FVarId VarInfo := {}
  tyvars : HashMap String (Expr × Expr) := {}
  termvars : HashMap (String × Ty) Expr := {}
  hyps : HashMap Expr Expr := {}
  types : HashMap Ty (Expr × Expr) := {}
  constsAt : HashMap (String × Ty) Expr := {}
  /-- hashes of the terms of the present proof, and the translations of its terms by their hash and
  that of the bound variables -/
  tmHashes : Squash TmTable := .mk ∅
  terms : HashMap (UInt64 × UInt64) (Term × List (String × Ty) × Expr) := {}
  /-- automatic definitions compared with the HOL definition in this run -/
  checked : HashSet String := {}
  /-- the same for types -/
  checkedTypes : HashSet String := {}
  /-- proofs of definitions and axioms brought to the expected form -/
  certified : HashMap String Expr := {}
  storedDone : HashMap String Res := {}
  /-- prefix for the names of auxiliary theorems -/
  auxPrefix : Name := `HOL.Theorem
  auxIdx : Nat := 0
  /-- Set while a tactic runs: stored theorems that have to be translated become theorems
  below this name, and nothing is added to the environment extension. -/
  localPrefix? : Option Name := none

abbrev TransM := ReaderT Context (StateRefT State MetaM)

/-!
When a proof becomes an auxiliary theorem of its own.  Each such theorem costs time and memory, about
as much as some hundred steps; but what has to be copied should be small. -/

/-- A shared proof of more steps, before a step that copies it (instantiation, a binder). -/
def cutShared : Nat := 24
/-- A proof used once of more steps, before such a step. -/
def cutCopied : Nat := 300
/-- Any proof of more steps. -/
def cutMax : Nat := 1000
/-- Any proof of larger depth. -/
def cutDepth : Nat := 200

def newVar (i : VarInfo) : TransM Expr :=
  modifyGet fun s =>
    let id : FVarId := ⟨.num `HOL.v s.vars.size⟩
    (.fvar id, { s with vars := s.vars.insert id i })

def tyVar (a : String) : TransM (Expr × Expr) := do
  if let some r := (← get).tyvars[a]? then return r
  let t ← newVar { kind := .tyvar, name := a, type := .sort 1, other := default }
  let i ← newVar { kind := .tyinst, name := a, type := .app (.const ``Nonempty [1]) t, other := t }
  modify fun s => { s with
    vars := s.vars.modify t.fvarId! ({ · with other := i })
    tyvars := s.tyvars.insert a (t, i) }
  return (t, i)

def termVar (x : String) (source : Ty) (type inst : Expr) : TransM Expr := do
  if let some v := (← get).termvars[(x, source)]? then return v
  let v ← newVar { kind := .term, name := x, type, other := inst, source }
  modify fun s => { s with termvars := s.termvars.insert (x, source) v }
  return v

def hypVar (c : Expr) : TransM Expr := do
  if let some v := (← get).hyps[c]? then return v
  let v ← newVar { kind := .hyp, name := "h", type := c, other := default }
  modify fun s => { s with hyps := s.hyps.insert c v }
  return v

def varInfo (id : FVarId) : TransM VarInfo := do
  match (← get).vars[id]? with
  | some i => return i
  | none => throwError "hol export: unknown variable"

/-- Variables, in the order in which they are abstracted. -/
structure Vars where
  types : Array FVarId := #[]
  terms : Array FVarId := #[]
  hyps : Array FVarId := #[]
  seen : HashSet FVarId := {}

/-- newVar allocates consecutive indices. A term's type and inhabitance
    proof and a hypothesis's statement precede the variable itself. The
    type/instance pair is handled together without following its back edge.
    Use the allocation order to avoid copying the whole variable table. -/
private def varIndex (id : FVarId) : TransM Nat := do
  let .num _ i := id.name | throwError "hol export: unknown variable"
  return i

/-- The variables of an expression, including those of their types. -/
def collectAt (bound : Nat) (vs : Vars) (e : Expr) : TransM Vars := do
  if !e.hasFVar then return vs
  let mut vs := vs
  for id in (collectFVars {} e).fvarIds do
    if vs.seen.contains id then continue
    let idx ← varIndex id
    if _h : idx < bound then
      let i ← varInfo id
      match i.kind with
      | .tyvar | .tyinst =>
        let t := if i.kind == .tyvar then id else i.other.fvarId!
        let inst := if i.kind == .tyvar then i.other.fvarId! else id
        vs := { vs with types := vs.types.push t, seen := (vs.seen.insert t).insert inst }
      | .term =>
        vs := { vs with seen := vs.seen.insert id }
        vs ← collectAt idx vs i.type
        vs := { vs with terms := vs.terms.push id }
      | .hyp =>
        vs := { vs with seen := vs.seen.insert id }
        vs ← collectAt idx vs i.type
        vs := { vs with hyps := vs.hyps.push id }
    else throwError "hol export: cyclic or unknown variable"
  return vs
termination_by bound

/-- A hypothesis depends on terms, terms on types, and types on no variables. -/
def collect (vs : Vars) (e : Expr) : TransM Vars := do
  collectAt (← get).vars.size vs e

/-- All variables in their final order: types by name, each followed by its
instance, then terms by name, then hypotheses. -/
def Vars.sorted (vs : Vars) : TransM (Array Expr) := do
  let byName (a : Array FVarId) : TransM (Array FVarId) := do
    let a ← a.mapIdxM fun k id => return ((← varInfo id).name, k, id)
    return (a.qsort fun x y => x.1 < y.1 || (x.1 == y.1 && x.2.1 < y.2.1)).map (·.2.2)
  let mut out := #[]
  for t in ← byName vs.types do out := (out.push (.fvar t)).push (← varInfo t).other
  return out ++ (← byName vs.terms).map .fvar ++ vs.hyps.map .fvar

/-- An inaccessible name for instances, so that they are shown as `[Nonempty A]`. -/
def instName : Name := addMacroScope `HOL.Export `inst 1

/-- Abstract variables, as `∀` or `fun`. -/
def abstractVars (all : Bool) (xs : Array Expr) (e : Expr) : TransM Expr := do
  let mut e := e.abstract xs
  for k in [0:xs.size] do
    let k := xs.size - 1 - k
    let i ← varInfo xs[k]!.fvarId!
    let t := i.type.abstractRange k xs
    let bi := match i.kind with
      | .tyinst => BinderInfo.instImplicit
      | .tyvar => .implicit
      | _ => .default
    let n := if i.kind == .tyinst then instName else Name.mkSimple i.name
    e := if all then .forallE n t e bi else .lam n t e bi
  return e

/-- Make the type variables explicit, for type constructors. -/
def explicit : Expr → Expr
  | .forallE n t b .implicit => .forallE n t (explicit b) .default
  | .forallE n t b bi => .forallE n t (explicit b) bi
  | e => e

/-! ### Substitution -/

/-- Simultaneous substitution for some type and term variables; type variables
are given together with their instances.  Term variables follow their types and
hypotheses follow their statements. -/
def substAt (bound : Nat) (types : TySubst) (seed : HashMap FVarId Expr) (e : Expr) : StateT (HashMap FVarId Expr) TransM Expr := do
  if !e.hasFVar then return e
  let substVar (id : FVarId) : StateT (HashMap FVarId Expr) TransM Expr := do
    if let some r := (← get)[id]? then return r
    let r ← match seed[id]? with
      | some r => pure r
      | none =>
        let idx ← varIndex id
        if _h : idx < bound then
          let i ← varInfo id
          match i.kind with
          | .tyvar | .tyinst => pure (.fvar id)
          | .term =>
            let t ← substAt idx types seed i.type
            let source := if types.isEmpty then i.source else i.source.subst types
            if source == i.source && t == i.type then pure (.fvar id)
            else termVar i.name source t (← substAt idx types seed i.other)
          | .hyp =>
            let c ← substAt idx types seed i.type
            if c == i.type then pure (.fvar id) else hypVar c
        else throwError "hol export: cyclic or unknown variable"
    modify (·.insert id r)
    return r
  let mut changed := false
  for id in (collectFVars {} e).fvarIds do
    if (← substVar id) != .fvar id then changed := true
  if !changed then return e
  let m ← get
  return e.replace fun
    | .fvar id => m[id]?
    | e => if e.hasFVar then none else some e
termination_by bound

def substExpr (seed : HashMap FVarId Expr) (e : Expr) (types : TySubst := []) : StateT (HashMap FVarId Expr) TransM Expr := do
  substAt (← getThe State).vars.size types seed e

/-! ### Theorems and definitions in Lean -/

/-- Only count the environment after a collision. At most one candidate
    per declaration can be in use. -/
def nameBudget (env : Environment) : Nat :=
  env.constants.fold (fun k _ _ => k + 1) 1

def freshAux : TransM Name := do
  let env ← getEnv
  let s ← get
  let candidate (i : Nat) := s.auxPrefix ++ Name.mkSimple s!"_step_{i}"
  let i := s.auxIdx + 1
  if !env.contains (candidate i) then
    modify fun s => { s with auxIdx := i }
    return candidate i
  for k in [:nameBudget env] do
    let j := i + 1 + k
    if !env.contains (candidate j) then
      modify fun s => { s with auxIdx := j }
      return candidate j
  throwError "hol export: no unused auxiliary name"

def freshName (n : Name) : CoreM Name := do
  let env ← getEnv
  unless env.contains n do return n
  for k in [:nameBudget env] do
    let m := n.appendIndexAfter (k + 1)
    unless env.contains m do return m
  throwError "hol export: no unused variant of {n}"

/-- The name for the translation of the stored theorem `n`.  It is private to the module,
so that modules that translate the same theorem can be imported together. -/
def storedName (n : String) : TransM Name := do
  match (← get).localPrefix? with
  | some p => freshName (p ++ Name.mkSimple n)
  | none => freshName (mkPrivateName (← getEnv) (`HOL.Theorem ++ Name.mkSimple n))

def addThm (name : Name) (type value : Expr) : TransM Unit := do
  -- without this, the kernel and the writer of the `.olean` file visit equal terms again
  let (type, value) := ShareCommon.shareCommon' (type, value)
  addDecl <| .thmDecl { name, levelParams := [], type, value }

def addDef (name : Name) (type value : Expr) : TransM Unit := do
  addDecl <| .defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  modifyEnv (addNoncomputable · name)

/-- Give arbitrary values to the variables of a proof that are not among `xs`. -/
def closeProof (xs : Array Expr) (proof : Expr) : TransM Expr := do
  let inXs : HashSet FVarId := xs.foldl (fun s x => s.insert x.fvarId!) {}
  let mut seed : HashMap FVarId Expr := {}
  let mut types : TySubst := []
  for t in (← collect {} proof).types do
    unless inXs.contains t do
      let info ← varInfo t
      types := (.bool, info.name) :: types
      seed := (seed.insert t (.sort 0)).insert info.other.fvarId! (.const ``ne_prop [])
  let mut proof := proof
  if !seed.isEmpty then proof ← (substExpr seed proof types).run' {}
  let mut seed' : HashMap FVarId Expr := {}
  for x in (← collect {} proof).terms do
    unless inXs.contains x do
      let i ← varInfo x
      seed' := seed'.insert x (mkApp2 (.const ``Classical.choice [1]) i.type i.other)
  if !seed'.isEmpty then proof ← (substExpr seed' proof).run' {}
  return proof

/-- Turn a translated theorem into a Lean theorem, and refer to that. -/
def cut (r : Res) (name? : Option Name := none) : TransM Res := do
  let used ← collect {} r.proof
  let mut vs ← collect {} r.concl
  for h in used.hyps do vs ← collect vs (.fvar h)
  let xs ← vs.sorted
  let name ← match name? with
    | some n => pure n
    | none => freshAux
  addThm name (← abstractVars true xs r.concl) (← abstractVars false xs (← closeProof xs r.proof))
  return { concl := r.concl, proof := mkAppN (.const name []) xs }

/-- Adapt a proof whose inferred type is `t` to the statement `s`, optionally
    through its native form. -/
def certifyTail (what : String) (s proof t : Expr) : MetaM Expr := do
  if ← withoutModifyingState (isDefEq t s) then return ← mkExpectedTypeHint proof s
  let (s', e) ← clean s
  if ← isDefEq t s' then return ← mkEqMPR e proof
  throwError "hol export: the proof registered for {what} proves{indentExpr t}\ninstead of{
    indentExpr s}\nor its native form{indentExpr s'}"

/-- Bring a registered proof to the statement `s`, a closed proposition. -/
def certify (what : String) (s proof : Expr) : MetaM Expr := do
  if proof.isConstOf ``rfl then
    let p ← forallTelescope s fun xs c => do
      let some (_, a, b) := c.eq? | throwError "hol export: `rfl` was registered for {what}"
      unless ← isDefEq a b do
        throwError "hol export: `rfl`, registered for {what}, does not prove{indentExpr c}"
      mkLambdaFVars xs (← mkEqRefl a)
    return ← mkExpectedTypeHint p s
  let t ← inferType proof
  if t == s then return proof
  certifyTail what s proof t

/-! ### Types and terms -/

/-- Instantiate a template. -/
def applyTemplate (e : Expr) (args : Array Expr) : Expr :=
  go e args.size
where
  go : Expr → Nat → Expr
    | b, 0 => b.instantiateRev args
    | .lam _ _ b _, n + 1 => go b n
    | _, _ => e.beta args

/-- The distinct type variables of a type, sorted. -/
def sortedVars (t : Ty) : List String := t.vars.foldr Kernel.insertName []

mutual
def matchTy (pat : Ty) (t : Ty) (σ : HashMap String Ty) : Option (HashMap String Ty) :=
  match pat, t with
  | .var a, t => match σ[a]? with
    | some t' => if t' = t then some σ else none
    | none => some (σ.insert a t)
  | .bool, .bool => some σ
  | .fn a b, .fn a' b' => matchTy a a' σ >>= matchTy b b'
  | .app c l, .app c' l' =>
    if c = c' then matchArgs l l' σ else none
  | _, _ => none

def matchArgs (ps ts : List Ty) (σ : HashMap String Ty) : Option (HashMap String Ty) :=
  match ps, ts with
  | [], [] => some σ
  | p :: ps, t :: ts => matchTy p t σ >>= matchArgs ps ts
  | _, _ => none
end

def eqTypes (f : Expr) : TransM (Expr × Expr) :=
  match f with
  | .forallE _ a b _ => return (a, b)
  | _ => throwError "hol export: not a function type{indentExpr f}"

def mkEq' (t a b : Expr) : Expr := mkApp3 (.const ``Eq [1]) t a b

def destEq (e : Expr) : TransM (Expr × Expr × Expr) :=
  match e with
  | .app (.app (.app (.const ``Eq _) t) a) b => return (t, a, b)
  | _ => throwError "hol export: not an equation{indentExpr e}"

/-- The name for a bound variable.  The parser makes `\GEN%PVAR%0. ?x. SETSPEC GEN%PVAR%0 (P x) x` of
`{x | P x}`; that gets the name of `x`. -/
def binderName (x : String) (body : Term) : String :=
  if !x.startsWith "GEN%PVAR%" then x else match body with
    | .comb (.const "?" _) (.abs y _ (.comb _ (.var y' _))) => if y == y' then y else "z"
    | _ => "z"

namespace Replay

/-- Symbol resolution is the only way replay can enter another definition.
    It is separate from recursion on term/type syntax and proof scheduling. -/
structure Resolver where
  typeMap : String → TransM TypeMap
  constMap : String → TransM (ConstMap × Ty)

/-- Translate a type and construct its Nonempty witness. -/
def trTy (rsl : Resolver) (τ : Ty) : TransM (Expr × Expr) := do
  if let some r := (← get).types[τ]? then return r
  let r ← match τ with
    | .var a => tyVar a
    | .bool => pure (.sort 0, .const ``ne_prop [])
    | .fn a b => do
      let (a, _) ← trTy rsl a
      let (b, i) ← trTy rsl b
      pure (.forallE `a a b .default, mkApp3 (.const ``ne_fun []) a b i)
    | .app c l => do
      let mut args := #[]
      for _h : t in l do
        let (t, i) ← trTy rsl t
        args := (args.push t).push i
      let m ← rsl.typeMap c
      pure (applyTemplate m.type args, applyTemplate m.inst args)
  modify fun s => { s with types := s.types.insert τ r }
  return r

/-- Instantiate a constant at the occurrence type. -/
def trConst (rsl : Resolver) (c : String) (ty : Ty) : TransM Expr := do
  if let some r := (← get).constsAt[(c, ty)]? then return r
  let r ← if c = "=" then do
      let .fn a _ := ty | throwError "hol export: type of ="
      pure (.app (.const ``Eq [1]) (← trTy rsl a).1)
    else do
      let (m, σ) ← rsl.constMap c
      let some i := matchTy σ ty {} | throwError "hol export: type of '{c}'"
      let mut args := #[]
      for v in sortedVars σ do
        let (t, inst) ← trTy rsl (i.getD v .bool)
        args := (args.push t).push inst
      pure (applyTemplate m.value args)
  modify fun s => { s with constsAt := s.constsAt.insert (c, ty) r }
  return r

/-- Translate the strict subterms only. A cache hit requires exact syntax and scope. -/
def trTm (rsl : Resolver) (env : List (String × Ty)) (t : Term) : TransM Expr := do
  let compute (_ : Unit) : TransM Expr := do
    match t with
    | .var x ty =>
      match env.findIdx? (· == (x, ty)) with
      | some k => return .bvar k
      | none =>
        let (a, i) ← trTy rsl ty
        termVar x ty a i
    | .const c ty => trConst rsl c ty
    | .comb s t => return .app (← trTm rsl env s) (← trTm rsl env t)
    | .abs x ty t => return .lam (.mkSimple (binderName x t)) (← trTy rsl ty).1 (← trTm rsl ((x, ty) :: env) t) .default
  unless t matches .comb .. | .abs .. do return ← compute ()
  -- the table is taken out of the state, so that it is changed in place
  let tb ← modifyGet fun s => (s.tmHashes, { s with tmHashes := .mk ∅ })
  let (h, tb) := hashFast t tb
  modify fun s => { s with tmHashes := tb }
  let key := (h.1, hash env)
  if let some (u, env', e) := (← get).terms[key]? then
    if env = env' && @decide _ (Term.fastEq t u) then return e
  let e ← compute ()
  modify fun s => { s with terms := s.terms.insert key (t, env, e) }
  return e

def trGiven (rsl : Resolver) (what : String) (φ : Term) (tvs : List String) (proof : Expr) : TransM Res := do
  let concl ← trTm rsl [] φ
  let mut xs := #[]
  for v in tvs do
    let (t, i) ← tyVar v
    xs := (xs.push t).push i
  xs := xs ++ (← collect {} concl).terms.map .fvar
  let p ← match (← get).certified[what]? with
    | some p => pure p
    | none =>
      let p ← certify what (← abstractVars true xs concl) proof
      modify fun s => { s with certified := s.certified.insert what p }
      pure p
  return { concl, proof := p.beta xs }

def trDefinition (rsl : Resolver) (c : String) : TransM Res := do
  let (m, σ) ← rsl.constMap c
  let some (.constDef _ rhs, _) := (← read).consts[c]? | throwError "hol export: '{c}' is not defined"
  let some p := m.proof?
    | throwError "hol export: a proof uses the definition of '{c}', but no proof of it was {
      ""}registered.  Statement:{indentExpr (← trTm rsl [] (Term.mkEq (.const c σ) rhs))}"
  trGiven rsl s!"the definition of '{c}'" (Term.mkEq (.const c σ) rhs) (sortedVars σ) p

def trTypeDef (rsl : Resolver) (n : String) (repAbs : Bool) : TransM Res := do
  let some (.typeDef _ abs rep vs P _) := (← read).types[n]?
    | throwError "hol export: '{n}' is not a defined type"
  let c := if repAbs then rep else abs
  let some φ := (Decl.typeDefAxioms n abs rep vs P)[if repAbs then 1 else 0]?
    | throwError "hol export: type definition"
  let (m, _) ← rsl.constMap c
  let some p := m.proof?
    | throwError "hol export: a proof uses the definition of the type '{n}', but no proof was {
      ""}registered for '{c}'.  Statement:{indentExpr (← trTm rsl [] φ)}"
  trGiven rsl s!"the constant '{c}' of a type definition" φ vs p

def trAxiom (rsl : Resolver) (φ : Term) : TransM Res := do
  let concl ← trTm rsl [] φ
  let xs ← (← collect {} concl).sorted
  let s ← abstractVars true xs concl
  let axs := (← getMaps).axs
  let mut found := none
  for p in axs do
    if (← inferType p) == s then found := some p; break
  if found.isNone then
    let (s', e) ← clean s
    for p in axs do
      if ← isDefEq (← inferType p) s' then found := some (← mkEqMPR e p); break
  let some p := found
    | throwError "hol export: unknown axiom; register a proof with `hol_map_axiom`{indentExpr s}"
  return { concl, proof := p.beta xs }

def trNode (rsl : Resolver) (p : Prf) (prems : List Res) : TransM Res := do
  match p, prems with
  | .refl t, _ =>
    let (τ, _) ← trTy rsl t.typeOf
    let t ← trTm rsl [] t
    return { concl := mkEq' τ t t, proof := mkApp2 (.const ``Eq.refl [1]) τ t }
  | .trans .., [p, q] =>
    let (τ, s, t) ← destEq p.concl
    let (_, _, u) ← destEq q.concl
    return { concl := mkEq' τ s u, proof := mkApp6 (.const ``Eq.trans [1]) τ s t u p.proof q.proof }
  | .mkComb .., [p, q] =>
    let (τ, f, g) ← destEq p.concl
    let (_, x, y) ← destEq q.concl
    let (a, b) ← eqTypes τ
    return {
      concl := mkEq' b (.app f x) (.app g y)
      proof := mkAppN (.const ``congr [1, 1]) #[a, b, f, g, x, y, p.proof, q.proof] }
  | .abs x ty _, [p] =>
    let (a, i) ← trTy rsl ty
    let v ← termVar x ty a i
    let (b, l, r) ← destEq p.concl
    let lam (e : Expr) : Expr := .lam (.mkSimple x) a (e.abstract #[v]) .default
    let l := lam l
    let r := lam r
    return {
      concl := mkEq' (.forallE `a a b .default) l r
      proof := mkApp5 (.const ``Export.abs []) a b l r (lam p.proof) }
  | .beta t, _ =>
    let .comb (.abs _ _ b) _ := t | throwError "hol export: BETA"
    let (τ, _) ← trTy rsl b.typeOf
    let t ← trTm rsl [] t
    let b ← trTm rsl [] b
    return { concl := mkEq' τ t b, proof := mkApp2 (.const ``Eq.refl [1]) τ b }
  | .assume t, _ =>
    let c ← trTm rsl [] t
    return { concl := c, proof := ← hypVar c }
  | .eqMp .., [p, q] =>
    let (_, a, b) ← destEq p.concl
    return { concl := b, proof := mkApp4 (.const ``Eq.mp [0]) a b p.proof q.proof }
  | .deductAntisym .., [p, q] =>
    let imp (c : Expr) (e : Expr) : TransM Expr := do
      return .lam `h c (e.abstract #[← hypVar c]) .default
    return {
      concl := mkEq' (.sort 0) p.concl q.concl
      proof := mkApp4 (.const ``deduct []) p.concl q.concl
        (← imp p.concl q.proof) (← imp q.concl p.proof) }
  | .instType i _, [p] =>
    let mut seed : HashMap FVarId Expr := {}
    for (τ, a) in i.reverse do -- the first pair for a variable counts
      let (t, inst) ← tyVar a
      let (t', inst') ← trTy rsl τ
      seed := (seed.insert t.fvarId! t').insert inst.fvarId! inst'
    subst i seed p
  | .inst θ _, [p] =>
    let mut seed : HashMap FVarId Expr := {}
    for (t, x, ty) in θ.reverse do
      let (a, i) ← trTy rsl ty
      seed := seed.insert (← termVar x ty a i).fvarId! (← trTm rsl [] t)
    subst [] seed p
  | .ax φ, _ => trAxiom rsl φ
  | .definition c, _ => trDefinition rsl c
  | .typeDefAbsRep n, _ => trTypeDef rsl n false
  | .typeDefRepAbs n, _ => trTypeDef rsl n true
  | .stored n, _ =>
    let some r := (← get).storedDone[n]? | throwError "hol export: stored theorem '{n}'"
    return r
  | _, _ => throwError "hol export: malformed proof"
where
  subst (types : TySubst) (seed : HashMap FVarId Expr) (p : Res) : TransM Res := do
    let act := do return (← substExpr seed p.concl types, ← substExpr seed p.proof types)
    let (concl, proof) ← act.run' {}
    return { p with concl, proof }

/-- A copying rule may first replace a large premise by a reference. -/
def cutPremise (nodes : Array Node) (rs : Array Res) (j : Nat) : TransM (Array Res) := do
  let limit := if nodes[j]!.uses > 1 then cutShared else cutCopied
  if rs[j]!.size > limit then return rs.set! j (← cut rs[j]!)
  return rs

def preparePremises (nodes : Array Node) (rs : Array Res) (n : Node) : TransM (Array Res) :=
  if n.prf matches .inst .. | .instType .. | .abs .. | .deductAntisym .. then
    n.premises.foldlM (cutPremise nodes) rs
  else pure rs

def stats (prems : List Res) (r : Res) : Res :=
  {r with size := prems.foldl (· + ·.size) 1, depth := prems.foldl (max · ·.depth) 0 + 1}

/-- One iteration of the actual array interpreter. -/
def trAt (rsl : Resolver) (nodes : Array Node) (rs : Array Res) (i : Nat) :
    TransM (Array Res) := do
  let n := nodes[i]!
  let rs ← preparePremises nodes rs n
  let prems := n.premises.map (rs[·]!)
  let r := stats prems (← trNode rsl n.prf prems)
  if i + 1 < nodes.size && (r.size > cutMax || r.depth > cutDepth) then
    return rs.push (← cut r)
  return rs.push r

def resetTerms : TransM Unit :=
  modify fun s => { s with tmHashes := .mk ∅, terms := {} }

def trNodes (rsl : Resolver) (nodes : Array Node) : TransM Res := do
  resetTerms
  let mut rs : Array Res := Array.mkEmpty nodes.size
  for i in [0:nodes.size] do
    rs ← trAt rsl nodes rs i
  match rs.back? with
  | some r => return r
  | none => throwError "hol export: empty proof"

def storedStatement (rsl : Resolver) (th : Thm) : TransM (Expr × Array Expr × Expr) := do
  let concl ← trTm rsl [] th.concl
  let mut vs ← collect {} concl
  for h in th.hyps do vs ← collect vs (← hypVar (← trTm rsl [] h))
  let xs ← vs.sorted
  return (concl, xs, ← abstractVars true xs concl)

def knownProof (rsl : Resolver) (n : String) (th : Thm) : TransM (Option Expr) := do
  let maps ← getMaps
  if let some p := maps.thms[n]? then
    let (_, _, s) ← storedStatement rsl th
    return some (← certify s!"the theorem '{n}'" s p)
  let some d := maps.exported[n]? | return none
  let some info := (← getEnv).find? d | return none
  let (_, _, s) ← storedStatement rsl th
  return if info.type == s then some (.const d []) else none

def finishStored (rsl : Resolver) (n : String) (th : Thm) (p : Expr) : TransM Unit := do
  let (concl, xs, _) ← storedStatement rsl th
  modify fun s => { s with storedDone := s.storedDone.insert n { concl, proof := p.beta xs } }

abbrev Cache := HashMap String Name

def replayFresh (rsl : Resolver) (n : String) (th : Thm) (nodes : Array Node) : TransM Unit := do
  let saved := ((← get).auxPrefix, (← get).auxIdx)
  let (_, xs, s) ← storedStatement rsl th
  let name ← storedName n
  modify fun s => { s with auxPrefix := name, auxIdx := 0 }
  let result ← trNodes rsl nodes
  modify fun s => { s with auxPrefix := saved.1, auxIdx := saved.2 }
  addThm name s (← abstractVars false xs (← closeProof xs result.proof))
  if (← get).localPrefix?.isNone then addEntry (.exported n name)
  finishStored rsl n th (.const name [])

/-- A cache hit is only a hint. A stale entry requests a restart. -/
def replayJob (rsl : Resolver) (cached : Cache) (n : String) (th : Thm)
    (nodes : Array Node) : TransM Bool := do
  if (← get).storedDone.contains n then return false
  if let some p ← knownProof rsl n th then
    finishStored rsl n th p
    return false
  if cached.contains n then return true
  replayFresh rsl n th nodes
  return false

def replayJobs (rsl : Resolver) (store : String → Option Thm) (cached : Cache) :
    List Schedule.Job → TransM (Option String)
  | [] => pure none
  | (n,nodes)::jobs => do
    let some th := store n | throwError "hol export: no theorem is stored as '{n}'"
    if ← replayJob rsl cached n th nodes then return some n
    replayJobs rsl store cached jobs

theorem cache_decreases {cache : Cache} {n : String} (h : n ∈ cache) :
    (cache.erase n).size < cache.size := by
  have hn := _root_.Std.HashMap.isEmpty_eq_false_iff_exists_mem.mpr (Exists.intro n h)
  simp [_root_.Std.HashMap.isEmpty_eq_size_eq_zero] at hn
  rw [_root_.Std.HashMap.size_erase, ite_eq_left h]
  omega

/-- Each retry strictly decreases the cache. No global retry counter. -/
def trStoredLoop (rsl : Resolver) (root : String) (store : String → Option Thm)
    (maps : Maps) (cached : Cache) : TransM Unit := do
  let done := (← get).storedDone
  let load := Schedule.fromStore store fun n =>
    done.contains n || maps.thms.contains n || cached.contains n
  let some plan := Schedule.plan load [root] | throwError "hol export: no schedule"
  match plan with
  | .error msg => throwError msg
  | .ok jobs =>
    match ← replayJobs rsl store cached jobs with
    | none => return
    | some n =>
      if _h : n ∈ cached then trStoredLoop rsl root store maps (cached.erase n)
      else throwError "hol export: unknown cache entry '{n}'"
termination_by cached.size
decreasing_by exact cache_decreases (by assumption)

def trStored (rsl : Resolver) (root : String) : TransM Unit := do
  if (← get).storedDone.contains root then return
  let ctx ← read
  let maps ← getMaps
  trStoredLoop rsl root ctx.stored maps maps.exported

/-- Replay the scheduled dependencies before the root. -/
def trPrf (rsl : Resolver) (p : Prf) : TransM Res := do
  let nodes := linearize p
  for n in storedNames nodes do trStored rsl n
  trNodes rsl nodes

/-- Construct the subtype and the abstraction and representation theorems. -/
def defineType (rsl : Resolver) (c abs rep : String) (vs : List String) (P x : Term) : TransM Unit := do
  let some w := (← read).tyWitness c
    | throwError "hol export: the theorem from which the type '{c}' was defined is not known"
  unless w.hyps.isEmpty && w.concl = .comb P x do
    throwError "hol export: wrong theorem given as the origin of the type '{c}'"
  let saved := ((← get).auxPrefix, (← get).auxIdx)
  let tyName ← freshName ((← read).autoRoot ++ `Types ++ Name.mkSimple c)
  modify fun s => { s with auxPrefix := tyName, auxIdx := 0 }
  let r ← trPrf rsl w.prf
  modify fun s => { s with auxPrefix := saved.1, auxIdx := saved.2 }
  let P' ← trTm rsl [] P
  let x' ← trTm rsl [] x
  let (a, _) ← trTy rsl (Decl.repTy P)
  -- `∃ x, P x`; variables of `x` do not matter
  let exProof := mkApp4 (.const ``Exists.intro [1]) a P' x' r.proof
  let ex ← cut { concl := mkApp2 (.const ``Exists [1]) a P', proof := exProof }
    (some (← freshName (tyName ++ `ex)))
  let mut xs := #[]
  for v in vs do
    let (t, i) ← tyVar v
    xs := (xs.push t).push i
  let ty := mkApp2 (.const ``Subtype [1]) a P'
  addDef tyName (explicit (← abstractVars true xs (.sort 1))) (← abstractVars false xs ty)
  let tyC := mkAppN (.const tyName []) xs
  let neName := tyName ++ `nonempty
  addThm neName (← abstractVars true xs (.app (.const ``Nonempty [1]) tyC))
    (← abstractVars false xs (mkApp3 (.const ``ne_sub []) a P' ex.proof))
  addInstance neName .global (eval_prio default)
  -- the two constants
  let absName ← freshName ((← read).autoRoot ++ `Const ++ Name.mkSimple abs)
  addDef absName (← abstractVars true xs (.forallE `r a tyC .default))
    (← abstractVars false xs (mkApp3 (.const ``absSub []) a P' ex.proof))
  let repName ← freshName ((← read).autoRoot ++ `Const ++ Name.mkSimple rep)
  addDef repName (← abstractVars true xs (.forallE `a tyC a .default))
    (← abstractVars false xs (.lam `a tyC (mkApp3 (.const ``Subtype.val [1]) a P' (.bvar 0)) .default))
  let tmpl (e : Expr) : TransM Expr := abstractVars false xs e
  addEntry (.type c {
    type := ← tmpl tyC, inst := ← tmpl (mkAppN (.const neName []) xs), auto := true })
  addEntry (.const abs {
    value := ← tmpl (mkAppN (.const absName []) xs), auto := true
    proof? := some (← tmpl (mkApp3 (.const ``abs_rep_sub []) a P' ex.proof)) })
  addEntry (.const rep {
    value := ← tmpl (mkAppN (.const repName []) xs), auto := true
    proof? := some (← tmpl (mkApp3 (.const ``rep_abs_sub []) a P' ex.proof)) })
  modify fun s => { s with
    checked := s.checked.insert abs |>.insert rep, checkedTypes := s.checkedTypes.insert c }

/-- Is `m` the subtype for the predicate `P` of a type definition with the type variables `vs`? -/
def isSubtypeMap (rsl : Resolver) (m : TypeMap) (vs : List String) (P : Term) : TransM Bool := do
  let mut args := #[]
  for v in vs do
    let (t, i) ← tyVar v
    args := (args.push t).push i
  let .const n _ := (applyTemplate m.type args).getAppFn | return false
  let some (.defnInfo info) := (← getEnv).find? n | return false
  let (a, _) ← trTy rsl (Decl.repTy P)
  return info.value.beta args == mkApp2 (.const ``Subtype [1]) a (← trTm rsl [] P)

def typeMap (rsl : Resolver) (c : String) : TransM TypeMap := do
  match (← getMaps).types[c]?, (← read).types[c]? with
  | some m, d? =>
    -- an automatic definition from another run may belong to another theory
    if m.auto && !(← get).checkedTypes.contains c then
      modify fun s => { s with checkedTypes := s.checkedTypes.insert c }
      let ok ← match d? with
        | some (.typeDef _ _ _ vs P _) => isSubtypeMap rsl m vs P
        | _ => pure false
      unless ok do throwError "hol export: the Lean definition made earlier for the type '{c}' does not agree {
        ""}with its HOL definition in the present theory"
    return m
  | none, some (.typeDef _ abs rep vs P x) =>
    if (← get).localPrefix?.isSome then throwError "hol export: the type '{c}' has no {
      ""}counterpart in Lean yet, and a tactic cannot define it"
    defineType rsl c abs rep vs P x
    match (← getMaps).types[c]? with
    | some m => return m
    | none => throwError "hol export: type {c}"
  | none, _ => throwError "hol export: the type constructor '{c}' has no definition; {
      ""}register a Lean type with `hol_map_type`"

def checkAuto (rsl : Resolver) (c : String) (m : ConstMap) (d : Decl) (σ : Ty) : TransM Unit := do
  let mut args := #[]
  for v in sortedVars σ do
    let (t, i) ← tyVar v
    args := (args.push t).push i
  let ok ← match d with
    | .constDef _ rhs => do
      let v := applyTemplate m.value args
      let .const n _ := v.getAppFn | pure false
      let some (.defnInfo info) := (← getEnv).find? n | pure false
      pure (info.value.beta v.getAppArgs == (← trTm rsl [] rhs))
    | .typeDef n _ _ vs P _ => do isSubtypeMap rsl (← rsl.typeMap n) vs P
    | _ => pure false
  unless ok do throwError "hol export: the Lean definition made earlier for '{c}' does not agree {
    ""}with its HOL definition in the present theory"

def constMap (rsl : Resolver) (c : String) : TransM (ConstMap × Ty) := do
  let some (d, σ) := (← read).consts[c]? | throwError "hol export: unknown constant '{c}'"
  match (← getMaps).consts[c]? with
  | some m =>
    -- an automatic definition from another run may belong to another theory
    if m.auto && !(← get).checked.contains c then
      modify fun s => { s with checked := s.checked.insert c }
      checkAuto rsl c m d σ
    return (m, σ)
  | none =>
    if (← get).localPrefix?.isSome then throwError "hol export: the constant '{c}' has no {
      ""}counterpart in Lean yet, and a tactic cannot define it"
    match d with
    | .constDef _ rhs =>
      let rhs' ← trTm rsl [] rhs
      let (ty, _) ← trTy rsl σ
      let mut xs := #[]
      for v in sortedVars σ do
        let (t, i) ← tyVar v
        xs := (xs.push t).push i
      let name ← freshName ((← read).autoRoot ++ `Const ++ Name.mkSimple c)
      addDef name (← abstractVars true xs ty) (← abstractVars false xs rhs')
      let value := mkAppN (.const name []) xs
      let m : ConstMap := {
        value := ← abstractVars false xs value, auto := true
        proof? := some (← abstractVars false xs (mkApp2 (.const ``Eq.refl [1]) ty value)) }
      addEntry (.const c m)
      modify fun s => { s with checked := s.checked.insert c }
      return (m, σ)
    | .typeDef n .. =>
      discard <| rsl.typeMap n
      match (← getMaps).consts[c]? with
      | some m => return (m, σ)
      | none => throwError "hol export: the type '{n}' has a Lean counterpart, but '{c}' has none; {
          ""}register one with `hol_map_const`"
    | _ => throwError "hol export: the constant '{c}' has no definition; {
        ""}register a Lean term with `hol_map_const`"

abbrev Signature := HashSet (Bool × String)

theorem erase_lt {s : Signature} {k : Bool × String} (h : k ∈ s) :
    (s.erase k).size < s.size := by
  have hn := _root_.Std.HashSet.isEmpty_eq_false_iff_exists_mem.mpr (Exists.intro k h)
  simp [_root_.Std.HashSet.isEmpty_eq_size_eq_zero] at hn
  rw [_root_.Std.HashSet.size_erase, ite_eq_left h]
  omega

/-- Erasing a symbol along the current path prevents cyclic automatic
    definitions. Sibling branches receive the original signature. -/
def resolve (s : Signature) : Resolver := {
  typeMap c := do
    if _h : (true,c) ∈ s then typeMap (resolve (s.erase (true,c))) c
    else
      let some m := (← getMaps).types[c]? | throwError "hol export: cyclic or unknown type '{c}'"
      return m
  constMap c := do
    if _h : (false,c) ∈ s then constMap (resolve (s.erase (false,c))) c
    else
      let some (_,σ) := (← read).consts[c]? | throwError "hol export: unknown constant '{c}'"
      let some m := (← getMaps).consts[c]? | throwError "hol export: cyclic constant '{c}'"
      return (m,σ)
}
termination_by s.size
decreasing_by all_goals exact erase_lt (by assumption)

end Replay

private def resolver : TransM Replay.Resolver := do return Replay.resolve (← read).signature

def trTy (τ : Ty) : TransM (Expr × Expr) := do
  Replay.trTy (← resolver) τ

def typeMap (c : String) : TransM TypeMap := do
  (← resolver).typeMap c

def defineType (c abs rep : String) (vs : List String) (P x : Term) : TransM Unit := do
  Replay.defineType (← resolver) c abs rep vs P x

def constMap (c : String) : TransM (ConstMap × Ty) := do
  (← resolver).constMap c

def checkAuto (c : String) (m : ConstMap) (d : Decl) (σ : Ty) : TransM Unit := do
  Replay.checkAuto (← resolver) c m d σ

def trConst (c : String) (ty : Ty) : TransM Expr := do
  Replay.trConst (← resolver) c ty

def trTm (env : List (String × Ty)) (t : Term) : TransM Expr := do
  Replay.trTm (← resolver) env t

def trGiven (what : String) (φ : Term) (tvs : List String) (proof : Expr) : TransM Res := do
  Replay.trGiven (← resolver) what φ tvs proof

def trDefinition (c : String) : TransM Res := do
  Replay.trDefinition (← resolver) c

def trTypeDef (n : String) (repAbs : Bool) : TransM Res := do
  Replay.trTypeDef (← resolver) n repAbs

def trAxiom (φ : Term) : TransM Res := do
  Replay.trAxiom (← resolver) φ

def trNodes (nodes : Array Node) : TransM Res := do
  Replay.trNodes (← resolver) nodes

def trNode (p : Prf) (prems : List Res) : TransM Res := do
  Replay.trNode (← resolver) p prems

def trPrf (p : Prf) : TransM Res := do
  Replay.trPrf (← resolver) p

def trStored (n : String) : TransM Unit := do
  Replay.trStored (← resolver) n

end HOL.Export
