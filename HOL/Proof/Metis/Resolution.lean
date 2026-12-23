import HOL.Proof.Metis.Rewrite
import HOL.Proof.Metis.Model
/-
Metis: clauses with ids and ordering constraints, the active and the waiting set, and the
resolution proof procedure.  See HOL/Proof/Metis/Basic.lean for the origin and the authors.
-/
namespace HOL.Metis_prover

variable {σ α β : Type}

/-! ### Clause = id + thm -/

inductive Clause.LiteralOrder where
  | No_literal_order
  | Unsigned_literal_order
  | Positive_literal_order
  deriving BEq

structure Clause.Parameters where
  ordering : Knuth_bendix_order.Kbo
  orderLiterals : Clause.LiteralOrder
  orderTerms : Bool

def Clause.default : Clause.Parameters where
  ordering := Knuth_bendix_order.default
  orderLiterals := .Positive_literal_order
  orderTerms := true
instance : Inhabited Clause.Parameters := ⟨Clause.default⟩

structure Clause where
  parameters : Clause.Parameters
  id : Int
  thm : Thm
  deriving Inhabited

namespace Clause

/-- The ids are not reused by the later calls of the prover. -/
def newId : M σ Int := do (← read).clauseId.modifyGet fun n => ((n : Int), n + 1)

protected def toString (cl : Clause) : String := cl.thm.toString
def equalThms (cl cl' : Clause) : Bool := cl.thm.equal cl'.thm
def newClause (parameters : Parameters) (thm : Thm) : M σ Clause :=
  return { parameters, id := ← newId, thm }
def literals (cl : Clause) : Literal.Set := cl.thm.clause
def isTautology (cl : Clause) : Bool := cl.thm.isTautology
def isContradiction (cl : Clause) : Bool := cl.thm.isContradiction

/-! The term ordering is used to cut down inferences -/

def strictlyLess (ordering : Knuth_bendix_order.Kbo) (x y : Term) : Bool :=
  Knuth_bendix_order.compare ordering x y == some .lt
def isLargerTerm (p : Parameters) (l_r : Term × Term) : Bool :=
  !p.orderTerms || !strictlyLess p.ordering l_r.1 l_r.2
def atomToTerms (atm : Atom) : List Term :=
  match atm.destEq with
  | none => [.Fn atm.1 atm.2]
  | some (l, r) => [l, r]
def notStrictlyLess (ordering : Knuth_bendix_order.Kbo) (xs ys : List Term) : Bool :=
  !xs.all fun x => ys.any fun y => strictlyLess ordering x y
def isLargerLiteral (p : Parameters) (lits : Literal.Set) : Literal → Bool :=
  let terms (q : Literal → Bool) : List Term :=
    lits.foldl (fun (lit, acc) => if q lit then atomToTerms lit.2 ++ acc else acc) []
  match p.orderLiterals with
  | .No_literal_order => fun _ => true
  | .Unsigned_literal_order =>
    let tms := terms fun _ => true
    fun (_, atm') => notStrictlyLess p.ordering (atomToTerms atm') tms
  | .Positive_literal_order => match lits.pick with
    | none => fun _ => true
    | some (pol, _) =>
      let tms := terms fun lit => lit.1 == pol
      fun (pol', atm') =>
        if pol != pol' then pol else notStrictlyLess p.ordering (atomToTerms atm') tms

def largestLiterals (cl : Clause) : Literal.Set :=
  let litSet := cl.literals
  let isLarger := isLargerLiteral cl.parameters litSet
  litSet.foldl (fun (lit, s) => if isLarger lit then s.add lit else s) .empty
def largestEquations (cl : Clause) : List (Literal × Rewrite.Orient × Term) :=
  let addEq (lit : Literal) (ort : Rewrite.Orient) (l_r : Term × Term)
      (acc : List (Literal × Rewrite.Orient × Term)) : List (Literal × Rewrite.Orient × Term) :=
    if isLargerTerm cl.parameters l_r then (lit, ort, l_r.1) :: acc else acc
  cl.largestLiterals.foldl (fun (lit, acc) => match lit.destEq with
    | none => acc
    | some (l, r) => addEq lit .Left_to_right (l, r) (addEq lit .Right_to_left (r, l) acc)) []
private def addLit : Literal × List (Literal × Term.Path × Term) → List (Literal × Term.Path × Term) :=
  fun (lit, acc) =>
    lit.nonVarTypedSubterms.foldl (fun acc (path, tm) => (lit, path, tm) :: acc) acc
def largestSubterms (cl : Clause) : List (Literal × Term.Path × Term) :=
  cl.largestLiterals.foldl addLit []
def allSubterms (cl : Clause) : List (Literal × Term.Path × Term) := cl.literals.foldl addLit []

/-! Subsumption -/

def subsumes (subs : Subsume Clause) (cl : Clause) : M σ Bool := subs.isStrictlySubsumed cl.literals

/-! Simplifying rules: these preserve the clause id -/

def freshVars (cl : Clause) : M σ Clause := return { cl with thm := ← Rule.freshVars cl.thm }
def simplify (cl : Clause) : Option Clause := (Rule.simplify cl.thm).map ({ cl with thm := · })
def reduce (units : Units) (cl : Clause) : Clause := { cl with thm := units.reduce cl.thm }
def rewrite (rewr : Rewrite) (cl : Clause) : Option Clause := do
  let simp (th : Thm) : Option Thm :=
    rewr.rewriteIdRule (Knuth_bendix_order.compare cl.parameters.ordering) cl.id th
  let thm ← match rewr.peek cl.id with
    | none => simp cl.thm
    | some ((_, thm), _) => if rewr.isReduced then some thm else simp thm
  return { cl with thm }

/-! Inference rules: these generate new clause ids -/

def factor (cl : Clause) : M σ (List Clause) :=
  (Rule.factor' cl.largestLiterals).mapM fun sub => newClause cl.parameters (.subst sub cl.thm)

/-- The theorem of the resolvent, or `none` if the rule fails or violates the ordering
constraints -/
def resolveThm (cl1 : Clause) (lit1 : Literal) (cl2 : Clause) (lit2 : Literal) : Option Thm := do
  let p := cl1.parameters
  let sub ← lit1.unify Substitute.empty lit2.negate
  let lit1 := lit1.subst sub
  let lit2 := lit1.negate
  let th1 := Thm.subst sub cl1.thm
  let th2 := Thm.subst sub cl2.thm
  guard (isLargerLiteral p th1.clause lit1)
  guard (isLargerLiteral p th2.clause lit2)
  return .resolve lit1 th1 th2
def resolve (cl1 : Clause) (lit1 : Literal) (cl2 : Clause) (lit2 : Literal) : M σ (Option Clause) := do
  match resolveThm cl1 lit1 cl2 lit2 with
  | none => return none
  | some th => newClause cl1.parameters th

abbrev WithData := Clause × Literal × Rewrite.Orient × Term
abbrev IntoData := Clause × Literal × Term.Path × Term

def paramodulateThm : WithData → IntoData → Option Thm
  | (cl1, lit1, ort1, tm1), (cl2, lit2, path2, tm2) => do
    let p := cl1.parameters
    let sub ← Substitute.unify Substitute.empty tm1 tm2
    let lit1 := lit1.subst sub
    let lit2 := lit2.subst sub
    let th1 := Thm.subst sub cl1.thm
    let th2 := Thm.subst sub cl2.thm
    guard (isLargerLiteral p th1.clause lit1)
    guard (isLargerLiteral p th2.clause lit2)
    let eqn : Rule.Equation := (← lit1.destEq, th1)
    let eqn := match ort1 with
      | .Left_to_right => eqn
      | .Right_to_left => Rule.symEqn eqn
    guard (isLargerTerm p eqn.1)
    Rule.rewrRule eqn lit2 path2 th2
def paramodulate (w : WithData) (i : IntoData) : M σ (Option Clause) := do
  match paramodulateThm w i with
  | none => return none
  | some th => newClause w.1.parameters th

end Clause

/-! ### Collections of axioms and conjectures -/

structure Ax_cj_thm where
  axioms_thm : List Thm
  conjecture_thm : List Thm
structure Ax_cj_cl where
  axioms_cl : List Clause
  conjecture_cl : List Clause

/-! ### The active set of clauses -/

structure Active.Simplify where
  subsumes : Bool
  reduce : Bool
  rewrites : Bool

structure Active.Parameters where
  clause : Clause.Parameters
  prefactor : Active.Simplify
  postfactor : Active.Simplify

def Active.maxSimplify : Active.Simplify := { subsumes := true, reduce := true, rewrites := true }
def Active.default : Active.Parameters where
  clause := Clause.default
  prefactor := Active.maxSimplify
  postfactor := Active.maxSimplify
instance : Inhabited Active.Parameters := ⟨Active.default⟩

structure Active where
  parameters : Active.Parameters
  clauses : Intmap Clause := {}
  units : Units := Units.empty
  rewrite : Rewrite
  subsume : Subsume Clause := {}
  literals : Literal_net (Clause × Literal) := {}
  equations : Term_net Clause.WithData := {}
  subterms : Term_net Clause.IntoData := {}
  allSubterms : Term_net (Clause × Term) := {}
  deriving Inhabited

namespace Active

def empty (parameters : Parameters) : Active where
  parameters
  rewrite := .newRewrite (Knuth_bendix_order.compare parameters.clause.ordering)
def size (active : Active) : Nat := active.clauses.size
/-- The clauses, newest first -/
def clauseList (active : Active) : List Clause := active.clauses.foldl (fun acc _ cl => cl :: acc) []
def saturation (active : Active) : M σ (List Clause) := do
  let remove (acc : List Clause × Subsume Unit) (cl : Clause) : M σ (List Clause × Subsume Unit) :=
    return if ← acc.2.isStrictlySubsumed cl.literals then acc
      else (cl :: acc.1, acc.2.insert cl.literals ())
  let (cls, _) ← active.clauseList.foldlM remove ([], {})
  return (← cls.foldlM remove ([], {})).1
protected def toString (active : Active) : String := s!"Active\{{active.size}}"

/-! Simplify clauses -/

/-- Rewriting, and simplifying after it, until nothing changes: post-rewrite simplification can
enable more rewrites:
```
  ~(X = f(X)) \/ ~(g(Y) = f(X)) \/ ~(c = f(X))
 ---------------------------------------------- rewrite
  ~(X = f(X)) \/ ~(g(Y) = X) \/ ~(c = X)
 ---------------------------------------------- simplify
  ~(g(Y) = f(g(Y))) \/ ~(c = g(Y))
 ---------------------------------------------- rewrite
  ~(c = f(c)) \/ ~(c = g(Y))
```
This was first observed in a bug discovered by Martin Desharnais and Jasmin Blanchett. -/
partial def rewriteClause (rewr : Rewrite) (cl : Clause) : M σ (Option Clause) := do
  let cl' ← liftO "Clause.rewrite" (cl.rewrite rewr)
  if cl.equalThms cl' then return some cl
  match cl'.simplify with
  | none => return none
  | some cl'' => if cl'.equalThms cl'' then return some cl' else rewriteClause rewr cl''

def simplify (simp : Simplify) (units : Units) (rewr : Rewrite) (subs : Subsume Clause)
    (cl : Clause) : M σ (Option Clause) := do
  let some cl := cl.simplify | return none
  let some cl ← if simp.rewrites then rewriteClause rewr cl else pure (some cl) | return none
  let cl := if simp.reduce then cl.reduce units else cl
  return if ← pure simp.subsumes <&&> Clause.subsumes subs cl then none else some cl
def simplifyActive (simp : Simplify) (active : Active) (cl : Clause) : M σ (Option Clause) :=
  simplify simp active.units active.rewrite active.subsume cl

/-! Add a clause into the active set -/

def addUnit (units : Units) (cl : Clause) : Units :=
  match cl.thm.destUnit with
  | some lit => units.add (lit, cl.thm)
  | none => units
def addRewrite (rewrite : Rewrite) (cl : Clause) : M σ Rewrite :=
  match cl.thm.destUnitEq with
  | some l_r => liftO "Rewrite.orient: reflexive" (rewrite.add cl.id (l_r, cl.thm))
  | none => return rewrite
def addSubsume (subsume : Subsume Clause) (cl : Clause) : Subsume Clause :=
  subsume.insert cl.literals cl
def addLiterals (literals : Literal_net (Clause × Literal)) (cl : Clause) :
    Literal_net (Clause × Literal) :=
  cl.largestLiterals.foldl (fun (lit, literals) =>
    if lit.2.isEq then literals else literals.insert lit (cl, lit)) literals
def addEquations (equations : Term_net Clause.WithData) (cl : Clause) : Term_net Clause.WithData :=
  cl.largestEquations.foldl (fun equations (lit, ort, tm) =>
    equations.insert tm (cl, lit, ort, tm)) equations
def addSubterms (subterms : Term_net Clause.IntoData) (cl : Clause) : Term_net Clause.IntoData :=
  cl.largestSubterms.foldl (fun subterms (lit, path, tm) =>
    subterms.insert tm (cl, lit, path, tm)) subterms
def addAllSubterms (allSubterms : Term_net (Clause × Term)) (cl : Clause) :
    Term_net (Clause × Term) :=
  cl.allSubterms.foldl (fun allSubterms (_, _, tm) => allSubterms.insert tm (cl, tm)) allSubterms

def addClause (active : Active) (cl : Clause) : Active :=
  { active with
    clauses := active.clauses.insert cl.id cl
    subsume := addSubsume active.subsume cl
    literals := addLiterals active.literals cl
    equations := addEquations active.equations cl
    subterms := addSubterms active.subterms cl
    allSubterms := addAllSubterms active.allSubterms cl }
def addFactorClause (active : Active) (cl : Clause) : M σ Active :=
  return { active with
    units := addUnit active.units cl
    rewrite := ← addRewrite active.rewrite cl }

/-! Derive (unfactored) consequences of a clause -/

private def consOpt (o : M σ (Option Clause)) (acc : List Clause) : M σ (List Clause) :=
  return match ← o with
    | some cl' => cl' :: acc
    | none => acc
def deduceResolution (literals : Literal_net (Clause × Literal)) (cl : Clause) :
    Literal × List Clause → M σ (List Clause) := fun (lit, acc) =>
  if lit.2.isEq then return acc else
  (literals.unify lit.negate).foldlM (fun acc (cl1, lit1) => consOpt (cl1.resolve lit1 cl lit) acc) acc
def deduceParamodulationWith (subterms : Term_net Clause.IntoData) (cl : Clause)
    (acc : List Clause) : Literal × Rewrite.Orient × Term → M σ (List Clause) :=
  fun (lit, ort, tm) => (subterms.unify tm).foldlM
    (fun acc into => consOpt (Clause.paramodulate (cl, lit, ort, tm) into) acc) acc
def deduceParamodulationInto (equations : Term_net Clause.WithData) (cl : Clause)
    (acc : List Clause) : Literal × Term.Path × Term → M σ (List Clause) :=
  fun (lit, path, tm) => (equations.unify tm).foldlM
    (fun acc w => consOpt (Clause.paramodulate w (cl, lit, path, tm)) acc) acc
def deduce (active : Active) (cl : Clause) : M σ (List Clause) := do
  let lits := cl.largestLiterals
  let eqns := cl.largestEquations
  let subtms := if active.equations.null then [] else cl.largestSubterms
  let acc ← lits.foldlM (deduceResolution active.literals cl) []
  let acc ← eqns.foldlM (deduceParamodulationWith active.subterms cl) acc
  let acc ← subtms.foldlM (deduceParamodulationInto active.equations cl) acc
  return acc.reverse

/-! Extract clauses from the active set that can be simplified -/

def clause_rewritables (active : Active) : M σ Intset :=
  active.clauses.foldlM (fun ids id cl => do
    let cl' ← liftO "Clause.rewrite" (cl.rewrite active.rewrite)
    return if cl.equalThms cl' then ids else ids.insert id) {}
def orderedRedexResidues : Rule.Equation × Option Rewrite.Orient → List (Term × Term × Bool)
  | (((l, r), _), ort) => match ort with
    | none => []
    | some .Left_to_right => [(l, r, true)]
    | some .Right_to_left => [(r, l, true)]
def unorderedRedexResidues : Rule.Equation × Option Rewrite.Orient → List (Term × Term × Bool)
  | (((l, r), _), ort) => match ort with
    | none => [(l, r, false), (r, l, false)]
    | some _ => []
def rewrite_rewritables (active : Active) (rewr_ids : List Rewrite.EquationId) : Intset :=
  let order := Knuth_bendix_order.compare active.parameters.clause.ordering
  let addRewr (acc : Intset) (id : Rewrite.EquationId) : Intset :=
    if active.clauses.contains id then acc.insert id else acc
  let addReduce (acc : Intset) : Term × Term × Bool → Intset := fun (l, r, ord) =>
    let isValidRewr (tm : Term) : Bool :=
      match Substitute.matchTerms Substitute.empty l tm with
      | none => false
      | some sub => ord || order tm (Substitute.subst (Substitute.normalize sub) r) == some .gt
    (active.allSubterms.matched l).foldl (init := acc) fun acc (cl, tm) =>
      if acc.contains cl.id then acc else if !isValidRewr tm then acc else acc.insert cl.id
  let addEquation (redexResidues : _ → List (Term × Term × Bool)) (acc : Intset)
      (id : Rewrite.EquationId) : Intset :=
    match active.rewrite.peek id with
    | none => acc
    | some eqn_ort => (redexResidues eqn_ort).foldl addReduce acc
  let ids := rewr_ids.foldl addRewr {}
  let ids := rewr_ids.foldl (addEquation orderedRedexResidues) ids
  rewr_ids.foldl (addEquation unorderedRedexResidues) ids
def choose_clause_rewritables (active : Active) (ids : List Rewrite.EquationId) : Bool :=
  active.size ≤ ids.length
def rewritables (active : Active) (ids : List Rewrite.EquationId) : M σ Intset :=
  if choose_clause_rewritables active ids then clause_rewritables active
  else return rewrite_rewritables active ids
def delete (active : Active) (ids : Intset) : Active :=
  if ids.isEmpty then active else
  let clausePred (cl : Clause) : Bool := !ids.contains cl.id
  { active with
    clauses := active.clauses.filter fun id _ => !ids.contains id
    subsume := active.subsume.filter clausePred
    literals := active.literals.filter fun x => clausePred x.1
    equations := active.equations.filter fun x => clausePred x.1
    subterms := active.subterms.filter fun x => clausePred x.1
    allSubterms := active.allSubterms.filter fun x => clausePred x.1 }
def extract_rewritables (active : Active) : M σ (Active × List Clause) := do
  if active.rewrite.isReduced then return (active, [])
  let (rewrite, ids) ← liftO "Rewrite.reduce'" active.rewrite.reduce'
  let active := { active with rewrite }
  let ids ← rewritables active ids
  let cls ← ids.foldlM (init := []) fun acc id =>
    return (← liftO "Mmap.get: element not found" active.clauses[id]?) :: acc
  return (active.delete ids, cls)

/-! Factor clauses -/

def prefactor_simplify (active : Active) (subsume : Subsume Clause) (cl : Clause) :
    M σ (Option Clause) :=
  simplify active.parameters.prefactor active.units active.rewrite subsume cl
def postfactor_simplify (active : Active) (subsume : Subsume Clause) (cl : Clause) :
    M σ (Option Clause) :=
  simplify active.parameters.postfactor active.units active.rewrite subsume cl
def sort_utilitywise (cls : List Clause) : List Clause :=
  let utility (cl : Clause) : Int :=
    match cl.literals.size with
    | 0 => -1
    | 1 => if cl.thm.isUnitEq then 0 else 1
    | n => n
  Mlist.sortMap utility compare cls

abbrev FactorState := Active × Subsume Clause × List Clause

mutual
partial def post_factor (s : FactorState) (cl : Clause) : M σ FactorState := do
  let (active, subsume, acc) := s
  match ← postfactor_simplify active subsume cl with
  | none => return s
  | some cl' =>
    if cl'.equalThms cl then
      return (← active.addFactorClause cl, addSubsume subsume cl, cl :: acc)
    else
      -- If the clause was changed in the post-factor simplification step, then it may have
      -- altered the set of largest literals in the clause.  The safest thing to do is to
      -- factor again.
      factor1 s cl'
partial def factor1 (s : FactorState) (cl : Clause) : M σ FactorState := do
  (sort_utilitywise (cl :: (← cl.factor))).foldlM post_factor s
end
def pre_factor (s : FactorState) (cl : Clause) : M σ FactorState := do
  match ← prefactor_simplify s.1 s.2.1 cl with
  | none => return s
  | some cl => factor1 s cl
partial def factor' (active : Active) (acc : List Clause) (cls : List Clause) :
    M σ (Active × List Clause) := do
  if cls.isEmpty then return (active, acc.reverse)
  let cls := sort_utilitywise cls
  let (active, _, acc) ← cls.foldlM pre_factor (active, active.subsume, acc)
  let (active, cls) ← active.extract_rewritables
  factor' active acc cls
def factor (active : Active) (cls : List Clause) : M σ (Active × List Clause) := factor' active [] cls

/-! Create a new active clause set and initialize clauses -/

def newActive (parameters : Parameters) (ths : Ax_cj_thm) : M σ (Active × Ax_cj_cl) := do
  let mk_clause (th : Thm) : M σ Clause := Clause.newClause parameters.clause th
  let active := empty parameters
  let (active, axioms_cl) ← active.factor (← ths.axioms_thm.mapM mk_clause)
  let (active, conjecture_cl) ← active.factor (← ths.conjecture_thm.mapM mk_clause)
  return (active, { axioms_cl, conjecture_cl })

/-- Add a clause into the active set and deduce all consequences. -/
def add (active : Active) (cl : Clause) : M σ (Active × List Clause) := do
  match ← simplifyActive maxSimplify active cl with
  | none => return (active, [])
  | some cl' =>
    if cl'.isContradiction then return (active, [cl'])
    if !cl.equalThms cl' then return ← active.factor [cl']
    let active := active.addClause cl
    let cl ← cl.freshVars
    let cls ← active.deduce cl
    active.factor cls

end Active

/-! ### The waiting set of clauses -/

abbrev Waiting.Weight := Float

structure Waiting.ModelParameters where
  model : Model.Parameters
  initialPerturbations : Nat
  maxChecks : Option Nat
  perturbations : Nat
  weight : Waiting.Weight

structure Waiting.Parameters where
  symbolsWeight : Waiting.Weight
  variablesWeight : Waiting.Weight
  literalsWeight : Waiting.Weight
  modelsP : List Waiting.ModelParameters

abbrev Waiting.Distance := Float

structure Waiting (σ : Type) where
  parameters : Waiting.Parameters
  clauses : Heap (Waiting.Weight × Waiting.Distance × Clause)
  models : List (Model σ)

namespace Waiting

def defaultModels : List ModelParameters :=
  [{ model := Model.default
     initialPerturbations := 100
     maxChecks := some 20
     perturbations := 0
     weight := 1.0 }]
def default : Parameters :=
  { symbolsWeight := 1.0, literalsWeight := 1.0, variablesWeight := 1.0, modelsP := defaultModels }

def size (w : Waiting σ) : Nat := w.clauses.size
protected def toString (w : Waiting σ) : String := s!"Waiting\{{w.size}}"

/-! Perturbing the models -/

abbrev ModelClause := Name.Set × Literal.Set

def mkModelClause (cl : Clause) : ModelClause := (cl.literals.freeVars, cl.literals)
def perturbModel (vM : Model σ) (cls : List ModelClause) (n : Nat) : M σ Unit := do
  if cls.isEmpty then return
  n.forM fun _ _ => cls.forM fun (fv, cl) => do
    let vV ← Model.randomValuation vM.size fv
    unless ← Model.interpretClause vM vV cl do Model.perturbClause vM vV cl
def initialModel (axioms conjecture : List ModelClause) (parm : ModelParameters) : M σ (Model σ) := do
  let m ← Model.newModel parm.model
  perturbModel m conjecture parm.initialPerturbations
  perturbModel m axioms parm.initialPerturbations
  return m
def checkModels (parms : List ModelParameters) (models : List (Model σ)) (mcl : ModelClause) :
    M σ Float :=
  (parms.zip models).foldlM (init := 1.0) fun z (parm, model) => do
    let (vT, vF) ← Model.check Model.interpretClause parm.maxChecks model mcl.1 mcl.2
    return (1.0 + vT.toFloat / (vT + vF).toFloat ^ parm.weight) * z
def perturbModels (parms : List ModelParameters) (models : List (Model σ)) (cls : List ModelClause) :
    M σ Unit :=
  (parms.zip models).forM fun (parm, model) => perturbModel model cls parm.perturbations

/-! Clause weights -/

def clauseSymbols (cl : Literal.Set) : Float := cl.typedSymbols.toFloat
def clauseVariables (cl : Literal.Set) : Float := (cl.freeVars.size + 1).toFloat
def clauseLiterals (cl : Literal.Set) : Float := (Mset.size cl).toFloat
def clausePriority (cl : Clause) : Float := 1e-12 * cl.id.toNat.toFloat
def clauseWeight (parm : Parameters) (mods : List (Model σ)) (dist : Distance) (mcl : ModelClause)
    (cl : Clause) : M σ Weight := do
  let lits := cl.literals
  let symbolsW := clauseSymbols lits ^ parm.symbolsWeight
  let variablesW := clauseVariables lits ^ parm.variablesWeight
  let literalsW := clauseLiterals lits ^ parm.literalsWeight
  let modelsW ← checkModels parm.modelsP mods mcl
  let weight := dist * symbolsW * variablesW * literalsW * modelsW
  return weight + clausePriority cl

/-! Adding new clauses -/

def add' (waiting : Waiting σ) (dist : Distance) (mcls : List ModelClause) (cls : List Clause) :
    M σ (Waiting σ) := do
  let { parameters, clauses, models } := waiting
  let dist := dist + Float.log cls.length.toFloat
  let clauses ← (mcls.zip cls).foldlM (init := clauses) fun acc (mcl, cl) =>
    return acc.add (← clauseWeight parameters models dist mcl cl, dist, cl)
  perturbModels parameters.modelsP models mcls
  return { parameters, clauses, models }
def add (waiting : Waiting σ) (dist : Distance) (cls : List Clause) : M σ (Waiting σ) :=
  if cls.isEmpty then return waiting else add' waiting dist (cls.map mkModelClause) cls

def cmp (a b : Weight × Distance × Clause) : Ordering :=
  if a.1 < b.1 then .lt else if a.1 > b.1 then .gt else .eq
def empty (parameters : Parameters) (axioms conjecture : List ModelClause) : M σ (Waiting σ) :=
  return { parameters, clauses := .newHeap cmp
           models := ← parameters.modelsP.mapM (initialModel axioms conjecture) }
def newWaiting (parameters : Parameters) (cls : Ax_cj_cl) : M σ (Waiting σ) := do
  let mAxioms := cls.axioms_cl.map mkModelClause
  let mConjecture := cls.conjecture_cl.map mkModelClause
  let waiting ← empty parameters mAxioms mConjecture
  if cls.axioms_cl.isEmpty && cls.conjecture_cl.isEmpty then return waiting
  add' waiting 0.0 (mAxioms ++ mConjecture) (cls.axioms_cl ++ cls.conjecture_cl)

/-- Removing the lightest clause -/
def remove (waiting : Waiting σ) : Option ((Distance × Clause) × Waiting σ) := do
  let ((_, dcl), clauses) ← waiting.clauses.remove
  return (dcl, { waiting with clauses })

end Waiting

/-! ### The resolution proof procedure -/

structure Resolution.Parameters where
  activeP : Active.Parameters
  waitingP : Waiting.Parameters

structure Resolution (σ : Type) where
  parameters : Resolution.Parameters
  active : Active
  waiting : Waiting σ

namespace Resolution

def default : Parameters := { activeP := Active.default, waitingP := Waiting.default }

def newResolution (parameters : Parameters) (ths : Ax_cj_thm) : M σ (Resolution σ) := do
  let (active, cls) ← Active.newActive parameters.activeP ths
  let waiting ← Waiting.newWaiting parameters.waitingP cls
  return { parameters, active, waiting }

inductive Decision where
  | Contradiction (th : Thm)
  | Satisfiable (ths : List Thm)
  deriving Inhabited
inductive State (σ : Type) where
  | Decided (dec : Decision)
  | Undecided (res : Resolution σ)

def iterate (res : Resolution σ) : M σ (State σ) := do
  match res.waiting.remove with
  | none => return .Decided (.Satisfiable ((← res.active.saturation).map (·.thm)))
  | some ((d, cl), waiting) =>
    if cl.isContradiction then return .Decided (.Contradiction cl.thm)
    let (active, cls) ← res.active.add cl
    let waiting ← waiting.add d cls
    return .Undecided { res with active, waiting }
/-- `none` if there is no decision after `limit` steps -/
partial def loop (limit : Option Nat) (res : Resolution σ) : M σ (Option Decision) := do
  if limit == some 0 then return none
  match ← iterate res with
  | .Decided dec => return some dec
  | .Undecided res => loop (limit.map (· - 1)) res

end Resolution

/-- The refutation of the clauses by the default parameters, `none` if it takes more steps than `limit`.
(`Loop.run`) -/
def Loop.run (limit : Option Nat) (rules : List Thm) : M σ (Option Thm) := do
  let res ← Resolution.newResolution Resolution.default { axioms_thm := rules, conjecture_thm := [] }
  match ← res.loop limit with
  | none => return none
  | some (.Contradiction thm) => return some thm
  | some (.Satisfiable _) => failwith "metis: found satisfiable assignment"

end HOL.Metis_prover
