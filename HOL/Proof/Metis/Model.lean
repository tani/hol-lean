import HOL.Proof.Metis.Logic
/-
Metis: random finite models, by which clauses are weighted.  See HOL/Proof/Metis/Basic.lean for
the origin and the authors.

Names of functions and relations that have a fixed meaning in the models can be given to the
prover, but `METIS` names the constants by numbers, so that only the numerals and equality occur.
-/
namespace HOL.Metis_prover.Model

variable {σ α β : Type}

def maxSpace : Nat := 1000

/-! ### Helper functions -/

/-- The bound is the square root of the largest integer of OCaml. -/
def multInt (x y : Nat) : Option Nat :=
  let m := 2147483648
  if x ≤ m && y ≤ m then some (x * y) else none
/-- `x ^ y` unless it is too large -/
partial def expInt (x y : Nat) : Option Nat :=
  if y ≤ 1 then some (if y = 0 then 1 else x)
  else if x ≤ 1 then some x
  else iexp x y 1
where
  iexp (x y acc : Nat) : Option Nat :=
    if y % 2 = 0 then iexp' x y acc else do iexp' x y (← multInt acc x)
  iexp' (x y acc : Nat) : Option Nat :=
    if y = 1 then some acc else do iexp (← multInt x x) (y / 2) acc

def boolToInt (b : Bool) : Int := if b then 1 else 0
def intToBool (i : Int) : Bool := i = 1

/-- A model of size `N` has integer elements `0...N-1`. -/
abbrev Element := Int

def zeroElement : Element := 0
def incrementElement (n : Nat) (i : Element) : Option Element :=
  if i + 1 = n then none else some (i + 1)
def elementListSpace (n arity : Nat) : Option Nat := do
  let m ← expInt n arity
  if m ≤ maxSpace then some m else none
def elementListIndex (n : Nat) (elts : List Element) : Nat :=
  (elts.foldl (fun (acc elt : Int) => n * acc + elt) 0).toNat

/-! ### The parts of the model that are fixed -/

/-- Larger maps than `NameArity.Map` -/
abbrev Map (β : Type) := Std.TreeMap NameArity β NameArity.compare

/-- The first argument is the size of the model. -/
abbrev FixedFunction := Nat → List Element → Option Element
abbrev FixedRelation := Nat → List Element → Option Bool

structure Fixed where
  functions : Map FixedFunction := {}
  relations : Map FixedRelation := {}
  deriving Inhabited

def uselessFixedFunction : FixedFunction := fun _ _ => none
def uselessFixedRelation : FixedRelation := fun _ _ => none

/-! A wrong number of arguments is an exception `Bug` upstream; it cannot occur, since the
functions are found by their arities. -/

def fixed0 (f : Nat → Option β) (sz : Nat) : List Element → Option β
  | [] => f sz
  | _ => none
def fixed1 (f : Nat → Element → Option β) (sz : Nat) : List Element → Option β
  | [x] => f sz x
  | _ => none
def fixed2 (f : Nat → Element → Element → Option β) (sz : Nat) : List Element → Option β
  | [x, y] => f sz x y
  | _ => none

def emptyFixed : Fixed := {}
def peekFunctionFixed (fix : Fixed) (na : NameArity) : Option FixedFunction := fix.functions[na]?
def peekRelationFixed (fix : Fixed) (na : NameArity) : Option FixedRelation := fix.relations[na]?
def getFunctionFixed (fix : Fixed) (na : NameArity) : FixedFunction :=
  (peekFunctionFixed fix na).getD uselessFixedFunction
def getRelationFixed (fix : Fixed) (na : NameArity) : FixedRelation :=
  (peekRelationFixed fix na).getD uselessFixedRelation
def insertFunctionFixed (fix : Fixed) (na : NameArity) (f : FixedFunction) : Fixed :=
  { fix with functions := fix.functions.insert na f }
def insertRelationFixed (fix : Fixed) (na : NameArity) (r : FixedRelation) : Fixed :=
  { fix with relations := fix.relations.insert na r }
/-- The names must be different (otherwise `Bug` upstream). -/
def unionFixed (fix1 fix2 : Fixed) : Fixed where
  functions := fix2.functions.foldl (fun m k f => m.insertIfNew k f) fix1.functions
  relations := fix2.relations.foldl (fun m k f => m.insertIfNew k f) fix1.relations
def unionListFixed (l : List Fixed) : Fixed := l.foldl unionFixed emptyFixed

def basicFixed : Fixed where
  functions := .ofList [(Term.hasTypeFunction, fixed2 fun _ x _ => some x)]
  relations := .ofList [(Atom.eqRelation, fixed2 fun _ x y => some (x == y))]

/-- Renaming fixed model parts -/
structure FixedMap where
  functionMap : List (NameArity × Name)
  relationMap : List (NameArity × Name)

def mapFixed (fixMap : FixedMap) (fix : Fixed) : Fixed where
  functions := compose fixMap.functionMap fix.functions
  relations := compose fixMap.relationMap fix.relations
where
  compose {β : Type} (m1 : List (NameArity × Name)) (m2 : Map β) : Map β :=
    .ofList (m1.filterMap fun (na, n) => m2[(n, na.2)]?.map (na, ·))

/-! ### Standard fixed model parts -/

def projectionMin : Nat := 1
def projectionMax : Nat := 9
def projectionList : List Nat := Useful.interval projectionMin (1 + projectionMax - projectionMin)
def projectionName (i : Nat) : Name := "project" ++ toString i
def projectionFn (i : Nat) : FixedFunction := fun _ elts => elts[i - 1]?
def arityProjectionFixed (arity : Nat) : Fixed where
  functions := .ofList ((Useful.interval projectionMin arity).map fun i =>
    ((projectionName i, arity), projectionFn i))
def projectionFixed : Fixed := unionListFixed (projectionList.map arityProjectionFixed)

def numeralMin : Int := -100
def numeralMax : Int := 100
def numeralList : List Int := (List.range 201).map fun (i : Nat) => numeralMin + i
def numeralName (i : Int) : Name :=
  if i < 0 then "negative" ++ toString (-i) else toString i

/-- The names of the arithmetical functions with their arities. -/
private def arith (numeral : Int → Nat → Option Element)
    (add div exp mod mult : Nat → Element → Element → Option Element)
    (neg pre : Nat → Element → Option Element) (sub : Nat → Element → Element → Option Element)
    (suc : Nat → Element → Option Element)
    (divides : Nat → Element → Element → Option Bool) (even : Nat → Element → Option Bool)
    (ge gt : Nat → Element → Element → Option Bool) (isZero : Nat → Element → Option Bool)
    (le lt : Nat → Element → Element → Option Bool) (odd : Nat → Element → Option Bool) :
    Fixed where
  functions := .ofList (numeralList.map (fun i => ((numeralName i, 0), fixed0 (numeral i))) ++
    [(("+", 2), fixed2 add), (("div", 2), fixed2 div), (("exp", 2), fixed2 exp),
     (("mod", 2), fixed2 mod), (("*", 2), fixed2 mult), (("~", 1), fixed1 neg),
     (("pre", 1), fixed1 pre), (("-", 2), fixed2 sub), (("suc", 1), fixed1 suc)])
  relations := .ofList
    [(("divides", 2), fixed2 divides), (("even", 1), fixed1 even), ((">=", 2), fixed2 ge),
     ((">", 2), fixed2 gt), (("isZero", 1), fixed1 isZero), (("<=", 2), fixed2 le),
     (("<", 2), fixed2 lt), (("odd", 1), fixed1 odd)]

/-- Arithmetic modulo the size -/
def modularFixed : Fixed :=
  let modN (n : Nat) (x : Int) : Int := x.tmod n
  let nz (n : Nat) (y : Int) : Int := if y = 0 then n else y
  arith (numeral := fun i n => some (modN n i))
    (add := fun n x y => some (modN n (x + y)))
    (div := fun n x y => some (x.tdiv (nz n y)))
    (exp := fun n x y => some (Useful.exp (fun (x, y) => modN n (x * y)) x y (modN n 1)))
    (mod := fun n x y => some (x.tmod (nz n y)))
    (mult := fun n x y => some (modN n (x * y)))
    (neg := fun n x => some (if x = 0 then 0 else n - x))
    (pre := fun n x => some (if x = 0 then n - 1 else x - 1))
    (sub := fun n x y => some (if x < y then n + x - y else x - y))
    (suc := fun n x => some (if x = n - 1 then 0 else x + 1))
    (divides := fun _ x y => some (Useful.divides x y))
    (even := fun _ x => some (x.tmod 2 = 0))
    (ge := fun _ x y => some (x ≥ y))
    (gt := fun _ x y => some (x > y))
    (isZero := fun _ x => some (x = 0))
    (le := fun _ x y => some (x ≤ y))
    (lt := fun _ x y => some (x < y))
    (odd := fun _ x => some (x.tmod 2 = 1))

/-- Arithmetic where the largest element stands for all larger numbers -/
def overflowFixed : Fixed :=
  let cutN (n : Nat) (x : Int) : Int := if x ≥ n then n - 1 else x
  let cmp (r : Int → Int → Bool) (n : Nat) (x y : Int) : Option Bool :=
    if x = n - 1 then if y = n - 1 then none else some false
    else if y = n - 1 then some true else some (r x y)
  arith (numeral := fun i n => if i < 0 then none else some (cutN n i))
    (add := fun n x y => some (cutN n (x + y)))
    (div := fun _ x y => if y = 0 then none else some (x.tdiv y))
    (exp := fun n x y => some (Useful.exp (fun (x, y) => cutN n (x * y)) x y (cutN n 1)))
    (mod := fun n x y => if y = 0 || x = n - 1 then none else some (x.tmod y))
    (mult := fun n x y => some (cutN n (x * y)))
    (neg := fun _ x => if x = 0 then some 0 else none)
    (pre := fun _ x => if x = 0 then none else some (x - 1))
    (sub := fun n x y => if y = 0 then some x else if x = n - 1 || x < y then none else some (x - y))
    (suc := fun n x => some (cutN n (x + 1)))
    (divides := fun n x y => if x = 1 || y = 0 then some true else if x = 0 then some false
      else if y = n - 1 then none else some (Useful.divides x y))
    (even := fun n x => if x = n - 1 then none else some (x.tmod 2 = 0))
    (ge := fun n y x => cmp (· ≤ ·) n x y)
    (gt := fun n y x => cmp (· < ·) n x y)
    (isZero := fun _ x => some (x = 0))
    (le := cmp (· ≤ ·))
    (lt := cmp (· < ·))
    (odd := fun n x => if x = n - 1 then none else some (x.tmod 2 = 1))

/-- Sets as bit vectors.  (Upstream, `singleton`, `insert` and `member` of a negative element,
which only comes from constants called `negative5` etc., are shifts by a negative number, whose
result is not specified.) -/
def setFixed : Fixed :=
  let eltN (n : Nat) : Nat := n.log2
  let univN (n : Nat) : Nat := 2 ^ eltN n - 1
  let setN (n : Nat) (x : Int) : Nat := (x % (univN n + 1 : Nat)).toNat
  let posN (n : Nat) (x : Int) : Nat := 1 <<< (x.toNat % eltN n)
  let fn1 (f : Nat → Int → Nat) : FixedFunction := fixed1 fun n x => some (f n x)
  let fn2 (f : Nat → Int → Int → Nat) : FixedFunction := fixed2 fun n x y => some (f n x y)
  { functions := .ofList
      [(("card", 1), fn1 setN), -- as upstream, where the arguments of a function are swapped
       (("complement", 1), fn1 fun n x => univN n ^^^ setN n x),
       (("difference", 2), fn2 fun n x y => setN n x &&& (univN n ^^^ setN n y)),
       (("empty", 0), fixed0 fun _ => some 0),
       (("insert", 2), fn2 fun n x y => posN n x ||| setN n y),
       (("intersect", 2), fn2 fun n x y => setN n x &&& setN n y),
       (("singleton", 1), fn1 posN),
       (("symmetricDifference", 2), fn2 fun n x y => setN n x ^^^ setN n y),
       (("union", 2), fn2 fun n x y => setN n x ||| setN n y),
       (("universe", 0), fixed0 fun n => some (univN n))]
    relations := .ofList
      [(("member", 2), fixed2 fun n x y => some (posN n x &&& setN n y != 0)),
       (("subset", 2), fixed2 fun n x y => some (setN n x &&& (univN n ^^^ setN n y) == 0))] }

/-- Lists as their lengths -/
def listFixed : Fixed :=
  let fix := unionFixed projectionFixed overflowFixed
  let sucFn := getFunctionFixed fix ("suc", 1)
  let baseFix := insertFunctionFixed fix ("suc", 2) (fixed2 fun sz _ x => sucFn sz [x])
  mapFixed
    { functionMap := [(("@", 2), "+"), (("::", 2), "suc"), (("length", 1), projectionName 1),
        (("nil", 0), numeralName 0), (("tail", 1), "pre")]
      relationMap := [(("null", 1), "isZero")] }
    baseFix

/-! ### Valuations -/

abbrev Valuation := Name.Map Element

def emptyValuation : Valuation := []
def insertValuation (vV : Valuation) (v_i : Name × Element) : Valuation := Mmap.insert vV v_i
def peekValuation (vV : Valuation) (v : Name) : Option Element := Mmap.peek vV v
def constantValuation (i : Element) (vs : Name.Set) : Valuation :=
  vs.foldl (fun (v, vV) => insertValuation vV (v, i)) emptyValuation
def zeroValuation : Name.Set → Valuation := constantValuation zeroElement
def getValuation (vV : Valuation) (v : Name) : M σ Element :=
  liftO "Model.getValuation: incomplete valuation" (peekValuation vV v)
def randomValuation (n : Nat) (vs : Name.Set) : M σ Valuation :=
  vs.foldlM (fun (v, vV) => return insertValuation vV (v, ← randomInt n)) emptyValuation
def incrementValuation (n : Nat) (vars : Name.Set) (vV : Valuation) : Option Valuation :=
  inc vars.toList vV
where
  inc : List Name → Valuation → Option Valuation
    | [], _ => none
    | v :: vs, vV => match incrementElement n ((peekValuation vV v).getD zeroElement) with
      | some i => some (insertValuation vV (v, i))
      | none => inc vs (insertValuation vV (v, zeroElement))
@[specialize] partial def foldValuation [Inhabited α] (n : Nat) (vars : Name.Set)
    (f : Valuation × α → M σ α) (acc : α) : M σ α := fold (zeroValuation vars) acc
where
  fold (vV : Valuation) (acc : α) : M σ α := do
    let acc ← f (vV, acc)
    match incrementValuation n vars vV with
    | none => return acc
    | some vV => fold vV acc

/-! ### Random finite mappings -/

/-- Mappings `Z^n -> Z`, which get their values when they are used.  Mappings with too many
arguments forget their values. -/
inductive Table (σ : Type) where
  | Forgetful_table
  | Array_table (a : ST.Ref σ (Array Int))

def cUNKNOWN : Int := -1
def newTable (n arity : Nat) : M σ (Table σ) :=
  match elementListSpace n arity with
  | none => return .Forgetful_table
  | some space => return .Array_table (← ST.mkRef (Array.replicate space cUNKNOWN))
def lookupTable (n vR : Nat) (table : Table σ) (elts : List Element) : M σ Element := do
  match table with
  | .Forgetful_table => randomInt vR
  | .Array_table a =>
    let i := elementListIndex n elts
    let r := (← a.get)[i]?.getD cUNKNOWN
    if r != cUNKNOWN then return r
    let r : Int ← randomInt vR
    a.modify (·.setIfInBounds i r)
    return r
def updateTable (n : Nat) (table : Table σ) (elts : List Element) (r : Element) : M σ Unit :=
  match table with
  | .Forgetful_table => return
  | .Array_table a => a.modify (·.setIfInBounds (elementListIndex n elts) r)

/-- Mappings `name * arity -> Z^arity -> Z` -/
structure Tables (σ : Type) where
  domainSize : Nat
  rangeSize : Nat
  tableMap : ST.Ref σ (Map (Table σ))

def newTables (n vR : Nat) : M σ (Tables σ) := return ⟨n, vR, ← ST.mkRef {}⟩
def getTables (tables : Tables σ) (n_a : NameArity) : M σ (Table σ) := do
  match (← tables.tableMap.get)[n_a]? with
  | some t => return t
  | none =>
    let t ← newTable tables.domainSize n_a.2
    tables.tableMap.modify (·.insert n_a t)
    return t
def lookupTables (tables : Tables σ) (f : Name × List Element) : M σ Element := do
  lookupTable tables.domainSize tables.rangeSize (← getTables tables (f.1, f.2.length)) f.2
def updateTables (tables : Tables σ) (f : Name × List Element) (r : Element) : M σ Unit := do
  updateTable tables.domainSize (← getTables tables (f.1, f.2.length)) f.2 r

/-! ### Random finite models -/

structure Parameters where
  size : Nat
  fixed : Fixed
  deriving Inhabited

structure _root_.HOL.Metis_prover.Model (σ : Type) where
  size : Nat
  fixedFunctions : Map FixedFunction
  fixedRelations : Map FixedRelation
  randomFunctions : Tables σ
  randomRelations : Tables σ

def newModel (parm : Parameters) : M σ (Model σ) := do
  return { size := parm.size
           fixedFunctions := parm.fixed.functions
           fixedRelations := parm.fixed.relations
           randomFunctions := ← newTables parm.size parm.size
           randomRelations := ← newTables parm.size 2 }

def peekFixedFunction (vM : Model σ) (f : Name × List Element) : Option Element := do
  (← vM.fixedFunctions[(f.1, f.2.length)]?) vM.size f.2
def isFixedFunction (vM : Model σ) (f : Name × List Element) : Bool := (peekFixedFunction vM f).isSome
def peekFixedRelation (vM : Model σ) (r : Name × List Element) : Option Bool := do
  (← vM.fixedRelations[(r.1, r.2.length)]?) vM.size r.2
def isFixedRelation (vM : Model σ) (r : Name × List Element) : Bool := (peekFixedRelation vM r).isSome

def defaultSize : Nat := 8
def defaultFixed : Fixed :=
  unionListFixed [basicFixed, projectionFixed, modularFixed, setFixed, listFixed]
def default : Parameters := { size := defaultSize, fixed := defaultFixed }

/-! ### Interpreting terms and formulas in the model -/

/-- Taking apart terms to interpret them. -/
def destTerm (tm : Term) : Term :=
  match tm with
  | .Var _ => tm
  | .Fn .. => match tm.stripApp with
    | (_, []) => tm
    | (.Var v, tms) => .Fn Term.appName (.Var v :: tms)
    | (.Fn f tms, tms') => .Fn f (tms ++ tms')

def interpretFunction (vM : Model σ) (f : Name × List Element) : M σ Element :=
  match peekFixedFunction vM f with
  | some r => return r
  | none => lookupTables vM.randomFunctions f
def interpretRelation (vM : Model σ) (r : Name × List Element) : M σ Bool := do
  match peekFixedRelation vM r with
  | some r => return r
  | none => return intToBool (← lookupTables vM.randomRelations r)
partial def interpretTerm (vM : Model σ) (vV : Valuation) (tm : Term) : M σ Element := do
  match destTerm tm with
  | .Var v => getValuation vV v
  | .Fn f tms => interpretFunction vM (f, ← tms.mapM (interpretTerm vM vV))
def interpretAtom (vM : Model σ) (vV : Valuation) (atm : Atom) : M σ Bool := do
  interpretRelation vM (atm.1, ← atm.2.mapM (interpretTerm vM vV))
partial def interpretFormula (vM : Model σ) (vV : Valuation) : Formula → M σ Bool
  | .True => return true
  | .False => return false
  | .Atom atm => interpretAtom vM vV atm
  | .Not p => return !(← interpretFormula vM vV p)
  | .Or p q => do if ← interpretFormula vM vV p then return true else interpretFormula vM vV q
  | .And p q => do if ← interpretFormula vM vV p then interpretFormula vM vV q else return false
  | .Imp p q => interpretFormula vM vV (.Or (.Not p) q)
  | .Iff p q => do -- the right argument is evaluated first, as by OCaml
    let q ← interpretFormula vM vV q
    return (← interpretFormula vM vV p) == q
  | .Forall v p => all vV p v vM.size
  | .Exists v p => interpretFormula vM vV (.Not (.Forall v (.Not p)))
where
  all (vV : Valuation) (fm : Formula) (v : Name) : Nat → M σ Bool
    | 0 => return true
    | i + 1 => do
      if ← interpretFormula vM (insertValuation vV (v, i)) fm then all vV fm v i else return false
def interpretLiteral (vM : Model σ) (vV : Valuation) (lit : Literal) : M σ Bool :=
  return (← interpretAtom vM vV lit.2) == lit.1
def interpretClause (vM : Model σ) (vV : Valuation) (cl : Literal.Set) : M σ Bool :=
  cl.existsM (interpretLiteral vM vV)

/-- Check whether random groundings of a formula are true in the model, and count for how many
it is true or false.  If it is cheaper, a systematic check is performed instead. -/
def check (interpret : Model σ → Valuation → α → M σ Bool) (maxChecks : Option Nat)
    (vM : Model σ) (fv : Name.Set) (x : α) : M σ (Nat × Nat) := do
  let score : Valuation × Nat × Nat → M σ (Nat × Nat) := fun (vV, vT, vF) =>
    return if ← interpret vM vV x then (vT + 1, vF) else (vT, vF + 1)
  let maxChecks := match maxChecks with
    | none => none
    | some m => match expInt vM.size fv.size with
      | some n => if n ≤ m then none else some m
      | none => some m
  match maxChecks with
  | some m => m.foldM (init := (0, 0)) fun _ _ acc => do
    score (← randomValuation vM.size fv, acc)
  | none => foldValuation vM.size fv score (0, 0)
def checkAtom (maxChecks : Option Nat) (vM : Model σ) (atm : Atom) : M σ (Nat × Nat) :=
  check interpretAtom maxChecks vM atm.freeVars atm
def checkFormula (maxChecks : Option Nat) (vM : Model σ) (fm : Formula) : M σ (Nat × Nat) :=
  check interpretFormula maxChecks vM fm.freeVars fm
def checkLiteral (maxChecks : Option Nat) (vM : Model σ) (lit : Literal) : M σ (Nat × Nat) :=
  check interpretLiteral maxChecks vM lit.freeVars lit
def checkClause (maxChecks : Option Nat) (vM : Model σ) (cl : Literal.Set) : M σ (Nat × Nat) :=
  check interpretClause maxChecks vM cl.freeVars cl

/-! ### Perturbing the model -/

def updateFunction (vM : Model σ) (f : Name × List Element) (elt : Element) : M σ Unit :=
  updateTables vM.randomFunctions f elt
def updateRelation (vM : Model σ) (r : Name × List Element) (pol : Bool) : M σ Unit :=
  updateTables vM.randomRelations r (boolToInt pol)

/-- Terms with interpretations embedded in the subterms -/
inductive ModelTerm where
  | Model_var
  | Model_fn (f : Name) (tms : List ModelTerm) (xs : List Element)
  deriving Inhabited

partial def modelTerm (vM : Model σ) (vV : Valuation) (tm : Term) : M σ (ModelTerm × Element) := do
  match destTerm tm with
  | .Var v => return (.Model_var, ← getValuation vV v)
  | .Fn f tms =>
    let (tms, xs) := (← tms.mapM (modelTerm vM vV)).unzip
    return (.Model_fn f tms xs, ← interpretFunction vM (f, xs))

inductive Perturbation where
  | Function_perturbation (f : Name × List Element) (elt : Element)
  | Relation_perturbation (r : Name × List Element) (pol : Bool)
  deriving Inhabited

def perturb (vM : Model σ) : Perturbation → M σ Unit
  | .Function_perturbation f elt => updateFunction vM f elt
  | .Relation_perturbation r pol => updateRelation vM r pol

mutual
partial def pertTerm (vM : Model σ) (target : List Element) (tm : ModelTerm)
    (acc : List Perturbation) : M σ (List Perturbation) := do
  if target.isEmpty then return acc
  match tm with
  | .Model_var => return acc
  | .Model_fn func tms xs =>
    let onTarget (ys : List Element) : M σ Bool :=
      return target.contains (← interpretFunction vM (func, ys))
    let acc := if isFixedFunction vM (func, xs) then acc else
      target.foldl (fun acc y => .Function_perturbation (func, xs) y :: acc) acc
    pertTerms vM onTarget tms xs acc
partial def pertTerms (vM : Model σ) (onTarget : List Element → M σ Bool)
    (tms : List ModelTerm) (xs : List Element) (acc : List Perturbation) :
    M σ (List Perturbation) := pert [] tms xs acc
where
  filterElements (pred : Element → M σ Bool) : Nat → List Element → M σ (List Element)
    | 0, acc => return acc
    | i + 1, acc => do filterElements pred i (if ← pred i then (i : Int) :: acc else acc)
  pert (ys : List Element) : List ModelTerm → List Element → List Perturbation →
      M σ (List Perturbation)
    | [], [], acc => return acc
    | tm :: tms, x :: xs, acc => do
      let pred (y : Element) : M σ Bool :=
        if y == x then return false else onTarget (ys.reverseAux (y :: xs))
      let target ← filterElements pred vM.size []
      let acc ← pertTerm vM target tm acc
      pert (x :: ys) tms xs acc
    | _, _, _ => bug "Model.pertTerms.pert"
end

def pertAtom (vM : Model σ) (vV : Valuation) (target : Bool) (atm : Atom)
    (acc : List Perturbation) : M σ (List Perturbation) := do
  let (rel, tms) := atm
  let onTarget (ys : List Element) : M σ Bool := return (← interpretRelation vM (rel, ys)) == target
  let (tms, xs) := (← tms.mapM (modelTerm vM vV)).unzip
  let acc := if isFixedRelation vM (rel, xs) then acc
    else .Relation_perturbation (rel, xs) target :: acc
  pertTerms vM onTarget tms xs acc
def pertLiteral (vM : Model σ) (vV : Valuation) (lit : Literal) (acc : List Perturbation) :
    M σ (List Perturbation) := pertAtom vM vV lit.1 lit.2 acc
def pertClause (vM : Model σ) (vV : Valuation) (cl : Literal.Set) (acc : List Perturbation) :
    M σ (List Perturbation) := cl.foldlM (fun (lit, acc) => pertLiteral vM vV lit acc) acc

def pickPerturb (vM : Model σ) (perts : List Perturbation) : M σ Unit := do
  if perts.isEmpty then return
  perturb vM perts[← randomInt perts.length]!
def perturbTerm (vM : Model σ) (vV : Valuation) (tm : Term) (target : List Element) : M σ Unit := do
  pickPerturb vM (← pertTerm vM target (← modelTerm vM vV tm).1 [])
def perturbAtom (vM : Model σ) (vV : Valuation) (atm : Atom) (target : Bool) : M σ Unit := do
  pickPerturb vM (← pertAtom vM vV target atm [])
def perturbLiteral (vM : Model σ) (vV : Valuation) (lit : Literal) : M σ Unit := do
  pickPerturb vM (← pertLiteral vM vV lit [])
def perturbClause (vM : Model σ) (vV : Valuation) (cl : Literal.Set) : M σ Unit := do
  pickPerturb vM (← pertClause vM vV cl [])

end HOL.Metis_prover.Model
