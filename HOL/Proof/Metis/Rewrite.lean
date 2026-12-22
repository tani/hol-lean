import HOL.Proof.Metis.Net
/-
Metis: the Knuth-Bendix term ordering, ordered rewriting for first order terms, and a store for
unit theorems.  See HOL/Proof/Metis/Basic.lean for the origin and the authors.
-/
namespace HOL.Metis_prover

variable {σ α β : Type}

/-! ### A term order: Knuth-Bendix, modified to extend to a total order on ground terms -/

/-- A reduction order; the result is `none` for incomparable terms. -/
abbrev ReductionOrder := Term → Term → Option Ordering

namespace Knuth_bendix_order

/-- The weight must be positive for all functions; the precedence must be a total order. -/
structure Kbo where
  weight : NameArity → Int
  precedence : NameArity → NameArity → Ordering

/-- The default weight: uniform. -/
def uniformWeight : NameArity → Int := fun _ => 1
/-- The default precedence: by arity. -/
def arityPrecedence : NameArity → NameArity → Ordering := fun (f1, n1) (f2, n2) =>
  (compare n1 n2).then (Name.compare f1 f2)
def default : Kbo := { weight := uniformWeight, precedence := arityPrecedence }

/-- Term weights: linear functions of the variables -/
structure Weight where
  m : Name.Map Int
  c : Int
  deriving Inhabited

def weightZero : Weight := ⟨[], 0⟩
def weightIsZero (w : Weight) : Bool := w.c = 0 && w.m.isEmpty
def weightNeg (w : Weight) : Weight := ⟨w.m.map fun (v, n) => (v, -n), -w.c⟩
def weightAdd (w1 w2 : Weight) : Weight := ⟨add w1.m w2.m, w1.c + w2.c⟩
where
  add : Name.Map Int → Name.Map Int → Name.Map Int
    | [], m2 => m2
    | m1, [] => m1
    | (v1, n1) :: m1, (v2, n2) :: m2 => match Name.compare v1 v2 with
      | .lt => (v1, n1) :: add m1 ((v2, n2) :: m2)
      | .gt => (v2, n2) :: add ((v1, n1) :: m1) m2
      | .eq => if n1 + n2 = 0 then add m1 m2 else (v1, n1 + n2) :: add m1 m2
  termination_by m1 m2 => m1.length + m2.length
def weightSubtract (w1 w2 : Weight) : Weight := weightAdd w1 (weightNeg w2)
def weightTerm (weight : NameArity → Int) (tm : Term) : Weight := wt ⟨[], -1⟩ tm
where
  wt (w : Weight) : Term → Weight
    | .Var v => ⟨Mmap.insert w.m (v, (Mmap.peek w.m v).getD 0 + 1), w.c + 1⟩
    | .Fn f a => wts ⟨w.m, w.c + weight (f, a.length)⟩ a
  wts (w : Weight) : List Term → Weight
    | [] => w
    | t :: l => wts (wt w t) l
def weightLowerBound (w : Weight) : Option Int :=
  if w.m.any fun (_, n) => n < 0 then none else some w.c

section
variable (kbo : Kbo)

private def firstNotEqualTerm (f : Term → Term → α) (dflt : α) (a1 a2 : List Term) : α :=
  match (a1.zip a2).find? fun (x, y) => !x.equal y with
  | some (x, y) => f x y
  | none => dflt -- `Bug`

def weightDifference (tm1 tm2 : Term) : Weight :=
  weightSubtract (weightTerm kbo.weight tm2) (weightTerm kbo.weight tm1)
mutual
partial def weightLess (tm1 tm2 : Term) : Bool :=
  let w := weightDifference kbo tm1 tm2
  if weightIsZero w then precedenceLess tm1 tm2 else weightDiffLess w tm1 tm2
partial def weightDiffLess (w : Weight) (tm1 tm2 : Term) : Bool :=
  match weightLowerBound w with
  | none => false
  | some n => if n = 0 then precedenceLess tm1 tm2 else n > 0
partial def precedenceLess : Term → Term → Bool
  | .Fn f1 a1, .Fn f2 a2 => match kbo.precedence (f1, a1.length) (f2, a2.length) with
    | .lt => true
    | .eq => firstNotEqualTerm weightLess false a1 a2
    | .gt => false
  | _, _ => false
end
def weightDiffGreater (w : Weight) (tm1 tm2 : Term) : Bool := weightDiffLess kbo (weightNeg w) tm2 tm1
mutual
partial def weightCmp (tm1 tm2 : Term) : Option Ordering :=
  let w := weightDifference kbo tm1 tm2
  if weightIsZero w then precedenceCmp tm1 tm2
  else if weightDiffLess kbo w tm1 tm2 then some .lt
  else if weightDiffGreater kbo w tm1 tm2 then some .gt
  else none
partial def precedenceCmp : Term → Term → Option Ordering
  | .Fn f1 a1, .Fn f2 a2 => match kbo.precedence (f1, a1.length) (f2, a2.length) with
    | .lt => some .lt
    | .eq => firstNotEqualTerm weightCmp none a1 a2
    | .gt => some .gt
  | _, _ => none -- `Bug`
end
end

/-- The Knuth-Bendix term order -/
def compare (kbo : Kbo) : ReductionOrder := fun tm1 tm2 =>
  if tm1.equal tm2 then some .eq else weightCmp kbo tm1 tm2

end Knuth_bendix_order

/-! ### Ordered rewriting for first order terms -/

inductive Rewrite.Orient where
  | Left_to_right
  | Right_to_left
  deriving Inhabited, BEq

abbrev Rewrite.EquationId := Int
abbrev Rewrite.Known := Intmap (Rule.Equation × Option Rewrite.Orient)

/-- A type of rewrite systems -/
structure Rewrite where
  order : ReductionOrder
  known : Rewrite.Known := {}
  redexes : Term_net (Rewrite.EquationId × Rewrite.Orient) := {}
  subterms : Term_net (Rewrite.EquationId × Bool × Term.Path) := {}
  waiting : Intset := {}
  deriving Inhabited

namespace Rewrite
open Orient

def toStringOrient : Orient → String
  | Left_to_right => "-->"
  | Right_to_left => "<--"
def toStringOrientOption : Option Orient → String
  | some ort => toStringOrient ort
  | none => "<->"

def deleteWaiting (rw : Rewrite) (id : EquationId) : Rewrite :=
  { rw with waiting := rw.waiting.erase id }
def newRewrite (order : ReductionOrder) : Rewrite := { order }
def peek (rw : Rewrite) (id : EquationId) : Option (Rule.Equation × Option Orient) := rw.known[id]?
def size (rw : Rewrite) : Nat := rw.known.size
def equations (rw : Rewrite) : List Rule.Equation :=
  rw.known.foldl (fun eqns _ (eqn, _) => eqn :: eqns) []

/-! Debug functions -/

section
variable (order : ReductionOrder) (known : Known) (id : EquationId)

mutual
private partial def termReducible.termRed (tm : Term) : Bool :=
  (known.any fun eqnId (eqn, ort) => eqnId != id &&
    ((ort != some Right_to_left && eqnRed eqn tm) ||
     (ort != some Left_to_right && eqnRed (Rule.symEqn eqn) tm))) || termReducible.subtermRed tm
where
  eqnRed (eqn : Rule.Equation) (tm : Term) : Bool :=
    match Substitute.matchTerms Substitute.empty eqn.1.1 tm with
    | none => false
    | some sub =>
      order tm (Substitute.subst (Substitute.normalize sub) eqn.1.2) == some .gt
private partial def termReducible.subtermRed : Term → Bool
  | .Var _ => false
  | .Fn _ tms => tms.any termReducible.termRed
end
def termReducible (tm : Term) : Bool := termReducible.termRed order known id tm
def literalReducible (lit : Literal) : Bool := lit.arguments.any (termReducible order known id)
def literalsReducible (lits : Literal.Set) : Bool := lits.exists (literalReducible order known id)
def thmReducible (th : Thm) : Bool := literalsReducible order known id th.clause
end

/-! Add equations into the system -/

/-- Fails for reflexive equations. -/
def orderToOrient : Option Ordering → Option (Option Orient)
  | some .eq => none
  | some .gt => some (some Left_to_right)
  | some .lt => some (some Right_to_left)
  | none => some none

def addRedexes (id : EquationId) (eqn_ort : Rule.Equation × Option Orient)
    (redexes : Term_net (EquationId × Orient)) : Term_net (EquationId × Orient) :=
  let (((l, r), _), ort) := eqn_ort
  match ort with
  | some Left_to_right => redexes.insert l (id, Left_to_right)
  | some Right_to_left => redexes.insert r (id, Right_to_left)
  | none => (redexes.insert l (id, Left_to_right)).insert r (id, Right_to_left)

def add (rw : Rewrite) (id : EquationId) (eqn : Rule.Equation) : Option Rewrite :=
  if rw.known.contains id then some rw else do
  let ort ← orderToOrient (rw.order eqn.1.1 eqn.1.2)
  return { rw with
    known := rw.known.insert id (eqn, ort)
    redexes := addRedexes id (eqn, ort) rw.redexes
    waiting := rw.waiting.insert id }
def addList (rw : Rewrite) (l : List (EquationId × Rule.Equation)) : Option Rewrite :=
  l.foldlM (fun rw (id, eqn) => rw.add id eqn) rw

/-! Rewriting (the order must be a refinement of the rewrite order) -/

/-- The newest equations first -/
def matchingRedexes (redexes : Term_net (EquationId × Orient)) (tm : Term) :
    List (EquationId × Orient) :=
  match redexes.matchNet tm with
  | [] => []
  | [x] => [x]
  | l => l.mergeSort fun a b => a.1 ≥ b.1
def wellOriented : Option Orient → Orient → Bool
  | none, _ => true
  | some ort, lr => ort == lr
def redexResidue : Orient → Rule.Equation → Term × Term
  | Left_to_right, (l_r, _) => l_r
  | Right_to_left, ((l, r), _) => (r, l)
def orientedEquation : Orient → Rule.Equation → Rule.Equation
  | Left_to_right, eqn => eqn
  | Right_to_left, eqn => Rule.symEqn eqn

section
variable (order : ReductionOrder) (known : Known) (redexes : Term_net (EquationId × Orient))
  (id : EquationId)

def rewrIdConv' : Rule.Conv := fun tm =>
  (matchingRedexes redexes tm).findSome? fun (id', lr) => do
    if id == id' then none else
    let (eqn, ort) ← known[id']?
    if !wellOriented ort lr then none else
    let (l, r) := redexResidue lr eqn
    let sub := Substitute.normalize (← Substitute.matchTerms Substitute.empty l tm)
    let tm' := Substitute.subst sub r
    if !(ort.isSome || order tm tm' == some .gt) then none else
    return (tm', .subst sub (orientedEquation lr eqn).2)
def rewriteIdConv' : Rule.Conv :=
  if known.isEmpty then Rule.allConv else Rule.repeatTopDownConv (rewrIdConv' order known redexes id)

end

/-- A conversion for an inequation of the clause -/
def mkNeqConv (order : ReductionOrder) (lit : Literal) : Option Rule.Conv := do
  let (l, r) ← lit.destNeq
  match order l r with
  | none | some .eq => none
  | some .lt =>
    let th := Rule.symmetryRule l r
    return fun tm => if tm.equal r then some (l, th) else none
  | some .gt =>
    let th := Thm.assume lit
    return fun tm => if tm.equal l then some (r, th) else none

abbrev NeqConvs := Literal.Map Rule.Conv
def neqConvsEmpty : NeqConvs := []
def neqConvsNull (neq : NeqConvs) : Bool := neq.isEmpty
def neqConvsAdd (order : ReductionOrder) (neq : NeqConvs) (lit : Literal) : Option NeqConvs :=
  (mkNeqConv order lit).map fun conv => Mmap.insert neq (lit, conv)
def mkNeqConvs (order : ReductionOrder) (lits : Literal.Set) : NeqConvs × Literal.Set :=
  lits.fold (β := NeqConvs × Literal.Set) (fun lit (neq, lits) =>
    match neqConvsAdd order neq lit with
    | some neq => (neq, lits)
    | none => (neq, lits.add lit)) (neqConvsEmpty, .empty)
def neqConvsDelete (neq : NeqConvs) (lit : Literal) : NeqConvs := Mmap.delete neq lit
/-- The conversion of the largest literal comes first. -/
def neqConvsToConv (neq : NeqConvs) : Rule.Conv :=
  Rule.firstConv (List.foldl (fun l (_, c) => c :: l) [] neq)

section
variable (order : ReductionOrder) (known : Known) (redexes : Term_net (EquationId × Orient))
  (id : EquationId)

def neqConvsRewrIdLiterule (neq : NeqConvs) : Rule.Literule :=
  if known.isEmpty && neqConvsNull neq then Rule.allLiterule else
  let conv := Rule.orelseConv (neqConvsToConv neq) (rewrIdConv' order known redexes id)
  Rule.allArgumentsLiterule (Rule.repeatTopDownConv conv)

def rewriteIdEqn' (eqn : Rule.Equation) : Option Rule.Equation := do
  let (l_r, th) := eqn
  let (neq, _) := mkNeqConvs order th.clause
  let literule := neqConvsRewrIdLiterule order known redexes id neq
  let (strongEqn, lit) := match Rule.equationLiteral eqn with
    | none => (true, Literal.mkEq l_r)
    | some lit => (false, lit)
  let (lit', litTh) ← literule lit
  if lit.equal lit' then return eqn
  else return (← lit'.destEq,
    if strongEqn then th
    else if !litTh.negateMember lit then litTh
    else .resolve lit th litTh)

partial def rewriteIdLiteralsRule' (lits : Literal.Set) (th : Thm) : Option Thm := do
  let mk_literule := neqConvsRewrIdLiterule order known redexes id
  let rec rewr_neq_lits (neq0 : NeqConvs) (lits : Literal.Set) (th : Thm) :
      Option (NeqConvs × Literal.Set × Thm) := do
    let (changed, neq, lits, th) ← neq0.foldlM (init := (false, neq0, lits, th))
      fun acc@(changed, neq, lits, th) (lit, _) => do
        let neq := neqConvsDelete neq lit
        let (lit', litTh) ← mk_literule neq lit
        if lit.equal lit' then return acc
        let th := if th.member lit then .resolve lit th litTh else th
        match neqConvsAdd order neq lit' with
        | some neq => return (true, neq, lits, th)
        | none => return (changed, neq, lits.add lit', th)
    if changed then rewr_neq_lits neq lits th else return (neq, lits, th)
  let (neq, lits) := mkNeqConvs order lits
  let (neq, lits, th) ← rewr_neq_lits neq lits th
  let rewr_literule := mk_literule neq
  lits.foldlM (fun (lit, th) =>
    if th.member lit then Rule.literalRule rewr_literule lit th else some th) th
def rewriteIdRule' (th : Thm) : Option Thm := rewriteIdLiteralsRule' order known redexes id th.clause th

end

def rewrIdConv (rw : Rewrite) (order : ReductionOrder) (id : EquationId) : Rule.Conv :=
  rewrIdConv' order rw.known rw.redexes id
def rewrConv (rw : Rewrite) (order : ReductionOrder) : Rule.Conv := rewrIdConv rw order (-1)
def rewriteIdConv (rw : Rewrite) (order : ReductionOrder) (id : EquationId) : Rule.Conv :=
  rewriteIdConv' order rw.known rw.redexes id
def rewriteConv (rw : Rewrite) (order : ReductionOrder) : Rule.Conv := rewriteIdConv rw order (-1)
def rewriteIdLiteralsRule (rw : Rewrite) (order : ReductionOrder) (id : EquationId)
    (lits : Literal.Set) : Rule.Rule := rewriteIdLiteralsRule' order rw.known rw.redexes id lits
def rewriteLiteralsRule (rw : Rewrite) (order : ReductionOrder) (lits : Literal.Set) : Rule.Rule :=
  rewriteIdLiteralsRule rw order (-1) lits
def rewriteIdRule (rw : Rewrite) (order : ReductionOrder) (id : EquationId) : Rule.Rule :=
  rewriteIdRule' order rw.known rw.redexes id
def rewriteRule (rw : Rewrite) (order : ReductionOrder) : Rule.Rule := rewriteIdRule rw order (-1)

/-! Inter-reduce the equations in the system -/

abbrev Subterms := Term_net (EquationId × Bool × Term.Path)

def addSubterms (id : EquationId) (eqn : Rule.Equation) (subterms : Subterms) : Subterms :=
  let ((l, r), _) := eqn
  let addSubterm (b : Bool) (net : Subterms) : Term.Path × Term → Subterms :=
    fun (path, tm) => net.insert tm (id, b, path)
  r.subterms.foldl (addSubterm false) (l.subterms.foldl (addSubterm true) subterms)
def sameRedexes : Option Orient → Term × Term → Term × Term → Bool
  | none, _, _ => false
  | some Left_to_right, (l0, _), (l, _) => l0.equal l
  | some Right_to_left, (_, r0), (_, r) => r0.equal r
def redexResidues : Option Orient → Term × Term → List (Term × Term × Bool)
  | none, (l, r) => [(l, r, false), (r, l, false)]
  | some Left_to_right, (l, r) => [(l, r, true)]
  | some Right_to_left, (l, r) => [(r, l, true)]
def findReducibles (order : ReductionOrder) (known : Known) (subterms : Subterms) (id : EquationId)
    (todo : Intset) (lrs : List (Term × Term × Bool)) : Intset :=
  let checkValidRewr : Term × Term × Bool → EquationId → Bool → Term.Path → Option Unit :=
    fun (l, r, ord) id' left path => do
      let (((x, y), _), _) ← known[id']?
      let tm ← (if left then x else y).subterm path
      let sub ← Substitute.matchTerms Substitute.empty l tm
      if ord then return
      guard (order tm (Substitute.subst (Substitute.normalize sub) r) == some .gt)
  lrs.foldl (init := todo) fun todo lr =>
    (subterms.matched lr.1).foldl (init := todo) fun todo (id', left, path) =>
      if id != id' && !todo.contains id' && (checkValidRewr lr id' left path).isSome
      then todo.insert id' else todo

structure Reduction where
  /-- ids of equations with new redexes -/
  rpl : Intset := {}
  /-- ids of equations with new subterms -/
  spl : Intset := {}
  todo : Intset := {}
  rw : Rewrite
  changed : Intset := {}

def reduce1 (newx : Bool) (id : EquationId) (eqn0_ort0 : Rule.Equation × Option Orient)
    (s : Reduction) : Option Reduction := do
  let (eqn0, ort0) := eqn0_ort0
  let (eq0, _) := eqn0
  let { order, known, redexes, subterms, waiting } := s.rw
  let eqn ← rewriteIdEqn' order known redexes id eqn0
  let (eq, _) := eqn
  let identical := eq.1.equal eq0.1 && eq.2.equal eq0.2
  let same_redexes := identical || sameRedexes ort0 eq0 eq
  let rpl := if same_redexes then s.rpl else s.rpl.insert id
  let spl := if newx || identical then s.spl else s.spl.insert id
  let changed := if !newx && identical then s.changed else s.changed.insert id
  let ort := if same_redexes then some ort0 else orderToOrient (order eq.1 eq.2)
  match ort with
  | none =>
    return { s with rpl, spl, changed, rw := { s.rw with known := known.erase id } }
  | some ort =>
    let todo := if !newx && same_redexes then s.todo else
      findReducibles order known subterms id s.todo (redexResidues ort eq)
    let known := if identical then known else known.insert id (eqn, ort)
    let redexes := if same_redexes then redexes else addRedexes id (eqn, ort) redexes
    let subterms := if newx || !identical then addSubterms id eqn subterms else subterms
    return { rpl, spl, todo, changed, rw := { order, known, redexes, subterms, waiting } }

/-- The first oriented equation, or else the first one -/
def pick (known : Known) (set : Intset) :
    Option (EquationId × Rule.Equation × Option Orient) := Id.run do
  for id in set do
    if let some x@(_, some _) := known[id]? then return some (id, x)
  for id in set do
    if let some x := known[id]? then return some (id, x)
  return none

def cleanRedexes (known : Known) (redexes : Term_net (EquationId × Orient)) (rpl : Intset) :
    Term_net (EquationId × Orient) :=
  if rpl.isEmpty then redexes else
  rpl.foldl (init := redexes.filter fun (id, _) => !rpl.contains id) fun reds id =>
    match known[id]? with
    | none => reds
    | some eqn_ort => addRedexes id eqn_ort reds
def cleanSubterms (known : Known) (subterms : Subterms) (spl : Intset) : Subterms :=
  if spl.isEmpty then subterms else
  spl.foldl (init := subterms.filter fun (id, _, _) => !spl.contains id) fun subtms id =>
    match known[id]? with
    | none => subtms
    | some (eqn, _) => addSubterms id eqn subtms
def rebuild (rpl spl : Intset) (rw : Rewrite) : Rewrite :=
  { rw with
    redexes := cleanRedexes rw.known rw.redexes rpl
    subterms := cleanSubterms rw.known rw.subterms spl }

partial def reduceAcc (s : Reduction) : Option (Rewrite × List EquationId) :=
  match pick s.rw.known s.todo with
  | some (id, eqn_ort) => do reduceAcc (← reduce1 false id eqn_ort { s with todo := s.todo.erase id })
  | none => match pick s.rw.known s.rw.waiting with
    | some (id, eqn_ort) => do
      reduceAcc (← reduce1 true id eqn_ort { s with rw := deleteWaiting s.rw id })
    | none => some (rebuild s.rpl s.spl s.rw, s.changed.toList)

def isReduced (rw : Rewrite) : Bool := rw.waiting.isEmpty
def reduce' (rw : Rewrite) : Option (Rewrite × List EquationId) :=
  if isReduced rw then some (rw, []) else reduceAcc { rw }
def reduce (rw : Rewrite) : Option Rewrite := (reduce' rw).map (·.1)

/-! Rewriting as a derived rule -/

def orderedRewrite (order : ReductionOrder) (ths : List Rule.Equation) : Rule.Rule := fun th => do
  let rw ← addList (newRewrite order) ((Mlist.enumerate ths).map fun (i, eqn) => ((i : Int), eqn))
  rewriteRule rw order th
def rewrite : List Rule.Equation → Rule.Rule := orderedRewrite fun _ _ => some .gt

end Rewrite

/-! ### A store for unit theorems -/

abbrev UnitThm := Literal × Thm
abbrev Units := Literal_net UnitThm

namespace Units

def empty : Units := {}
def size (units : Units) : Nat := Literal_net.size units
protected def toString (units : Units) : String := s!"U\{{size units}}"

/-- Also adds the symmetric theorem of an equation or inequation. -/
def add (units : Units) (uTh : UnitThm) : Units :=
  let (lit, th) := uTh
  let net := units.insert lit uTh
  match lit.sym with
  | none => net
  | some lit' => net.insert lit' (lit', (Rule.sym lit th).getD th)
def addList (units : Units) (l : List UnitThm) : Units := l.foldl add units

/-- Matching: the first unit theorem of which the literal is an instance -/
def matchUnits (units : Units) (lit : Literal) : Option (UnitThm × Subst) :=
  (units.matchNet lit).findSome? fun uTh =>
    (uTh.1.matchLiterals Substitute.empty lit).map (uTh, ·)

/-- Reducing by repeated matching and resolution -/
partial def reduce (units : Units) (th : Thm) : Thm := Rule.removeSym (red th.clause th)
where
  red (news : Literal.Set) (th : Thm) : Thm :=
    if news.null then th else
    let (news, th) := news.foldl red1 (.empty, th)
    red news th
  red1 : Literal × Literal.Set × Thm → Literal.Set × Thm := fun (lit, news, th) =>
    match lit.destIrrefl with
    | some tm => (news, .resolve lit th (.refl tm))
    | none =>
      let lit' := lit.negate
      match matchUnits units lit' with
      | none => (news, th)
      | some ((_, rth), sub) =>
        let rth := Thm.subst sub rth
        ((rth.clause.delete lit').union news, .resolve lit th rth)

end Units

end HOL.Metis_prover
