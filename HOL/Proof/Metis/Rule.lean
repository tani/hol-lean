import HOL.Proof.Metis.Logic
/-
Metis: the logical kernel for first order clausal theorems, proofs, and derived rules.  See
HOL/Proof/Metis/Basic.lean for the origin and the authors.
-/
namespace HOL.Metis_prover

variable {σ α β : Type}

/-! ### A logical kernel for first order clausal theorems -/

inductive Thm.InferenceType where
  | Axiom
  | Assume
  | Subst
  | Factor
  | Resolve
  | Refl
  | Equality
  deriving Inhabited, BEq

/-- A clause with the last inference and its premises. -/
inductive Thm where
  | mk (cl : Literal.Set) (inf : Thm.InferenceType) (ths : List Thm)
  deriving Inhabited

namespace Thm

def clause : Thm → Literal.Set
  | mk cl _ _ => cl
def inference : Thm → InferenceType × List Thm
  | mk _ inf ths => (inf, ths)

def isTautology (th : Thm) : Bool :=
  let chk : Literal × Option Atom.Set → Option Atom.Set
    | (_, none) => none
    | ((pol, atm), some set) =>
      if (pol && atm.isRefl) || set.member atm then none else some (set.add atm)
  (th.clause.foldl chk (some .empty)).isNone
def isContradiction (th : Thm) : Bool := th.clause.null
def destUnit (th : Thm) : Option Literal :=
  match th.clause with
  | .Node .Empty lit .Empty _ => some lit
  | _ => none
def isUnit (th : Thm) : Bool := th.destUnit.isSome
def destUnitEq (th : Thm) : Option (Term × Term) := do (← th.destUnit).destEq
def isUnitEq (th : Thm) : Bool := th.destUnitEq.isSome
def member (lit : Literal) (th : Thm) : Bool := Mset.member lit th.clause
def negateMember (lit : Literal) (th : Thm) : Bool := th.clause.negateMember lit

/-- A total order, by the clauses. -/
protected def compare (th1 th2 : Thm) : Ordering := th1.clause.compare th2.clause
def equal (th1 th2 : Thm) : Bool := th1.clause.equal th2.clause

def freeIn (v : Name) (th : Thm) : Bool := th.clause.freeIn v
def freeVars (th : Thm) : Name.Set := th.clause.freeVars

def inferenceTypeToString : InferenceType → String
  | .Axiom => "axiom"
  | .Assume => "assume"
  | .Subst => "subst"
  | .Factor => "factor"
  | .Resolve => "resolve"
  | .Refl => "refl"
  | .Equality => "equality"
protected def toString (th : Thm) : String :=
  inferenceTypeToString th.inference.1 ++ ": " ++ th.clause.toString
/-- `print_proof`, as a string, with the lines of the premises indented -/
partial def print_proof (th : Thm) : String := go "" th
where
  go (ind : String) (th : Thm) : String :=
    let (infType, ths) := th.inference
    s!"{ind}Inference: {inferenceTypeToString infType}\n{ind}Clauses: {th.clause.toString}\n\
      {ind}Theorems: " ++
      (if ths.isEmpty then "<none>\n" else "\n" ++ String.join (ths.map (go (ind ++ "  "))))

/-! Primitive rules of inference -/

/--
```
----- axiom C
  C
``` -/
def «axiom» (cl : Literal.Set) : Thm := mk cl .Axiom []

/--
```
----------- assume L
  L \/ ~L
``` -/
def assume (lit : Literal) : Thm := mk (.fromList [lit, lit.negate]) .Assume []

/--
```
   C
-------- subst s
  C[s]
``` -/
def subst (sub : Subst) (th : Thm) : Thm :=
  match th.clause.subst? sub, th with
  | none, _ => th
  | some cl', mk _ .Subst ths => mk cl' .Subst ths
  | some cl', _ => mk cl' .Subst [th]

/--
```
  L \/ C    ~L \/ D
--------------------- resolve L
       C \/ D
```
The literal `L` must occur in the first theorem, and `~L` in the second theorem. -/
def resolve (lit : Literal) (th1 th2 : Thm) : Thm :=
  mk ((th1.clause.delete lit).union (th2.clause.delete lit.negate)) .Resolve [th1, th2]

/--
```
--------- refl t
  t = t
``` -/
def refl (tm : Term) : Thm := mk (.singleton (.mkRefl tm)) .Refl []

/--
```
------------------------ equality L p t
  ~(s = t) \/ ~L \/ L'
```
where `s` is the subterm of `L` at path `p`, and `L'` is `L` with the subterm at path `p`
being replaced by `t`. -/
def equality (lit : Literal) (path : Term.Path) (t : Term) : Option Thm := do
  let s ← lit.subterm path
  let lit' ← lit.replace (path, t)
  return mk (.fromList [.mkNeq (s, t), lit.negate, lit']) .Equality []

end Thm

/-! ### Proofs in first order logic -/

namespace Proof

inductive Inference where
  | Axiom (cl : Literal.Set)
  | Assume (atm : Atom)
  | Subst (sub : Subst) (th : Thm)
  | Resolve (atm : Atom) (th1 th2 : Thm)
  | Refl (tm : Term)
  | Equality (lit : Literal) (path : Term.Path) (tm : Term)
  deriving Inhabited

abbrev Proof := List (Thm × Inference)

def parents : Inference → List Thm
  | .Subst _ th => [th]
  | .Resolve _ th th' => [th, th']
  | _ => []
def inferenceToThm : Inference → Option Thm
  | .Axiom cl => some (.axiom cl)
  | .Assume atm => some (.assume (true, atm))
  | .Subst sub th => some (.subst sub th)
  | .Resolve atm th th' => some (.resolve (true, atm) th th')
  | .Refl tm => some (.refl tm)
  | .Equality lit path r => Thm.equality lit path r

/-! Reconstructing single inferences.  The errors are the exceptions `Bug` of upstream. -/

partial def reconstructSubst (cl cl' : Literal.Set) : Except String Subst :=
  Substitute.normalize <$> recon [(cl.toList, Substitute.empty)]
where
  recon : List (List Literal × Subst) → Except String Subst
    | [] => throw "can't reconstruct Subst rule"
    | ([], sub) :: others => if (cl.subst sub).equal cl' then return sub else recon others
    | (lit :: lits, sub) :: others =>
      recon <| cl'.fold (β := List (List Literal × Subst)) (fun lit' acc =>
        match lit.matchLiterals sub lit' with
        | none => acc
        | some sub => (lits, sub) :: acc) others

def reconstructResolvant (cl1 cl2 cl : Literal.Set) : Except String Literal :=
  match if !cl1.subset cl then (cl1.difference cl).pick
      else if !cl2.subset cl then (cl2.difference cl).pick.map Literal.negate
      else -- A useless resolution, but we must reconstruct it anyway
        (Mset.intersectList [cl1, cl1.negate, cl2, cl2.negate]).pick with
  | some lit => return lit
  | none => throw "can't reconstruct Resolve rule"

partial def reconstructEquality (cl : Literal.Set) : Except String (Literal × Term.Path × Term) := do
  let rec sync (s t : Term) (path : Term.Path) (a a' : Name × List Term) : Option Term.Path :=
    if !(a.1 == a'.1 && a.2.length == a'.2.length) then none else
    match (Mlist.enumerate (a.2.zip a'.2)).filter fun (_, x, y) => !x.equal y with
    | [(i, tm, tm')] =>
      let path := i :: path
      if tm.equal s && tm'.equal t then some path.reverse else
      match tm, tm' with
      | .Fn f a, .Fn f' a' => sync s t path (f, a) (f', a')
      | _, _ => none
    | _ => none
  let recon : Literal × Literal × Literal → Option (Literal × Term.Path × Term)
    | (neq, (pol, atm), (pol', atm')) => do
      if pol == pol' then none else
      let (s, t) ← neq.destNeq
      let path ← if !s.equal t then sync s t [] atm atm'
        else if !atm.equal atm' then none
        else atm.find s.equal
      return ((pol', atm), path, t)
  let candidates ← match cl.toList.partition Literal.isNeq with
    | ([l1], [l2, l3]) => pure [(l1, l2, l3), (l1, l3, l2)]
    | ([l1, l2], [l3]) => pure [(l1, l2, l3), (l1, l3, l2), (l2, l1, l3), (l2, l3, l1)]
    | ([l1], [l2]) => pure [(l1, l1, l2), (l1, l2, l1)]
    | _ => throw "reconstructEquality: malformed"
  match Mlist.first recon candidates with
  | some info => return info
  | none => throw "can't reconstruct Equality rule"

def reconstruct (cl : Literal.Set) : Thm.InferenceType × List Thm → Except String Inference
  | (.Axiom, []) => return .Axiom cl
  | (.Assume, []) => match cl.findl Literal.positive with
    | some (_, atm) => return .Assume atm
    | none => throw "malformed Assume inference"
  | (.Subst, [th]) => return .Subst (← reconstructSubst th.clause cl) th
  | (.Resolve, [th1, th2]) => do
    let (pol, atm) ← reconstructResolvant th1.clause th2.clause cl
    return if pol then .Resolve atm th1 th2 else .Resolve atm th2 th1
  | (.Refl, []) => match cl.pick.bind Literal.destRefl with
    | some tm => return .Refl tm
    | none => throw "malformed Refl inference"
  | (.Equality, []) => do
    let (x, y, z) ← reconstructEquality cl
    return .Equality x y z
  | _ => throw "malformed inference"
def thmToInference (th : Thm) : Except String Inference := reconstruct th.clause th.inference

/-- Reconstructing whole proofs: the inferences in an order in which they can be made, without
repetitions. -/
partial def proof (th : Thm) : Except String Proof := do
  let (_, acc) ← addProof th (addThms th {}, [])
  return acc.reverse
where
  addThms (th : Thm) (ths : Literal.Set_map Thm) : Literal.Set_map Thm :=
    let cl := th.clause
    if ths.contains cl then ths else
    let ths := th.inference.2.foldl (fun ths th => addThms th ths) ths
    if ths.contains cl then ths else ths.insert cl th
  addProof (th : Thm) (s : Literal.Set_map Thm × Proof) : Except String (Literal.Set_map Thm × Proof) := do
    let cl := th.clause
    match s.1[cl]? with
    | none => return s
    | some th =>
      let (ths, acc) ← th.inference.2.foldlM (fun s th => addProof th s) s
      return (ths.erase cl, (th, ← thmToInference th) :: acc)

def freeIn (v : Name) (p : Proof) : Bool :=
  p.any fun
    | (_, .Axiom lits) => lits.freeIn v
    | (_, .Assume atm) => atm.freeIn v
    | (th, .Subst ..) => th.freeIn v
    | (_, .Resolve ..) => false
    | (_, .Refl tm) => tm.freeIn v
    | (_, .Equality lit _ tm) => lit.freeIn v || tm.freeIn v
def freeVars (p : Proof) : Name.Set :=
  p.foldl (init := .empty) fun set th_inf => set.union <| match th_inf with
    | (_, .Axiom lits) => lits.freeVars
    | (_, .Assume atm) => atm.freeVars
    | (th, .Subst ..) => th.freeVars
    | (_, .Resolve ..) => .empty
    | (_, .Refl tm) => tm.freeVars
    | (_, .Equality lit _ tm) => lit.freeVars.union tm.freeVars

end Proof

/-! ### Derived rules for creating first order logic theorems -/

namespace Rule

def xVarName : Name := "x"
def xVar : Term := .Var xVarName
def yVarName : Name := "y"
def yVar : Term := .Var yVarName
def zVarName : Name := "z"
def zVar : Term := .Var zVarName
def xIVarName (i : Nat) : Name := "x" ++ toString i
def xIVar (i : Nat) : Term := .Var (xIVarName i)
def yIVarName (i : Nat) : Name := "y" ++ toString i
def yIVar (i : Nat) : Term := .Var (yIVarName i)

/--
```
--------- reflexivity
  x = x
``` -/
def reflexivityRule (x : Term) : Thm := .refl x
def reflexivity : Thm := reflexivityRule xVar

/--
```
--------------------- symmetry
  ~(x = y) \/ y = x
``` -/
def symmetryRule (x y : Term) : Thm :=
  let reflTh := reflexivityRule x
  let reflLit := Literal.mkRefl x
  match Thm.equality reflLit [0] y with
  | some eqTh => .resolve reflLit reflTh eqTh
  | none => reflTh -- cannot happen
def symmetry : Thm := symmetryRule xVar yVar

/--
```
--------------------------------- transitivity
  ~(x = y) \/ ~(y = z) \/ x = z
``` -/
def transitivity : Thm :=
  match Thm.equality (.mkEq (yVar, zVar)) [0] xVar with
  | some eqTh => .resolve (.mkEq (yVar, xVar)) symmetry eqTh
  | none => symmetry -- cannot happen

/-- `symEq` or `symNeq` for the literal `lit`, whose sides are `x` and `y` -/
private def symWith (lit : Literal) (x y : Term) (th : Thm) : Thm :=
  if x.equal y then th else
  let sub := Substitute.fromList (if lit.1 then [(xVarName, x), (yVarName, y)]
    else [(xVarName, y), (yVarName, x)])
  .resolve lit th (.subst sub symmetry)

/--
```
  x = y \/ C
-------------- symEq (x = y)
  y = x \/ C
``` -/
def symEq (lit : Literal) (th : Thm) : Option Thm := do
  let (x, y) ← lit.destEq
  return symWith lit x y th

/-- An equation consists of two terms (t,u) plus a theorem (stronger than) t = u \/ C. -/
abbrev Equation := (Term × Term) × Thm

def equationLiteral (eqn : Equation) : Option Literal :=
  let lit := Literal.mkEq eqn.1
  if eqn.2.member lit then some lit else none
def reflEqn (t : Term) : Equation := ((t, t), .refl t)
def symEqn (eqn : Equation) : Equation :=
  let ((t, u), th) := eqn
  if t.equal u then eqn else
  ((u, t), match equationLiteral eqn with
    | some t_u => symWith t_u t u th
    | none => th)
def transEqn (eqn1 eqn2 : Equation) : Equation :=
  let ((x, y), th1) := eqn1
  let ((_, z), th2) := eqn2
  if x.equal y then eqn2
  else if y.equal z then eqn1
  else if x.equal z then reflEqn x
  else ((x, z), match equationLiteral eqn1 with
    | none => th1
    | some x_y => match equationLiteral eqn2 with
      | none => th2
      | some y_z =>
        let sub := Substitute.fromList [(xVarName, x), (yVarName, y), (zVarName, z)]
        .resolve y_z th2 (.resolve x_y th1 (.subst sub transitivity)))

/-! Conversions -/

/-- A conversion takes a term t and either returns a term u together with a theorem
(stronger than) t = u \/ C, or fails. -/
abbrev Conv := Term → Option (Term × Thm)

def allConv : Conv := fun tm => some (tm, .refl tm)
def noConv : Conv := fun _ => none
def thenConvTrans (tm : Term) (res1 res2 : Term × Thm) : Term × Thm :=
  (res2.1, (transEqn ((tm, res1.1), res1.2) ((res1.1, res2.1), res2.2)).2)
def thenConv (conv1 conv2 : Conv) : Conv := fun tm => do
  let res1 ← conv1 tm
  let res2 ← conv2 res1.1
  return thenConvTrans tm res1 res2
def orelseConv (conv1 conv2 : Conv) : Conv := fun tm =>
  match conv1 tm with
  | none => conv2 tm
  | res => res
def tryConv (conv : Conv) : Conv := orelseConv conv allConv
def changedConv (conv : Conv) : Conv := fun tm => do
  let res ← conv tm
  if tm == res.1 then none else some res
partial def repeatConv (conv : Conv) : Conv := fun tm =>
  tryConv (thenConv conv (repeatConv conv)) tm
def firstConv : List Conv → Conv
  | [] => noConv
  | [conv] => conv
  | conv :: convs => orelseConv conv (firstConv convs)
def everyConv : List Conv → Conv
  | [] => allConv
  | [conv] => conv
  | conv :: convs => thenConv conv (everyConv convs)

def rewrConv (eqn : Equation) (path : Term.Path) : Conv := fun tm => do
  let ((x, y), eqTh) := eqn
  if x.equal y then allConv tm
  else if path.isEmpty then return (y, eqTh)
  else
    let reflLit := Literal.mkRefl tm
    let th ← Thm.equality reflLit (1 :: path) y
    let th := Thm.resolve reflLit (.refl tm) th
    let th := match equationLiteral eqn with
      | none => th
      | some x_y => .resolve x_y eqTh th
    return (← tm.replace (path, y), th)
def pathConv (conv : Conv) (path : Term.Path) : Conv := fun tm => do
  let x ← tm.subterm path
  let (y, th) ← conv x
  rewrConv ((x, y), th) path tm
def subtermConv (conv : Conv) (i : Nat) : Conv := pathConv conv [i]
def subtermsConv (conv : Conv) : Conv := fun tm =>
  match tm with
  | .Var _ => allConv tm
  | .Fn _ a => everyConv ((Useful.interval 0 a.length).map (subtermConv conv)) tm

/-! Applying a conversion to every subterm, with some traversal strategy -/

partial def bottomUpConv (conv : Conv) : Conv := fun tm =>
  thenConv (subtermsConv (bottomUpConv conv)) (repeatConv conv) tm
partial def topDownConv (conv : Conv) : Conv := fun tm =>
  thenConv (repeatConv conv) (subtermsConv (topDownConv conv)) tm
partial def repeatTopDownConv (conv : Conv) : Conv := f
where
  f : Conv := fun tm => thenConv (repeatConv conv) g tm
  g : Conv := fun tm => thenConv (subtermsConv f) h tm
  h : Conv := fun tm => tryConv (thenConv conv f) tm

/-! Literules -/

/-- A literule (bad pun) takes a literal L and either returns a literal L' with a theorem
(stronger than) ~L \/ L' \/ C, or fails. -/
abbrev Literule := Literal → Option (Literal × Thm)

def allLiterule : Literule := fun lit => some (lit, .assume lit)
def noLiterule : Literule := fun _ => none
def thenLiterule (literule1 literule2 : Literule) : Literule := fun lit => do
  let res1@(lit', th1) ← literule1 lit
  let res2@(lit'', th2) ← literule2 lit'
  if lit.equal lit' then return res2
  else if lit'.equal lit'' then return res1
  else if lit.equal lit'' then allLiterule lit
  else return (lit'', if !th1.member lit' then th1
    else if !th2.negateMember lit' then th2
    else .resolve lit' th1 th2)
def orelseLiterule (literule1 literule2 : Literule) : Literule := fun lit =>
  match literule1 lit with
  | none => literule2 lit
  | res => res
def tryLiterule (literule : Literule) : Literule := orelseLiterule literule allLiterule
def changedLiterule (literule : Literule) : Literule := fun lit => do
  let res ← literule lit
  if lit == res.1 then none else some res
partial def repeatLiterule (literule : Literule) : Literule := fun lit =>
  tryLiterule (thenLiterule literule (repeatLiterule literule)) lit
def firstLiterule : List Literule → Literule
  | [] => noLiterule
  | [literule] => literule
  | literule :: literules => orelseLiterule literule (firstLiterule literules)
def everyLiterule : List Literule → Literule
  | [] => allLiterule
  | [literule] => literule
  | literule :: literules => thenLiterule literule (everyLiterule literules)
def rewrLiterule (eqn : Equation) (path : Term.Path) : Literule := fun lit => do
  let ((x, y), eqTh) := eqn
  if x.equal y then allLiterule lit else
  let th ← Thm.equality lit path y
  let th := match equationLiteral eqn with
    | none => th
    | some x_y => .resolve x_y eqTh th
  return (← lit.replace (path, y), th)
def pathLiterule (conv : Conv) (path : Term.Path) : Literule := fun lit => do
  let tm ← lit.subterm path
  let (tm', th) ← conv tm
  rewrLiterule ((tm, tm'), th) path lit
def argumentLiterule (conv : Conv) (i : Nat) : Literule := pathLiterule conv [i]
def allArgumentsLiterule (conv : Conv) : Literule := fun lit =>
  everyLiterule ((Useful.interval 0 lit.arity).map (argumentLiterule conv)) lit

/-! Rules -/

/-- A rule takes one theorem and either deduces another or fails. -/
abbrev Rule := Thm → Option Thm

def allRule : Rule := some
def noRule : Rule := fun _ => none
/-- As upstream, the second rule is applied first. -/
def thenRule (rule1 rule2 : Rule) : Rule := fun th => do rule1 (← rule2 th)
def orelseRule (rule1 rule2 : Rule) : Rule := fun th =>
  match rule1 th with
  | none => rule2 th
  | res => res
def tryRule (rule : Rule) : Rule := orelseRule rule allRule
def changedRule (rule : Rule) : Rule := fun th => do
  let th' ← rule th
  if !th.equal th' then some th' else none
partial def repeatRule (rule : Rule) : Rule := fun th => tryRule (thenRule rule (repeatRule rule)) th
def firstRule : List Rule → Rule
  | [] => noRule
  | [rule] => rule
  | rule :: rules => orelseRule rule (firstRule rules)
def everyRule : List Rule → Rule
  | [] => allRule
  | [rule] => rule
  | rule :: rules => thenRule rule (everyRule rules)
def literalRule (literule : Literule) (lit : Literal) : Rule := fun th => do
  let (lit', litTh) ← literule lit
  if lit.equal lit' then return th
  else if !litTh.negateMember lit then return litTh
  else return .resolve lit th litTh
def rewrRule (eqTh : Equation) (lit : Literal) (path : Term.Path) : Rule :=
  literalRule (rewrLiterule eqTh path) lit
def pathRule (conv : Conv) (lit : Literal) (path : Term.Path) : Rule :=
  literalRule (pathLiterule conv path) lit
def literalsRule (literule : Literule) (lits : Literal.Set) : Rule := fun th =>
  lits.foldlM (fun (lit, th) => if th.member lit then literalRule literule lit th else some th) th
def allLiteralsRule (literule : Literule) : Rule := fun th => literalsRule literule th.clause th
def convRule (conv : Conv) : Rule := allLiteralsRule (allArgumentsLiterule conv)

private def congruence (th : Thm) (lit : Literal) (n : Nat) (path : Nat → Term.Path) : Thm :=
  ((List.range n).foldl (init := (th, lit)) fun (th, lit) i =>
    match Thm.equality lit (path i) (yIVar i), lit.replace (path i, yIVar i) with
    | some eqTh, some lit' => (.resolve lit th eqTh, lit')
    | _, _ => (th, lit)).1 -- cannot happen

/--
```
---------------------------------------------- functionCongruence (f,n)
  ~(x0 = y0) \/ ... \/ ~(x{n-1} = y{n-1}) \/
  f x0 ... x{n-1} = f y0 ... y{n-1}
``` -/
def functionCongruence (fn : NameArity) : Thm :=
  let tm := Term.Fn fn.1 ((List.range fn.2).map xIVar)
  congruence (.refl tm) (.mkRefl tm) fn.2 fun i => [1, i]
/--
```
---------------------------------------------- relationCongruence (R,n)
  ~(x0 = y0) \/ ... \/ ~(x{n-1} = y{n-1}) \/
  ~R x0 ... x{n-1} \/ R y0 ... y{n-1}
``` -/
def relationCongruence (rn : NameArity) : Thm :=
  let lit : Literal := (false, rn.1, (List.range rn.2).map xIVar)
  congruence (.assume lit) lit rn.2 fun i => [i]

/--
```
  ~(x = y) \/ C
----------------- symNeq ~(x = y)
  ~(y = x) \/ C
``` -/
def symNeq (lit : Literal) (th : Thm) : Option Thm := do
  let (x, y) ← lit.destNeq
  return symWith lit x y th
/-- `symEq` or `symNeq` -/
def sym (lit : Literal) (th : Thm) : Option Thm := do
  let (x, y) ← lit.2.destEq
  return symWith lit x y th

/--
```
  ~(x = x) \/ C
----------------- removeIrrefl
        C
```
where all irreflexive equalities. -/
def removeIrrefl (th : Thm) : Thm :=
  let irrefl : Literal × Thm → Thm := fun (lit, th) => match lit.destIrrefl with
    | some x => .resolve lit th (.refl x)
    | none => th
  th.clause.foldl irrefl th

/--
```
  x = y \/ y = x \/ C
----------------------- removeSym
      x = y \/ C
```
where all duplicate copies of equalities and disequalities are removed. -/
def removeSym (th : Thm) : Thm :=
  let rem : Literal × Literal.Set × Thm → Literal.Set × Thm := fun (lit, eqs, th) =>
    match lit.sym with
    | none => (eqs, th)
    | some lit' =>
      if eqs.member lit then (eqs, (sym lit th).getD th) else (eqs.add lit', th)
  (th.clause.foldl rem (.empty, th)).2

/--
```
  ~(v = t) \/ C
----------------- expandAbbrevs
     C[t/v]
```
where t must not contain any occurrence of the variable v. -/
partial def expandAbbrevs (th : Thm) : Thm :=
  let expand (lit : Literal) : Option Subst := do
    let (x, y) ← lit.destNeq
    if !(x.isTypedVar || y.isTypedVar) then none
    else if x.equal y then none
    else Substitute.unify Substitute.empty x y
  match th.clause.firstl expand with
  | none => removeIrrefl th
  | some sub => expandAbbrevs (.subst sub th)

/-- simplify = isTautology + expandAbbrevs + removeSym -/
partial def simplify (th : Thm) : Option Thm :=
  if th.isTautology then none else
  let th' := removeSym (expandAbbrevs th)
  if th.equal th' then some th else simplify th'

/-- A renaming substitution is applied, so that all of the variables are replaced by fresh
variables. -/
def freshVars (th : Thm) : M σ Thm := return .subst (← Substitute.freshVars th.freeVars) th

/-! Factoring:
```
               C
---------------------------- factor
  C_s_1, C_s_2, ..., C_s_n
```
where each s_i is a substitution that factors C, meaning that the theorem

  C_s_i = (removeIrrefl o removeSym o Thm.subst s_i) C

has fewer literals than C.

Also, if s is any substitution that factors C, then one of the s_i will result in a theorem
C_s_i that strictly subsumes the theorem C_s. -/

inductive Edge where
  | Factor_edge (a b : Atom)
  | Refl_edge (a b : Term)
  deriving Inhabited

inductive JoinStatus where
  | Joined
  | Joinable (sub : Subst)
  | Apart

def joinEdge (sub : Subst) (edge : Edge) : JoinStatus :=
  match match edge with
    | .Factor_edge atm atm' => atm.unify sub atm'
    | .Refl_edge tm tm' => Substitute.unify sub tm tm' with
  | none => .Apart
  | some sub' => if Substitute.size sub == Substitute.size sub' then .Joined else .Joinable sub'

def updateApart (sub : Subst) (edges : List Edge) : Option (List Edge) :=
  edges.foldlM (init := []) fun acc edge => match joinEdge sub edge with
    | .Joined => none
    | .Joinable _ => some (edge :: acc)
    | .Apart => some acc

/-- In the following functions, `Joined` is an exception `Bug`, which cannot happen. -/
def addFactorEdge (lit lit' : Literal) (acc : List (Subst × Edge)) : List (Subst × Edge) :=
  if lit.1 != lit'.1 then acc else
  let edge := .Factor_edge lit.2 lit'.2
  match joinEdge Substitute.empty edge with
  | .Joinable sub => (sub, edge) :: acc
  | _ => acc
def addReflEdge (lit : Literal) (acc : List Edge) : List Edge :=
  match lit.destEq with
  | none => acc
  | some (x, y) => match joinEdge Substitute.empty (.Refl_edge x y) with
    | .Joinable _ => .Refl_edge x y :: acc
    | _ => acc
def addIrreflEdge (lit : Literal) (acc : List (Subst × Edge)) : List (Subst × Edge) :=
  match lit.destNeq with
  | none => acc
  | some (x, y) => match joinEdge Substitute.empty (.Refl_edge x y) with
    | .Joinable sub => (sub, .Refl_edge x y) :: acc
    | _ => acc

abbrev Todo := List Edge × Subst × List Edge

def init_edges (acc : List (List Edge × Subst × Edge)) (apart : List Edge) :
    List (Subst × Edge) → List Todo
  | [] =>
    (acc.foldl (init := ([], [])) fun (edges, acc) (apart, sub, edge) =>
      (edge :: edges, (apart, sub, edges) :: acc)).2
  | (sub, edge) :: sub_edges =>
    match updateApart sub apart with
    | some apart' => init_edges ((apart', sub, edge) :: acc) (edge :: apart) sub_edges
    | none => init_edges acc apart sub_edges

def mk_edges (apart : List Edge) (sub_edges : List (Subst × Edge)) : List Literal → List Todo
  | [] => init_edges [] apart sub_edges
  | lit :: lits =>
    let sub_edges := lits.foldl (fun acc l => addFactorEdge lit l acc) sub_edges
    match lit.sym with
    | none => mk_edges apart sub_edges lits
    | some lit' =>
      let apart := addReflEdge lit apart
      let sub_edges := addIrreflEdge lit sub_edges
      let sub_edges := lits.foldl (fun acc l => addFactorEdge lit' l acc) sub_edges
      mk_edges apart sub_edges lits

partial def fact (acc : List Subst) : List Todo → List Subst
  | [] => acc
  | (_, sub, []) :: others => fact (sub :: acc) others
  | (apart, sub, edge :: edges) :: others =>
    fact acc <| match joinEdge sub edge with
      | .Joinable sub' =>
        let others := (edge :: apart, sub, edges) :: others
        match updateApart sub' apart with
        | none => others
        | some apart' => (apart', sub', edges) :: others
      | _ => (apart, sub, edges) :: others

/-- The substitutions -/
def factor' (cl : Literal.Set) : List Subst := fact [] (mk_edges [] [] cl.toList)
def factor (th : Thm) : List Thm :=
  (factor' th.clause).map fun sub => removeIrrefl (removeSym (.subst sub th))

end Rule

end HOL.Metis_prover
