import HOL.Proof.Metis.Basic
/-
Metis: first order terms, substitutions, atoms, formulas and literals.  See
HOL/Proof/Metis/Basic.lean for the origin and the authors.
-/
namespace HOL.Metis_prover

variable {σ α β : Type}

/-! ### First order logic terms -/

inductive Term where
  | Var (v : Name)
  | Fn (f : Name) (args : List Term)
  deriving Inhabited, Repr

namespace Term

mutual
@[instance_reducible] private def eq (a b : Term) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ => match a, b with
    | Var x, Var y => if h : x = y then isTrue (h ▸ rfl) else isFalse (by simp [h])
    | Fn f l, Fn g m =>
      if h : f = g then match eqs l m with
        | isTrue h' => isTrue (h ▸ h' ▸ rfl)
        | isFalse h' => isFalse (by simp [h'])
      else isFalse (by simp [h])
    | Var _, Fn .. => isFalse (by simp)
    | Fn .., Var _ => isFalse (by simp)
@[instance_reducible] private def eqs : (a b : List Term) → Decidable (a = b)
  | [], [] => isTrue rfl
  | a :: l, b :: m => match eq a b with
    | isTrue h => match eqs l m with
      | isTrue h' => isTrue (h ▸ h' ▸ rfl)
      | isFalse h' => isFalse (by simp [h'])
    | isFalse h => isFalse (by simp [h])
  | [], _ :: _ => isFalse (by simp)
  | _ :: _, [] => isFalse (by simp)
end
instance : DecidableEq Term := eq

/-- The same as `compare tm1 tm2 = 0`. -/
@[inline] def equal (tm1 tm2 : Term) : Bool := tm1 == tm2

mutual
/-- A total comparison function for terms. -/
protected def compare : Term → Term → Ordering
  | Var v1, Var v2 => Name.compare v1 v2
  | Var _, Fn .. => .lt
  | Fn .., Var _ => .gt
  | Fn f1 a1, Fn f2 a2 => match Name.compare f1 f2 with
    | .eq => match compare a1.length a2.length with
      | .eq => compareList a1 a2
      | c => c
    | c => c
/-- `lexCompare compare` -/
def compareList : List Term → List Term → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | t :: l, u :: m => match Term.compare t u with
    | .eq => compareList l m
    | c => c
end
instance : Ord Term := ⟨Term.compare⟩

/-! Constructors and destructors -/

def destVar : Term → Option Name
  | Var v => some v
  | Fn .. => none
def isVar (tm : Term) : Bool := tm.destVar.isSome
def equalVar (v : Name) : Term → Bool
  | Var v' => v == v'
  | _ => false
def destFn : Term → Option (Name × List Term)
  | Fn f a => some (f, a)
  | Var _ => none
def isFn (tm : Term) : Bool := tm.destFn.isSome
def fnName (tm : Term) : Option Name := tm.destFn.map (·.1)
def fnArguments (tm : Term) : Option (List Term) := tm.destFn.map (·.2)
def fnArity (tm : Term) : Option Nat := tm.fnArguments.map (·.length)
def fnFunction (tm : Term) : Option NameArity := tm.destFn.map fun (f, a) => (f, a.length)

mutual
private def addFunctions (fs : NameArity.Set) : Term → NameArity.Set
  | Var _ => fs
  | Fn n l => addFunctionsList (fs.add (n, l.length)) l
private def addFunctionsList (fs : NameArity.Set) : List Term → NameArity.Set
  | [] => fs
  | t :: l => addFunctionsList (addFunctions fs t) l
end
def functions (tm : Term) : NameArity.Set := addFunctions .empty tm
def functionNames (tm : Term) : Name.Set :=
  tm.functions.foldl (fun ((n, _), s) => s.add n) .empty

def mkConst (c : Name) : Term := Fn c []
def destConst : Term → Option Name
  | Fn c [] => some c
  | _ => none
def isConst (tm : Term) : Bool := tm.destConst.isSome

def mkBinop (f : Name) (ab : Term × Term) : Term := Fn f [ab.1, ab.2]
def destBinop (f : Name) : Term → Option (Term × Term)
  | Fn x [a, b] => if x == f then some (a, b) else none
  | _ => none
def isBinop (f : Name) (tm : Term) : Bool := (tm.destBinop f).isSome

/-- The size of a term in symbols. -/
partial def symbols : Term → Nat
  | Var _ => 1
  | Fn _ args => args.foldl (fun n t => n + symbols t) 1

/-! Subterms -/

abbrev Path := List Nat

def subterm : Term → Path → Option Term
  | tm, [] => some tm
  | Var _, _ :: _ => none
  | Fn _ tms, h :: t => match tms[h]? with
    | some tm => subterm tm t
    | none => none

/-- All subterms with their paths, the last one first. -/
partial def subterms (tm : Term) : List (Path × Term) := go [] tm []
where
  go (path : Path) (tm : Term) (acc : List (Path × Term)) : List (Path × Term) :=
    let acc := (path.reverse, tm) :: acc
    match tm with
    | Var _ => acc
    | Fn _ args => (Mlist.enumerate args).foldl (fun acc (n, arg) => go (n :: path) arg acc) acc

def replace (tm : Term) : Path × Term → Option Term
  | ([], res) => some (if equal res tm then tm else res)
  | (h :: t, res) => match tm with
    | Var _ => none
    | Fn f tms => do
      let arg' ← replace (← tms[h]?) (t, res)
      return Fn f (Mlist.updateNth h arg' tms)
termination_by p => p.1

/-- The path of the first subterm with a property. -/
partial def find (pred : Term → Bool) (tm : Term) : Option Path := go [] tm
where
  go (path : Path) (tm : Term) : Option Path :=
    if pred tm then some path.reverse else
    match tm with
    | Var _ => none
    | Fn _ a => (Mlist.enumerate a).findSome? fun (i, t) => go (i :: path) t

/-! Variables -/

mutual
def freeIn (v : Name) : Term → Bool
  | Var w => v == w
  | Fn _ args => freeInList v args
def freeInList (v : Name) : List Term → Bool
  | [] => false
  | t :: l => freeIn v t || freeInList v l
end
mutual
def addFreeVars (vs : Name.Set) : Term → Name.Set
  | Var v => vs.add v
  | Fn _ args => addFreeVarsList vs args
def addFreeVarsList (vs : Name.Set) : List Term → Name.Set
  | [] => vs
  | t :: l => addFreeVarsList (addFreeVars vs t) l
end
def freeVarsList (tms : List Term) : Name.Set := addFreeVarsList .empty tms
def freeVars (tm : Term) : Name.Set := addFreeVars .empty tm

def newVar : M σ Term := return Var (← Name.newName)
def newVars (n : Nat) : M σ (List Term) := return (← Name.newNames n).map Var
def variantPrime (av : Name.Set) : Name → Name := Name.variantPrime av.member
def variantNum (av : Name.Set) : Name → Name := Name.variantNum av.member

/-! Special support for terms with type annotations -/

def hasTypeFunctionName : Name := ":"
def hasTypeFunction : NameArity := (hasTypeFunctionName, 2)
def destFnHasType : Name × List Term → Option (Term × Term)
  | (f, a) => if f != hasTypeFunctionName then none else
    match a with
    | [tm, ty] => some (tm, ty)
    | _ => none
def isFnHasType (fa : Name × List Term) : Bool := (destFnHasType fa).isSome
def isTypedVar : Term → Bool
  | Var _ => true
  | Fn f a => match destFnHasType (f, a) with
    | some (Var _, _) => true
    | _ => false
partial def typedSymbols : Term → Nat
  | Var _ => 1
  | Fn f a => match destFnHasType (f, a) with
    | some (tm, _) => typedSymbols tm
    | none => a.foldl (fun n t => n + typedSymbols t) 1
/-- All subterms except for variables, the last one first. -/
partial def nonVarTypedSubterms (tm : Term) : List (Path × Term) := go [] tm []
where
  go (path : Path) (tm : Term) (acc : List (Path × Term)) : List (Path × Term) :=
    match tm with
    | Var _ => acc
    | Fn f a => match destFnHasType (f, a) with
      | some (Var _, _) => acc
      | some (t, _) => go (0 :: path) t ((path.reverse, tm) :: acc)
      | none => (Mlist.enumerate a).foldl (fun acc (n, arg) => go (n :: path) arg acc)
          ((path.reverse, tm) :: acc)

/-! Special support for terms with an explicit function application operator -/

def appName : Name := "."
def mkApp (fa : Term × Term) : Term := Fn appName [fa.1, fa.2]
def destApp (tm : Term) : Option (Term × Term) := tm.destBinop appName
def isApp (tm : Term) : Bool := tm.destApp.isSome
def listMkApp (f : Term) (l : List Term) : Term := l.foldl (fun acc x => mkApp (x, acc)) f
partial def stripApp (tm : Term) : Term × List Term := strip [] tm
where
  strip (tms : List Term) (tm : Term) : Term × List Term :=
    match destApp tm with
    | some (f, a) => strip (a :: tms) f
    | none => (tm, tms)

protected partial def toString : Term → String
  | Var v => v
  | Fn n [] => n
  | Fn n l => n ++ "(" ++ ", ".intercalate (l.map Term.toString) ++ ")"
instance : ToString Term := ⟨Term.toString⟩

end Term

/-! ### First order logic substitutions -/

/-- Terms for variables, sorted by the variables. -/
abbrev Subst := Name.Map Term

namespace Substitute

def empty : Subst := []
def null (s : Subst) : Bool := s.isEmpty
def size (s : Subst) : Nat := Mmap.size s
def peek (s : Subst) (v : Name) : Option Term := Mmap.peek s v
def insert (s : Subst) (v_tm : Name × Term) : Subst := Mmap.insert s v_tm
def singleton (v_tm : Name × Term) : Subst := [v_tm]
def toList (s : Subst) : List (Name × Term) := s
def fromList (l : List (Name × Term)) : Subst := Mmap.fromList l
def foldl (f : Name × Term × β → β) (b : β) (s : Subst) : β := Mmap.foldl f b s

/-- Normalizing removes identity substitutions. -/
def normalize (s : Subst) : Subst := Mmap.filter (fun (v, tm) => !tm.equalVar v) s

mutual
private def tmSub (s : Subst) : Term → Term
  | .Var v => match peek s v with
    | some tm => tm
    | none => .Var v
  | .Fn f args => .Fn f (tmSubList s args)
private def tmSubList (s : Subst) : List Term → List Term
  | [] => []
  | t :: l => tmSub s t :: tmSubList s l
end
/-- Applying a substitution to a first order logic term. -/
def subst (s : Subst) (tm : Term) : Term := if null s then tm else tmSub s tm

/-- Restricting a substitution to a given set of variables. -/
def restrict (s : Subst) (vs : Name.Set) : Subst := Mmap.filter (fun (v, _) => vs.member v) s
def remove (s : Subst) (vs : Name.Set) : Subst := Mmap.filter (fun (v, _) => !vs.member v) s

/-- Composing two substitutions so that the following identity holds:
`subst (compose sub1 sub2) tm = subst sub2 (subst sub1 tm)` -/
def compose (sub1 sub2 : Subst) : Subst :=
  if null sub2 then sub1 else foldl (fun (v, tm, s) => insert s (v, subst sub2 tm)) sub2 sub1

/-- Creating the union of two compatible substitutions. -/
def union : Subst → Subst → Option Subst
  | [], s2 => some s2
  | s1, [] => some s1
  | (v1, t1) :: s1, (v2, t2) :: s2 => match Name.compare v1 v2 with
    | .lt => (union s1 ((v2, t2) :: s2)).map ((v1, t1) :: ·)
    | .gt => (union ((v1, t1) :: s1) s2).map ((v2, t2) :: ·)
    | .eq => if t1.equal t2 then (union s1 s2).map ((v1, t1) :: ·) else none
termination_by s1 s2 => s1.length + s2.length

/-- Substitutions can be inverted iff they are renaming substitutions. -/
def invert (s : Subst) : Option Subst :=
  s.foldlM (init := empty) fun s (v, tm) => match tm with
    | .Var w => if Mmap.inDomain w s then none else some (insert s (w, .Var v))
    | .Fn .. => none
def isRenaming (s : Subst) : Bool := (invert s).isSome

/-- Creating a substitution to freshen variables. -/
def freshVars (s : Name.Set) : M σ Subst :=
  s.foldlM (fun (v, m) => return insert m (v, ← Term.newVar)) empty

def redexes (s : Subst) : Name.Set := foldl (fun (v, _, s) => s.add v) .empty s
def residueFreeVars (s : Subst) : Name.Set := foldl (fun (_, t, s) => t.addFreeVars s) .empty s
def freeVars (s : Subst) : Name.Set := foldl (fun (v, t, s) => t.addFreeVars (s.add v)) .empty s
def functions (s : Subst) : NameArity.Set :=
  foldl (fun (_, t, s) => s.union t.functions) .empty s

mutual
/-- Matching for first order logic terms. -/
def matchTerms (sub : Subst) : Term → Term → Option Subst
  | .Var v, tm => match peek sub v with
    | none => some (insert sub (v, tm))
    | some tm' => if tm.equal tm' then some sub else none
  | .Fn f1 args1, .Fn f2 args2 => if f1 == f2 then matchList sub args1 args2 else none
  | .Fn .., .Var _ => none
/-- Matching of all arguments, of which there must be the same number. -/
def matchList (sub : Subst) : List Term → List Term → Option Subst
  | [], [] => some sub
  | t :: l, u :: m => match matchTerms sub t u with
    | some sub => matchList sub l m
    | none => none
  | _, _ => none
end

mutual
/-- Unification for first order logic terms.  Upstream, `solve` returns the same pointer iff
the substitution did not have to be extended; here one can compare the sizes. -/
private partial def solve (sub : Subst) : List (Term × Term) → Option Subst
  | [] => some sub
  | (tm1, tm2) :: rest => solve' sub (subst sub tm1) (subst sub tm2) rest
private partial def solve' (sub : Subst) (tm1 tm2 : Term) (rest : List (Term × Term)) :
    Option Subst :=
  match tm1, tm2 with
  | .Var v, tm =>
    if tm.equalVar v then solve sub rest
    else if tm.freeIn v then none
    else match peek sub v with
      | none => solve (compose sub (singleton (v, tm))) rest
      | some tm' => solve' sub tm' tm rest
  | tm1, .Var v => solve' sub (.Var v) tm1 rest
  | .Fn f1 args1, .Fn f2 args2 =>
    if f1 == f2 && args1.length == args2.length then solve sub (args1.zip args2 ++ rest) else none
end
def unify (sub : Subst) (tm1 tm2 : Term) : Option Subst := solve sub [(tm1, tm2)]

end Substitute

/-! ### First order logic atoms -/

abbrev Atom := Name × List Term

namespace Atom

def name (atm : Atom) : Name := atm.1
def arguments (atm : Atom) : List Term := atm.2
def arity (atm : Atom) : Nat := atm.2.length
def relation (atm : Atom) : NameArity := (atm.1, atm.2.length)
def functions (atm : Atom) : NameArity.Set :=
  Mlist.foldl (fun (tm, acc) => tm.functions.union acc) .empty atm.2
def functionNames (atm : Atom) : Name.Set :=
  Mlist.foldl (fun (tm, acc) => tm.functionNames.union acc) .empty atm.2

def mkBinop (p : Name) (ab : Term × Term) : Atom := (p, [ab.1, ab.2])
def destBinop (p : Name) : Atom → Option (Term × Term)
  | (x, [a, b]) => if x == p then some (a, b) else none
  | _ => none
def isBinop (p : Name) (atm : Atom) : Bool := (destBinop p atm).isSome

/-- The size of an atom in symbols. -/
def symbols (atm : Atom) : Nat := Mlist.foldl (fun (tm, z) => tm.symbols + z) 1 atm.2

/-- A total comparison function for atoms. -/
protected def compare (a b : Atom) : Ordering :=
  match Name.compare a.1 b.1 with
  | .eq => Term.compareList a.2 b.2
  | c => c
instance (priority := high) : Ord Atom := ⟨Atom.compare⟩
def equal (a b : Atom) : Bool := a == b

def subterm (atm : Atom) : Term.Path → Option Term
  | [] => none -- `Bug`
  | h :: t => do (← atm.2[h]?).subterm t
def subterms (atm : Atom) : List (Term.Path × Term) :=
  Mlist.foldl (fun ((n, tm), l) => tm.subterms.map (fun (p, s) => (n :: p, s)) ++ l) []
    (Mlist.enumerate atm.2)
def replace (atm : Atom) : Term.Path × Term → Option Atom
  | ([], _) => none -- `Bug`
  | (h :: t, res) => do
    let tm' ← (← atm.2[h]?).replace (t, res)
    return (atm.1, Mlist.updateNth h tm' atm.2)
def find (pred : Term → Bool) (atm : Atom) : Option Term.Path :=
  Mlist.first (fun (i, tm) => (tm.find pred).map (i :: ·)) (Mlist.enumerate atm.2)

def freeIn (v : Name) (atm : Atom) : Bool := Term.freeInList v atm.2
def addFreeVars (vs : Name.Set) (atm : Atom) : Name.Set := Term.addFreeVarsList vs atm.2
def freeVars (atm : Atom) : Name.Set := addFreeVars .empty atm

def subst (sub : Subst) (atm : Atom) : Atom := (atm.1, atm.2.map (Substitute.subst sub))

def matchAtoms (sub : Subst) (a b : Atom) : Option Subst :=
  if a.1 == b.1 then Substitute.matchList sub a.2 b.2 else none
def unify (sub : Subst) (a b : Atom) : Option Subst :=
  if a.1 == b.1 && a.2.length == b.2.length then
    (a.2.zip b.2).foldlM (fun sub (tm1, tm2) => Substitute.unify sub tm1 tm2) sub
  else none

/-! The equality relation -/

def eqRelationName : Name := "="
def eqRelationArity : Nat := 2
def eqRelation : NameArity := (eqRelationName, eqRelationArity)
def mkEq : Term × Term → Atom := mkBinop eqRelationName
def destEq (atm : Atom) : Option (Term × Term) := destBinop eqRelationName atm
def isEq (atm : Atom) : Bool := (destEq atm).isSome
def mkRefl (tm : Term) : Atom := mkEq (tm, tm)
def destRefl (atm : Atom) : Option Term := do
  let (l, r) ← destEq atm
  if l.equal r then some l else none
def isRefl (atm : Atom) : Bool := (destRefl atm).isSome
/-- Fails for reflexive equations. -/
def sym (atm : Atom) : Option Atom := do
  let (l, r) ← destEq atm
  if l.equal r then none else some (mkEq (r, l))
def lhs (atm : Atom) : Option Term := (destEq atm).map (·.1)
def rhs (atm : Atom) : Option Term := (destEq atm).map (·.2)

def typedSymbols (atm : Atom) : Nat := Mlist.foldl (fun (tm, z) => tm.typedSymbols + z) 1 atm.2
def nonVarTypedSubterms (atm : Atom) : List (Term.Path × Term) :=
  Mlist.foldl (fun ((n, arg), acc) =>
      Mlist.foldl (fun ((path, tm), acc) => (n :: path, tm) :: acc) acc arg.nonVarTypedSubterms)
    [] (Mlist.enumerate atm.2)

abbrev Set := Mset Atom
abbrev Map (β : Type) := Mmap Atom β

end Atom

/-! ### First order logic formulas -/

inductive Formula where
  | True
  | False
  | Atom (a : Atom)
  | Not (p : Formula)
  | And (p q : Formula)
  | Or (p q : Formula)
  | Imp (p q : Formula)
  | Iff (p q : Formula)
  | Forall (v : Name) (p : Formula)
  | Exists (v : Name) (p : Formula)
  deriving Inhabited, DecidableEq, Repr

namespace Formula

def mkBoolean : Bool → Formula
  | true => True
  | false => False
def destBoolean : Formula → Option Bool
  | True => some true
  | False => some false
  | _ => none
def isBoolean (fm : Formula) : Bool := fm.destBoolean.isSome
def isTrue (fm : Formula) : Bool := fm matches True
def isFalse (fm : Formula) : Bool := fm matches False

/-- Fold over the atoms from the left to the right. -/
def foldAtoms (f : β → Metis_prover.Atom → β) (b : β) : Formula → β
  | True | False => b
  | Atom a => f b a
  | Not p | Forall _ p | Exists _ p => foldAtoms f b p
  | And p q | Or p q | Imp p q | Iff p q => foldAtoms f (foldAtoms f b p) q
def functions (fm : Formula) : NameArity.Set :=
  fm.foldAtoms (fun fs atm => atm.functions.union fs) .empty
def functionNames (fm : Formula) : Name.Set :=
  fm.foldAtoms (fun fs atm => atm.functionNames.union fs) .empty
def relations (fm : Formula) : NameArity.Set :=
  fm.foldAtoms (fun fs atm => fs.add atm.relation) .empty
def relationNames (fm : Formula) : Name.Set :=
  fm.foldAtoms (fun fs atm => fs.add atm.name) .empty

def destAtom : Formula → Option Metis_prover.Atom
  | Atom atm => some atm
  | _ => none
def isAtom (fm : Formula) : Bool := fm.destAtom.isSome
def destNeg : Formula → Option Formula
  | Not p => some p
  | _ => none
def isNeg (fm : Formula) : Bool := fm.destNeg.isSome
def stripNeg (fm : Formula) : Nat × Formula := strip 0 fm
where
  strip (n : Nat) : Formula → Nat × Formula
    | Not fm => strip (n + 1) fm
    | fm => (n, fm)

private def listMk (op : Formula → Formula → Formula) (unit : Formula) (fms : List Formula) :
    Formula :=
  match fms.reverse with
  | [] => unit
  | fm :: fms => fms.foldl (fun y x => op x y) fm

def listMkConj : List Formula → Formula := listMk And True
def stripConj : Formula → List Formula
  | True => []
  | fm => strip fm
where
  strip : Formula → List Formula
    | And p q => p :: strip q
    | fm => [fm]
def flattenConj (fm : Formula) : List Formula := flat fm []
where
  flat : Formula → List Formula → List Formula
    | And p q, acc => flat p (flat q acc)
    | True, acc => acc
    | fm, acc => fm :: acc

def listMkDisj : List Formula → Formula := listMk Or False
def stripDisj : Formula → List Formula
  | False => []
  | fm => strip fm
where
  strip : Formula → List Formula
    | Or p q => p :: strip q
    | fm => [fm]
def flattenDisj (fm : Formula) : List Formula := flat fm []
where
  flat : Formula → List Formula → List Formula
    | Or p q, acc => flat p (flat q acc)
    | False, acc => acc
    | fm, acc => fm :: acc

def listMkEquiv : List Formula → Formula := listMk Iff True
def stripEquiv : Formula → List Formula
  | True => []
  | fm => strip fm
where
  strip : Formula → List Formula
    | Iff p q => p :: strip q
    | fm => [fm]
def flattenEquiv (fm : Formula) : List Formula := flat fm []
where
  flat : Formula → List Formula → List Formula
    | Iff p q, acc => flat p (flat q acc)
    | True, acc => acc
    | fm, acc => fm :: acc

def destForall : Formula → Option (Name × Formula)
  | Forall v f => some (v, f)
  | _ => none
def isForall (fm : Formula) : Bool := fm.destForall.isSome
def listMkForall : List Name × Formula → Formula
  | (vs, body) => vs.foldr Forall body
/-- As upstream, the largest variable is outermost. -/
def setMkForall : Name.Set × Formula → Formula
  | (vs, body) => vs.foldr (fun (x, y) => Forall x y) body
def stripForall : Formula → List Name × Formula
  | Forall v b => let (vs, tm) := stripForall b; (v :: vs, tm)
  | tm => ([], tm)

def destExists : Formula → Option (Name × Formula)
  | Exists v f => some (v, f)
  | _ => none
def isExists (fm : Formula) : Bool := fm.destExists.isSome
def listMkExists : List Name × Formula → Formula
  | (vs, body) => vs.foldr Exists body
def setMkExists : Name.Set × Formula → Formula
  | (vs, body) => vs.foldr (fun (x, y) => Exists x y) body
def stripExists : Formula → List Name × Formula
  | Exists v b => let (vs, tm) := stripExists b; (v :: vs, tm)
  | tm => ([], tm)

/-- The size of a formula in symbols. -/
def symbols : Formula → Nat
  | True | False => 1
  | Atom atm => atm.symbols
  | Not p | Forall _ p | Exists _ p => p.symbols + 1
  | And p q | Or p q | Imp p q | Iff p q => p.symbols + q.symbols + 1

private def rank : Formula → Nat
  | True => 0
  | False => 1
  | Atom _ => 2
  | Not _ => 3
  | And .. => 4
  | Or .. => 5
  | Imp .. => 6
  | Iff .. => 7
  | Forall .. => 8
  | Exists .. => 9
/-- A total comparison function for formulas. -/
protected def compare : Formula → Formula → Ordering
  | Atom a, Atom b => a.compare b
  | Not p1, Not p2 => Formula.compare p1 p2
  | And p1 q1, And p2 q2 | Or p1 q1, Or p2 q2 | Imp p1 q1, Imp p2 q2 | Iff p1 q1, Iff p2 q2 =>
    (Formula.compare p1 p2).then (Formula.compare q1 q2)
  | Forall v1 p1, Forall v2 p2 | Exists v1 p1, Exists v2 p2 =>
    (Name.compare v1 v2).then (Formula.compare p1 p2)
  | a, b => compare a.rank b.rank
instance : Ord Formula := ⟨Formula.compare⟩
def equal (a b : Formula) : Bool := a == b

def freeIn (v : Name) : Formula → Bool
  | True | False => false
  | Atom atm => atm.freeIn v
  | Not p => freeIn v p
  | And p q | Or p q | Imp p q | Iff p q => freeIn v p || freeIn v q
  | Forall w p | Exists w p => v != w && freeIn v p
def freeVarsList (fms : List Formula) : Name.Set := fms.foldl (fun vs fm => fv vs .empty fm) .empty
where
  fv (vs bv : Name.Set) : Formula → Name.Set
    | True | False => vs
    | Atom atm => vs.union (atm.freeVars.difference bv)
    | Not p => fv vs bv p
    | And p q | Or p q | Imp p q | Iff p q => fv (fv vs bv p) bv q
    | Forall v p | Exists v p => fv vs (bv.add v) p
def freeVars (fm : Formula) : Name.Set := freeVarsList [fm]

def specialize (fm : Formula) : Formula := (stripForall fm).2
def generalize (fm : Formula) : Formula := listMkForall (fm.freeVars.toList, fm)

/-- Substitution, renaming bound variables with primes. -/
def subst (sub : Subst) (fm : Formula) : Formula :=
  if Substitute.null sub then fm else match fm with
  | True | False => fm
  | Atom atm => Atom (atm.subst sub)
  | Not p => Not (subst sub p)
  | And p q => And (subst sub p) (subst sub q)
  | Or p q => Or (subst sub p) (subst sub q)
  | Imp p q => Imp (subst sub p) (subst sub q)
  | Iff p q => Iff (subst sub p) (subst sub q)
  | Forall v p => let v' := variant sub v p; Forall v' (subst (under sub v v') p)
  | Exists v p => let v' := variant sub v p; Exists v' (subst (under sub v v') p)
where
  variant (sub : Subst) (v : Name) (p : Formula) : Name :=
    let f : Name × Name.Set → Name.Set := fun (w, s) =>
      if w == v then s else
      match Substitute.peek sub w with
      | none => s.add w
      | some tm => tm.addFreeVars s
    Term.variantPrime (p.freeVars.foldl f .empty) v
  under (sub : Subst) (v v' : Name) : Subst :=
    if v == v' then Substitute.remove sub (.singleton v) else Substitute.insert sub (v, .Var v')

/-! The equality relation -/

def mkEq (ab : Term × Term) : Formula := Atom (.mkEq ab)
def destEq (fm : Formula) : Option (Term × Term) := do (← fm.destAtom).destEq
def isEq (fm : Formula) : Bool := fm.destEq.isSome
def mkNeq (ab : Term × Term) : Formula := Not (mkEq ab)
def destNeq : Formula → Option (Term × Term)
  | Not fm => fm.destEq
  | _ => none
def isNeq (fm : Formula) : Bool := fm.destNeq.isSome
def mkRefl (tm : Term) : Formula := Atom (.mkRefl tm)
def destRefl (fm : Formula) : Option Term := do (← fm.destAtom).destRefl
def isRefl (fm : Formula) : Bool := fm.destRefl.isSome
def sym (fm : Formula) : Option Formula := do return Atom (← (← fm.destAtom).sym)
def lhs (fm : Formula) : Option Term := fm.destEq.map (·.1)
def rhs (fm : Formula) : Option Term := fm.destEq.map (·.2)

def demote : Formula → Term
  | True => .Fn "T" []
  | False => .Fn "F" []
  | Atom (p, tms) => .Fn p tms
  | Not p => .Fn "~" [demote p]
  | And p q => .Fn "/\\" [demote p, demote q]
  | Or p q => .Fn "\\/" [demote p, demote q]
  | Imp p q => .Fn "==>" [demote p, demote q]
  | Iff p q => .Fn "<=>" [demote p, demote q]
  | Forall v b => .Fn "!" [.Var v, demote b]
  | Exists v b => .Fn "?" [.Var v, demote b]
instance : ToString Formula := ⟨fun fm => fm.demote.toString⟩

/-! Splitting goals -/

def add_asms (asms : List Formula) (goal : Formula) : Formula :=
  if asms.isEmpty then goal else Imp (listMkConj asms.reverse) goal
def add_var_asms (asms : List Formula) (v : Name) (goal : Formula) : Formula :=
  add_asms asms (Forall v goal)
def split (asms : List Formula) : Bool → Formula → List Formula
  | true, True => []
  | true, Not f => split asms false f
  | true, And f1 f2 => split asms true f1 ++ split (f1 :: asms) true f2
  | true, Or f1 f2 => split (Not f1 :: asms) true f2
  | true, Imp f1 f2 => split (f1 :: asms) true f2
  | true, Iff f1 f2 => split (f1 :: asms) true f2 ++ split (f2 :: asms) true f1
  | true, Forall v f => (split [] true f).map (add_var_asms asms v)
  | false, False => []
  | false, Not f => split asms true f
  | false, And f1 f2 => split (f1 :: asms) false f2
  | false, Or f1 f2 => split asms false f1 ++ split (Not f1 :: asms) false f2
  | false, Imp f1 f2 => split asms true f1 ++ split (f1 :: asms) false f2
  | false, Iff f1 f2 => split (f1 :: asms) false f2 ++ split (Not f2 :: asms) true f1
  | false, Exists v f => (split [] false f).map (add_var_asms asms v)
  | pol, fm => [add_asms asms (if pol then fm else Not fm)]
def splitGoal (fm : Formula) : List Formula := split [] true fm

end Formula

/-! ### First order logic literals -/

abbrev Literal := Bool × Atom

namespace Literal

def polarity (lit : Literal) : Bool := lit.1
def atom (lit : Literal) : Atom := lit.2
def name (lit : Literal) : Name := lit.2.name
def arguments (lit : Literal) : List Term := lit.2.arguments
def arity (lit : Literal) : Nat := lit.2.arity
def positive (lit : Literal) : Bool := lit.1
def negative (lit : Literal) : Bool := !lit.1
def negate (lit : Literal) : Literal := (!lit.1, lit.2)
def relation (lit : Literal) : NameArity := lit.2.relation
def functions (lit : Literal) : NameArity.Set := lit.2.functions
def functionNames (lit : Literal) : Name.Set := lit.2.functionNames

def mkBinop (rel : Name) : Bool × Term × Term → Literal
  | (pol, a, b) => (pol, Atom.mkBinop rel (a, b))
def destBinop (rel : Name) (lit : Literal) : Option (Bool × Term × Term) :=
  (Atom.destBinop rel lit.2).map (lit.1, ·)
def isBinop (rel : Name) (lit : Literal) : Bool := (destBinop rel lit).isSome

def toFormula : Literal → Formula
  | (true, atm) => .Atom atm
  | (false, atm) => .Not (.Atom atm)
def fromFormula : Formula → Option Literal
  | .Atom atm => some (true, atm)
  | .Not (.Atom atm) => some (false, atm)
  | _ => none

def symbols (lit : Literal) : Nat := lit.2.symbols

/-- A total comparison function for literals. -/
protected def compare (a b : Literal) : Ordering :=
  match Useful.boolCompare a.1 b.1 with
  | .eq => a.2.compare b.2
  | c => c
instance (priority := high) : Ord Literal := ⟨Literal.compare⟩
def equal (a b : Literal) : Bool := a.1 == b.1 && a.2 == b.2

def subterm (lit : Literal) (path : Term.Path) : Option Term := lit.2.subterm path
def subterms (lit : Literal) : List (Term.Path × Term) := lit.2.subterms
def replace (lit : Literal) (path_tm : Term.Path × Term) : Option Literal :=
  (lit.2.replace path_tm).map (lit.1, ·)

def freeIn (v : Name) (lit : Literal) : Bool := lit.2.freeIn v
def freeVars (lit : Literal) : Name.Set := lit.2.freeVars
def subst (sub : Subst) (lit : Literal) : Literal := (lit.1, lit.2.subst sub)
def matchLiterals (sub : Subst) (a b : Literal) : Option Subst :=
  if a.1 == b.1 then a.2.matchAtoms sub b.2 else none
def unify (sub : Subst) (a b : Literal) : Option Subst :=
  if a.1 == b.1 then a.2.unify sub b.2 else none

/-! The equality relation -/

def mkEq (lr : Term × Term) : Literal := (true, .mkEq lr)
def destEq : Literal → Option (Term × Term)
  | (true, atm) => atm.destEq
  | (false, _) => none
def isEq (lit : Literal) : Bool := (destEq lit).isSome
def mkNeq (lr : Term × Term) : Literal := (false, .mkEq lr)
def destNeq : Literal → Option (Term × Term)
  | (false, atm) => atm.destEq
  | (true, _) => none
def isNeq (lit : Literal) : Bool := (destNeq lit).isSome
def mkRefl (tm : Term) : Literal := (true, .mkRefl tm)
def destRefl : Literal → Option Term
  | (true, atm) => atm.destRefl
  | (false, _) => none
def isRefl (lit : Literal) : Bool := (destRefl lit).isSome
def mkIrrefl (tm : Term) : Literal := (false, .mkRefl tm)
def destIrrefl : Literal → Option Term
  | (true, _) => none
  | (false, atm) => atm.destRefl
def isIrrefl (lit : Literal) : Bool := (destIrrefl lit).isSome
def sym (lit : Literal) : Option Literal := lit.2.sym.map (lit.1, ·)
def lhs (lit : Literal) : Option Term := lit.2.lhs
def rhs (lit : Literal) : Option Term := lit.2.rhs

def typedSymbols (lit : Literal) : Nat := lit.2.typedSymbols
def nonVarTypedSubterms (lit : Literal) : List (Term.Path × Term) := lit.2.nonVarTypedSubterms

protected def toString (lit : Literal) : String := toString lit.toFormula

abbrev Map (β : Type) := Mmap Literal β
/-- Clauses -/
abbrev Set := Mset Literal

namespace Set

def negateMember (lit : Literal) (set : Set) : Bool := set.member lit.negate
def negate (set : Set) : Set := set.foldl (fun (lit, set) => set.add lit.negate) .empty
def relations (set : Set) : NameArity.Set :=
  set.foldl (fun (lit, set) => set.add lit.relation) .empty
def functions (set : Set) : NameArity.Set :=
  set.foldl (fun (lit, set) => set.union lit.functions) .empty
def freeIn (v : Name) (set : Set) : Bool := set.exists (Literal.freeIn v)
def addFreeVars (vs : Name.Set) (set : Set) : Name.Set :=
  set.foldl (fun (lit, vs) => lit.2.addFreeVars vs) vs
def freeVars (set : Set) : Name.Set := addFreeVars .empty set
def freeVarsList (l : List Set) : Name.Set := l.foldl addFreeVars .empty
def symbols (set : Set) : Nat := set.foldl (fun (lit, z) => lit.symbols + z) 0
def typedSymbols (set : Set) : Nat := set.foldl (fun (lit, z) => lit.typedSymbols + z) 0

/-- `none` if upstream returns a pointer to the same set: that is the case iff no atom has an
argument.  Otherwise the tree is built anew, which can change its shape. -/
def subst? (sub : Subst) (lits : Set) : Option Set :=
  if lits.all fun lit => lit.2.2.isEmpty then none else
  some (lits.foldl (fun (lit, lits') => lits'.add (lit.subst sub)) .empty)
def subst (sub : Subst) (lits : Set) : Set := (subst? sub lits).getD lits

def conjoin (set : Set) : Formula := .listMkConj (set.toList.map toFormula)
def disjoin (set : Set) : Formula := .listMkDisj (set.toList.map toFormula)
protected def toString (cl : Set) : String :=
  "{" ++ ", ".intercalate (cl.toList.map Literal.toString) ++ "}"

end Set

instance : Ord Set := ⟨Mset.compare⟩
abbrev Set_map (β : Type) := Std.TreeMap Set β Mset.compare
abbrev Set_set := Std.TreeSet Set Mset.compare

end Literal

end HOL.Metis_prover
