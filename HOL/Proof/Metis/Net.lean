import HOL.Proof.Metis.Rule
/-
Metis: matching and unification for sets of terms, atoms and literals, and subsumption checking
for clauses.  See HOL/Proof/Metis/Basic.lean for the origin and the authors.
-/
namespace HOL.Metis_prover

variable {σ α β : Type}

/-! ### Matching and unification for sets of first order logic terms -/

/-- Quotient terms: all variables are the same. -/
inductive Qterm where
  | Var
  | Fn (f : NameArity) (args : List Qterm)
  deriving Inhabited, BEq

inductive Term_net.Net (α : Type) where
  | Result (l : List α)
  | Single (qtm : Qterm) (n : Net α)
  | Multiple (vs : Option (Net α)) (fs : List (NameArity × Net α))
  deriving Inhabited

/-- A type of term sets that can be efficiently matched and unified.  Upstream has a parameter
`fifo` in addition. -/
structure Term_net (α : Type) where
  fifo : Bool := false
  /-- the number of the next element -/
  next : Nat := 0
  /-- the size and the net -/
  net : Option (Nat × Term_net.Net (Nat × α)) := none

namespace Term_net
open Net

def anonymousName : Name := "_"
def anonymousVar : Term := .Var anonymousName

mutual
def compareQterm : Qterm → Qterm → Ordering
  | .Var, .Var => .eq
  | .Var, .Fn .. => .lt
  | .Fn .., .Var => .gt
  | .Fn f1 a1, .Fn f2 a2 => match NameArity.compare f1 f2 with
    | .eq => compareQterms a1 a2
    | c => c
def compareQterms : List Qterm → List Qterm → Ordering
  | q1 :: l1, q2 :: l2 => match compareQterm q1 q2 with
    | .eq => compareQterms l1 l2
    | c => c
  | _, _ => .eq
end
def equalQterm (q1 q2 : Qterm) : Bool := q1 == q2

mutual
def termToQterm : Term → Qterm
  | .Var _ => .Var
  | .Fn f l => .Fn (f, l.length) (termsToQterms l)
def termsToQterms : List Term → List Qterm
  | [] => []
  | t :: l => termToQterm t :: termsToQterms l
end

mutual
def matchQtermQterm : Qterm → Qterm → Bool
  | .Var, _ => true
  | .Fn .., .Var => false
  | .Fn f a, .Fn g b => NameArity.equal f g && matchQtermsQterms a b
def matchQtermsQterms : List Qterm → List Qterm → Bool
  | q :: l, q' :: l' => matchQtermQterm q q' && matchQtermsQterms l l'
  | _, _ => true
end

mutual
def matchQtermTerm : Qterm → Term → Bool
  | .Var, _ => true
  | .Fn .., .Var _ => false
  | .Fn (f, n) a, .Fn g b => n == b.length && f == g && matchQtermsTerms a b
def matchQtermsTerms : List Qterm → List Term → Bool
  | q :: l, t :: l' => matchQtermTerm q t && matchQtermsTerms l l'
  | _, _ => true
end

abbrev Qsubst := Name.Map Qterm

mutual
def matchTermQterm (qsub : Qsubst) : Term → Qterm → Option Qsubst
  | .Var v, qtm => match Mmap.peek qsub v with
    | none => some (Mmap.insert qsub (v, qtm))
    | some qtm' => if equalQterm qtm qtm' then some qsub else none
  | .Fn .., .Var => none
  | .Fn f a, .Fn (g, n) b => if a.length == n && f == g then matchTermsQterms qsub a b else none
def matchTermsQterms (qsub : Qsubst) : List Term → List Qterm → Option Qsubst
  | t :: l, q :: l' => match matchTermQterm qsub t q with
    | some qsub => matchTermsQterms qsub l l'
    | none => none
  | _, _ => some qsub
end

mutual
def unifyQtermQterm : Qterm → Qterm → Option Qterm
  | .Var, x => some x
  | x@(.Fn ..), .Var => some x
  | .Fn f a, .Fn g b => if NameArity.equal f g then (unifyQterms a b).map (.Fn f) else none
def unifyQterms : List Qterm → List Qterm → Option (List Qterm)
  | q :: l, q' :: l' => do return (← unifyQtermQterm q q') :: (← unifyQterms l l')
  | _, _ => some []
end

mutual
def unifyQtermTerm (qsub : Qsubst) : Qterm → Term → Option Qsubst
  | .Var, _ => some qsub
  | qtm@(.Fn ..), .Var v => match Mmap.peek qsub v with
    | none => some (Mmap.insert qsub (v, qtm))
    | some qtm' => (unifyQtermQterm qtm qtm').map fun qtm => Mmap.insert qsub (v, qtm)
  | .Fn (f, n) a, .Fn g b => if n == b.length && f == g then unifyQtermsTerms qsub a b else none
def unifyQtermsTerms (qsub : Qsubst) : List Qterm → List Term → Option Qsubst
  | q :: l, t :: l' => match unifyQtermTerm qsub q t with
    | some qsub => unifyQtermsTerms qsub l l'
    | none => none
  | _, _ => some qsub
end

partial def qtermToTerm : Qterm → Term
  | .Var => anonymousVar
  | .Fn (f, _) l => .Fn f (l.map qtermToTerm)

/-! Basic operations -/

def newNet (fifo : Bool := false) : Term_net α := { fifo }
def size (net : Term_net α) : Nat :=
  match net.net with
  | none => 0
  | some (i, _) => i
def null (net : Term_net α) : Bool := net.size = 0

partial def computeSize : Net α → Nat
  | Result l => l.length
  | Single _ n => computeSize n
  | Multiple vs fs => fs.foldl (fun acc (_, n) => acc + computeSize n)
      (match vs with | some n => computeSize n | none => 0)

def singles (qtms : List Qterm) (a : Net α) : Net α := qtms.foldr Single a

mutual
partial def add (a : Net α) (qtms : List Qterm) (net : Net α) : Net α :=
  match a, qtms, net with
  | Result l, [], Result l' => Result (l ++ l')
  | a, qtm :: qtms, Single qtm' n =>
    if equalQterm qtm qtm' then Single qtm (add a qtms n)
    else add a (qtm :: qtms) (add n [qtm'] (Multiple none []))
  | a, .Var :: qtms, Multiple vs fs => Multiple (some (oadd a qtms vs)) fs
  | a, .Fn f l :: qtms, Multiple vs fs =>
    Multiple vs (Mmap.insert fs (f, oadd a (l ++ qtms) (Mmap.peek fs f)))
  | _, _, _ => net -- `Bug`
partial def oadd (a : Net α) (qtms : List Qterm) : Option (Net α) → Net α
  | none => singles qtms a
  | some n => add a qtms n
end

def insert (net : Term_net α) (tm : Term) (a : α) : Term_net α :=
  let (i, n) := match net.net with
    | none => (0, none)
    | some (i, n) => (i, some n)
  { net with
    next := net.next + 1
    net := some (i + 1, oadd (Result [(net.next, a)]) [termToQterm tm] n) }
def fromList (fifo : Bool) (l : List (Term × α)) : Term_net α :=
  l.foldl (fun n (tm, a) => n.insert tm a) (newNet fifo)

partial def filt (pred : α → Bool) : Net (Nat × α) → Option (Net (Nat × α))
  | Result l => match l.filter fun (_, a) => pred a with
    | [] => none
    | l => some (Result l)
  | Single qtm n => (filt pred n).map (Single qtm)
  | Multiple vs fs =>
    let vs := vs.bind (filt pred)
    let fs := Mmap.mapPartial (fun (_, n) => filt pred n) fs
    if vs.isNone && fs.isEmpty then none else some (Multiple vs fs)
def filter (pred : α → Bool) (net : Term_net α) : Term_net α :=
  match net.net with
  | none => net
  | some (_, n) => { net with net := (filt pred n).map fun n => (computeSize n, n) }

/-! Specialized fold operations to support matching and unification -/

/-- The numbers of missing arguments, the functions and the terms read, newest first. -/
abbrev Stack := List Nat × List NameArity × List Qterm

mutual
partial def norm : Stack → Stack
  | (0 :: ks, f :: fs, qtms) =>
    let (a, qtms) := Mlist.revDivide qtms f.2
    stackAddQterm (.Fn f a) (ks, fs, qtms)
  | stack => stack
partial def stackAddQterm (qtm : Qterm) : Stack → Stack
  | (k :: ks, fs, qtms) => norm ((k - 1) :: ks, fs, qtm :: qtms)
  | (ks, fs, qtms) => norm (ks, fs, qtm :: qtms)
end
def stackAddFn (f : NameArity) : Stack → Stack
  | (ks, fs, qtms) => norm (f.2 :: ks, f :: fs, qtms)
def stackEmpty : Stack := ([], [], [])
def stackValue : Stack → Qterm
  | ([], [], [qtm]) => qtm
  | _ => .Var -- `Bug`

partial def foldTerms (inc : Qterm × Net α × β → β) (acc : β) (net : Net α) : β :=
  fold acc [(1, stackEmpty, net)]
where
  fold (acc : β) : List (Nat × Stack × Net α) → β
    | [] => acc
    | (0, stack, net) :: rest => fold (inc (stackValue stack, net, acc)) rest
    | (n + 1, stack, Single qtm net) :: rest => fold acc ((n, stackAddQterm qtm stack, net) :: rest)
    | (n + 1, stack, Multiple v fns) :: rest =>
      let rest := match v with
        | none => rest
        | some net => (n, stackAddQterm .Var stack, net) :: rest
      fold acc (fns.foldl (fun x (f, net) => (f.2 + n, stackAddFn f stack, net) :: x) rest)
    | _ => acc -- `Bug`

partial def foldEqualTerms (pat : Qterm) (inc : Qterm × Net α × β → β) (acc : β) (net : Net α) : β :=
  fold [pat] net
where
  fold : List Qterm → Net α → β
    | [], net => inc (pat, net, acc)
    | pat :: pats, Single qtm net => if equalQterm pat qtm then fold pats net else acc
    | .Var :: pats, Multiple v _ => match v with
      | none => acc
      | some net => fold pats net
    | .Fn f a :: pats, Multiple _ fns => match Mmap.peek fns f with
      | none => acc
      | some net => fold (a ++ pats) net
    | _, _ => acc -- `Bug`

partial def foldUnifiableTerms (pat : Qterm) (inc : Qterm × Net α × β → β) (acc : β)
    (net : Net α) : β := fold acc [([pat], stackEmpty, net)]
where
  fold (acc : β) : List (List Qterm × Stack × Net α) → β
    | [] => acc
    | ([], stack, net) :: rest => fold (inc (stackValue stack, net, acc)) rest
    | (.Var :: pats, stack, net) :: rest =>
      fold acc (foldTerms (fun (qtm, n, l) => (pats, stackAddQterm qtm stack, n) :: l) rest net)
    | (pat :: pats, stack, Single qtm net) :: rest => match unifyQtermQterm pat qtm with
      | none => fold acc rest
      | some qtm => fold acc ((pats, stackAddQterm qtm stack, net) :: rest)
    | (pat@(.Fn f a) :: pats, stack, Multiple v fns) :: rest =>
      let rest := match v with
        | none => rest
        | some net => (pats, stackAddQterm pat stack, net) :: rest
      let rest := match Mmap.peek fns f with
        | none => rest
        | some net => (a ++ pats, stackAddFn f stack, net) :: rest
      fold acc rest
    | _ => acc -- `Bug`

/-! Matching and unification queries.  These functions return OVER-APPROXIMATIONS!  Filter
afterwards to get the precise set of satisfying values. -/

def finally' (fifo : Bool) (l : List (Nat × α)) : List α :=
  (if fifo then l.mergeSort fun a b => a.1 ≤ b.1 else l).map (·.2)

/-- The elements that match a term -/
partial def matchNet (net : Term_net α) (tm : Term) : List α :=
  match net.net with
  | none => []
  | some (_, n) => finally' net.fifo (mat [] [(n, [tm])])
where
  mat (acc : List (Nat × α)) : List (Net (Nat × α) × List Term) → List (Nat × α)
    | [] => acc
    | (Result l, []) :: rest => mat (l ++ acc) rest
    | (Single qtm n, tm :: tms) :: rest =>
      mat acc (if matchQtermTerm qtm tm then (n, tms) :: rest else rest)
    | (Multiple vs fs, tm :: tms) :: rest =>
      let rest := match vs with
        | none => rest
        | some n => (n, tms) :: rest
      let rest := match tm with
        | .Var _ => rest
        | .Fn f l => match Mmap.peek fs (f, l.length) with
          | none => rest
          | some n => (n, l ++ tms) :: rest
      mat acc rest
    | _ => acc -- `Bug`

/-- The elements that a term matches -/
partial def matched (net : Term_net α) (tm : Term) : List α :=
  match net.net with
  | none => []
  | some (_, n) => finally' net.fifo (mat [] [([], n, [tm])])
where
  mat (acc : List (Nat × α)) : List (Qsubst × Net (Nat × α) × List Term) → List (Nat × α)
    | [] => acc
    | (_, Result l, []) :: rest => mat (l ++ acc) rest
    | (qsub, Single qtm net, tm :: tms) :: rest => match matchTermQterm qsub tm qtm with
      | none => mat acc rest
      | some qsub => mat acc ((qsub, net, tms) :: rest)
    | (qsub, net@(Multiple ..), .Var v :: tms) :: rest => match Mmap.peek qsub v with
      | none => mat acc (foldTerms (fun (qtm, net, rest) =>
          (Mmap.insert qsub (v, qtm), net, tms) :: rest) rest net)
      | some qtm => mat acc (foldEqualTerms qtm (fun (_, net, rest) => (qsub, net, tms) :: rest)
          rest net)
    | (qsub, Multiple _ fns, .Fn f a :: tms) :: rest =>
      mat acc <| match Mmap.peek fns (f, a.length) with
        | none => rest
        | some net => (qsub, net, a ++ tms) :: rest
    | _ => acc -- `Bug`

/-- The elements that unify with a term -/
partial def unify (net : Term_net α) (tm : Term) : List α :=
  match net.net with
  | none => []
  | some (_, n) => finally' net.fifo (mat [] [([], n, [tm])])
where
  mat (acc : List (Nat × α)) : List (Qsubst × Net (Nat × α) × List Term) → List (Nat × α)
    | [] => acc
    | (_, Result l, []) :: rest => mat (l ++ acc) rest
    | (qsub, Single qtm net, tm :: tms) :: rest => match unifyQtermTerm qsub qtm tm with
      | none => mat acc rest
      | some qsub => mat acc ((qsub, net, tms) :: rest)
    | (qsub, net@(Multiple ..), .Var v :: tms) :: rest =>
      let inc : Qterm × Net (Nat × α) × _ → _ := fun (qtm, net, rest) =>
        (Mmap.insert qsub (v, qtm), net, tms) :: rest
      match Mmap.peek qsub v with
      | none => mat acc (foldTerms inc rest net)
      | some qtm => mat acc (foldUnifiableTerms qtm inc rest net)
    | (qsub, Multiple v fns, .Fn f a :: tms) :: rest =>
      let rest := match v with
        | none => rest
        | some net => (qsub, net, tms) :: rest
      mat acc <| match Mmap.peek fns (f, a.length) with
        | none => rest
        | some net => (qsub, net, a ++ tms) :: rest
    | _ => acc -- `Bug`

end Term_net

/-! ### Matching and unification for sets of first order logic atoms -/

abbrev Atom_net := Term_net

namespace Atom_net

def atomToTerm (atm : Atom) : Term := .Fn atm.1 atm.2
def termToAtom : Term → Option Atom
  | .Var _ => none -- `Bug`
  | .Fn f a => some (f, a)
def insert (net : Atom_net α) (atm : Atom) (a : α) : Atom_net α :=
  Term_net.insert net (atomToTerm atm) a
def fromList (fifo : Bool) (l : List (Atom × α)) : Atom_net α :=
  l.foldl (fun n (atm, a) => insert n atm a) (Term_net.newNet fifo)
def matchNet (net : Atom_net α) (atm : Atom) : List α := Term_net.matchNet net (atomToTerm atm)
def matched (net : Atom_net α) (atm : Atom) : List α := Term_net.matched net (atomToTerm atm)
def unify (net : Atom_net α) (atm : Atom) : List α := Term_net.unify net (atomToTerm atm)

end Atom_net

/-! ### Matching and unification for sets of first order logic literals -/

structure Literal_net (α : Type) where
  positive : Atom_net α := {}
  negative : Atom_net α := {}

namespace Literal_net

def newNet (fifo : Bool := false) : Literal_net α := ⟨.newNet fifo, .newNet fifo⟩
def pos (net : Literal_net α) : Nat := Term_net.size net.positive
def neg (net : Literal_net α) : Nat := Term_net.size net.negative
def size (net : Literal_net α) : Nat := net.pos + net.neg
def insert (net : Literal_net α) (lit : Literal) (a : α) : Literal_net α :=
  match net, lit with
  | ⟨p, n⟩, (true, atm) => ⟨Atom_net.insert p atm a, n⟩
  | ⟨p, n⟩, (false, atm) => ⟨p, Atom_net.insert n atm a⟩
def fromList (fifo : Bool) (l : List (Literal × α)) : Literal_net α :=
  l.foldl (fun n (lit, a) => insert n lit a) (newNet fifo)
def filter (pred : α → Bool) (net : Literal_net α) : Literal_net α :=
  ⟨Term_net.filter pred net.positive, Term_net.filter pred net.negative⟩
def matchNet (net : Literal_net α) (lit : Literal) : List α :=
  Atom_net.matchNet (if lit.1 then net.positive else net.negative) lit.2
def matched (net : Literal_net α) (lit : Literal) : List α :=
  Atom_net.matched (if lit.1 then net.positive else net.negative) lit.2
def unify (net : Literal_net α) (lit : Literal) : List α :=
  Atom_net.unify (if lit.1 then net.positive else net.negative) lit.2

end Literal_net

/-! ### Subsumption checking for first order logic clauses -/

abbrev Clause_id := Nat

/-- A type of clause sets that supports efficient subsumption checking -/
structure Subsume (α : Type) where
  empty : List (Literal.Set × Subst × α) := []
  unitn : Literal_net (Literal × Literal.Set × α) := {}
  -- the clauses with several literals
  nextId : Nat := 0
  clauses : Std.TreeMap Nat (List Literal × Literal.Set × α) := {}
  /-- ids and lengths of clauses -/
  fstLits : Literal_net (Nat × Nat) := {}
  sndLits : Literal_net (Nat × Nat) := {}

namespace Subsume

/-- The first element with a property, and the others -/
def findRest (pred : α → Bool) (l : List α) : Option (α × List α) := f [] l
where
  f (ys : List α) : List α → Option (α × List α)
    | [] => none
    | x :: xs => if pred x then some (x, ys.reverseAux xs) else f (x :: ys) xs

def clauseSym (lits : List Literal) : List Literal :=
  lits.foldl (fun acc lit => match lit.sym with
    | none => acc
    | some lit => lit :: acc) lits
def sortClause (cl : Literal.Set) : List Literal :=
  Mlist.sortMap Literal.typedSymbols (Useful.revCompare compare) cl.toList
def incompatible (lit : Literal) : Literal → Bool :=
  let lits := clauseSym [lit]
  fun lit' => !lits.any fun lit => (lit'.unify Substitute.empty lit).isSome

/-- Sets of ids and lengths, sorted by the lengths -/
abbrev IdSet := Std.TreeSet (Nat × Nat) fun a b => (compare a.2 b.2).then (compare a.1 b.1)

def newSubsume : Subsume α := {}
def size (s : Subsume α) : Nat := s.empty.length + s.unitn.size + s.clauses.size

def insert (s : Subsume α) (cl' : Literal.Set) (a : α) : Subsume α :=
  match sortClause cl' with
  | [] => { s with empty := (cl', Substitute.empty, a) :: s.empty }
  | [lit] => { s with unitn := s.unitn.insert lit (lit, cl', a) }
  | fstLit :: sndLit :: otherLits =>
    let id_length := (s.nextId, cl'.size)
    let (sndLit, otherLits) :=
      (findRest (incompatible fstLit) (sndLit :: otherLits)).getD (sndLit, otherLits)
    { s with
      nextId := s.nextId + 1
      clauses := s.clauses.insert s.nextId (otherLits ++ [fstLit, sndLit], cl', a)
      fstLits := s.fstLits.insert fstLit id_length
      sndLits := s.sndLits.insert sndLit id_length }

def filter (pred : α → Bool) (s : Subsume α) : Subsume α :=
  let s := { s with
    empty := s.empty.filter fun (_, _, x) => pred x
    unitn := s.unitn.filter fun (_, _, x) => pred x }
  let clauses' := s.clauses.filter fun _ (_, _, x) => pred x
  if s.clauses.size = clauses'.size then s else
  let predId : Nat × Nat → Bool := fun (id, _) => clauses'.contains id
  { s with
    clauses := clauses'
    fstLits := s.fstLits.filter predId
    sndLits := s.sndLits.filter predId }

/-! Subsumption checking -/

/-- A clause that subsumes another one, with the substitution -/
abbrev Result (α : Type) := Literal.Set × Subst × α

def matchLit (lit' lit : Literal) (acc : List Subst) : List Subst :=
  match lit'.matchLiterals Substitute.empty lit with
  | some sub => sub :: acc
  | none => acc

partial def genClauseSubsumes (pred : Result α → Bool) (cl' : Literal.Set) (lits' cl : List Literal)
    (a : α) : Option (Result α) := do search [← mkSubsl [] Substitute.empty lits']
where
  mkSubsl (acc : List (List Subst)) (sub : Subst) :
      List Literal → Option (Subst × List (List Subst))
    | [] => some (sub, Mlist.sortMap List.length compare acc)
    | lit' :: lits' => match cl.foldl (fun acc lit => matchLit lit' lit acc) [] with
      | [] => none
      | [sub'] => do mkSubsl acc (← Substitute.union sub sub') lits'
      | subs => mkSubsl (subs :: acc) sub lits'
  search : List (Subst × List (List Subst)) → Option (Result α)
    | [] => none
    | (sub, []) :: others =>
      let x := (cl', sub, a)
      if pred x then some x else search others
    | (_, [] :: _) :: others => search others
    | (sub, (sub' :: subs) :: subsl) :: others =>
      let others := (sub, subs :: subsl) :: others
      match Substitute.union sub sub' with
      | none => search others
      | some sub => search ((sub, subsl) :: others)

def unitSubsumes (pred : Result α → Bool) (unitn : Literal_net (Literal × Literal.Set × α)) :
    List Literal → Option (Result α) :=
  Mlist.first fun lit =>
    Mlist.first (fun (lit', cl', a) => do
      let sub ← lit'.matchLiterals Substitute.empty lit
      let x := (cl', sub, a)
      if pred x then some x else none) (unitn.matchNet lit)

/-- The candidates found in a net, and the number of random numbers that upstream uses for the
set of them -/
private def candidates (lits : Literal_net (Nat × Nat)) (max : Option Nat) (cl : List Literal) :
    IdSet × Nat :=
  cl.foldl (init := ({}, 0)) fun acc lit =>
    (lits.matchNet lit).foldl (init := acc) fun (set, n) id_len =>
      if max.any (· < id_len.2) then (set, n) else
      let (present, set) := set.containsThenInsert id_len
      (set, if present then n else n + 1)

def nonunitSubsumes (pred : Result α → Bool) (s : Subsume α) (max : Option Nat)
    (cl : List Literal) : M σ (Option (Result α)) := do
  let (fstCands, n) := candidates s.fstLits max cl
  let (sndCands, m) := candidates s.sndLits max cl
  randomPriorities (n + m)
  for id_len in fstCands do
    if sndCands.contains id_len then
      let some (lits', cl', a) := s.clauses[id_len.1]? | failwith "Mmap.get: element not found"
      if let some r := genClauseSubsumes pred cl' lits' cl a then return some r
  return none

def genSubsumes (pred : Result α → Bool) (s : Subsume α) (max : Option Nat) (cl : Literal.Set) :
    M σ (Option (Result α)) := do
  if let some x := s.empty.find? pred then return some x
  if max == some 0 then return none
  let cl := clauseSym cl.toList
  if let some x := unitSubsumes pred s.unitn cl then return some x
  if max == some 1 then return none
  nonunitSubsumes pred s max cl

def subsumes (pred : Result α → Bool) (s : Subsume α) (cl : Literal.Set) :
    M σ (Option (Result α)) := genSubsumes pred s none cl
def strictlySubsumes (pred : Result α → Bool) (s : Subsume α) (cl : Literal.Set) :
    M σ (Option (Result α)) := genSubsumes pred s (some cl.size) cl
def isSubsumed (s : Subsume α) (cl : Literal.Set) : M σ Bool :=
  return (← subsumes (fun _ => true) s cl).isSome
def isStrictlySubsumed (s : Subsume α) (cl : Literal.Set) : M σ Bool :=
  return (← strictlySubsumes (fun _ => true) s cl).isSome

/-! Single clause versions -/

def clauseSubsumes (cl' cl : Literal.Set) : Option Subst :=
  (genClauseSubsumes (fun _ => true) cl' (sortClause cl') (clauseSym cl.toList) ()).map (·.2.1)
def clauseStrictlySubsumes (cl' cl : Literal.Set) : Option Subst :=
  if cl'.size > cl.size then none else clauseSubsumes cl' cl

end Subsume

end HOL.Metis_prover
