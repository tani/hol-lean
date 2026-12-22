import HOL.Proof.Impconv
import HOL.Proof.Hashtbl
/-
A SAT solver as a derived rule: `sat.ml` of HOL Light (John Harrison and others; see its
LICENSE).

    SAT_RULE : term -> thm
    SAT_TAC, ASM_SAT_TAC : tactic

`SAT_RULE` proves a formula that is a propositional tautology when its subformulas not built by
the propositional connectives (and conditionals between formulas) are taken as atoms,
like `TAUT` but by the method of modern SAT solvers, which copes with much larger problems.
The formula is negated and put into clauses, a search is made for an assignment of truth
values to the atoms that satisfies them, and when it has shown that there is none, the
steps of resolution that show it are replayed as a HOL proof.

The solver itself (`sat_create`, `sat_newvar`, `sat_addclause`, `sat_solve` and `sat_prove`
below) works on clauses of numbered literals, each clause with a theorem or a derivation
from other clauses, and calls a given function on each full assignment that it finds.
That is how the SMT rule of `Smt.lean` is built on it: there the function consults solvers
for theories and adds clauses that rule the assignment out.

The representation of clauses as theorems is that of the Minisat interface (Hasan Amjad).

The solver makes the same steps in the same order as upstream's.  It runs in `SatM`, the
monad of Lean with exceptions and local references that can be run in pure code.  The
literals of all clauses are in one array.
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq

/-! ### Clauses as theorems

A clause is represented by a theorem `A |- F` with one hypothesis for each literal, saying
that the literal is false: for a literal `p` the hypothesis is `p <=> F`, and for a literal
`~p` it is `p` (the same "dual" form as the Minisat interface uses).  Resolution of two
clauses on `v` is then just three primitive inferences. -/

hol_thm SAT_RESOLVE.pth := UNDISCH (TAUT hol!`F ==> p`)

/-- The part of `SAT_RESOLVE` that depends only on `v`: `F |- v <=> F` and `F |- v` -/
def SAT_RESOLVE_pths (v : Term) : HolM (Thm × Thm) := do
  let p ← hol!`p:bool`
  let f := .const "F" .bool
  return (← INST [(← mk_iff (v, f), p)] SAT_RESOLVE.pth, ← INST [(v, p)] SAT_RESOLVE.pth)

def SAT_RESOLVE_with (pths : Thm × Thm) (th_pos th_neg : Thm) : HolM Thm :=
  EQ_MP (DEDUCT_ANTISYM_RULE pths.1 th_pos) (DEDUCT_ANTISYM_RULE pths.2 th_neg)

/-- `th_pos` is the clause containing `v` and `th_neg` the one containing `~v`. -/
def SAT_RESOLVE (v : Term) (th_pos th_neg : HolM Thm) : HolM Thm := do
  SAT_RESOLVE_with (← SAT_RESOLVE_pths v) (← th_pos) (← th_neg)

hol_thm SAT_LITFIX.pth_neg := UNDISCH (TAUT hol!`(p <=> F) ==> ~p`)
hol_thm SAT_LITFIX.pth_pos := UNDISCH (TAUT hol!`p ==> (~p <=> F)`)

/-- Put literal hypotheses into that form: `~p` becomes `p <=> F`, and `~p <=> F` becomes `p`.
To be used only on theorems all of whose hypotheses are literals of a clause. -/
partial def SAT_LITFIX (th : HolM Thm) : HolM Thm := do
  let th ← th
  fix th (hyp th)
where
  fix (th : Thm) (hs : List Term) : HolM Thm := do
    match hs with
    | [] => return th
    | .comb (.const "~" _) r :: _ =>
      let th' ← PROVE_HYP (INST [(r, hol!`p:bool`)] SAT_LITFIX.pth_neg) th
      fix th' (hyp th')
    | .comb (.comb (.const "=" _) (.comb (.const "~" _) r)) (.const "F" _) :: _ =>
      let th' ← PROVE_HYP (INST [(r, hol!`p:bool`)] SAT_LITFIX.pth_pos) th
      fix th' (hyp th')
    | _ :: hs' => fix th hs'

namespace Sat

def tTm : Term := .const "T" .bool
def fTm : Term := .const "F" .bool
/-- `mk_neg` for a formula -/
def neg (tm : Term) : Term := .comb (.const "~" (.fn .bool .bool)) tm
def iff (l r : Term) : Term :=
  .comb (.comb (.const "=" (.fn .bool (.fn .bool .bool))) l) r
def imp (l r : Term) : Term :=
  .comb (.comb (.const "==>" (.fn .bool (.fn .bool .bool))) l) r

end Sat

/-! View a formula as a clause: `sat_disjuncts` gives its literals, breaking up
disjunctions, implications and negated conjunctions, and `SAT_FALSIFY` proves it false
under the assumption that all those literals are, with the assumptions in the dual form
above: `A |- tm <=> F`. -/

mutual
private def disjPos (tm : Term) (acc : List Term) : List Term :=
  match tm with
  | .comb (.comb (.const "\\/" _) l) r => disjPos l (disjPos r acc)
  | .comb (.comb (.const "==>" _) l) r => disjNeg l (disjPos r acc)
  | .comb (.const "~" _) l => disjNeg l acc
  | _ => tm :: acc
private def disjNeg (tm : Term) (acc : List Term) : List Term :=
  match tm with
  | .comb (.comb (.const "/\\" _) l) r => disjNeg l (disjNeg r acc)
  | .comb (.const "~" _) l => disjPos l acc
  | _ => Sat.neg tm :: acc
end
def sat_disjuncts (tm : Term) : List Term := disjPos tm []

hol_thm SAT_FALSIFY.pth_or := TAUT hol!`F \/ F <=> F`
hol_thm SAT_FALSIFY.pth_imp := TAUT hol!`T ==> F <=> F`
hol_thm SAT_FALSIFY.pth_and := TAUT hol!`T /\ T <=> T`
hol_thm SAT_FALSIFY.pth_nt := TAUT hol!`~T <=> F`
hol_thm SAT_FALSIFY.pth_nf := TAUT hol!`~F <=> T`

namespace SAT_FALSIFY
mutual
def pos (tm : Term) : HolM Thm :=
  match tm with
  | .comb (.comb op@(.const "\\/" _) l) r => TRANS (MK_COMB (AP_TERM op (pos l), pos r)) pth_or
  | .comb (.comb op@(.const "==>" _) l) r => TRANS (MK_COMB (AP_TERM op (neg l), pos r)) pth_imp
  | .comb op@(.const "~" _) l => TRANS (AP_TERM op (neg l)) pth_nt
  | _ => ASSUME (Sat.iff tm Sat.fTm)
def neg (tm : Term) : HolM Thm :=
  match tm with
  | .comb (.comb op@(.const "/\\" _) l) r => TRANS (MK_COMB (AP_TERM op (neg l), neg r)) pth_and
  | .comb op@(.const "~" _) l => TRANS (AP_TERM op (pos l)) pth_nf
  | _ => EQT_INTRO (ASSUME tm)
end
end SAT_FALSIFY

def SAT_FALSIFY (tm : Term) : HolM Thm := SAT_FALSIFY.pos tm

/-! ### Split a theorem into "conjuncts" in a general sense -/

hol_thm SAT_CONJUNCTS.and1 := UNDISCH (TAUT hol!`p /\ q ==> p`)
hol_thm SAT_CONJUNCTS.and2 := UNDISCH (TAUT hol!`p /\ q ==> q`)
hol_thm SAT_CONJUNCTS.or1 := UNDISCH (TAUT hol!`~(p \/ q) ==> ~p`)
hol_thm SAT_CONJUNCTS.or2 := UNDISCH (TAUT hol!`~(p \/ q) ==> ~q`)
hol_thm SAT_CONJUNCTS.imp1 := UNDISCH (TAUT hol!`~(p ==> q) ==> p`)
hol_thm SAT_CONJUNCTS.imp2 := UNDISCH (TAUT hol!`~(p ==> q) ==> ~q`)
hol_thm SAT_CONJUNCTS.nn := UNDISCH (TAUT hol!`~ ~p ==> p`)

namespace SAT_CONJUNCTS

def rule (pth : HolM Thm) (a b : Term) (th : Thm) : HolM Thm :=
  PROVE_HYP th (INST [(a, hol!`p:bool`), (b, hol!`q:bool`)] pth)

partial def split (th : Thm) (acc : List Thm) : HolM (List Thm) := do
  match concl th with
  | .comb (.comb (.const "/\\" _) a) b =>
    split (← rule and1 a b th) (← split (← rule and2 a b th) acc)
  | .comb (.const "~" _) (.comb (.comb (.const "\\/" _) a) b) =>
    split (← rule or1 a b th) (← split (← rule or2 a b th) acc)
  | .comb (.const "~" _) (.comb (.comb (.const "==>" _) a) b) =>
    split (← rule imp1 a b th) (← split (← rule imp2 a b th) acc)
  | .comb (.const "~" _) (.comb (.const "~" _) a) => split (← rule nn a a th) acc
  | _ => return th :: acc

end SAT_CONJUNCTS

def SAT_CONJUNCTS (th : HolM Thm) : HolM (List Thm) := do SAT_CONJUNCTS.split (← th) []

/-! ### The SAT solver

Conflict-driven clause learning with two watched literals, first-UIP learning, a
move-to-front decision queue, phase saving, restarts, and forgetting of the less useful
learned clauses.  Variables are numbered from 0; the literals of variable `v` are `2 * v`
(positive) and `2 * v + 1` (negative).

Each clause has a proof: either a theorem (made only if needed) or a resolution chain: a
starting clause, then a list of (literal,clause) where the clause contains the literal
and is resolved on it with the result so far.  Every variable set at decision level 0
has a one-literal clause as its reason, so that such variables can be resolved away. -/

inductive SatProof where
  /-- a computation of the theorem, run if it is needed -/
  | thm (th : HolM Thm)
  | chain (start : Nat) (steps : List (Nat × Nat))
instance : Inhabited SatProof := ⟨.chain 0 []⟩

abbrev SatM (σ : Type) := EST String σ

structure SatSolver (σ : Type) where
  /-- the state of HOL Light, for computations in `HolM` -/
  hol : ST.Ref σ HolState
  nvars : ST.Ref σ Nat
  /-- variable: its HOL term -/
  vterm : ST.Ref σ (Array Term)
  /-- literal: 1 true, -1 false, 0 -/
  value : ST.Ref σ (Array Int)
  /-- variable: decision level -/
  level : ST.Ref σ (Array Nat)
  /-- variable: implying clause or -1 -/
  reason : ST.Ref σ (Array Int)
  /-- variable: literal last true -/
  phase : ST.Ref σ (Array Nat)
  /-- variable: position on the trail -/
  tpos : ST.Ref σ (Array Nat)
  /-- variable: mark for analysis -/
  seen : ST.Ref σ (Array Bool)
  /-- literals in order of assignment -/
  trail : ST.Ref σ (Array Nat)
  ntrail : ST.Ref σ Nat
  /-- next literal to propagate -/
  qhead : ST.Ref σ Nat
  /-- trail size at each decision -/
  tlim : ST.Ref σ (Array Nat)
  dlevel : ST.Ref σ Nat
  /-- the literals of all clauses -/
  lits : ST.Ref σ (Array Nat)
  /-- clause: where its literals begin and how many there are -/
  cstart : ST.Ref σ (Array Nat)
  clen : ST.Ref σ (Array Nat)
  proofs : ST.Ref σ (Array SatProof)
  nclauses : ST.Ref σ Nat
  /-- literal: clauses watching it -/
  watches : ST.Ref σ (Array (List Nat))
  /-- learned clauses, with a measure of how useful each should be -/
  learnts : ST.Ref σ (List (Nat × Nat))
  nlearnts : ST.Ref σ Nat
  /-- decision queue, newest first -/
  vprev : ST.Ref σ (Array Int)
  vnext : ST.Ref σ (Array Int)
  vstamp : ST.Ref σ (Array Nat)
  vhead : ST.Ref σ Int
  /-- all newer variables are assigned -/
  vsearch : ST.Ref σ Int
  nstamp : ST.Ref σ Nat
  /-- the empty clause, or -1 -/
  empty : ST.Ref σ Int
  nconflicts : ST.Ref σ Nat
  ndecisions : ST.Ref σ Nat
  /-- conflicts until next restart -/
  restart : ST.Ref σ Nat

namespace Sat
variable {σ : Type}

@[inline] def get {α : Type} [Inhabited α] (r : ST.Ref σ (Array α)) (i : Nat) : SatM σ α :=
  return (← r.get)[i]!
@[inline] def set {α : Type} (r : ST.Ref σ (Array α)) (i : Nat) (a : α) : SatM σ Unit :=
  r.modify (·.set! i a)
@[inline] def incr (r : ST.Ref σ Nat) : SatM σ Unit := r.modify (· + 1)

/-- Run a computation in `HolM`. -/
@[inline] def hol {α : Type} (r : ST.Ref σ HolState) (x : HolM α) : SatM σ α := do
  let res : Except String α ← r.modifyGet fun st =>
    match x.run st with
    | .ok a st => (.ok a, st)
    | .error e st => (.error e, st)
  match res with
  | .ok a => return a
  | .error e => throw e

/-- Run a computation with local references in `HolM`; the state is in the given one. -/
@[inline] def run {α : Type} (f : (σ : Type) → ST.Ref σ HolState → SatM σ α) : HolM α := do
  let st ← modifyGet fun st => (st, {})
  let r : Except String (Except String α × HolState) := runEST fun σ => do
    let r ← ST.mkRef st
    let res ← tryCatch (Except.ok <$> f σ r) fun e => return .error e
    return (res, ← r.get)
  match r with
  | .ok (res, st) =>
    MonadStateOf.set st
    ofExcept res
  | .error e => throw e

end Sat
open Sat

section Solver
variable {σ : Type}

def sat_create (hol : ST.Ref σ HolState) : SatM σ (SatSolver σ) := do
  return {
    hol, nvars := ← ST.mkRef 0, vterm := ← ST.mkRef #[], value := ← ST.mkRef #[]
    level := ← ST.mkRef #[], reason := ← ST.mkRef #[], phase := ← ST.mkRef #[]
    tpos := ← ST.mkRef #[], seen := ← ST.mkRef #[], trail := ← ST.mkRef #[]
    ntrail := ← ST.mkRef 0, qhead := ← ST.mkRef 0, tlim := ← ST.mkRef #[0]
    dlevel := ← ST.mkRef 0, lits := ← ST.mkRef #[], cstart := ← ST.mkRef #[]
    clen := ← ST.mkRef #[], proofs := ← ST.mkRef #[], nclauses := ← ST.mkRef 0
    watches := ← ST.mkRef #[], learnts := ← ST.mkRef [], nlearnts := ← ST.mkRef 0
    vprev := ← ST.mkRef #[], vnext := ← ST.mkRef #[], vstamp := ← ST.mkRef #[]
    vhead := ← ST.mkRef (-1), vsearch := ← ST.mkRef (-1), nstamp := ← ST.mkRef 0
    empty := ← ST.mkRef (-1), nconflicts := ← ST.mkRef 0, ndecisions := ← ST.mkRef 0
    restart := ← ST.mkRef 100 }

def sat_newvar (s : SatSolver σ) (tm : Term) : SatM σ Nat := do
  let v ← s.nvars.get
  s.nvars.set (v + 1)
  s.vterm.modify (·.push tm)
  s.value.modify fun a => (a.push 0).push 0
  s.watches.modify fun a => (a.push []).push []
  s.level.modify (·.push 0)
  s.reason.modify (·.push (-1))
  s.phase.modify (·.push (2 * v + 1))
  s.tpos.modify (·.push 0)
  s.seen.modify (·.push false)
  s.trail.modify (·.push 0)
  s.tlim.modify (·.push 0)
  let h ← s.vhead.get
  s.vprev.modify (·.push (-1))
  s.vnext.modify (·.push h)
  if h ≥ 0 then set s.vprev h.toNat (Int.ofNat v)
  s.vhead.set v
  incr s.nstamp
  let n ← s.nstamp.get
  s.vstamp.modify (·.push n)
  s.vsearch.set v
  return v

def sat_newclause (s : SatSolver σ) (c : List Nat) (prf : SatProof) : SatM σ Nat := do
  let i ← s.nclauses.get
  s.nclauses.set (i + 1)
  let start := (← s.lits.get).size
  s.lits.modify fun a => c.foldl Array.push a
  s.cstart.modify (·.push start)
  s.clen.modify (·.push c.length)
  s.proofs.modify (·.push prf)
  return i

/-- The literals of a clause -/
def sat_clause (s : SatSolver σ) (i : Nat) : SatM σ (List Nat) := do
  let b ← get s.cstart i
  let n ← get s.clen i
  let a ← s.lits.get
  return go a (b + n) n []
where
  go (a : Array Nat) (e : Nat) : Nat → List Nat → List Nat
    | 0, acc => acc
    | k+1, acc => go a (e - 1) k (a[e - 1]! :: acc)

/-- Resolve a clause, all of whose literals except possibly `keep` are false at level 0,
with the unit clauses for those literals. -/
def sat_units (s : SatSolver σ) (i : Nat) (keep : Option Nat) : SatM σ SatProof := do
  let c ← sat_clause s i
  let reason ← s.reason.get
  return .chain i <| c.foldr (init := []) fun q acc =>
    if some q == keep then acc else (q ^^^ 1, reason[q / 2]!.toNat) :: acc

def sat_enqueue (s : SatSolver σ) (l r : Nat) : SatM σ Unit := do
  let v := l / 2
  let dl ← s.dlevel.get
  let r' ← if dl = 0 && (← get s.clen r) > 1 then do
      let u ← sat_units s r (some l)
      sat_newclause s [l] u
    else pure r
  set s.value l 1
  set s.value (l ^^^ 1) (-1)
  set s.level v dl
  set s.reason v (Int.ofNat r')
  set s.phase v l
  let n ← s.ntrail.get
  set s.tpos v n
  set s.trail n l
  s.ntrail.set (n + 1)

def sat_backtrack (s : SatSolver σ) (lev : Nat) : SatM σ Unit := do
  if (← s.dlevel.get) > lev then
    let n ← get s.tlim lev
    let m ← s.ntrail.get
    for k in [0 : m - n] do
      let l ← get s.trail (m - 1 - k)
      let v := l / 2
      set s.value l 0
      set s.value (l ^^^ 1) 0
      let vs ← s.vsearch.get
      if vs < 0 then s.vsearch.set v
      else if (← get s.vstamp v) > (← get s.vstamp vs.toNat) then s.vsearch.set v
    s.ntrail.set n
    s.qhead.set n
    s.dlevel.set lev

/-- Watch a literal in a clause. -/
@[inline] def sat_watch (s : SatSolver σ) (l i : Nat) : SatM σ Unit :=
  s.watches.modify (·.modify l (i :: ·))

/-- Add a clause, given as a list of literals perhaps with repetitions: but nothing is done
if it contains both a literal and its negation.  This is to be used only at decision
level 0. -/
def sat_addclause (s : SatSolver σ) (lits : List Nat) (prf : SatProof) : SatM σ Unit := do
  let lits := setify compare lits
  if lits.any fun l => l % 2 = 0 && mem (l + 1) lits then return
  let c ← do
    let value ← s.value.get
    pure (sort (fun l l' => value[l]! ≥ value[l']!) lits)
  let i ← sat_newclause s c prf
  match c with
  | [] => s.empty.set i
  | c0 :: rest =>
    let v0 ← get s.value c0
    if v0 == -1 then
      let u ← sat_units s i none
      let j ← sat_newclause s [] u
      s.empty.set j
    else if v0 == 1 then return
    else match rest with
      | [] => sat_enqueue s c0 i
      | c1 :: _ =>
        if (← get s.value c1) == -1 then sat_enqueue s c0 i
        else
          sat_watch s c0 i
          sat_watch s c1 i

/-- The position in the array of literals, from `k` on and before `e`, of one that is not false. -/
private partial def findWatch (lits : Array Nat) (value : Array Int) (k e : Nat) : Nat :=
  if k < e && value[lits[k]!]! == -1 then findWatch lits value (k + 1) e else k

private partial def scanWatches (s : SatSolver σ) (fl : Nat) : List Nat → SatM σ Int
  | [] => return -1
  | ws@(i :: rest) => do
    let b ← get s.cstart i
    let c0 ← get s.lits b
    let c0 ← if c0 == fl then do
        let c1 ← get s.lits (b + 1)
        s.lits.modify fun a => (a.set! b c1).set! (b + 1) fl
        pure c1
      else pure c0
    let v0 ← get s.value c0
    if v0 == 1 then
      sat_watch s fl i
      scanWatches s fl rest
    else
      let e := b + (← get s.clen i)
      let k := findWatch (← s.lits.get) (← s.value.get) (b + 2) e
      if k < e then
        let ck ← get s.lits k
        s.lits.modify fun a => (a.set! (b + 1) ck).set! k fl
        sat_watch s ck i
        scanWatches s fl rest
      else if v0 == -1 then
        s.watches.modify (·.modify fl (ws.foldl (fun acc i => i :: acc)))
        return i
      else
        sat_watch s fl i
        sat_enqueue s c0 i
        scanWatches s fl rest

/-- Unit propagation; returns a clause that has become false, or -1. -/
partial def sat_propagate (s : SatSolver σ) : SatM σ Int := do
  let q ← s.qhead.get
  if q < (← s.ntrail.get) then
    let fl := (← get s.trail q) ^^^ 1
    s.qhead.set (q + 1)
    let ws ← s.watches.modifyGet fun a => (a[fl]!, a.set! fl [])
    let confl ← scanWatches s fl ws
    if confl < 0 then sat_propagate s else return confl
  else return -1

/-- Move a variable to the front of the decision queue. -/
def sat_bump (s : SatSolver σ) (v : Nat) : SatM σ Unit := do
  let h ← s.vhead.get
  if h != Int.ofNat v then
    let p ← get s.vprev v
    let n ← get s.vnext v
    set s.vnext p.toNat n
    if n ≥ 0 then set s.vprev n.toNat p
    set s.vprev v (-1)
    set s.vnext v h
    set s.vprev h.toNat (Int.ofNat v)
    s.vhead.set v
  incr s.nstamp
  set s.vstamp v (← s.nstamp.get)
  if (← get s.value (2 * v)) == 0 then s.vsearch.set v

/-- The data that the analysis of a conflict collects. -/
private structure Analysis (σ : Type) where
  learnt : ST.Ref σ (List Nat)
  chain : ST.Ref σ (List (Nat × Nat))
  units : ST.Ref σ (List (Nat × Nat))
  marked : ST.Ref σ (List Nat)
  count : ST.Ref σ Nat

private def visitClause (s : SatSolver σ) (a : Analysis σ) (i : Nat) (p : Option Nat) :
    SatM σ Unit := do
  let dl ← s.dlevel.get
  for q in ← sat_clause s i do
    let v := q / 2
    if some q != p && !(← get s.seen v) then
      set s.seen v true
      a.marked.modify (v :: ·)
      let lv ← get s.level v
      if lv = 0 then
        let r ← get s.reason v
        a.units.modify ((q ^^^ 1, r.toNat) :: ·)
      else if lv = dl then incr a.count
      else a.learnt.modify (q :: ·)

/-- Resolve back from the position `i` of the trail to the first unique implication point. -/
private partial def findUip (s : SatSolver σ) (a : Analysis σ) (i : Nat) : SatM σ Nat := do
  let p ← get s.trail i
  if !(← get s.seen (p / 2)) then findUip s a (i - 1) else
  a.count.modify (· - 1)
  if (← a.count.get) = 0 then return p else
  let r := (← get s.reason (p / 2)).toNat
  a.chain.modify ((p, r) :: ·)
  visitClause s a r (some p)
  findUip s a (i - 1)

/-- Learn a clause from a conflict by resolving back to the first unique implication point,
then backjump and assert it.  A literal of the clause is then dropped if all the other
literals of its reason are in the clause (or false at level 0): that is one more
resolution step.  Taking the literals latest first means such a step never brings back a
literal that was dropped earlier.  A clause of more than two literals is recorded with the
number of decision levels its literals come from: the fewer, the more useful it tends
to be later. -/
def sat_analyze (s : SatSolver σ) (confl : Nat) : SatM σ Unit := do
  let a : Analysis σ := {
    learnt := ← ST.mkRef [], chain := ← ST.mkRef [], units := ← ST.mkRef []
    marked := ← ST.mkRef [], count := ← ST.mkRef 0 }
  visitClause s a confl none
  let uip ← findUip s a ((← s.ntrail.get) - 1)
  let redundant (q : Nat) : SatM σ Bool := do
    let r ← get s.reason (q / 2)
    if r < 0 then return false else
    let ok ← (← sat_clause s r.toNat).allM fun u => do
      return (← get s.seen (u / 2)) || (← get s.level (u / 2)) = 0
    if ok then
      a.chain.modify ((q ^^^ 1, r.toNat) :: ·)
      visitClause s a r.toNat (some (q ^^^ 1))
    return ok
  let sorted ← do
    let tpos ← s.tpos.get
    pure (sort (fun l l' => tpos[l / 2]! ≥ tpos[l' / 2]!) (← a.learnt.get))
  let rest ← sorted.filterM fun q => return !(← redundant q)
  let marked ← a.marked.get
  let bumps ← do
    let level ← s.level.get
    let vstamp ← s.vstamp.get
    pure (sort (fun v v' => vstamp[v]! ≤ vstamp[v']!) (marked.filter fun v => level[v]! > 0))
  bumps.forM (sat_bump s)
  marked.forM fun v => set s.seen v false
  let c := (uip ^^^ 1) :: rest
  let prf := .chain confl ((← a.chain.get).reverseAux (← a.units.get))
  let k ← sat_newclause s c prf
  if c.length > 2 then
    let levels ← do
      let level ← s.level.get
      pure (setify compare (c.map fun q => level[q / 2]!))
    s.learnts.modify ((levels.length, k) :: ·)
    incr s.nlearnts
  match rest with
  | [] => sat_backtrack s 0
  | q :: _ =>
    let lev ← get s.level (q / 2)
    sat_backtrack s lev
    sat_watch s (uip ^^^ 1) k
    sat_watch s q k
  sat_enqueue s (uip ^^^ 1) k

/-- Forget the less useful half of the recorded learned clauses.  This is to be used at
decision level 0, when none of them is the reason for an assignment.  They stay in the
table of clauses, since the proofs of later clauses may depend on them, but are no longer
watched. -/
def sat_reduce (s : SatSolver σ) : SatM σ Unit := do
  let l := sort (fun (m, _) (m', _) => m ≤ m') (← s.learnts.get)
  let keep := l.take (l.length / 2)
  let dropped := (l.drop (l.length / 2)).foldl (fun d (_, k) => d.set! k true)
    (Array.replicate (← s.nclauses.get) false)
  s.watches.modify (·.map (·.filter fun k => !dropped[k]!))
  s.learnts.set keep
  s.nlearnts.set keep.length

private def sat_max_conflicts : HolM Nat := return (← get).sat_max_conflicts

/-- The main loop.  When all variables are assigned, `final` is called; it may backtrack to
level 0 and add clauses, returning true, or accept the assignment by returning false.
Returns the index of the empty clause, or fails if an assignment is accepted.  Learned
clauses are forgotten when there are too many compared with the clauses given, the
allowance being raised a little each time. -/
@[specialize] partial def sat_solve (s : SatSolver σ) (final : SatM σ Bool) : SatM σ Nat := do
  let maxConflicts ← hol s.hol sat_max_conflicts
  solve maxConflicts (1000 + (← s.nclauses.get) / 3)
where
  nextVar : SatM σ (Option Nat) := do
    let v ← s.vsearch.get
    if v < 0 then return none else
    if (← get s.value (2 * v.toNat)) != 0 then
      s.vsearch.set (← get s.vnext v.toNat)
      nextVar
    else return some v.toNat
  solve (maxConflicts limit : Nat) : SatM σ Nat := do
    let e ← s.empty.get
    if e ≥ 0 then return e.toNat else
    let confl ← sat_propagate s
    if confl ≥ 0 then
      if (← s.dlevel.get) = 0 then
        let u ← sat_units s confl.toNat none
        sat_newclause s [] u
      else
        sat_analyze s confl.toNat
        incr s.nconflicts
        let n ← s.nconflicts.get
        if n > maxConflicts then throw "too many conflicts" else
        if n ≥ (← s.restart.get) then
          s.restart.set (n + 100 + n / 2)
          sat_backtrack s 0
        if (← s.nlearnts.get) > limit then
          sat_backtrack s 0
          sat_reduce s
          solve maxConflicts (limit + 500)
        else solve maxConflicts limit
    else
      match ← nextVar with
      | some v =>
        let n ← s.ntrail.get
        let dl ← s.dlevel.get
        set s.tlim dl n
        s.dlevel.set (dl + 1)
        incr s.ndecisions
        set s.reason v (-1)
        let l ← get s.phase v
        set s.value l 1
        set s.value (l ^^^ 1) (-1)
        set s.level v (dl + 1)
        set s.tpos v n
        set s.trail n l
        s.ntrail.set (n + 1)
        solve maxConflicts limit
      | none =>
        if ← final then solve maxConflicts limit else throw "satisfiable"

end Solver

namespace Sat

private def needed (proofs : Array SatProof) (k : Nat) : Array Bool := Id.run do
  let mut need := Array.replicate (k + 1) false
  let mut todo := [k]
  repeat
    let i :: rest := todo | break
    todo := rest
    if !need[i]! then
      need := need.set! i true
      if let .chain j steps := proofs[i]! then
        todo := j :: steps.foldl (fun l (_, d) => d :: l) todo
  return need

/-- The theorems of resolution for a variable, made once. -/
private def pths (vterm : Array Term) (v : Nat) (cache : Array (Option (Thm × Thm))) :
    HolM ((Thm × Thm) × Array (Option (Thm × Thm))) := do
  match cache[v]? with
  | some (some p) => return (p, cache)
  | _ =>
    let p ← SAT_RESOLVE_pths vterm[v]!
    return (p, cache.set! v (some p))

def prove (proofs : Array SatProof) (vterm : Array Term) (k : Nat) : HolM Thm := do
  let need := needed proofs k
  let truth ← TRUTH
  let mut ths : Array Thm := Array.replicate (k + 1) truth
  let mut cache : Array (Option (Thm × Thm)) := Array.replicate vterm.size none
  for i in [0 : k + 1] do
    if need[i]! then
      match proofs[i]! with
      | .thm th =>
        let th ← th
        ths := ths.set! i th
      | .chain j steps =>
        let mut th := ths.getD j truth
        for (p, d) in steps do
          let (pp, cache') ← pths vterm (p / 2) cache
          cache := cache'
          let thd := ths.getD d truth
          th ← if p % 2 = 0 then SAT_RESOLVE_with pp thd th else SAT_RESOLVE_with pp th thd
        ths := ths.set! i th
  return ths.getD k truth

end Sat

/-- Construct the theorem for a clause, replaying just the resolution steps that it depends
on. -/
def sat_prove {σ : Type} (s : SatSolver σ) (k : Nat) : SatM σ Thm := do
  let proofs ← s.proofs.get
  let vterm ← s.vterm.get
  hol s.hol (Sat.prove proofs vterm k)

/-! ### Variables for formulas

A formula built by a propositional connective gets a variable defined by clauses in the
usual (Tseitin) way; each such clause is an instance of a tautology proved in advance.
But there is no need for new symbols in the logic: the variable simply stands for the
formula itself.  Anything else is an atom.

Given the variable `v` made for a formula `tm` and a function for the literals of other
formulas, `sat_define` adds the clauses that define `v` and returns the kind of formula (0
for an atom, 1-5 for one built by `/\`, `\/`, `==>`, `<=>` or a conditional, and 6 for `T` or
`F`) with the literals of its parts. -/

namespace Sat

/-- The kind of a formula, itself, and the clauses.  The theorem of clause `i` of kind `k` is
stored as `"sat_definitions.k.i"`, with literals in the dual form. -/
def definitions : HolM (List (Nat × Term × List (List Term))) := do
  let d (k : Nat) (tm : HolM Term) (cls : List (List (HolM Term))) :
      HolM (Nat × Term × List (List Term)) := return (k, ← tm, ← cls.mapM runAll)
  runAll
    [d 1 hol!`p /\ q`
      [[hol!`~(p /\ q)`, hol!`p:bool`], [hol!`~(p /\ q)`, hol!`q:bool`],
       [hol!`p /\ q`, hol!`~p`, hol!`~q`]],
     d 2 hol!`p \/ q`
      [[hol!`p \/ q`, hol!`~p`], [hol!`p \/ q`, hol!`~q`],
       [hol!`~(p \/ q)`, hol!`p:bool`, hol!`q:bool`]],
     d 3 hol!`p ==> q`
      [[hol!`p ==> q`, hol!`p:bool`], [hol!`p ==> q`, hol!`~q`],
       [hol!`~(p ==> q)`, hol!`~p`, hol!`q:bool`]],
     d 4 hol!`(p:bool) = q`
      [[hol!`~(p <=> q)`, hol!`~p`, hol!`q:bool`], [hol!`~(p <=> q)`, hol!`p:bool`, hol!`~q`],
       [hol!`p <=> q`, hol!`p:bool`, hol!`q:bool`], [hol!`p <=> q`, hol!`~p`, hol!`~q`]],
     d 5 hol!`if r then p:bool else q`
      [[hol!`~(if r then p:bool else q)`, hol!`~r`, hol!`p:bool`],
       [hol!`~(if r then p:bool else q)`, hol!`r:bool`, hol!`q:bool`],
       [hol!`if r then p:bool else q`, hol!`~r`, hol!`~p`],
       [hol!`if r then p:bool else q`, hol!`r:bool`, hol!`~q`],
       [hol!`~(if r then p:bool else q)`, hol!`p:bool`, hol!`q:bool`],
       [hol!`if r then p:bool else q`, hol!`~p`, hol!`~q`]]]

/-- A literal of such a clause: `4` for the formula itself, otherwise the position of `p`, `q`,
`r`, and whether it is negated -/
def code (ptm : Term) (l : Term) : Nat × Nat :=
  let (tm, n) := match l with
    | .comb (.const "~" _) t => (t, 1)
    | t => (t, 0)
  (if tm == ptm then 4 else match tm with
    | .var "p" _ => 0
    | .var "q" _ => 1
    | _ => 2, n)

/-- The literals of the clauses, by kind; these are the codes of those of `definitions`. -/
def codes : Nat → List (List (Nat × Nat))
  | 1 => [[(4,1),(0,0)], [(4,1),(1,0)], [(4,0),(0,1),(1,1)]]
  | 2 => [[(4,0),(0,1)], [(4,0),(1,1)], [(4,1),(0,0),(1,0)]]
  | 3 => [[(4,0),(0,0)], [(4,0),(1,1)], [(4,1),(0,1),(1,0)]]
  | 4 => [[(4,1),(0,1),(1,0)], [(4,1),(0,0),(1,1)], [(4,0),(0,0),(1,0)], [(4,0),(0,1),(1,1)]]
  | 5 => [[(4,1),(2,1),(0,0)], [(4,1),(2,0),(1,0)], [(4,0),(2,1),(0,1)], [(4,0),(2,0),(1,1)],
          [(4,1),(0,0),(1,0)], [(4,0),(0,1),(1,1)]]
  | _ => []

end Sat

hol_step do
  let dual (l : Term) : Term := match l with
    | .comb (.const "~" _) t => t
    | t => Sat.iff t Sat.fTm
  for (k, ptm, cls) in ← Sat.definitions do
    if cls.map (·.map (Sat.code ptm)) != Sat.codes k then failwith "sat_definitions" else
    for (c, i) in cls.zipIdx do
      save_thm s!"sat_definitions.{k}.{i}"
        (← UNDISCH_ALL (TAUT (c.foldr (fun l t => Sat.imp (dual l) t) Sat.fTm : Term)))
hol_thm sat_define.tth := UNDISCH (TAUT hol!`(T <=> F) ==> F`)

@[specialize] def sat_define {σ : Type} (s : SatSolver σ) (lit : Term → SatM σ Nat) (v : Nat)
    (tm : Term) : SatM σ (Nat × List Nat) := do
  let define (k : Nat) (args : List Term) : SatM σ (Nat × List Nat) := do
    let ls ← args.mapM lit
    let insts : List (HolM Term × HolM Term) :=
      (args.map pure).zip [hol!`p:bool`, hol!`q:bool`, hol!`r:bool`]
    let mut i := 0
    for c in codes k do
      let name := s!"sat_definitions.{k}.{i}"
      sat_addclause s
        (c.map fun (a, n) => (if a = 4 then 2 * v else ls.getD a 0) ^^^ n)
        (.thm (SAT_LITFIX (INST insts (thm name))))
      i := i + 1
    return (k, ls)
  match tm with
  | .comb (.comb (.const "/\\" _) a) b => define 1 [a, b]
  | .comb (.comb (.const "\\/" _) a) b => define 2 [a, b]
  | .comb (.comb (.const "==>" _) a) b => define 3 [a, b]
  | .comb (.comb (.const "=" (.fn .bool _)) a) b => define 4 [a, b]
  | .comb (.comb (.comb (.const "COND" (.fn _ (.fn .bool _))) c) a) b => define 5 [a, b, c]
  | .const "T" _ => sat_addclause s [2 * v] (.thm sat_define.tth); return (6, [])
  | .const "F" _ => sat_addclause s [2 * v + 1] (.thm (ASSUME fTm)); return (6, [])
  | _ => return (0, [])

/-! ### Terms up to alpha-conversion -/

namespace sat_alpha

def has_abs : Term → Bool
  | .abs .. => true
  | .comb f x => has_abs f || has_abs x
  | _ => false

partial def canon (fvs : List Term) (n : Nat) (env : List (Term × Term)) (tm : Term) : Term :=
  match tm with
  | .var .. => (env.lookup tm).getD tm
  | .comb f x => .comb (canon fvs n env f) (canon fvs n env x)
  | .abs x ty b =>
    let x' := "%" ++ toString n
    if mem (.var x' ty) fvs then canon fvs (n + 1) env tm
    else .abs x' ty (canon fvs (n + 1) ((.var x ty, .var x' ty) :: env) b)
  | _ => tm

end sat_alpha

/-- A standard form of a term under alpha-conversion, so that terms differing only in the
names of bound variables can be looked up as the same thing: each bound variable is
renamed according to the number of binders around it, passing over any name that a free
variable of the term has (with the same type), so that none is captured. -/
def sat_alpha (tm : Term) : Term :=
  if sat_alpha.has_abs tm then sat_alpha.canon (frees tm) 0 [] tm else tm

/-! ### The rule

The truth values `T` and `F` are first simplified away, together with double negations.
(This is also needed for the theorems of clauses to be put together correctly: a formula
`p <=> F` would be confused with the hypothesis saying that the literal `p` is false.)
Bound variables are given standard names, so that atoms differing only in those are the
same atom.  Then the negation of the formula is asserted, as one clause for each of its
conjuncts, and the refutation found gives the formula itself. -/

hol_thm SAT_TRUTH_CLAUSES := TAUT
 hol!`((p <=> F) <=> ~p) /\ ((F <=> p) <=> ~p) /\
  ((p <=> T) <=> p) /\ ((T <=> p) <=> p) /\
  (T /\ p <=> p) /\ (p /\ T <=> p) /\
  (F /\ p <=> F) /\ (p /\ F <=> F) /\
  (T \/ p <=> T) /\ (p \/ T <=> T) /\
  (F \/ p <=> p) /\ (p \/ F <=> p) /\
  (T ==> p <=> p) /\ (p ==> T <=> T) /\
  (F ==> p <=> T) /\ (p ==> F <=> ~p) /\
  (~T <=> F) /\ (~F <=> T) /\ (~ ~p <=> p)`

hol_step freeze_net "SAT_RULE" [SAT_TRUTH_CLAUSES, COND_CLAUSES]

namespace SAT_RULE

private partial def lit {σ : Type} (s : SatSolver σ) (vars : ST.Ref σ (TermMap Nat)) (tm : Term) :
    SatM σ Nat := do
  match tm with
  | .comb (.const "~" _) t => return (← lit s vars t) ^^^ 1
  | _ =>
    match (← vars.get)[tm]? with
    | some v => return 2 * v
    | none =>
      let v ← sat_newvar s tm
      vars.modify (·.insert tm v)
      discard <| sat_define s (lit s vars) v tm
      return 2 * v

def prove (tm : Term) : HolM Thm := do
  let ths ← SAT_CONJUNCTS (ASSUME (mk_neg tm))
  let th ← Sat.run fun _ r => do
    let s ← sat_create r
    let vars ← ST.mkRef {}
    for th in ths do
      let c := concl th
      let ls ← if c == fTm then pure [] else (sat_disjuncts c).mapM (lit s vars)
      sat_addclause s ls (.thm (if c == fTm then pure th else EQ_MP (SAT_FALSIFY c) th))
    let k ← tryCatch (sat_solve s (return false)) fun msg =>
      throw (if msg == "satisfiable" then "SAT_RULE: not a tautology" else "SAT_RULE: " ++ msg)
    let stats := [← s.nvars.get, ← s.nclauses.get, ← s.ndecisions.get, ← s.nconflicts.get]
    hol r do modify fun st => { st with sat_stats := stats }
    sat_prove s k
  CCONTR tm th

end SAT_RULE

def SAT_RULE (tm : HolM Term) : HolM Thm := do
  let eth ← apply_conv (FROZEN_REWRITE_CONV "SAT_RULE" TOP_DEPTH_CONV) tm
  let tm' ← rand (concl eth)
  EQ_MP (SYM eth) (if tm' == tTm then TRUTH else SAT_RULE.prove (sat_alpha tm'))

/-! ### Tactics: for a goal that is a tautology in itself, or given the assumptions -/

def SAT_TAC : Tactic := return fun (asl, w) => do (← ACCEPT_TAC (SAT_RULE w)) (asl, w)

def ASM_SAT_TAC : Tactic := REPEAT (POP_ASSUM MP_TAC) THEN SAT_TAC

hol_load loadSat

end HOL
