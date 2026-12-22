import HOL.Proof.Sat
/-
A simple SMT-style prover as a derived rule: a SAT solver combined with solvers for theories
and with instantiation of quantified formulas.  This is `smt.ml` of HOL Light (John
Harrison and others; see its LICENSE).

    SMT : thm list -> term -> thm
    GEN_SMT : int -> thm list -> term -> thm
    SMT_TAC, ASM_SMT_TAC : thm list -> tactic

These are used like `MESON`, `MESON_TAC` and `ASM_MESON_TAC`, but are meant for goals that
combine propositional structure with equality and arbitrary functions, linear arithmetic
over the natural numbers, integers and reals, the constructors of recursive types, and
some simple reasoning with quantifiers.  The results are derived by primitive inference.

The method is the usual "lazy" one.  The negation of the goal is asserted and the SAT solver
of `Sat.lean` looks for an assignment of truth values to the atomic formulas making it
true.  Each assignment found is examined by the theory solvers, which see the atoms as
statements about their theories.  Congruence closure, for equality and arbitrary
functions, is done here, as is the treatment of functions given by abstractions
(`f = (\x. t[x])` gives `!x. f x = t[x]`).  Support for other theories is set up as they are
developed, in the files concerned.

A solver that finds the assignment impossible returns a theorem saying so, which is given
to the SAT solver as a new clause, and the search continues.  When no assignments are left,
the SAT solver's refutation is replayed as a HOL proof.  Solvers may also return other
clauses, e.g. `|- x = y \/ x < y \/ y < x` to make the SAT solver consider those cases, and
this is how they cooperate in the manner of Nelson and Oppen: the arithmetic solver is told
the equalities found by congruence closure, and in return reports any equalities it implies
between terms that occur as arguments of other functions.

A quantified formula is an atom like any other to the SAT solver.  When `!x. P[x]` is true in
an assignment, instances `P[t]` are added (and when it is false, `~P[v]` for a new variable
`v`; dually for `?`).  If the formula needing such a witness arose itself as part of an
instance, say as `?y. Q[t,y]` from `!x. ... (?y. Q[x,y]) ...`, then the witness is `f t` for a new
function `f` that goes with that part of the formula (a Skolem function), so that equal
instances have equal witnesses.

If no new terms of the type of `x` can arise from instances (roughly: no function applied to
a quantified variable gives a result of that type), then all the terms `t` of that type in
the problem are used, and that is enough: no search is needed.  Otherwise instances are
found by matching subterms of `P[x]` against the terms that have arisen, modulo the current
congruence closure, as in Simplify and later SMT solvers.  Theorems given to `SMT` are used
in the same way, with their type variables instantiated as well.  Only instances that are
not already true in the assignment are added.  When matching finds none, a last resort is
tried on the formulas of the problem and the theorems given: the hypotheses of a formula
are matched against the terms that have arisen, and other variables are given the terms of
the original problem in turn; a variable that stands for a predicate, as in an induction
scheme, also the bodies of the quantified formulas there.  If that too finds nothing,
instances are made as in resolution, by unifying a positive literal of one formula with a
negative literal of another.  The test against the assignment and these last steps follow
the first-order prover of Chris Walton's QILean project.

A formula in which a hypothesis equates a quantified variable to a term, such as
`!y. (?x. y = f x /\ P x) ==> Q y`, is used as well in the form that the one-point rule gives
it, here `!x. P x ==> Q (f x)`.

Support for a theory is added in these ways:

* a solver, a function that is given the literals of an assignment and returns theorems
  refuting them or otherwise constraining them:

      instance : BasicConvs := BasicConvs.extendTheory inferInstance "NAME" SOLVER
      hol_step extend_smt_theories "NAME"

* lemmas to be instantiated by matching, added by `extend_smt_lemmas`;

* rules for the simplification that every formula gets first, added by `extend_smt_rewrites`,
  `extend_smt_convs` and `extend_smt_values`.  Conversions are given by names, as for
  `extend_basic_convs`, and so are the functions recognizing values:

      instance : BasicConvs := BasicConvs.extendValue inferInstance "is_numeral" is_numeral

The combination of theory solvers by exchange of equalities follows the "decision" library
for hol90 by Richard Boulton ("Combining Decision Procedures in the HOL System", TPHOLs
1995), itself based on Nelson and Oppen.  The treatment of quantified variables over types
with finitely many terms is the idea of Pascal Fontaine and Pascal Gribomont.

The search makes the same steps in the same order as upstream's, including the order of
enumerations of hash tables (`Hashtbl.lean`).  Settings are fields of `HolState`.
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq
open Sat

/-! ### The prover state

The SAT solver together with a table of terms.  Every term that arises is given a number,
with combinations determined by the numbers of rator and rand (so the table is in effect
hash-consed), and the propositional variable for a formula is recorded against its number.
Abstractions and numerals are not broken down.  Terms other than rators are also listed by
type and by head function, for use in instantiation, and each term has a "generation": 0
for the terms of the original problem, and otherwise the generation of the instance
introducing it.  The abstraction under a quantifier is not listed with the terms of its type
but kept apart, and a value that came from evaluating something in an instance (16 from
2 EXP 4) is not listed at all: neither is to be put for a variable as a matter of course,
or instances would breed instances without end.

Each variable has a kind: 0 for an atom, 1-5 for a formula built by `/\`, `\/`, `==>`, `<=>`
or a conditional (with the literals of its parts), and 6 for `T` or `F`.  Each asserted clause
is also kept as a "root": literals that guard it and literals one of which must then hold. -/

instance : OCamlHash (Term × Nat) := ⟨fun p => OCamlHash.ocamlHash p.1⟩

/-- How to find instances: the variables whose types are fixed, the literals with their
variables, the hypotheses to be matched for the former, and the sets of patterns. -/
structure SmtPlan where
  fixedvs : List Term
  lits : List (Term × List Term)
  hfix : List Term
  triggers : List (List Term)

structure SmtState (σ : Type) where
  hol : ST.Ref σ HolState
  sat : SatSolver σ
  /-- on the clauses added in the call -/
  limit : Nat
  leaves : ST.Ref σ (TermMap Nat)
  leafOrder : ST.Ref σ (KeyOrder (Term × Nat))
  combs : ST.Ref σ (Std.HashMap (Nat × Nat) Nat)
  /-- numbers of terms looked up -/
  tids : ST.Ref σ (TermMap Nat)
  nterms : ST.Ref σ Nat
  /-- term number: the term -/
  tterm : ST.Ref σ (Array Term)
  /-- term number: rator or -1 -/
  trator : ST.Ref σ (Array Int)
  /-- term number: rand or -1 -/
  trand : ST.Ref σ (Array Int)
  /-- term number: variable or -1 -/
  tvar : ST.Ref σ (Array Int)
  /-- term number: generation -/
  tgen : ST.Ref σ (Array Nat)
  /-- term number: listed below? -/
  tused : ST.Ref σ (Array Bool)
  bytype : ST.Ref σ (TyMap (List Nat))
  bytypeOrder : ST.Ref σ (KeyOrder Ty)
  byhead : ST.Ref σ (Std.HashMap String (List Nat))
  /-- bodies of quantifiers -/
  binders : ST.Ref σ (TyMap (List Nat))
  bindersOrder : ST.Ref σ (KeyOrder Ty)
  /-- values that evaluation produced -/
  computed : ST.Ref σ (TermMap Unit)
  /-- generation of terms being added -/
  gen : ST.Ref σ Nat
  /-- boolean arguments of functions -/
  boolargs : ST.Ref σ (List Nat)
  /-- literals always to be relevant -/
  forced : ST.Ref σ (List Nat)
  /-- Boolean arguments made relevant -/
  opened : ST.Ref σ (List Term)
  /-- variable: its term number -/
  vtid : ST.Ref σ (Array Nat)
  /-- variable: kind as above -/
  vkind : ST.Ref σ (Array Nat)
  /-- variable: literals of the parts -/
  vargs : ST.Ref σ (Array (List Nat))
  roots : ST.Ref σ (Array (List Nat × List Nat))
  /-- the clauses asserted so far -/
  known : ST.Ref σ (Std.HashMap (List Nat) Unit)
  /-- types that may get new terms -/
  growing : ST.Ref σ (List Ty)
  /-- variable: how to instantiate it -/
  quants : ST.Ref σ (Std.HashMap Nat SmtQuant)
  /-- general lemmas to instantiate -/
  lemmas : ST.Ref σ (List SmtQuant)
  /-- instances made: owner, the terms and types put in -/
  insts : ST.Ref σ (Std.HashMap (Int × List Int × TyInst) Unit)
  /-- owner: how to find its instances -/
  plans : ST.Ref σ (Std.HashMap (Int × Bool) SmtPlan)
  /-- witnesses with existence thms -/
  skolems : ST.Ref σ (List (Term × Thm))
  /-- for Skolem functions -/
  rules : ST.Ref σ (Std.HashMap String (List (List Term × Thm)))
  /-- bound on generations matched -/
  depth : ST.Ref σ Nat
  /-- were matches lost to the bound? -/
  postponed : ST.Ref σ Bool
  /-- number of the next new variable -/
  fresh : ST.Ref σ Nat
  nchecks : ST.Ref σ Nat
  nlemmas : ST.Ref σ Nat

section Table
variable {σ : Type}

def smt_create (hol : ST.Ref σ HolState) (limit : Nat) : SatM σ (SmtState σ) := do
  return {
    hol, limit, sat := ← sat_create hol
    leaves := ← ST.mkRef {}, leafOrder := ← ST.mkRef (.create 1000), combs := ← ST.mkRef {}
    tids := ← ST.mkRef {}, nterms := ← ST.mkRef 0, tterm := ← ST.mkRef #[]
    trator := ← ST.mkRef #[], trand := ← ST.mkRef #[], tvar := ← ST.mkRef #[]
    tgen := ← ST.mkRef #[], tused := ← ST.mkRef #[]
    bytype := ← ST.mkRef {}, bytypeOrder := ← ST.mkRef (.create 100), byhead := ← ST.mkRef {}
    binders := ← ST.mkRef {}, bindersOrder := ← ST.mkRef (.create 20)
    computed := ← ST.mkRef {}, gen := ← ST.mkRef 0, boolargs := ← ST.mkRef []
    forced := ← ST.mkRef [], opened := ← ST.mkRef [], vtid := ← ST.mkRef #[]
    vkind := ← ST.mkRef #[], vargs := ← ST.mkRef #[], roots := ← ST.mkRef #[]
    known := ← ST.mkRef {}, growing := ← ST.mkRef [], quants := ← ST.mkRef {}
    lemmas := ← ST.mkRef [], insts := ← ST.mkRef {}, plans := ← ST.mkRef {}
    skolems := ← ST.mkRef [], rules := ← ST.mkRef {}, depth := ← ST.mkRef 1
    postponed := ← ST.mkRef false, fresh := ← ST.mkRef 1, nchecks := ← ST.mkRef 0
    nlemmas := ← ST.mkRef 0 }

/-! New variables.  The variables made in a call are numbered upwards (as by `genvars`) from
an index set at its start, which is beyond those of all the variables of the problem and
of the lemmas: so they are distinct from those and from each other, and the same whenever
the call is repeated.  The functions that make such variables are in the monad `GvM`, with
the number of the next one as the state. -/

abbrev GvM := StateT Nat HolM

def gv (ty : Ty) : GvM Term := modifyGet fun n => (mk_genvar (n, ty), n + 1)

/-- Run a function that makes new variables. -/
def withGv {α : Type} (st : SmtState σ) (x : GvM α) : SatM σ α := do
  let (a, n) ← Sat.hol st.hol (x.run (← st.fresh.get))
  st.fresh.set n
  return a

def smt_genvar (st : SmtState σ) (ty : Ty) : SatM σ Term := do
  let n ← st.fresh.get
  st.fresh.set (n + 1)
  return mk_genvar (n, ty)

def smt_newterm (st : SmtState σ) (tm : Term) (i j : Int) : SatM σ Nat := do
  let k ← st.nterms.get
  st.nterms.set (k + 1)
  let g ← st.gen.get
  let g ← if i < 0 then pure g
    else pure (max g (max (← get st.tgen i.toNat) (← get st.tgen j.toNat)))
  st.tterm.modify (·.push tm)
  st.trator.modify (·.push i)
  st.trand.modify (·.push j)
  st.tvar.modify (·.push (-1))
  st.tgen.modify (·.push g)
  st.tused.modify (·.push false)
  return k

/-- Is it `NUMERAL`? -/
@[inline] private def isNumeralConst : Term → Bool
  | .const "NUMERAL" _ => true
  | _ => false

private def hasBoolArgs : Term → Bool
  | .const c _ => c == "/\\" || c == "\\/" || c == "==>" || c == "~" || c == "=" || c == "COND"
  | _ => false

private def head : Term → Term
  | .comb f _ => head f
  | tm => tm

mutual
/-- The number of a term, entering it in the table if it is new.  Abstractions are
identified up to alpha-conversion, by renaming the bound variables in a standard way
(`sat_alpha`) before looking them up. -/
partial def smt_tid (st : SmtState σ) (tm : Term) : SatM σ Nat := do
  let k ← match (← st.tids.get)[tm]? with
    | some k => pure k
    | none => do
      let k ← smt_rator_tid st tm
      st.tids.modify (·.insert tm k)
      pure k
  if !(← get st.tused k) then
    set st.tused k true
    if !(← st.computed.get).contains tm then
      let ty := type_of tm
      if !(← st.bytype.get).contains ty then st.bytypeOrder.modify (·.add ty)
      st.bytype.modify fun m => m.alter ty fun l => some (k :: l.getD [])
    if is_comb tm then
      match head tm with
      | .const s _ | .var s _ =>
        st.byhead.modify fun m => m.alter s fun l => some (k :: l.getD [])
      | _ => pure ()
  return k

partial def smt_rator_tid (st : SmtState σ) (tm : Term) : SatM σ Nat := do
  let leaf : SatM σ Nat := do
    let tm' := sat_alpha tm
    match (← st.leaves.get)[tm']? with
    | some k => return k
    | none =>
      let k ← smt_newterm st tm (-1) (-1)
      st.leaves.modify (·.insert tm' k)
      st.leafOrder.modify (·.add (tm', k))
      if is_abs tm then discard <| smt_ground st [] tm
      return k
  match tm with
  | .comb f x =>
    if isNumeralConst f then leaf else
    let i ← smt_rator_tid st f
    -- The body of a quantifier is kept apart from the terms of its type
    let isQuant := match f with
      | .const c _ => c == "!" || c == "?"
      | _ => false
    let j ← if isQuant then do
        let j ← smt_rator_tid st x
        let ty := type_of x
        match (← st.binders.get)[ty]? with
        | some l => if !l.elem j then st.binders.modify (·.insert ty (j :: l))
        | none =>
          st.bindersOrder.modify (·.add ty)
          st.binders.modify (·.insert ty [j])
        pure j
      else smt_tid st x
    match (← st.combs.get)[(i, j)]? with
    | some k => return k
    | none =>
      let k ← smt_newterm st tm (Int.ofNat i) (Int.ofNat j)
      st.combs.modify (·.insert (i, j) k)
      if type_of x == bool_ty && !hasBoolArgs (head f) then st.boolargs.modify (j :: ·)
      return k
  | _ => leaf

/-- Enter in the table the subterms of an abstraction that do not involve its bound
variables (nor the others in `bvs`): these also count as terms of the problem.  Returns
whether the term itself involves those variables. -/
partial def smt_ground (st : SmtState σ) (bvs : List Term) (tm : Term) : SatM σ Bool := do
  match tm with
  | .var .. => return mem tm bvs
  | .const .. => return false
  | .abs x ty b =>
    if ← smt_ground st (.var x ty :: bvs) b then return bvs.any (vfree_in · tm)
    else
      discard <| smt_tid st b
      return false
  | .comb f x =>
    let hf ← smt_ground st bvs f
    let hx ← smt_ground st bvs x
    if hf && !hx then discard <| smt_tid st x
    else if hx && !hf then discard <| smt_rator_tid st f
    return hf || hx
end

/-- The same, but only for terms already in the table. -/
partial def smt_tid_old (st : SmtState σ) (tm : Term) : SatM σ (Option Nat) := do
  match (← st.tids.get)[tm]? with
  | some k => return some k
  | none =>
    let leaf : SatM σ (Option Nat) := return (← st.leaves.get)[sat_alpha tm]?
    let k? ← match tm with
      | .comb f x =>
        if isNumeralConst f then leaf else do
        let some i ← smt_tid_old st f | return none
        let some j ← smt_tid_old st x | return none
        return (← st.combs.get)[(i, j)]?
      | _ => leaf
    if let some k := k? then st.tids.modify (·.insert tm k)
    return k?

partial def smt_lit_old (st : SmtState σ) (tm : Term) : SatM σ (Option Nat) := do
  match tm with
  | .comb (.const "~" _) t => return (← smt_lit_old st t).map (· ^^^ 1)
  | _ =>
    let some i ← smt_tid_old st tm | return none
    let v ← get st.tvar i
    return if v < 0 then none else some (2 * v.toNat)

/-- The literal for a formula: its variable is recorded against the number of the formula
as a term, and the clauses that define the variable of a formula built by a
propositional connective are added by `sat_define`. -/
partial def smt_lit (st : SmtState σ) (tm : Term) : SatM σ Nat := do
  match tm with
  | .comb (.const "~" _) t => return (← smt_lit st t) ^^^ 1
  | _ =>
    let i ← smt_tid st tm
    let v ← get st.tvar i
    if v ≥ 0 then return 2 * v.toNat else
    let v ← sat_newvar st.sat tm
    set st.tvar i (Int.ofNat v)
    st.vtid.modify (·.push i)
    st.vkind.modify (·.push 0)
    st.vargs.modify (·.push [])
    let (k, args) ← sat_define st.sat (smt_lit st) v tm
    set st.vkind v k
    set st.vargs v args
    return 2 * v

/-- The clauses of a theorem `A |- p`, one for each conjunct of `p`.  Each is given as the
literals for the terms `gs`, which should be hypotheses that are to be part of the clause
(other hypotheses are just carried along), the literals of the conjunct, and the
corresponding theorem. -/
@[specialize] def smt_clauses (st : SmtState σ) (lit : Term → SatM σ Nat) (gs : List Term)
    (th : Thm) : SatM σ (List (List Nat × List Nat × Thm)) := do
  let guards ← gs.mapM lit
  (← Sat.hol st.hol (SAT_CONJUNCTS th)).mapM fun th' => do
    let tm := concl th'
    let ls ← if tm == fTm then pure [] else (sat_disjuncts tm).mapM lit
    return (guards, ls, th')

def smt_clause_key : List Nat × List Nat × Thm → List Nat
  | (guards, disjs, _) => setify compare (guards.map (· ^^^ 1) ++ disjs)

/-- Assert a theorem in that way.  If `fix` is true the hypotheses `gs` are in their natural
form and need converting to the form used for clauses. -/
def smt_assert (st : SmtState σ) (gs : List Term) (fix : Bool) (th : Thm) : SatM σ Unit := do
  for c in ← smt_clauses st (smt_lit st) gs th do
    let (guards, disjs, th') := c
    let key := smt_clause_key c
    if !(← st.known.get).contains key then
      st.known.modify (·.insert key ())
      if !disjs.isEmpty then st.roots.modify (·.push (guards, disjs))
      sat_addclause st.sat key <| .thm do
        let tm := concl th'
        let th'' ← if tm == fTm then pure th' else EQ_MP (SAT_FALSIFY tm) th'
        if fix then SAT_LITFIX th'' else return th''

/-- Would asserting a theorem, with all its hypotheses as literals, give anything new? -/
def smt_isnew (st : SmtState σ) (th : Thm) : SatM σ Bool :=
  tryCatch (do
    let cs ← smt_clauses st (fun tm => do
      let some l ← smt_lit_old st tm | throw "Not_found"
      return l) (hyp th) th
    let known ← st.known.get
    return cs.any fun c => !known.contains (smt_clause_key c))
    fun _ => return true

/-! ### Relevant atoms

Given a full assignment, find a subset of the atoms whose values are enough to make every
root hold, working down from the roots.  If a root's guards are all relevant (and so true),
one true literal of the rest is made relevant; relevance of a formula passes to enough of
its parts to determine its value.  Some formulas are always relevant: those that occur as
arguments of functions, so that congruence closure knows their values.  Returns the
relevant variables with their values. -/

private structure Assignment where
  value : Array Int
  vkind : Array Nat
  vargs : Array (List Nat)

@[inline] private def Assignment.holds (a : Assignment) (l : Nat) : Bool := a.value[l]! == 1

mutual
private partial def mark (a : Assignment) (l : Nat) (rel : Array Bool) : Array Bool :=
  let v := l / 2
  if rel[v]! then rel else
  let rel := rel.set! v true
  let pos := l % 2 = 0
  let tl (l : Nat) := if a.holds l then l else l ^^^ 1
  match a.vkind[v]!, a.vargs[v]! with
  | 1, [x, y] => if pos then mark a y (mark a x rel) else pick a [x ^^^ 1, y ^^^ 1] rel
  | 2, [x, y] => if pos then pick a [x, y] rel else mark a (y ^^^ 1) (mark a (x ^^^ 1) rel)
  | 3, [x, y] => if pos then pick a [x ^^^ 1, y] rel else mark a (y ^^^ 1) (mark a x rel)
  | 4, [x, y] => mark a (tl y) (mark a (tl x) rel)
  | 5, [x, y, c] => mark a (tl (if a.holds c then x else y)) (mark a (tl c) rel)
  | _, _ => rel
private partial def pick (a : Assignment) (ls : List Nat) (rel : Array Bool) : Array Bool :=
  let ts := ls.filter a.holds
  if ts.any fun l => rel[l / 2]! then rel else
  match ts with
  | t :: _ => mark a t rel
  | [] => rel
end

private partial def markRoots (a : Assignment) (roots : Array (List Nat × List Nat))
    (rel : Array Bool) : Array Bool :=
  let (rel, progress) := roots.foldl (init := (rel, false)) fun (rel, progress) (guards, disjs) =>
    if guards.all (fun l => a.holds l && rel[l / 2]!) &&
       !disjs.any (fun l => a.holds l && rel[l / 2]!)
    then (pick a disjs rel, true) else (rel, progress)
  if progress then markRoots a roots rel else rel

def smt_relevant (st : SmtState σ) : SatM σ (List (Nat × Bool)) := do
  let a : Assignment :=
    { value := ← st.sat.value.get, vkind := ← st.vkind.get, vargs := ← st.vargs.get }
  let n ← st.sat.nvars.get
  let rel := (← st.forced.get).foldl (init := Array.replicate n false) fun rel l =>
    mark a (if a.holds l then l else l ^^^ 1) rel
  let rel := markRoots a (← st.roots.get) rel
  return n.fold (init := []) fun i _ vars =>
    let v := n - 1 - i
    if rel[v]! && a.vkind[v]! < 6 then (v, a.holds (2 * v)) :: vars else vars

end Table

/-! ### Congruence closure

This is of the relevant formulas, over their subterms.  One of the form `s = t` that is
true merges `s` and `t`; any other is merged with `T` or `F` according to its value.
Combinations are merged when their rators and their rands are.  Each merge is recorded as
an edge between the two terms in a forest, labelled with the atom responsible (or -1 for a
congruence), from which a proof of equality of any two terms in a class can be read off.

The result has the representative of a term's class, what is needed to prove two terms
equal (with the atoms used as hypotheses), and theorems refuting the atoms if they are
contradictory: `T` equal to `F`, or the two sides of a false equation equal.  It also has any
Boolean terms that are arguments of functions but are equal to neither `T` nor `F`, and
finally functions on term numbers giving the class and its members. -/

hol_thm smt_cc.pth_nt := TAUT hol!`~T <=> F`
hol_thm smt_cc.pth_nf := TAUT hol!`~F <=> T`

/-- The forest of merged terms. -/
structure SmtForest where
  parent : Array Int
  label : Array Int
  trator : Array Int
  trand : Array Int
  tterm : Array Term
  vterm : Array Term
  /-- the relevant atoms with their values, and the terms that each merges -/
  atoms : Array (Nat × Bool)
  ends : Array (Nat × Nat)
  /-- A Boolean term that is an argument of a function needs the value `T` or `F`.  The merges
  of the atoms do not give one to an equation (a true one just has its sides merged), nor to
  a negation, which is not an atom: so such an equation is merged with its value, and `~T`
  with `F` and `~F` with `T`, when congruence does the rest.  Each of these merges has a
  theorem, and the label `-2 - k` for the `k`th of them. -/
  extras : Array (Nat × Nat × Thm)

structure SmtCC (σ : Type) where
  forest : SmtForest
  /-- the theorems for the edges, by the lower end -/
  memo : ST.Ref σ (Array (Option Thm))
  /-- term number: representative of the class, or itself if it is not active -/
  root : Array Nat
  active : Array Bool
  classes : Thunk (Array (List Nat))
  contr : List Thm
  open_bools : List Term

namespace SmtCC
variable {σ : Type}

/-- For terms that arose later, or are not in the closure, only the term itself. -/
@[inline] def find (c : SmtCC σ) (i : Nat) : Nat := if h : i < c.root.size then c.root[i] else i
def members (c : SmtCC σ) (i : Nat) : List Nat :=
  if i < c.root.size && c.active[i]! then c.classes.get[c.root[i]!]! else [i]

end SmtCC

namespace smt_cc
variable {σ : Type}

abbrev ExplainM := StateT (Array (Option Thm)) HolM

mutual
/-- The equations along the path from `a` to `b` in the forest -/
partial def chain (f : SmtForest) (a b : Nat) : ExplainM (List Thm) := do
  let rec ancestors (i : Int) (acc : List Nat) : List Nat :=
    if i < 0 then acc else ancestors f.parent[i.toNat]! (i.toNat :: acc)
  let rec common : List Nat → List Nat → Option Nat → Option Nat
    | h1 :: t1, h2 :: t2, c => if h1 = h2 then common t1 t2 (some h1) else c
    | _, _, c => c
  let some c := common (ancestors a []) (ancestors b []) none
    | (failwith "smt_cc: chain" : HolM (List Thm))
  let rec path (i : Nat) : ExplainM (List Thm) := do
    if i = c then return [] else
    let e ← edge f i
    return e :: (← path f.parent[i]!.toNat)
  let p ← path a
  let q ← (← path b).mapM fun th => (SYM th : HolM Thm)
  return p ++ q.reverse

partial def explain (f : SmtForest) (a b : Nat) : ExplainM Thm := do
  if a = b then REFL f.tterm[a]! else
  let l ← chain f a b
  (end_itlistM (fun th1 th2 => TRANS th1 th2) l : HolM Thm)

partial def edge (f : SmtForest) (i : Nat) : ExplainM Thm := do
  match (← getThe (Array (Option Thm)))[i]! with
  | some th => return th
  | none =>
    let j := f.parent[i]!.toNat
    let l := f.label[i]!
    let th : Thm ←
      if l < -1 then
        let some (a, _, th) := f.extras[(-2 - l).toNat]? | (failwith "smt_cc: edge" : HolM Thm)
        if a = i then pure th else (SYM th : HolM Thm)
      else if l < 0 then
        let th1 ← explain f f.trator[i]!.toNat f.trator[j]!.toNat
        let th2 ← explain f f.trand[i]!.toNat f.trand[j]!.toNat
        (MK_COMB (th1, th2) : HolM Thm)
      else
        let (v, b) := f.atoms[l.toNat]!
        let tm := f.vterm[v]!
        let th : Thm ← ((if !b then EQF_INTRO (ASSUME (neg tm))
          else if is_eq tm then ASSUME tm else EQT_INTRO (ASSUME tm)) : HolM Thm)
        if f.ends[l.toNat]!.1 = i then pure th else (SYM th : HolM Thm)
    modifyThe (Array (Option Thm)) fun m => m.set! i (some th)
    return th
end

/-- Run a computation of explanations. -/
def run {α : Type} (hol : ST.Ref σ HolState) (memo : ST.Ref σ (Array (Option Thm)))
    (x : ExplainM α) : SatM σ α := do
  let m ← memo.modifyGet fun m => (m, #[])
  let n := m.size
  let (a, m) ← tryCatch (Sat.hol hol (x.run m)) fun e => do
    memo.set (Array.replicate n none)
    throw e
  memo.set m
  return a

/-- The arrays that change while terms are merged. -/
structure Merging (σ : Type) where
  active : ST.Ref σ (Array Bool)
  uf : ST.Ref σ (Array Nat)
  size : ST.Ref σ (Array Nat)
  uses : ST.Ref σ (Array (List Nat))
  sigs : ST.Ref σ (Std.HashMap (Nat × Nat) Nat)
  parent : ST.Ref σ (Array Int)
  label : ST.Ref σ (Array Int)
  trator : Array Int
  trand : Array Int

partial def find (m : Merging σ) (i : Nat) : SatM σ Nat := do
  let j ← get m.uf i
  if j = i then return i else
  let k ← find m j
  if k != j then set m.uf i k
  return k

partial def activate (m : Merging σ) (i : Nat) : SatM σ Unit := do
  if !(← get m.active i) then
    set m.active i true
    let j := m.trator[i]!
    if j ≥ 0 then
      let j := j.toNat
      let k := m.trand[i]!.toNat
      activate m j
      activate m k
      m.uses.modify (·.modify j (i :: ·))
      m.uses.modify (·.modify k (i :: ·))
      m.sigs.modify (·.insert (j, k) i)

partial def reroot (m : Merging σ) (i : Nat) (j l : Int) : SatM σ Unit := do
  let i' ← get m.parent i
  let l' ← get m.label i
  set m.parent i j
  set m.label i l
  if i' ≥ 0 then reroot m i'.toNat (Int.ofNat i) l'

partial def merge (m : Merging σ) : List (Nat × Nat × Int) → SatM σ Unit
  | [] => return
  | (a, b, l) :: rest => do
    let ra ← find m a
    let rb ← find m b
    if ra = rb then merge m rest else
    let (ra, rb) := if (← get m.size ra) ≤ (← get m.size rb) then (ra, rb) else (rb, ra)
    reroot m a (Int.ofNat b) l
    set m.uf ra rb
    let sa ← get m.size ra
    m.size.modify (·.modify rb (· + sa))
    let ua ← get m.uses ra
    let more ← ua.foldrM (init := rest) fun p acc => do
      let f ← find m m.trator[p]!.toNat
      let x ← find m m.trand[p]!.toNat
      match (← m.sigs.get)[(f, x)]? with
      | some q => if (← find m q) = (← find m p) then return acc else return (p, q, -1) :: acc
      | none =>
        m.sigs.modify (·.insert (f, x) p)
        return acc
    m.uses.modify (·.modify rb (ua.reverseAux ·))
    merge m more

end smt_cc

open smt_cc in
def smt_cc {σ : Type} (st : SmtState σ) (atoms : List (Nat × Bool)) : SatM σ (SmtCC σ) := do
  let tt ← smt_tid st tTm
  let ff ← smt_tid st fTm
  let nt := neg tTm
  let nf := neg fTm
  -- The Boolean arguments of functions, and what any of them negates
  let boolargs ← st.boolargs.get
  let bargs ← do
    let tterm ← st.tterm.get
    let trand ← st.trand.get
    let rec unneg (fuel i : Nat) (acc : List Nat) : List Nat :=
      if acc.elem i then acc else
      match fuel, tterm[i]! with
      | fuel + 1, .comb (.const "~" _) _ => unneg fuel trand[i]!.toNat (i :: acc)
      | _, _ => i :: acc
    pure (boolargs.foldr (unneg tterm.size) [])
  let negs ← do
    let tterm ← st.tterm.get
    pure (bargs.any fun i => is_neg tterm[i]!)
  let tnt ← if negs then smt_tid st nt else pure 0
  let tnf ← if negs then smt_tid st nf else pure 0
  let trator ← st.trator.get
  let trand ← st.trand.get
  let tterm ← st.tterm.get
  let vterm ← st.sat.vterm.get
  let vtid ← st.vtid.get
  let sides (i : Nat) : Nat × Nat := (trand[trator[i]!.toNat]!.toNat, trand[i]!.toNat)
  let ends := (atoms.map fun (v, b) =>
    let i := vtid[v]!
    if b && is_eq vterm[v]! then sides i else (i, if b then tt else ff)).toArray
  let atomArr := atoms.toArray
  let n ← st.nterms.get
  let m : Merging σ := {
    active := ← ST.mkRef (Array.replicate n false), uf := ← ST.mkRef (Array.range n)
    size := ← ST.mkRef (Array.replicate n 1), uses := ← ST.mkRef (Array.replicate n [])
    sigs := ← ST.mkRef {}, parent := ← ST.mkRef (Array.replicate n (-1))
    label := ← ST.mkRef (Array.replicate n (-1)), trator, trand }
  let is_diseq (i : Nat) : Bool :=
    let (v, b) := atomArr[i]!
    !b && is_eq vterm[v]!
  activate m tt
  activate m ff
  for (a, b) in ends do
    activate m a
    activate m b
  let extras : Array (Nat × Nat × Thm) ← if bargs.isEmpty then pure #[] else Sat.hol st.hol do
    let l1 ← if negs then
        pure [(tnt, ff, ← pth_nt), (tnf, tt, ← pth_nf)]
      else pure []
    let l2 ← atoms.filterMapM fun (v, b) => do
      let tm := vterm[v]!
      if !is_eq tm then return none else
      let e := vtid[v]!
      if !bargs.elem e then return none
      else if b then return some (e, tt, ← EQT_INTRO (ASSUME tm))
      else return some (e, ff, ← EQF_INTRO (ASSUME (neg tm)))
    return (l1 ++ l2).toArray
  for (a, b, _) in extras do
    activate m a
    activate m b
  for h : i in [0 : ends.size] do
    let (a, b) := ends[i]'h.upper
    if a != b && !is_diseq i then merge m [(a, b, Int.ofNat i)]
  for h : k in [0 : extras.size] do
    let (a, b, _) := extras[k]'h.upper
    merge m [(a, b, -2 - Int.ofNat k)]
  let active ← m.active.get
  let mut root : Array Nat := Array.emptyWithCapacity n
  for i in [0 : n] do
    root := root.push (← smt_cc.find m i)
  let forest : SmtForest := {
    parent := ← m.parent.get, label := ← m.label.get, trator, trand, tterm, vterm
    atoms := atomArr, ends, extras }
  let memo ← ST.mkRef (Array.replicate n none)
  let rt := root[tt]!
  let rf := root[ff]!
  let open_bools := (setify compare boolargs).filterMap fun i =>
    if active[i]! && root[i]! != rt && root[i]! != rf then some tterm[i]! else none
  let contr ← if rt = rf then
      run st.hol memo do
        let th ← explain forest tt ff
        return [← (EQ_MP th TRUTH : HolM Thm)]
    else do
      let bad := (List.range ends.size).find? fun i => is_diseq i &&
        (let (a, b) := sides vtid[atomArr[i]!.1]!; root[a]! = root[b]!)
      match bad with
      | none => pure []
      | some i =>
        let tm := vterm[atomArr[i]!.1]!
        let (a, b) := sides vtid[atomArr[i]!.1]!
        if a = b then Sat.hol st.hol do
          return [← EQ_MP (EQF_INTRO (ASSUME (neg tm))) (REFL (lhand tm))]
        else
          -- The equations a = m1, m1 = m2, ..., mk = b along the path show a = b.  Return this
          -- as a sequence of steps a = m(j-1), m(j-1) = m(j) |- a = m(j), so that the
          -- intermediate equations a = m(j) become available to the SAT solver in later
          -- refutations
          run st.hol memo do
            let ths ← chain forest a b
            match ths with
            | [] => (failwith "hd" : HolM (List Thm))
            | [th1] => return [th1]
            | th1 :: ths =>
              let mut prev := th1
              let mut acc := []
              for th in ths do
                let th' ← (TRANS prev th : HolM Thm)
                acc := th' :: acc
                prev ← (ASSUME (concl th') : HolM Thm)
              return acc
  let classes : Thunk (Array (List Nat)) := .mk fun _ =>
    n.fold (init := Array.replicate n []) fun k _ c =>
      let i := n - 1 - k
      if active[i]! then c.modify root[i]! (i :: ·) else c
  return { forest, memo, root, active, classes, contr, open_bools }

namespace SmtCC
variable {σ : Type}

private def lookup (st : SmtState σ) (c : SmtCC σ) (tm : Term) : SatM σ (Option Nat) := do
  let some i ← smt_tid_old st tm | return none
  return if i < c.active.size && c.active[i]! then some i else none

/-- The representative of the class of a term, as a function, for the tables of terms as they
are now -/
def rep (st : SmtState σ) (c : SmtCC σ) : SatM σ (Term → Term) := do
  let tids ← st.tids.get
  let leaves ← st.leaves.get
  let combs ← st.combs.get
  let rec tid (tm : Term) : Option Nat :=
    match tids[tm]? with
    | some k => some k
    | none => match tm with
      | .comb f x =>
        if isNumeralConst f then leaves[tm]? else do
          let i ← tid f
          let j ← tid x
          combs[(i, j)]?
      | _ => leaves[sat_alpha tm]?
  return fun tm => match tid tm with
    | some i => if i < c.active.size && c.active[i]! then c.forest.tterm[c.root[i]!]! else tm
    | none => tm

def prove_eq (st : SmtState σ) (c : SmtCC σ) (l r : Term) : SatM σ Thm := do
  let some a ← lookup st c l | throw "smt_cc: prove_eq"
  let some b ← lookup st c r | throw "smt_cc: prove_eq"
  if c.find a = c.find b then smt_cc.run st.hol c.memo (smt_cc.explain c.forest a b)
  else throw "smt_cc: prove_eq"

end SmtCC

/-! ### Quantifiers

A quantified formula is just an atom to the SAT solver, and is dealt with according to the
value it is given.  One that needs a witness, i.e. `?x. P[x]` when true or `!x. P[x]` when
false, gets a new variable `v` for it and the assumption `(?x. P[x]) ==> P[v]` or respectively
`~(!x. P[x]) ==> ~P[v]`; since the corresponding `|- ?v. ...` is a theorem, the assumption can be
removed from the final result by `CHOOSE`. -/

hol_thm SMT_WITNESS.pth_ex := prove
   (hol!`!P:A->bool. ?y. (?) P ==> P y`,
    GEN_TAC THEN
    GEN_REWRITE_TAC (BINDER_CONV ∘ LAND_CONV ∘ RAND_CONV) [GSYM ETA_AX] THEN
    MESON_TAC [])
hol_thm SMT_WITNESS.pth_all := prove
   (hol!`!P:A->bool. ?y. ~((!) P) ==> ~P y`,
    GEN_TAC THEN
    GEN_REWRITE_TAC (BINDER_CONV ∘ LAND_CONV ∘ RAND_CONV ∘ RAND_CONV)
     [GSYM ETA_AX] THEN
    MESON_TAC [])
hol_thm SMT_WITNESS.pth_neg := UNDISCH (TAUT hol!`(p <=> F) ==> ~p`)

/-- The variable with the existence theorem, the literal, and the theorem -/
def SMT_WITNESS (tm : Term) : GvM ((Term × Thm) × (Term × Thm)) := do
  let abs ← (rand tm : HolM Term)
  let eth : Thm ← (if is_exists tm then
      CONV_RULE (BINDER_CONV (RAND_CONV BETA_CONV)) (ISPEC abs SMT_WITNESS.pth_ex)
    else CONV_RULE (BINDER_CONV (RAND_CONV (RAND_CONV BETA_CONV)))
      (ISPEC abs SMT_WITNESS.pth_all) : HolM Thm)
  let (y, bod) ← (dest_exists (concl eth) : HolM _)
  let v ← gv (type_of y)
  let ath ← (do ASSUME (← vsubst [(v, y)] bod) : HolM Thm)
  if is_exists tm then return ((v, eth), (tm, ← (UNDISCH ath : HolM Thm)))
  else return ((v, eth), (neg tm,
    ← (MP ath (INST [(tm, hol!`p:bool`)] SMT_WITNESS.pth_neg) : HolM Thm)))

hol_step freeze_net "SMT_BODY" [NOT_EXISTS_THM]

namespace SMT_BODY
partial def conv : TermConv := fun tm => do
  (← FROZEN_REWRITE_CONV "SMT_BODY" I THENC TRY_CONV (BINDER_CONV conv)) tm
end SMT_BODY

/-- The other case, `!x. P[x]` when true or `?x. P[x]` when false, calls for instances.
Starting from the literal, this gives a theorem with the body as conclusion and new
variables for all the outer quantified variables. -/
def SMT_BODY (tm : Term) : GvM (List Term × Thm) := do
  let th : Thm ← (if is_neg tm then CONV_RULE SMT_BODY.conv (ASSUME tm) else ASSUME tm : HolM Thm)
  let vs ← (strip_forall (concl th)).1.mapM fun v => gv (type_of v)
  return (vs, ← (SPECL vs th : HolM Thm))

/-! ### Skolem functions

An instance of that body may contain `?y. Q[ts,y]` where the body has `?y. Q[xs,y]`, with
`xs` the variables bound above it, and if true this needs a witness in its turn (likewise
`!y. Q[ts,y]` if false).  It is better that this be `f ts` for a new variable `f` than another
variable, so that instances with equal `ts` have the same witness.  So for each such
subformula of the body that may need a witness, this makes a rule: `xs` with
`(?y. Q[xs,y]) <=> Q[xs,f xs]`, or in the other case `(!y. Q[xs,y]) <=> Q[xs,f xs]`, as a
theorem.  Its hypothesis is that statement for all `xs`, which is true for some `f`: `f` with
that theorem is returned too, for use at the end as with `SMT_WITNESS`.  Subformulas of
`Q[xs,f xs]` are treated likewise. -/

/-- A name by which to look for a rule that might apply to a formula, or `""` if there is
none. -/
def smt_rule_key (vs : List Term) (tm : Term) : String :=
  match tm with
  | .comb (.const "!" _) (.abs x ty p) | .comb (.const "?" _) (.abs x ty p) =>
    smt_rule_key (.var x ty :: vs) p
  | .comb (.const "~" _) p => smt_rule_key vs p
  | .comb (.comb (.const "/\\" _) p) _ | .comb (.comb (.const "\\/" _) p) _
  | .comb (.comb (.const "==>" _) p) _ => smt_rule_key vs p
  | _ => match head tm with
    | .const s _ => s
    | v@(.var s _) => if !mem v vs then s else ""
    | _ => ""

hol_thm SMT_SKOLEM.pth_ex := prove
   (hol!`!P:A->bool. (?) P <=> P((@) P)`,
    GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV ∘ RAND_CONV) [GSYM ETA_AX] THEN
    MESON_TAC [SELECT_AX])
hol_step freeze_net "SMT_SKOLEM.pth_all"
  [prove (hol!`!P:A->bool. (!x. P x) <=> ~(?x. ~P x)`, MESON_TAC [])]
hol_step freeze_net "SMT_SKOLEM.pth_neg" [TAUT hol!`~ ~p <=> p`]

namespace SMT_SKOLEM

abbrev Rules := List (String × List Term × Thm)
abbrev Skolems := List (Term × Thm)

def skolem (scope : List Term) (tm : Term) : StateT (Rules × Skolems) GvM Thm := do
  let (y, q) ← (dest_exists tm : HolM _)
  let xs := scope.filter (vfree_in · tm)
  let lam ← (do list_mk_abs (xs, ← mk_select (y, q)) : HolM Term)
  let f ← (gv (type_of lam) : GvM Term)
  let (th, sk) ← (do
    let prop ← list_mk_forall (xs, ← mk_eq (tm, ← vsubst [(← list_mk_comb (f, xs), y)] q))
    -- |- tm <=> Q[xs,lam xs], and so |- ?f. prop
    let eth ← CONV_RULE
      (RAND_CONV (BETA_CONV THENC SUBS_CONV [SYM (RIGHT_BETAS xs (REFL lam))]))
      (ISPEC (rand tm) SMT_SKOLEM.pth_ex)
    let ex ← EXISTS (mk_exists (f, prop), lam) (GENL xs eth)
    return (← SPECL xs (ASSUME prop), ex) : HolM (Thm × Thm))
  modify fun (rules, sks) => (rules, (f, sk) :: sks)
  return th

/-- `sign` is 1 where the formula is to be true, -1 where false, and 0 where it may be either;
`scope` lists the variables bound so far. -/
partial def walk (sign : Int) (scope : List Term) (tm : Term) :
    StateT (Rules × Skolems) GvM Unit := do
  let quant (isAll : Bool) (x p : Term) : StateT (Rules × Skolems) GvM Unit := do
    -- Instantiated if its value is d, when the body has that value too, and given a witness
    -- if -d
    let d : Int := if isAll then 1 else -1
    if sign != -d then walk d (union [x] scope) p
    if sign != d then
      let eq : Thm ← if !isAll then skolem scope tm else do
        let th1 ← (apply_conv (FROZEN_REWRITE_CONV "SMT_SKOLEM.pth_all" I) tm : HolM Thm)
        let tm1 ← (rand (concl th1) : HolM Term)
        let sk ← skolem scope (← (rand tm1 : HolM Term))
        (do let th2 ← TRANS th1 (AP_TERM (rator tm1) sk)
            TRANS th2 (apply_conv (FROZEN_REWRITE_CONV "SMT_SKOLEM.pth_neg" I) (rand (concl th2)))
          : HolM Thm)
      let xs := scope.filter (vfree_in · tm)
      modify fun (rules, sks) => ((smt_rule_key xs tm, xs, eq) :: rules, sks)
      walk (-d) scope (← (rand (concl eq) : HolM Term))
  match tm with
  | .comb (.const "~" _) p => walk (-sign) scope p
  | .comb (.comb (.const "/\\" _) p) q | .comb (.comb (.const "\\/" _) p) q =>
    walk sign scope p
    walk sign scope q
  | .comb (.comb (.const "==>" _) p) q =>
    walk (-sign) scope p
    walk sign scope q
  | .comb (.comb (.const "=" (.fn .bool _)) p) q =>
    walk 0 scope p
    walk 0 scope q
  | .comb (.const "!" _) (.abs x ty p) => quant true (.var x ty) p
  | .comb (.const "?" _) (.abs x ty p) => quant false (.var x ty) p
  | _ => return

end SMT_SKOLEM

def SMT_SKOLEM (vs : List Term) (th : Thm) :
    GvM (List (String × List Term × Thm) × List (Term × Thm)) := do
  return (← (SMT_SKOLEM.walk 1 vs (concl th)).run ([], [])).2

/-! ### Patterns -/

private def logicalOps : List String := ["/\\", "\\/", "==>", "~", "!", "?", "?!"]

namespace smt_patterns
partial def pats (vs bvs : List Term) (tm : Term) (acc : List Term) : List Term :=
  match tm with
  | .abs x ty b => pats vs (.var x ty :: bvs) b acc
  | .comb .. =>
    let (h, args) := strip_comb tm
    let acc' := itlist (pats vs bvs) (h :: args) acc
    let ok := match h with
      | .const c _ => !logicalOps.elem c
      | .var .. => !mem h bvs
      | _ => false
    if ok && (vs.isEmpty || vs.any (vfree_in · tm)) && !bvs.any (vfree_in · tm)
    then insert tm acc' else acc'
  | _ => acc
end smt_patterns

/-- Subterms of `tm` usable as patterns to match so as to find values for the variables `vs`:
applications of some function other than a logical one that involve those variables, and no
variables bound inside `tm`.  The function may itself be one of the variables, but such a
pattern is only of use once another pattern has given a value to that variable. -/
def smt_patterns (vs : List Term) (tm : Term) : List Term := smt_patterns.pats vs [] tm []

/-- Does the variable `v` occur in `tm` only as a function applied to arguments?  Such a
variable stands for a predicate or the like, and it may need to be given a formula of the
problem as its value (see `smt_instances`). -/
def smt_applied (v : Term) (tm : Term) : Bool :=
  match tm with
  | .comb f x => x != v && smt_applied v x && (f == v || smt_applied v f)
  | .abs _ _ b => smt_applied v b
  | _ => true

def isFunTy : Ty → Bool
  | .fn .. => true
  | _ => false

def smt_quant (poly : Bool) (th : Thm) (vs : List Term) : SmtQuant where
  qvars := vs
  qthm := th
  qpats := smt_patterns vs (concl th)
  qfuns := vs.filter fun v => isFunTy (type_of v) && smt_applied v (concl th)
  qpoly := poly
  qenum := !poly

/-- Choose patterns to cover the variables `need`: if possible every minimal single pattern
that contains them all, each of them a way of finding instances; otherwise one set of
patterns that covers as many as possible.  Some patterns are used only if nothing else will
do in either case, and then not one that has a larger instance among them: with `m < n` as a
pattern for `|- m < SUC n <=> m = n \/ m < n` each instance would give rise to another.  These
are the equations, and for the default lemmas (`strict`) also the applications of functions
that theory solvers interpret, as listed in `smt_interpreted`, which would otherwise match
far too much.  For the formulas of the problem and the theorems given to `SMT` such a pattern
is as good a guide to the instances wanted as any other, provided again that it has no
larger instance.  The interpreted functions that are commutative are listed in
`smt_commutative`. -/
def smt_triggers (strict : Bool) (pats need : List Term) : HolM (List (List Term)) := do
  let singles (pats : List Term) : List (List Term) :=
    let l := pats.filter fun p => !mem (head p) need && subset need (frees p)
    (l.filter fun p => !l.any fun p' => p' != p && free_in p' p).map fun p => [p]
  let several (pats : List Term) : List (List Term) × List Term :=
    let rec greedy (fuel : Nat) (left acc : List Term) : List Term × List Term :=
      let score (p : Term) : Nat :=
        if mem (head p) left then 0 else (intersect (frees p) left).length
      match fuel, left, pats with
      | _, [], _ | _, _, [] | 0, _, _ => (acc.reverse, left)
      | fuel + 1, _, p0 :: _ =>
        let best := itlist (fun p b => if score p > score b then p else b) pats p0
        if score best = 0 then (acc.reverse, left)
        else greedy fuel (subtract left (frees best)) (best :: acc)
    let (ps, left) := greedy need.length need []
    (if ps.isEmpty then [] else [ps], left)
  let matches_ (p q : Term) : HolM Bool := can (term_match (subtract (frees p) need) p q)
  let grows (p : Term) : HolM Bool :=
    pats.anyM fun q => do return (← matches_ p q) && !(← matches_ q p)
  let interpreted := (← get).smt_interpreted
  let plain ← pats.filterM fun p => do
    match head p with
    | .const "=" _ => return false
    | .const c _ => if interpreted.elem c then return !strict && !(← grows p) else return true
    | _ => return true
  match singles plain with
  | ts@(_ :: _) => return ts
  | [] =>
    let rest ← pats.filterM fun p => return !(← grows p)
    match singles rest with
    | ts@(_ :: _) => return ts
    | [] =>
      let (ts, left) := several plain
      if !ts.isEmpty && left.isEmpty then return ts else
      let (ts', left') := several rest
      return if ts.isEmpty || left'.length < left.length then ts' else ts

/-! ### Routine simplification applied to all formulas before they are used

To start with it is beta-reduction, expansion of unique existence, and removal of truth
values.  More is added as theories are set up: rewrite rules by `extend_smt_rewrites`, and
conversions, each with a pattern for the terms it applies to, by `extend_smt_convs`.  The
constants of a type, such as numerals, are declared by `extend_smt_values`, which is given a
function that recognizes them and conversions that evaluate functions applied to them,
e.g. `7 MOD 2`. -/

def smt_value [b : BasicConvs] : HolM (Term → Bool) := return b.isValue (← get).smt_values

/-- What `smt_inert` needs to know -/
structure SmtInert where
  value : Term → Bool
  heads : List String
  ops : List String

/-- Says of a term that putting it for a variable in a formula that is simplified already
gives nothing to do: it is not an abstraction or a value, and not headed by a constant
that heads an argument in the pattern of some rule, nor is it a function headed by one that
heads such a pattern. -/
def SmtInert.smt_inert (s : SmtInert) (tm : Term) : Bool :=
  !(is_abs tm || s.value tm) &&
  match head tm with
  | .const c _ => !(s.heads.elem c || s.ops.elem c && isFunTy (type_of tm))
  | _ => true

namespace extend_smt_convs

partial def inner (tm : Term) (heads : List String) : List String :=
  let (h, args) := strip_comb tm
  let heads := match h with
    | .const c _ => insert c heads
    | _ => heads
  args.foldl (fun heads t => inner t heads) heads

/-- Enter a conversion in the net, with its pattern. -/
def add (pat : Term) (conv : Gconv) : HolM Unit := modify fun st =>
  let (h, args) := strip_comb pat
  { st with
    smt_simp_ops := match h with
      | .const c _ => insert c st.smt_simp_ops
      | _ => st.smt_simp_ops
    smt_simp_heads := args.foldl (fun heads t => inner t heads) st.smt_simp_heads
    smt_simp_net := (enterGconv [] (pat, (2, conv)) { net := st.smt_simp_net }).net }

end extend_smt_convs

/-- `extend_smt_convs [(name, pattern)]`, for conversions with these names in the current
instance of `BasicConvs`. -/
def extend_smt_convs [BasicConvs] (convs : List (String × HolM Term)) : HolM Unit := do
  for (name, pat) in convs do
    check_conv name
    extend_smt_convs.add (← pat) (.named name)

def extend_smt_rewrites (ths : List (HolM Thm)) : HolM Unit := do
  for th in ← itlistM (fun th => mk_rewrites false th) (← runAll ths) [] do
    extend_smt_convs.add (← lhand (concl th)) (.rewr (← prepMatch false lhs th))

/-- `extend_smt_values recognizer convs`, with names in the current instance of `BasicConvs`: the
recognizer was added by `BasicConvs.extendValue`. -/
def extend_smt_values [b : BasicConvs] (recognizer : String)
    (convs : List (String × HolM Term)) : HolM Unit := do
  if (b.value? recognizer).isNone then
    failwith s!"no instance of BasicConvs has the value {recognizer}"
  modify fun st => { st with
    smt_values := recognizer :: st.smt_values.filter (· != recognizer) }
  for (name, pat) in convs do
    check_conv name
    extend_smt_convs.add (← pat) (.valued name)

instance : BasicConvs := BasicConvs.extend inferInstance "BETA_CONV" BETA_CONV
hol_step extend_smt_convs [("BETA_CONV", hol!`(\x:A. s:B) t`)]

hol_step extend_smt_rewrites [EXISTS_UNIQUE_THM, SAT_TRUTH_CLAUSES, COND_CLAUSES]

private def simpNet [b : BasicConvs] : HolM ConvNet :=
  return { net := (← get).smt_simp_net, basic := b }

def SMT_SIMP_CONV [BasicConvs] : Conv := do TOP_DEPTH_CONV (REWRITES_CONV (← simpNet))

namespace SMT_SIMP_AT_CONV

/-- `none` if `tm` has none of the terms in it -/
partial def around (conv : TermConv) (tms : List Term) (tm : Term) : HolM (Option Thm) := do
  if mem tm tms then return some (← REFL tm) else
  let th? : Option Thm ← match tm with
    | .comb f x => do
      match ← around conv tms f with
      | some th => match ← around conv tms x with
        | some th' => some <$> MK_COMB (th, th')
        | none => some <$> MK_COMB (th, REFL x)
      | none => match ← around conv tms x with
        | some th' => some <$> AP_TERM f th'
        | none => pure none
    | .abs x ty b => do
      match ← around conv tms b with
      | some th => some <$> ABS (.var x ty : Term) th
      | none => pure none
    | _ => pure none
  let some th := th? | return none
  return some (← TRANS th (apply_conv (TRY_CONV conv) (rand (concl th))))

end SMT_SIMP_AT_CONV

/-- For a term in which only the subterms containing a term of the list given can need any
simplification, as when those terms have been put for variables in a formula that was
simplified already: the rest of it is not looked at. -/
def SMT_SIMP_AT_CONV [BasicConvs] (tms : List Term) : Conv := do
  let net ← simpNet
  let conv ← REWRITES_CONV net THENC SMT_SIMP_CONV
  return fun tm => do
    match ← attempt? (SMT_SIMP_AT_CONV.around conv tms tm) with
    | some (some th) => return th
    | _ => REFL tm

/-! ### The one-point rule

A formula such as `!y. (?x. y = f x /\ P x) ==> Q y` is of little use as it stands: the
instances wanted have terms `f a` for `y`, which need not occur anywhere.  But it is
equivalent to `!x. P x ==> Q (f x)`.  Given a theorem with the variables `vs` to be
instantiated, this returns such consequences of it.  For each clause of the formula (the two
directions of an equivalence count separately), the quantifiers that range over the clause
are brought to the front: universal ones where the formula is to be true, existential ones
where false.  Then a variable that a hypothesis of the clause equates to a term is replaced
by that term.  The clauses where this does nothing are left out, as are those it makes
trivial. -/

hol_step freeze_net "SMT_UNWIND.pos_conv"
   [LEFT_IMP_EXISTS_THM, RIGHT_IMP_FORALL_THM, LEFT_OR_FORALL_THM,
    RIGHT_OR_FORALL_THM, NOT_EXISTS_THM]
hol_step freeze_net "SMT_UNWIND.neg_conv"
   [LEFT_AND_EXISTS_THM, RIGHT_AND_EXISTS_THM, NOT_FORALL_THM]
hol_step freeze_net "SMT_UNWIND.refl_conv" [REFL_CLAUSE]

namespace SMT_UNWIND

def pos_conv : Conv := FROZEN_REWRITE_CONV "SMT_UNWIND.pos_conv" I
def neg_conv : Conv := FROZEN_REWRITE_CONV "SMT_UNWIND.neg_conv" I

partial def pull (conv : Conv) : TermConv := fun tm => do
  (← TRY_CONV (conv THENC BINDER_CONV (pull conv))) tm

mutual
partial def pos : TermConv := fun tm => do
  match tm with
  | .comb (.const "!" _) (.abs ..) => (← BINDER_CONV pos) tm
  | .comb (.comb (.const "==>" _) _) _ =>
    (← COMB2_CONV (RAND_CONV neg) pos THENC pull pos_conv) tm
  | .comb (.comb (.const "\\/" _) _) _ => (← BINOP_CONV pos THENC pull pos_conv) tm
  | .comb (.const "~" _) _ => (← RAND_CONV neg THENC pull pos_conv) tm
  | _ => REFL tm
partial def neg : TermConv := fun tm => do
  match tm with
  | .comb (.const "?" _) (.abs ..) => (← BINDER_CONV neg) tm
  | .comb (.comb (.const "/\\" _) _) _ => (← BINOP_CONV neg THENC pull neg_conv) tm
  | .comb (.const "~" _) _ => (← RAND_CONV pos THENC pull neg_conv) tm
  | _ => REFL tm
end

/-- Whether there is anything to do: a hypothesis that equates a variable to a term, in a
formula that is to be true or false according to `sign` -/
def scan (sign : Bool) (vs : List Term) (tm : Term) : Bool :=
  match tm with
  | .comb (.const "~" _) p => scan (!sign) vs p
  | .comb (.comb (.const "==>" _) p) q => sign && (scan false vs p || scan true vs q)
  | .comb (.comb (.const "\\/" _) p) q => sign && (scan true vs p || scan true vs q)
  | .comb (.comb (.const "/\\" _) p) q => !sign && (scan false vs p || scan false vs q)
  | .comb (.const "!" _) (.abs x ty p) => sign && scan sign (.var x ty :: vs) p
  | .comb (.const "?" _) (.abs x ty p) => !sign && scan sign (.var x ty :: vs) p
  | .comb (.comb (.const "=" _) l) r =>
    !sign && (mem l vs && !vfree_in l r || mem r vs && !vfree_in r l)
  | _ => false

def top (vs : List Term) (tm : Term) : Bool :=
  match tm with
  | .comb (.comb (.const "/\\" _) p) q => top vs p || top vs q
  | .comb (.comb (.const "=" (.fn .bool _)) p) q =>
    scan false vs p || scan true vs q || scan false vs q || scan true vs p
  | _ => scan true vs tm

partial def views (th : Thm) : HolM (List Thm) := do
  let tm := concl th
  if is_conj tm then return (← views (← CONJUNCT1 th)) ++ (← views (← CONJUNCT2 th))
  else if is_iff tm then
    let (th1, th2) ← EQ_IMP_RULE th
    return [th1, th2]
  else return [th]

partial def unwind (vs : List Term) (th : Thm) : HolM (List Term × Thm) := do
  let eq? : Option (Term × Term) := (sat_disjuncts (concl th)).findSome? fun
    | .comb (.const "~" _) (.comb (.comb (.const "=" _) a) b) =>
      if mem a vs && !vfree_in a b then some (a, b)
      else if mem b vs && !vfree_in b a then some (b, a)
      else none
    | _ => none
  match eq? with
  | some ((x : Term), (t : Term)) => unwind (subtract vs [x]) (← INST [(t, x)] th)
  | none => return (vs, th)

end SMT_UNWIND

open SMT_UNWIND in
def SMT_UNWIND [BasicConvs] (vs : List Term) (th : Thm) : GvM (List Thm) := do
  if !top vs (concl th) then return [] else
  -- the variables are numbered from the last clause to the first
  (← (views th : HolM _)).foldrM (init := []) fun th acc => do
    let some th1 ← (attempt? (CONV_RULE SMT_UNWIND.pos th) : HolM _) | return acc
    let ys ← (strip_forall (concl th1)).1.mapM fun v => gv (type_of v)
    let r : HolM (Option Thm) := do
      let p ← unwind (vs ++ ys) (← SPECL ys th1)
      let vs' : List Term := p.1
      let th2 := p.2
      if vs'.length = vs.length + ys.length then return none else
      let th3 ← CONV_RULE
        (FROZEN_REWRITE_CONV "SMT_UNWIND.refl_conv" ONCE_DEPTH_CONV THENC SMT_SIMP_CONV) th2
      if concl th3 == tTm then return none else
      let ws := vs'.filter fun v => vfree_in v (concl th3)
      return some (← GENL ws th3)
    match ← (attempt? r : HolM _) with
    | some (some th) => return th :: acc
    | _ => return acc

/-! ### Types that can get new terms as instances are made

An instance of a formula has a new term for each subterm containing a quantified variable,
and new witnesses for any quantifier inside it that needs them.  So this notes the types of
all such things, for a formula under a quantifier that is to be instantiated; `sign` is 1 if
the formula is to be true, -1 if false, and 0 if it could be either.

For a variable of any other type the terms of the original problem are the only possible
instances, and so it suffices to try them all. -/

partial def smt_growth (bvs : List Term) (sign : Int) (tm : Term) (growing : List Ty) :
    List Ty :=
  match tm with
  | .comb (.const "~" _) a => smt_growth bvs (-sign) a growing
  | .comb (.comb (.const "/\\" _) a) b | .comb (.comb (.const "\\/" _) a) b =>
    smt_growth bvs sign b (smt_growth bvs sign a growing)
  | .comb (.comb (.const "==>" _) a) b =>
    smt_growth bvs sign b (smt_growth bvs (-sign) a growing)
  | .comb (.const "!" _) (.abs x ty b) =>
    smt_growth (.var x ty :: bvs) sign b (if sign ≤ 0 then insert ty growing else growing)
  | .comb (.const "?" _) (.abs x ty b) =>
    smt_growth (.var x ty :: bvs) sign b (if sign ≥ 0 then insert ty growing else growing)
  | .abs x ty b => smt_growth (.var x ty :: bvs) 0 b growing
  | .comb f x =>
    let growing := if bvs.any (vfree_in · tm) then insert (type_of tm) growing else growing
    smt_growth bvs 0 x (smt_growth bvs 0 f growing)
  | _ => growing

/-- OCaml's `compare` on instantiations of types -/
def compare_tyinst : TyInst → TyInst → Ordering
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | p :: l, q :: m =>
    ((compare_type p.1 q.1).then (compare_type p.2 q.2)).then (compare_tyinst l m)

private def comparePair (p q : Ty × Ty) : Ordering :=
  (compare_type p.1 q.1).then (compare_type p.2 q.2)

private def nontrivial (tyin : TyInst) : TyInst := tyin.filter fun (x, y) => x != y

/-- For a lemma with type variables: the ways of instantiating them that give its constants
types with which they occur in the problem (constants that do not occur say nothing; `[[]]`
if nothing is learnt). -/
def smt_tyseeds {σ : Type} (st : SmtState σ) (q : SmtQuant) : SatM σ (List TyInst) := do
  let logical := logicalOps ++ ["COND", "=", "@"]
  let consts := setify compare_term <| find_terms (fun
    | .const c ty => !(tyvars ty).isEmpty && !logical.elem c
    | _ => false) (concl q.qthm)
  let leaves ← st.leafOrder.get
  return consts.foldr (init := [[]]) fun c seeds =>
    match c with
    | .const name ty =>
      let occs := leaves.fold (b := []) fun (tm, _) acc =>
        match tm with
        | .const name' ty' => if name' == name then insert ty' acc else acc
        | _ => acc
      let seeds' := setify compare_tyinst <| seeds.flatMap fun tyin =>
        occs.filterMap fun ty' => type_match? ty ty' tyin
      if seeds'.isEmpty || seeds'.length > 16 then seeds else seeds'
    | _ => seeds

/-- A formula seen as a conjunction of clauses, each a list of literals: an equivalence
counts as two implications. -/
def smt_views (tm : Term) : List (List Term) :=
  match tm with
  | .comb (.comb (.const "/\\" _) p) q => smt_views p ++ smt_views q
  | .comb (.comb (.const "=" (.fn .bool _)) p) q =>
    [sat_disjuncts (imp p q), sat_disjuncts (imp q p)]
  | _ => [sat_disjuncts tm]

/-! ### Instances

Find instances of a quantified formula or lemma, calling `found` on each new one with its
generation and the instantiated theorem.  Variables whose types cannot get new terms are
given every term of that type in turn.  The others are found by matching patterns against
the terms in the table of generation below the current bound.  The matching is modulo the
current congruence closure: a subterm of the pattern may match any member of the class of
the corresponding subterm.  If there are no patterns such variables are instead given
every term of their type.

The function `truth` gives the value of a formula in the assignment (1 true, -1 false, 0 not
settled).  An instance that is already true is not produced, since it would change nothing
(it is found again in a later round if it is no longer true then), and a partial match is
given up as soon as it makes true one literal of the formula seen as a clause.

If `exhaust` is set, for the last resort, the patterns are instead the hypotheses of that
clause, and the variables they leave are given the terms of the original problem; this is
done only for the formulas of the problem and the theorems given to `SMT` (`qenum`), also when
the latter have type variables, which are then instantiated to fit the terms, starting from
the types at which their constants occur.  There a variable that a hypothesis equates to a
term is given that term, a variable of a function type may also be given a function that is
applied in the problem, and a variable with no candidate at all gets a term made up for the
purpose.  A variable that the formula uses only as a function may then be given the body of a
quantified formula of the original problem as well: so `P` in an induction scheme gets
`\n. Q[n]` where `!n. Q[n]` is to be proved. -/

namespace smt_instances
variable {σ : Type}

/-- The arguments of the functions below that do not change -/
structure Ctx (σ : Type) where
  st : SmtState σ
  cc : SmtCC σ
  truth : Term → SatM σ Int
  exhaust : Bool
  owner : Int
  q : SmtQuant
  found : Nat → Thm → SatM σ Unit
  /-- the variables whose types cannot get new terms, or have only two -/
  fixed : Term → Bool
  interpreted : List String
  commutative : List String
  inert : SmtInert
  smt_depth : Nat
  budget : ST.Ref σ Int
  lits : List (Term × List Term)
  hfix : List Term

/-- An instantiation of variables by numbers of terms, and of types -/
abbrev Env := List (Term × Nat) × TyInst

private def logicalOps' : List String := logicalOps ++ ["COND"]

variable (c : Ctx σ)

/-- In the last resort only terms of the original problem are tried, one for each class. -/
def first (tgen : Array Nat) (i : Nat) : Bool :=
  tgen[i]! = 0 && (c.cc.members i).all fun j => tgen[j]! > 0 || j ≥ i

/-- For a variable of a function type the functions applied in the problem are candidates in
the last resort, though they are not terms of it in their own right: with the type
instantiations that fit. -/
def operators (ty : Ty) (tyin : TyInst) : SatM σ (List (Nat × TyInst)) := do
  if !isFunTy ty then return [] else
  let tused ← c.st.tused.get
  let tgen ← c.st.tgen.get
  let fits (k : Nat) (ty' : Ty) (acc : List (Nat × TyInst)) : List (Nat × TyInst) :=
    if c.q.qpoly then
      match type_match? ty ty' tyin with
      | some tyin' => (k, tyin') :: acc
      | none => acc
    else if ty' == ty then (k, tyin) :: acc else acc
  return (← c.st.leafOrder.get).fold (b := []) fun (tm, k) acc =>
    if tused[k]! || tgen[k]! > 0 then acc else
    match tm with
    | .const s ty' =>
      if logicalOps'.elem s || s == "=" || s == "@" || c.interpreted.elem s then acc
      else fits k ty' acc
    | .var _ ty' => fits k ty' acc
    | _ => acc

/-- The bodies of the quantified formulas of the original problem, by type: for a variable
used only as a function, in the last resort -/
def bodies (v : Term) : SatM σ (List (Ty × List Nat)) := do
  if c.exhaust && mem v c.q.qfuns then
    let tgen ← c.st.tgen.get
    let binders ← c.st.binders.get
    return (← c.st.bindersOrder.get).fold (b := []) fun ty acc =>
      (ty, (binders.getD ty []).filter fun i => tgen[i]! = 0) :: acc
  else return []

def all_of (v : Term) : SatM σ (List Nat) := do
  let st := c.st
  let ty := type_of v
  if ty == bool_ty then return [← smt_tid st tTm, ← smt_tid st fTm] else
  let l := (← st.bytype.get).getD ty []
  let ops1 ← if c.fixed v || c.exhaust then pure ((← operators c ty []).map (·.1)) else pure []
  let ops := ops1 ++ ((← bodies c v).lookup ty).getD []
  let made_up : SatM σ (List Nat) := do return [← smt_tid st (← smt_genvar st ty)]
  -- A type is not empty: if there is no term of it, make one up, unless instances may be
  -- found by matching and bring terms with them
  if l.isEmpty && ops.isEmpty && (c.fixed v || c.exhaust) then made_up
  else if c.fixed v then return l ++ ops
  else if c.exhaust then
    let l' ← do
      let tgen ← st.tgen.get
      pure (l.filter (first c tgen) ++ ops)
    if l'.isEmpty then made_up else return l'
  else
    let depth ← st.depth.get
    let l' ← do
      let tgen ← st.tgen.get
      pure (l.filter fun i => tgen[i]! < depth)
    if l'.length < l.length then st.postponed.set true
    return l'

/-- The terms that a variable may be given, each with the instantiation of types: for a lemma
with type variables, any term of a type that is an instance of the variable's -/
def candidates (v : Term) (tyin : TyInst) : SatM σ (List (Nat × TyInst)) := do
  if !c.q.qpoly then return (← all_of c v).map fun i => (i, tyin) else
  let ty := type_of v
  let l1 ← do
    let tgen ← c.st.tgen.get
    let bytype ← c.st.bytype.get
    let l := (← c.st.bytypeOrder.get).fold (fun ty' acc =>
      match type_match? ty ty' tyin with
      | some tyin' => (bytype.getD ty' []).foldr (init := acc) fun i acc =>
        if first c tgen i then (i, tyin') :: acc else acc
      | none => acc) []
    pure (sort (fun (i, _) (j, _) => tgen[i]! ≤ tgen[j]!) l)
  let l3 := (← bodies c v).flatMap fun (ty', l) =>
    match type_match? ty ty' tyin with
    | some tyin' => l.map fun i => (i, tyin')
    | none => []
  let l := l1 ++ (← operators c ty tyin) ++ l3
  -- If there is none, but the type is settled, make a term up
  if !l.isEmpty || (tyvars ty).any (fun tv => !tyin.any fun (_, tv') => tv' == tv) then
    return l
  else return [(← smt_tid c.st (← smt_genvar c.st (type_subst tyin ty)), tyin)]

/-- The substitution for a partial or complete instance -/
def subst (env : List (Term × Nat)) (tyin' : TyInst) : SatM σ TmInst := do
  let tterm ← c.st.tterm.get
  return env.map fun (v, i) => (tterm[i]!, if tyin'.isEmpty then v else inst tyin' v)

/-- An instance of a term -/
def instance_ (sub : TmInst) (tyin' : TyInst) (tm : Term) : SatM σ Term :=
  Sat.hol c.st.hol (vsubst sub (if tyin'.isEmpty then tm else inst tyin' tm))

def finish [BasicConvs] (e : Env) (gens : List Nat) : SatM σ Unit := do
  let (env, tyin) := e
  let st := c.st
  let q := c.q
  -- An instance is known by the terms and the types put in
  let tyin' := setify comparePair (nontrivial tyin)
  let key : Int × List Int × TyInst := (c.owner, q.qvars.map (fun v => match env.lookup v with
    | some i => Int.ofNat i
    | none => -1), tyin')
  c.budget.modify (· - 1)
  if (← st.insts.get).contains key then return
  -- Not an instance at a type that is foreign to the problem: one of the formula's type
  -- variables left as it is, when no term has it
  let ok ← if !q.qpoly then pure tyin'.isEmpty else do
    let tvs := subtract (type_vars_in_term (concl q.qthm)) (tyin.map (·.2))
    if tvs.isEmpty then pure true else
      let tys := (← st.bytypeOrder.get).fold (fun ty acc => union (tyvars ty) acc) []
      pure (subset tvs tys)
  if !ok then return
  let sub ← subst c env tyin'
  -- An instance that holds in the model already is of no use now
  if (← c.truth (← instance_ c sub tyin' (concl q.qthm))) == 1 then return
  st.insts.modify (·.insert key ())
  let th ← Sat.hol st.hol (INSTANTIATE ([], sub, tyin') q.qthm)
  -- The formulas instantiated are already simplified, so an instance needs simplifying only
  -- around terms put in that could give something to do
  let tms := (sub.map (·.1)).filter (!c.inert.smt_inert ·)
  let th' ← if tms.isEmpty then pure th else do
    let th' ← Sat.hol st.hol (CONV_RULE (SMT_SIMP_AT_CONV tms) th)
    -- The values that evaluation has produced are not to be put for variables in their turn
    for v in subtract (find_terms c.inert.value (concl th')) (find_terms c.inert.value (concl th)) do
      st.computed.modify (·.insert v ())
    pure th'
  c.found (gens.foldr max 0) th'

/-- A partial instance in which one of the literals is already true in the model cannot lead
to an instance that fails there, and is given up. -/
def dead (e : Env) : SatM σ Bool := do
  let (env, tyin) := e
  let tyin' := nontrivial tyin
  if tyin'.isEmpty || c.q.qpoly then
    let sub ← subst c env tyin'
    c.lits.anyM fun (l, vs) => do
      if vs.all fun v => (env.lookup v).isSome then
        return (← c.truth (← instance_ c sub tyin' l)) == 1
      else return false
  else return false

/-- Give values to the variables `vs` in all ways. -/
partial def enumerate [BasicConvs] (vs : List Term) (e : Env) (gens : List Nat) :
    SatM σ Unit := do
  match vs with
  | [] => finish c e gens
  | v :: rest =>
    let (env, tyin) := e
    for (i, tyin') in ← candidates c v tyin do
      if !c.exhaust || (← c.budget.get) > 0 then
        let e' : Env := ((v, i) :: env, tyin')
        if ← (if rest.isEmpty && !c.exhaust then pure true else return !(← dead c e')) then
          let g ← get c.st.tgen i
          enumerate rest e'
            ((if c.fixed v && !c.q.qpoly && !(c.exhaust && mem v c.q.qfuns)
              then g else g + 1) :: gens)

mutual
/-- Match pattern against term number `i`, modulo congruence.  A variable is given the oldest
term of the class, so that instances that are the same modulo congruence coincide: but
not a truth value or a numeral, which could be simplified away with what is said about the
term.  Of the combinations in a class, those with the same classes of function and
argument match in the same ways, so one of them is enough. -/
partial def ematch (pat : Term) (i : Nat) (e : Env) (k : Env → SatM σ Unit) : SatM σ Unit := do
  let (env, tyin) := e
  let st := c.st
  let other : SatM σ Unit := do
    if let some j ← smt_tid_old st pat then
      if c.cc.find j = c.cc.find i then k e
  match pat with
  | .var _ ty =>
    if mem pat c.q.qvars then
      let fresh : SatM σ Unit := do
        match type_match? ty (type_of (← get st.tterm i)) tyin with
        | some tyin' =>
          let i' ← do
            let tterm ← st.tterm.get
            pure (((c.cc.members i).find? fun j => !c.inert.value tterm[j]!).getD i)
          k ((pat, i') :: env, tyin')
        | none => return
      match env.lookup pat with
      | some j =>
        -- as upstream, a failure of the continuation is caught here
        tryCatch (if c.cc.find j = c.cc.find i then k e else return) fun _ => fresh
      | none => fresh
    else other
  | .comb pf _ =>
    if isNumeralConst pf then other else
    let mut seen : List (Nat × Nat) := []
    for j in c.cc.members i do
      let j1 ← get st.trator j
      if j1 ≥ 0 then
        let key := (c.cc.find j1.toNat, c.cc.find (← get st.trand j).toNat)
        if !seen.elem key then
          seen := key :: seen
          ematch_comb pat j e k
  | .const s ty =>
    if c.q.qpoly then
      for j in c.cc.members i do
        match ← get st.tterm j with
        | .const s' ty' =>
          if s' == s then
            match type_match? ty ty' tyin with
            | some tyin' => k (env, tyin')
            | none => pure ()
        | _ => pure ()
    else other
  | _ => other

/-- Match a combination against the combination with number `j` itself, trying the arguments
of a commutative operator both ways round. -/
partial def ematch_comb (pat : Term) (j : Nat) (e : Env) (k : Env → SatM σ Unit) :
    SatM σ Unit := do
  let st := c.st
  let j1 ← get st.trator j
  if j1 ≥ 0 then
    let j1 := j1.toNat
    let j2 := (← get st.trand j).toNat
    match pat with
    | .comb pf pb =>
      let single := ematch pf j1 e fun e' => ematch pb j2 e' k
      match pf with
      | .comb op@(.const s _) pa =>
        let j11 ← get st.trator j1
        if c.commutative.elem s && j11 ≥ 0 then
          let x := (← get st.trand j1).toNat
          let y := j2
          ematch op j11.toNat e fun e' => do
            ematch pa x e' fun e'' => ematch pb y e'' k
            ematch pa y e' fun e'' => ematch pb x e'' k
        else single
      | _ => single
    | _ => return
end

/-- Match the patterns in turn, then deal with any variables left. -/
partial def matching [BasicConvs] (pats : List Term) (e : Env) (gens : List Nat) :
    SatM σ Unit := do
  let (env, _) := e
  let st := c.st
  let q := c.q
  let vs := if !pats.isEmpty || q.qpoly && !c.exhaust then []
    else q.qvars.filter fun v => (env.lookup v).isNone
  -- A complete instance is checked against the model when it turns out to be new, so not
  -- here as well (but in the last resort those that fail the check do not count against the
  -- budget)
  if pats.isEmpty && vs.isEmpty && !c.exhaust then finish c e gens else
  if ← dead c e then return else
  match pats with
  | [] => enumerate c vs e gens
  | p :: rest =>
    let general : SatM σ Unit := do
      let h := head p
      let h' ← match env.lookup h with
        | some i => do pure (head (← get st.tterm i))
        | none => pure h
      let name := match h' with
        | .const s _ | .var s _ => s
        | _ => ""
      let fx := mem p c.hfix
      for i in (← st.byhead.get).getD name [] do
        let g ← get st.tgen i
        if !fx && !c.exhaust && g ≥ (← st.depth.get) then st.postponed.set true else
        if g < c.smt_depth then
          ematch_comb c p i e fun e' => matching rest e' ((if fx then g else g + 1) :: gens)
    if !c.exhaust then general else
    match p with
    | .comb (.comb (.const "=" _) l) r =>
      -- A negated equation among the hypotheses: only an instance that makes the two sides
      -- equal fails in the model, so match one side, then the other with a term in the same
      -- class
      let next (i : Nat) (e' : Env) : SatM σ Unit := do
        matching rest e' (((← get st.tgen i) + 1) :: gens)
      let side (a b : Term) : SatM σ Unit := do
        let avs := q.qvars.filter fun v => vfree_in v a
        if avs.isEmpty then
          match ← smt_tid_old st a with
          | some i => ematch c b i e (next i)
          | none => return
        else if avs.all (fun v => (env.lookup v).isSome) &&
            mem b q.qvars && (env.lookup b).isNone then
          -- The other side is a variable: give it this very term
          let tyin' := nontrivial e.2
          let tm ← instance_ c (← subst c env tyin') tyin' a
          let g ← st.gen.get
          st.gen.set 1
          let i ← smt_tid st tm
          st.gen.set g
          ematch c b i e (next i)
        else if is_comb a then
          let h := head a
          match h with
          | .const name _ | .var name _ =>
            if !mem h q.qvars then
              for i in (← st.byhead.get).getD name [] do
                if (← get st.tgen i) < c.smt_depth then
                  ematch_comb c a i e fun e' => ematch c b i e' (next i)
          | _ => return
      side l r
      side r l
    | _ => general

/-- First give values to the fixed variables that no hypothesis contains. -/
partial def start [BasicConvs] (triggers : List (List Term)) (vs : List Term) (e : Env)
    (gens : List Nat) : SatM σ Unit := do
  match vs with
  | [] => for ps in triggers do matching c ps e gens
  | v :: rest =>
    for i in ← all_of c v do
      start triggers rest ((v, i) :: e.1, e.2) ((← get c.st.tgen i) :: gens)

end smt_instances

private def isLogicalOrEq (s : String) : Bool := s == "=" || s == "COND" || logicalOps.elem s

/-- Make the plan for finding instances. -/
private def smt_plan (exhaust : Bool) (q : SmtQuant) (fixedvs : List Term) : HolM SmtPlan := do
  let interpreted := (← get).smt_interpreted
  -- The literals of the formula seen as a clause, with their variables
  let lits := (sat_disjuncts (concl q.qthm)).map fun l => (l, q.qvars.filter (vfree_in · l))
  -- Its hypotheses, i.e. its negated atoms with variables: those usable as patterns (see
  -- `smt_triggers`), and equations between terms.  An instance fails in the model only if
  -- its hypotheses are true there, and for the first kind that means they match terms that
  -- exist (or it is likely enough), so matching finds what is needed
  let negs := lits.filterMap fun
    | (.comb (.const "~" _) a, _ :: _) => some a
    | _ => none
  let usable (a : Term) : Bool := mem a q.qpats &&
    match head a with
    | .const s _ => !(isLogicalOrEq s || !q.qenum && interpreted.elem s)
    | _ => true
  let equation (a : Term) : Bool := match a with
    | .comb (.comb (.const "=" _) _) r => type_of r != bool_ty
    | _ => false
  let hyps := negs.filter usable
  let eqs := negs.filter equation
  let hfix := hyps.filter fun a => fixedvs.any (vfree_in · a)
  let need := subtract q.qvars fixedvs
  let triggers ←
    if exhaust then
      -- In the last resort match all the hypotheses, with terms of any generation, and also
      -- try all the terms of the original problem for the variables (as many as the budget
      -- allows)
      if !q.qenum then pure [] else
      pure <| ((smt_views (concl q.qthm)).filterMap fun view =>
        let negs := view.filterMap fun l =>
          if q.qvars.any (vfree_in · l) then
            match l with
            | .comb (.const "~" _) a => some a
            | _ => none
          else none
        let hs := negs.filter fun a => mem a hyps || mem a eqs || usable a || equation a
        if hs.isEmpty then none else some hs) ++ [[]]
    else do
      let ts ← if need.isEmpty && !q.qpoly then pure [[]] else do
        let ts ← smt_triggers (!q.qenum) q.qpats need
        pure (if ts.isEmpty && !q.qpoly then [[]] else ts)
      pure (ts.map (hfix ++ ·))
  return { fixedvs, lits, hfix, triggers }

private def smtInert [BasicConvs] : HolM SmtInert := do
  let st ← get
  return { value := ← smt_value, heads := st.smt_simp_heads, ops := st.smt_simp_ops }

def smt_instances {σ : Type} [BasicConvs] (st : SmtState σ) (cc : SmtCC σ)
    (truth : Term → SatM σ Int) (exhaust : Bool) (owner : Int) (q : SmtQuant)
    (found : Nat → Thm → SatM σ Unit) : SatM σ Unit := do
  let growing ← st.growing.get
  let fixed (v : Term) : Bool :=
    let ty := type_of v
    ty == bool_ty || !mem ty growing
  -- Variables of types with finitely many terms are given all of them, except those in
  -- hypotheses usable as patterns, which are matched.  The rest of the plan depends only on
  -- the formula and on which variables those are, and is kept from one round to the next
  let fixedvs := if q.qpoly then [] else q.qvars.filter fixed
  let make : SatM σ SmtPlan := do
    let plan ← Sat.hol st.hol (smt_plan exhaust q fixedvs)
    st.plans.modify (·.insert (owner, exhaust) plan)
    return plan
  let plan ← match (← st.plans.get)[(owner, exhaust)]? with
    | some plan => if plan.fixedvs == fixedvs then pure plan else make
    | none => make
  if plan.triggers.isEmpty then
    -- nothing to do, except for terms that upstream makes up on the way
    if plan.fixedvs.isEmpty then return
  let (inert, interpreted, commutative, depth) ← Sat.hol st.hol do
    let s ← get
    return (← smtInert, s.smt_interpreted, s.smt_commutative, s.smt_depth)
  let c : smt_instances.Ctx σ := {
    st, cc, truth, exhaust, owner, q, found, fixed, interpreted, commutative, inert
    smt_depth := depth, budget := ← ST.mkRef 1000, lits := plan.lits, hfix := plan.hfix }
  let vs := fixedvs.filter fun v => !plan.hfix.any (vfree_in v)
  let tyseeds ← if exhaust && q.qpoly then smt_tyseeds st q else pure [[]]
  for tyin in if tyseeds == [[]] then tyseeds else tyseeds ++ [[]] do
    smt_instances.start c plan.triggers vs ([], tyin) []

/-! ### Instances by unification

The last resort of all, when even that finds nothing: instances as in resolution.  Where a
positive literal of one quantified formula and a negative literal of another (both seen as
clauses, and `active` lists the formulas with their owners) are atoms that can be unified,
both formulas are instantiated accordingly, with an arbitrary term for any variable left
over.  Unlike matching, this can give instances with terms that have not arisen: from
`P(f x)` and `~P y`, the instance of the latter with `f a`. -/

namespace smt_unify

/-- A formula in one of the ways to instantiate its types: its variables, usable atoms and
equated variables.  `index` is its position in the list of the formulas. -/
structure Clause where
  index : Nat
  owner : Int
  q : SmtQuant
  fix : Bool
  tyin : TyInst
  vs : List Term
  atoms : List (Bool × Term)
  eqd : List (Term × Term)

partial def fill {σ : Type} (st : SmtState σ) (arb : Ty → SatM σ Term) (ins eqd : TmInst)
    (vars : List Term) (n : Nat) (tm : Term) : SatM σ Term := do
  let tm' ← Sat.hol st.hol (vsubst ins tm)
  let sub ← (intersect (frees tm') vars).mapM fun u => do
    match if n > 0 then eqd.lookup u else none with
    | some t => return (← fill st arb ins eqd vars (n - 1) t, u)
    | none => return (← arb (type_of u), u)
  Sat.hol st.hol (vsubst sub tm')

end smt_unify

open smt_unify in
def smt_unify {σ : Type} [BasicConvs] (st : SmtState σ) (truth : Term → SatM σ Int)
    (active : List (Int × SmtQuant × Bool)) (add : Bool → Nat → Thm → SatM σ Unit) :
    SatM σ Unit := do
  let interpreted ← Sat.hol st.hol (return (← getThe HolState).smt_interpreted)
  let atoms (q : SmtQuant) : List (Bool × Term) :=
    (smt_views (concl q.qthm)).flatten.filterMap fun l =>
      let (pos, a) := match l with
        | .comb (.const "~" _) a => (false, a)
        | a => (true, a)
      if !mem a q.qpats then none else
      match head a with
      | .const c _ => if isLogicalOrEq c || interpreted.elem c then none else some (pos, a)
      | h@(.var ..) => if mem h q.qvars then none else some (pos, a)
      | _ => none
  -- A variable that a hypothesis equates to a term is best given it
  let equated (q : SmtQuant) : List (Term × Term) :=
    (smt_views (concl q.qthm)).flatten.filterMap fun
      | .comb (.const "~" _) (.comb (.comb (.const "=" _) x) t) =>
        if mem x q.qvars && !vfree_in x t then some (x, t)
        else if mem t q.qvars && !vfree_in t x then some (t, x)
        else none
      | _ => none
  -- An arbitrary term of a type: the first of the original problem, or one made up (and
  -- kept as such a term)
  let arbs : ST.Ref σ (List (Ty × Term)) ← ST.mkRef []
  let arb (ty : Ty) : SatM σ Term := do
    match (← arbs.get).lookup ty with
    | some tm => return tm
    | none =>
      let l ← do
        let tgen ← st.tgen.get
        pure (((← st.bytype.get).getD ty []).filter fun i => tgen[i]! = 0)
      let tm ← match l.getLast? with
        | none => do
          let v ← smt_genvar st ty
          discard <| smt_tid st v
          pure v
        | some i => get st.tterm i
      arbs.modify ((ty, tm) :: ·)
      return tm
  -- Terms made here are not terms of the original problem
  let tid (tm : Term) : SatM σ Nat := do
    let g ← st.gen.get
    st.gen.set 1
    let i ← smt_tid st tm
    st.gen.set g
    return i
  let count : ST.Ref σ Nat ← ST.mkRef 0
  let instance_ (c : Clause) (vs tms : List Term) : SatM σ Unit := do
    let ids ← tms.mapM tid
    let key : Int × List Int × TyInst := (c.owner, ids.map Int.ofNat, setify comparePair c.tyin)
    if !(← st.insts.get).contains key && (← count.get) < 300 then
      if tms.length != vs.length then throw "zip"
      let sub := tms.zip vs
      if (← truth (← Sat.hol st.hol (vsubst sub (inst c.tyin (concl c.q.qthm))))) != 1 then
        st.insts.modify (·.insert key ())
        count.modify (· + 1)
        let gens ← do
          let tgen ← st.tgen.get
          pure (ids.foldr (fun i m => max tgen[i]! m) 0)
        add c.fix (1 + gens)
          (← Sat.hol st.hol (CONV_RULE SMT_SIMP_CONV (INSTANTIATE ([], sub, c.tyin) c.q.qthm)))
  -- Each formula; one with type variables in each way that fits the problem
  let cls ← active.zipIdx.mapM fun ((owner, q, fix), index) => do
    let ats := atoms q
    let eqd := equated q
    let tvs := type_vars_in_term (concl q.qthm)
    return (← if q.qpoly then smt_tyseeds st q else pure [[]]).filterMap fun tyin =>
      if !subset tvs (tyin.map (·.2)) then none else
      let tyin' := nontrivial tyin
      let f := inst tyin'
      some ({ index, owner, q, fix, tyin := tyin', vs := q.qvars.map f
              atoms := ats.map fun (p, a) => (p, f a)
              eqd := eqd.map fun (x, t) => (f x, f t) } : Clause)
  let cls := cls.flatten
  for c1 in cls do
    for c2 in cls do
      for (p1, a1) in c1.atoms do
        if p1 then
          for (p2, a2) in c2.atoms do
            if !p2 && !(c1.index = c2.index && a1 == a2) then
              tryCatch (do
                let vs2' ← c2.vs.mapM fun v => smt_genvar st (type_of v)
                let ren : TmInst := vs2'.zip c2.vs
                let ins : TmInst ← Sat.hol st.hol
                  (do return (← term_unify (c1.vs ++ vs2') a1 (← vsubst ren a2)).2.1)
                let eqd2 ← Sat.hol st.hol <| c2.eqd.mapM fun (x, t) => do
                  return (← vsubst ren x, ← vsubst ren t)
                let fill := smt_unify.fill st arb ins (c1.eqd ++ eqd2) (c1.vs ++ vs2') 3
                instance_ c1 c1.vs (← c1.vs.mapM fill)
                instance_ c2 c2.vs (← vs2'.mapM fill))
                fun _ => return

/-! ### Quantified formulas among the relevant atoms, and the general lemmas -/

/-- Something to be asserted: generation, literal hypotheses, whether to fix them, theorem -/
abbrev SmtItem := Nat × List Term × Bool × Thm

def smt_quantifiers {σ : Type} [BasicConvs] (st : SmtState σ) (cc : SmtCC σ)
    (truth : Term → SatM σ Int) (exhaust : Bool) (atoms : List (Nat × Bool)) :
    SatM σ (List SmtItem) := do
  let results : ST.Ref σ (List SmtItem) ← ST.mkRef []
  let count : ST.Ref σ Nat ← ST.mkRef (← st.nlemmas.get)
  let add (fix : Bool) (g : Nat) (th : Thm) : SatM σ Unit := do
    count.modify (· + 1)
    if (← count.get) > st.limit then throw "too many instances"
    results.modify ((g, hyp th, fix, th) :: ·)
  let active : ST.Ref σ (List (Int × SmtQuant × Bool)) ← ST.mkRef []
  let instances (owner : Int) (q : SmtQuant) (fix : Bool) : SatM σ Unit := do
    if exhaust && q.qenum then active.modify ((owner, q, fix) :: ·)
    smt_instances st cc truth exhaust owner q (add fix)
  for (v, b) in atoms do
    let tm ← get st.sat.vterm v
    let all := is_forall tm
    if all || is_exists tm then
      let owner := Int.ofNat v
      if all == b then
        let q ← match (← st.quants.get)[v]? with
          | some q => pure q
          | none => do
            let (vs, th) ← withGv st (SMT_BODY (if b then tm else neg tm))
            -- What the one-point rule gives is asserted as a formula in its own right
            for th' in ← withGv st (SMT_UNWIND vs th) do
              let g ← get st.tgen (← smt_tid st tm)
              results.modify ((g, hyp th', true, th') :: ·)
            let th ← Sat.hol st.hol (CONV_RULE SMT_SIMP_CONV th)
            let q := smt_quant false th vs
            -- Skolem functions for the witnesses that instances will need, which count as
            -- terms of the problem
            let (rules, sks) ← withGv st (SMT_SKOLEM vs th)
            for (k, r) in rules do
              st.rules.modify fun m => m.alter k fun l => some (r :: l.getD [])
            st.skolems.modify (sks ++ ·)
            for (f, _) in sks do discard <| smt_rator_tid st f
            st.growing.modify (smt_growth [] (if b then 1 else -1) tm ·)
            st.quants.modify (·.insert v q)
            pure q
        instances owner q true
      else if !(← st.insts.get).contains (owner, [], []) then
        st.insts.modify (·.insert (owner, [], []) ())
        -- The witness: by a Skolem function if the formula is an instance of the left-hand
        -- side of a rule, and otherwise a new variable
        let rules ← st.rules.get
        let candidates := rules.getD (smt_rule_key [] tm) [] ++ rules.getD "" []
        let byRule? ← Sat.hol st.hol <| attempt? <| tryfind (fun (xs, eq) => do
          let pat ← lhand (concl eq)
          let i ← term_match (subtract (frees pat) xs) pat tm
          if i.2.2.any fun (ty, ty') => ty != ty' then fail else
          let eq' ← INSTANTIATE i eq
          if !all then return (tm, ← EQ_MP eq' (ASSUME tm)) else
          let g := neg tm
          return (g, ← EQ_MP (AP_TERM (.const "~" (.fn .bool .bool) : Term) eq') (ASSUME g)))
          candidates
        let (g, fix, th) ← match byRule? with
          | some (g, th) => pure (g, true, th)
          | none => do
            let (w, (g, th)) ← withGv st (SMT_WITNESS tm)
            st.skolems.modify (w :: ·)
            if isFunTy (type_of w.1) then discard <| smt_rator_tid st w.1
            pure (g, false, th)
        let gen ← get st.tgen (← smt_tid st tm)
        results.modify ((gen, [g], fix, th) :: ·)
  let mut n : Int := 0
  for q in ← st.lemmas.get do
    n := n - 1
    instances n q false
  if exhaust && (← results.get).isEmpty then smt_unify st truth (← active.get).reverse add
  results.get

/-! ### Lemmas that are always available

These are used by matching patterns in them against the terms that arise (never by trying
every term), and their type variables may be instantiated too.  So e.g. `|- !x y. FST(x,y) = x`
is instantiated for each pair `(x,y)` that turns up.  This is a simple way of supporting a
theory when a few such instances are all that is needed.  What the one-point rule gives for
a lemma is used as a further lemma. -/

namespace smt_lemma_quants

partial def split (th : Thm) : HolM (List Thm) := do
  let th' ← SPEC_ALL th
  if is_conj (concl th') then return (← (← CONJUNCTS th').mapM split).flatten else return [th']

def quant [BasicConvs] (th : Thm) : GvM SmtQuant := do
  let th' ← (GEN_ALL th : HolM Thm)
  let vs ← (strip_forall (concl th')).1.mapM fun v => gv (type_of v)
  return smt_quant true (← (CONV_RULE SMT_SIMP_CONV (SPECL vs th') : HolM Thm)) vs

end smt_lemma_quants

open smt_lemma_quants in
def smt_lemma_quants [BasicConvs] (th : Thm) : GvM (List SmtQuant) := do
  let l ← (← (split th : HolM _)).mapM fun th => do
    let q ← quant th
    let qs ← (← SMT_UNWIND q.qvars q.qthm).mapM quant
    return q :: qs.filter fun q' => !q'.qvars.isEmpty
  return l.flatten

/-- Add lemmas.  The variables put for the quantified variables of each lemma are numbered on
from those of the lemmas before, and apart from any in the lemma itself. -/
def extend_smt_lemmas [BasicConvs] (ths : List (HolM Thm)) : HolM Unit := do
  for th in ths do
    let th ← th
    let next := max (← get).smt_lemma_index (genvar_index [concl th])
    let (qs, next) ← (smt_lemma_quants th).run next
    modify fun st => { st with smt_lemmas := st.smt_lemmas ++ qs, smt_lemma_index := next }

/-- Add a theory solver, with a name in the current instance of `BasicConvs`: it was added by
`BasicConvs.extendTheory`.  A solver is given a function mapping a term to a representative of
its class under congruence closure, and the literals that currently hold.  It returns
theorems of the form `A |- p` where each hypothesis in `A` is one of those literals or an
equation between terms with the same representative: a refutation `A |- F`, or something else
it wants taken into account, e.g. a case split `|- x = y \/ x < y \/ y < x`.  It should return
nothing if the literals look consistent to it.  If it fails, it is taken to have given up on
these literals: the search goes on, but should nothing else refute them, `SMT` fails saying
so. -/
def extend_smt_theories [b : BasicConvs] (name : String) : HolM Unit := do
  if (b.theory? name).isNone then
    failwith s!"no instance of BasicConvs has the theory {name}"
  modify fun st => { st with
    smt_theories := st.smt_theories.filter (· != name) ++ [name] }

/-! ### The check made on each full assignment

The relevant atoms are closed under congruence; unless that gives a contradiction, each
theory solver in turn is tried until one produces a clause not already present.  If none
does, quantified formulas are instantiated, raising the bound on the generations of terms
used (up to `smt_depth`) if that gives nothing, and as a last resort trying all the terms of
the original problem. -/

namespace smt_final
variable {σ : Type}

mutual
/-- The value of a formula in the assignment: 1 if true, -1 if false and 0 if not settled by
the relevant atoms and the equalities among terms -/
partial def truth (st : SmtState σ) (cc : SmtCC σ) (rel : Array Int) (tm : Term) : SatM σ Int := do
  let truth := truth st cc rel
  match tm with
  | .const "T" _ => return 1
  | .const "F" _ => return -1
  | .comb (.const "~" _) p => return - (← truth p)
  | .comb (.comb (.const "/\\" _) p) q => return min (← truth p) (← truth q)
  | .comb (.comb (.const "\\/" _) p) q => return max (← truth p) (← truth q)
  | .comb (.comb (.const "==>" _) p) q => return max (- (← truth p)) (← truth q)
  | .comb (.comb (.const "=" (.fn .bool _)) p) q =>
    let a ← truth p
    let b ← truth q
    if a == 0 || b == 0 then atom st cc rel tm else return if a == b then 1 else -1
  | _ => atom st cc rel tm
partial def atom (st : SmtState σ) (cc : SmtCC σ) (rel : Array Int) (tm : Term) : SatM σ Int := do
  let l? ← smt_lit_old st tm
  match l? with
  | some l =>
    -- `rel` has the values of the relevant variables, 0 for the others
    let b := rel.getD (l / 2) 0
    if b != 0 then return if (b == 1) == (l % 2 = 0) then 1 else -1 else equal
  | none => equal
where
  equal : SatM σ Int := do
    match tm with
    | .comb (.comb (.const "=" _) l) r =>
      let some i ← smt_tid_old st l | return 0
      let some j ← smt_tid_old st r | return 0
      return if cc.find i = cc.find j then 1 else 0
    | _ => return 0
end

/-- Give the hypotheses that are equations found by congruence closure their proofs. -/
def discharge (st : SmtState σ) (cc : SmtCC σ) (lits : List Term) (th : Thm) : SatM σ Thm :=
  (hyp th).foldrM (init := th) fun h th => do
    if mem h lits then return th else
    match h with
    | .comb (.comb (.const "=" _) l) r =>
      tryCatch (do
        let eq ← cc.prove_eq st l r
        Sat.hol st.hol (PROVE_HYP eq th))
        fun _ => return th
    | _ => return th

/-- The assertions of the first solver that has something new, and the message of the last
that gave up -/
def theories [b : BasicConvs] (st : SmtState σ) (cc : SmtCC σ) (lits : List Term)
    (gaveup : ST.Ref σ String) : List String → SatM σ (Option (List SmtItem))
  | [] => return none
  | name :: names => do
    let ths : List Thm ← match b.theory? name with
      | none => pure []
      | some solver => do
        let rep ← cc.rep st
        tryCatch (Sat.hol st.hol (solver b.toConvTable rep lits)) fun msg => do
          gaveup.set (name ++ ": " ++ msg)
          return []
    let ths ← ths.mapM (discharge st cc lits)
    let ths ← ths.filterM (smt_isnew st)
    if ths.isEmpty then theories st cc lits gaveup names
    else return some (ths.map fun th => (0, hyp th, true, th))

partial def quantifiers [BasicConvs] (st : SmtState σ) (cc : SmtCC σ) (rel : Array Int)
    (atoms : List (Nat × Bool)) (smt_depth : Nat) : SatM σ (List SmtItem) := do
  st.postponed.set false
  let l ← smt_quantifiers st cc (truth st cc rel) false atoms
  if !l.isEmpty then return l
  else if (← st.postponed.get) && (← st.depth.get) < smt_depth then
    st.depth.modify (· + 1)
    quantifiers st cc rel atoms smt_depth
  else
    let l ← smt_quantifiers st cc (truth st cc rel) true atoms
    if !l.isEmpty then return l else throw ""

end smt_final

def smt_final {σ : Type} [BasicConvs] (st : SmtState σ) : SatM σ Bool := do
  let s := st.sat
  st.nchecks.modify (· + 1)
  let (smt_depth, theories, trace) ← Sat.hol st.hol do
    let h ← getThe HolState
    return (h.smt_depth, h.smt_theories, h.smt_trace)
  let vars ← smt_relevant st
  let atoms ← do
    let vkind ← st.vkind.get
    pure (vars.filter fun (v, _) => vkind[v]! = 0)
  let lits ← do
    let vterm ← s.vterm.get
    pure (atoms.map fun (v, b) => if b then vterm[v]! else neg vterm[v]!)
  let cc ← smt_cc st vars
  let gaveup ← ST.mkRef ""
  let rel := vars.foldl (init := Array.replicate (← s.nvars.get) 0) fun a (v, b) =>
    a.set! v (if b then (1 : Int) else -1)
  -- A Boolean argument with no value is made relevant, once; if that does not give it a
  -- value, carry on without one
  let open_new := subtract cc.open_bools (← st.opened.get)
  tryCatch (do
    let l : List SmtItem ←
      if !cc.contr.isEmpty then pure (cc.contr.map fun th => (0, hyp th, true, th))
      else if !open_new.isEmpty then pure [] else do
        match ← smt_final.theories st cc lits gaveup theories with
        | some l => pure l
        | none => smt_final.quantifiers st cc rel atoms smt_depth
    -- The limit is on the clauses from all these sources together (the instances are also
    -- counted while they are made, in `smt_quantifiers`, so that no more are made than can be
    -- used)
    if (← st.nlemmas.get) + l.length > st.limit then throw "too many instances"
    sat_backtrack s 0
    for tm in open_new do
      let l ← smt_lit st tm
      st.forced.modify (l :: ·)
      st.opened.modify (tm :: ·)
    for (g, gs, fix, th) in l.reverse do
      if trace then Sat.hol st.hol do report (← string_of_thm th)
      st.gen.set g
      smt_assert st gs fix th
    st.gen.set 0
    st.nlemmas.modify (· + l.length)
    return true)
    fun msg => do
      if msg == "too many instances" then throw msg else
      let g ← gaveup.get
      if g != "" then throw ("gave up (" ++ g ++ ")") else
      if trace then Sat.hol st.hol do
        let l ← lits.mapM fun tm => string_of_term tm
        report ("SMT: no more to do (" ++ msg ++ "); literals:\n" ++ "\n".intercalate l)
      return false

/-! ### The main rule -/

namespace SMT_PRESIMP_CONV

private def isCond (tm : Term) : Bool := match tm with
  | .comb (.comb (.comb (.const "COND" _) _) _) _ => true
  | _ => false

private def hasTermCond (tm : Term) : Bool :=
  (find_term? (fun t => isCond t && type_of t != bool_ty) tm).isSome

partial def conds : TermConv := fun tm => do
  match tm with
  | .comb (.const "~" _) _ => (← RAND_CONV conds) tm
  | .comb (.comb (.const "/\\" _) _) _ | .comb (.comb (.const "\\/" _) _) _
  | .comb (.comb (.const "==>" _) _) _ | .comb (.comb (.const "=" (.fn .bool _)) _) _ =>
    (← BINOP_CONV conds) tm
  | .comb (.const "!" _) (.abs ..) | .comb (.const "?" _) (.abs ..) => (← BINDER_CONV conds) tm
  | _ =>
    if isCond tm && type_of tm == bool_ty then (← COMB2_CONV (BINOP_CONV conds) conds) tm
    else if hasTermCond tm then
      let th ← CONDS_ELIM_CONV tm
      let tm' ← rand (concl th)
      if tm' == tm then return th else TRANS th (conds tm')
    else REFL tm

end SMT_PRESIMP_CONV

open SMT_PRESIMP_CONV in
def SMT_PRESIMP_CONV [BasicConvs] : TermConv := fun tm => do
  let th ← (← SMT_SIMP_CONV) tm
  let tm' ← rand (concl th)
  if hasTermCond tm' then TRANS th (conds tm') else return th

/-- Run the search, and forget the results kept by the solver for arithmetic. -/
private def forgetting {α : Type} (x : HolM α) : HolM α := do
  let r ← tryCatch x fun e => do
    modify fun st => { st with smt_memo := {} }
    throw e
  modify fun st => { st with smt_memo := {} }
  return r

/-- The main rule, with a given limit on the clauses that may be added during the search
(instances of quantified formulas and of lemmas, and what the theory solvers return); `SMT` is
this with the limit `smt_max_instances`.  A small limit gives an attempt that either succeeds
soon or gives up.  The numbers of variables, clauses, decisions, conflicts, checks, lemmas and
terms are left in the field `sat_stats` of the state.

As the solvers are found by their names, this fails if the instance of `BasicConvs` at the
place where it is used is not one with all of them. -/
def GEN_SMT [b : BasicConvs] (limit : Nat) (ths : List (HolM Thm)) (tm : HolM Term) : HolM Thm := do
  let ths ← runAll ths
  let tm ← tm
  let s ← get
  for name in s.smt_theories do
    if (b.theory? name).isNone then failwith s!"no instance of BasicConvs has the theory {name}"
  for name in s.smt_values do
    if (b.value? name).isNone then failwith s!"no instance of BasicConvs has the value {name}"
  let ths' : List Thm ← ths.mapM fun (th : Thm) => do
    let th' ← CONV_RULE SMT_PRESIMP_CONV (GEN_ALL th)
    -- A fact such as |- inv(&1) = &1 that evaluates to T is kept as it is, for the sake of
    -- the terms in it
    return if concl th' == tTm && (find_term? is_abs (concl th)).isNone then th else th'
  let goal ← CONV_RULE SMT_PRESIMP_CONV (ASSUME (mk_neg tm))
  modify fun st => { st with smt_branches := 0, smt_memo := {} }
  let (th, skolems) ← forgetting <| Sat.run fun σ r => do
    let st ← smt_create r limit
    st.lemmas.set s.smt_lemmas
    st.fresh.set (ths.foldr (fun (th : Thm) n => max n (genvar_index (concl th :: hyp th)))
      (max s.smt_lemma_index (genvar_index [tm])))
    for th' in ths' do
      if (type_vars_in_term (concl th')).isEmpty || !(hyp th').isEmpty then
        smt_assert st [] false th'
      else
        let qs ← withGv st (smt_lemma_quants th')
        st.lemmas.modify ((qs.map fun q => { q with qenum := true }) ++ ·)
    smt_assert st [] false goal
    let s := st.sat
    let report : SatM σ Unit := do
      let l := [← s.nvars.get, ← s.nclauses.get, ← s.ndecisions.get, ← s.nconflicts.get,
        ← st.nchecks.get, ← st.nlemmas.get, ← st.nterms.get]
      Sat.hol r do
        modify fun st => { st with sat_stats := l }
        if (← get).smt_verbose then
          let names := ["variables", "clauses", "decisions", "conflicts", "checks", "lemmas", "terms"]
          HOL.report ("SMT: " ++ ", ".intercalate ((l.zip names).map fun (n, s) => s!"{n} {s}"))
    let k ← tryCatch (sat_solve s (smt_final st)) fun msg => do
      report
      throw (if msg == "satisfiable" then "SMT: no proof found" else "SMT: " ++ msg)
    report
    return (← sat_prove s k, ← st.skolems.get)
  let th ← CCONTR tm (rev_itlistM (fun (v, eth) th => CHOOSE (v, eth) th) skolems th)
  if subset (hyp th) (unions (ths.map hyp)) then return th
  else failwith "SMT: unexpected hypotheses in result"

def SMT [BasicConvs] (ths : List (HolM Thm)) (tm : HolM Term) : HolM Thm := do
  GEN_SMT (← get).smt_max_instances ths tm

/-! ### Functions given by abstractions

These are otherwise just atomic terms: a true equation `f = (\x. t[x])` yields
`!x. f x = t[x]`, and a false one `?x. ~(f x = t[x])`. -/

hol_thm SMT_FUNCTIONS.pth := prove
   (hol!`!f g:A->B. ~(f = g) ==> ?x. ~(f x = g x)`,
    REWRITE_TAC [FUN_EQ_THM, NOT_FORALL_THM])

def SMT_FUNCTIONS [BasicConvs] (_rep : Term → Term) (lits : List Term) : HolM (List Thm) :=
  mapfilter (fun lit => do
    let (l, r) ← dest_eq (← if is_neg lit then rand lit else pure lit)
    if !(is_abs l || is_abs r) then fail else
    CONV_RULE SMT_SIMP_CONV
      (if is_neg lit then MP (ISPECL [l, r] SMT_FUNCTIONS.pth) (ASSUME lit)
       else EQ_MP (ISPECL [l, r] FUN_EQ_THM) (ASSUME lit))) lits

instance : BasicConvs := BasicConvs.extendTheory inferInstance "functions" SMT_FUNCTIONS
hol_step extend_smt_theories "functions"

/-! ### The first lemmas to be instantiated by matching

These are for conditionals, and the property of a term `@x. P[x]`. -/

hol_step extend_smt_lemmas
 [prove (hol!`!b (x:A) y. (b ==> (if b then x else y) = x) /\
                     (~b ==> (if b then x else y) = y)`,
        REPEAT GEN_TAC THEN BOOL_CASES_TAC hol!`b:bool` THEN REWRITE_TAC []),
  prove (hol!`!P:A->bool. (?x. P x) ==> P((@) P)`, MESON_TAC [SELECT_AX])]

/-! ### Tactics -/

def SMT_TAC [BasicConvs] (ths : List (HolM Thm)) : Tactic := return fun (asl, w) => do
  (← ACCEPT_TAC (SMT ths w)) (asl, w)

def ASM_SMT_TAC [BasicConvs] (ths : List (HolM Thm)) : Tactic := return fun (asl, w) => do
  (← ACCEPT_TAC (SMT (asl.map (fun p => pure p.2) ++ ths) w)) (asl, w)

hol_load loadSmt

end HOL
