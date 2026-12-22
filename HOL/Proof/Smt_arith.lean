import HOL.Proof.Calc_rat
/-
Linear arithmetic for the rule `SMT`: the second part of `calc_rat.ml` of HOL Light (John
Harrison, University of Cambridge Computer Laboratory; copyright University of Cambridge 1998,
John Harrison 1998-2007; see its LICENSE).

Upstream keeps linear forms in finite partial functions with terms as arguments, that is in
Patricia trees over hash values.  The variable that is eliminated from an equation, and the order in
which arbitrary values are given to variables, depend on the order in these trees.  Here the variables
are numbered in that order for each call of the solver, and a linear form is a sorted list.
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq
open RealSyntax

/-! ### Rational constants (and decimals) are values for the SMT rule, which
evaluates these operations on them. -/

instance : BasicConvs := BasicConvs.extendValue inferInstance "real" fun tm =>
  is_ratconst tm || tm matches .comb (.comb (.const "DECIMAL" _) _) _
hol_step extend_smt_values "real" real_rat_red_conv_list

/-! ### Linear arithmetic for the SMT rule (see "Smt.lean")

This starts with a solver for linear constraints over the reals, given as theorems with
conclusions `p = &0`, `p >= &0` or `p > &0` for normalized polynomials `p`.  It works like the
linear prover behind `REAL_ARITH`: Gaussian elimination for the equations, then Fourier-Motzkin
elimination for the inequalities.  Each derived constraint is a linear combination of those given,
and comes with the coefficients of that (worked out only when wanted).  So a refutation is a
combination of the theorems that adds up to a false constraint between numbers, and it is proved
by scaling the theorems used, adding them, and normalizing the sum once.  But if the constraints
are consistent the result is a model instead, with which any such `p` can be evaluated: values
are chosen for the variables in the reverse order to that in which they were eliminated, each
consistent with the constraints it was eliminated from.  Integers are chosen where possible, and
otherwise arbitrary variables are made different, to avoid accidental equalities.  The function
`kind` picks out variables to be eliminated first, and so given values last: the least possible
value if it returns 1, and the greatest if 2.

Polynomials are normalized as by `REAL_POLY_CONV`, but first by a version of it whose arithmetic
on coefficients works only for integers: that is usually all there is to do, and faster. -/

def SMT_POLY_CONV : TermConv := fun tm => do
  (← (RealArith.INT_POLY Normalizer.POLYNOMIAL_CONV : TermConv) THENC REAL_POLY_CONV) tm

hol_step do
  let pth_lt ← REAL_ARITH hol!`&0:real < &n + &1`
  save_table "smt_linear" #[
    ← REWRITE_RULE [GSYM real_ge] (SPEC hol!`n:num` REAL_POS),
    ← REAL_ARITH hol!`&0:real >= &0`,
    ← prove
     (hol!`x:real = &0 ==> y >= &0 ==> c * x + y >= &0`,
      SIMP_TAC [REAL_MUL_RZERO, REAL_ADD_LID]),
    ← prove
     (hol!`x:real >= &0 ==> y >= &0 ==> &n * x + y >= &0`,
      SIMP_TAC [real_ge, REAL_LE_ADD, REAL_LE_MUL, REAL_POS]),
    ← prove
     (hol!`x:real > &0 ==> y >= &0 ==> &n * x + y >= &0`,
      SIMP_TAC [real_ge, real_gt, REAL_LE_ADD, REAL_LE_MUL, REAL_POS,
               REAL_LT_IMP_LE]),
    ← prove
     (hol!`x:real > &0 ==> y >= &0 ==> (&n + &1) * x + y > &0`,
      SIMP_TAC [real_ge, real_gt, REAL_LTE_ADD, REAL_LT_MUL,
               pth_lt])]

namespace SmtLinear

/-- Sums of multiples of numbered things, sorted by the numbers.  In linear forms these are the
variables, and in certificates the constraints given. -/
abbrev Sum := List (Nat × Rat)

def Sum.add : Sum → Sum → Sum
  | [], l => l
  | l, [] => l
  | (i, a) :: l, (j, b) :: m =>
    if i < j then (i, a) :: add l ((j, b) :: m)
    else if j < i then (j, b) :: add ((i, a) :: l) m
    else
      let c := a + b
      if c = 0 then add l m else (i, c) :: add l m
termination_by l m => l.length + m.length

def Sum.scale (c : Rat) (l : Sum) : Sum := if c = 1 then l else l.map fun (i, a) => (i, c * a)
def Sum.coeff (v : Nat) : Sum → Rat
  | [] => 0
  | (i, a) :: l => if i < v then coeff v l else if i = v then a else 0
def Sum.mix (c1 : Rat) (e1 : Sum) (c2 : Rat) (e2 : Sum) : Sum := (e1.scale c1).add (e2.scale c2)

/-- A linear form -/
structure Lin where
  const : Rat
  vars : Sum
  deriving Inhabited

def Lin.coeff (e : Lin) (v : Nat) : Rat := e.vars.coeff v
def Lin.mix (c1 : Rat) (e1 : Lin) (c2 : Rat) (e2 : Lin) : Lin :=
  ⟨c1 * e1.const + c2 * e2.const, .mix c1 e1.vars c2 e2.vars⟩

/-- The variables and their coefficients, added to the accumulator, and the constant -/
partial def lin_of_hol (tm : Term) (acc : List (Term × Rat) × Rat) : List (Term × Rat) × Rat :=
  let (l, k) := acc
  match rat_of_term? tm with
  | some c => (l, k + c)
  | none =>
    match tm with
    | .comb (.comb (.const "real_add" _) p) q => lin_of_hol p (lin_of_hol q acc)
    | .comb (.comb (.const "real_mul" _) p) q =>
      match rat_of_term? p with
      | some c => ((q, c) :: l, k)
      | none => ((tm, 1) :: l, k)
    | _ => ((tm, 1) :: l, k)

/-- The variables of a problem -/
structure Vars where
  /-- in the order of upstream's trees -/
  terms : Array Term
  index : TermMap Nat
  /-- their positions in the order of terms -/
  rank : Array Nat
  /-- the function `kind` -/
  kind : Array Nat

def Vars.make (kind : Term → Nat) (pols : List (List (Term × Rat) × Rat)) : Vars :=
  let seen : TermMap Unit := pols.foldl (init := {}) fun m (l, _) =>
    l.foldl (fun m (t, _) => m.insert t ()) m
  let keyed := seen.toArray.map fun (t, _) =>
    (RealArith.Hash.reversed (OCamlHash.ocamlHash t).toUInt32, t)
  let sorted := keyed.qsort fun (h, t) (h', t') => h < h' || h == h' && compare_term t t' == .lt
  let terms := sorted.map (·.2)
  let index : TermMap Nat := terms.zipIdx.foldl (fun m (t, i) => m.insert t i) {}
  let byTerm := (Array.range terms.size).qsort fun i j =>
    compare_term terms[i]! terms[j]! == .lt
  let rank := byTerm.zipIdx.foldl (fun r (i, k) => r.set! i k) (Array.replicate terms.size 0)
  { terms, index, rank, kind := terms.map kind }

def Vars.lin (vs : Vars) (p : List (Term × Rat) × Rat) : Lin :=
  ⟨p.2, p.1.foldl (fun e (t, c) => e.add [(vs.index.getD t 0, c)]) []⟩

/-- The values given to variables, and the arbitrary ones: these are numbered in the order in
which they are asked for. -/
structure Assignment where
  vars : Vars
  vals : Array (Option Rat)
  gens : Array (Option Rat)
  /-- arbitrary values for terms that are not variables of the problem -/
  extra : TermMap Rat := {}
  count : Nat := 0

abbrev ModelM := StateT Assignment HolM

def newgen : ModelM Rat := fun m =>
  return ((10007 + 9973 * m.count : Nat), { m with count := m.count + 1 })

/-- `gen` -/
def gen (v : Nat) : ModelM Rat := do
  match (← get).gens[v]! with
  | some x => return x
  | none =>
    let x ← newgen
    modify fun m => { m with gens := m.gens.set! v (some x) }
    return x

def value (v : Nat) : ModelM Rat := do
  let x ← gen v
  return (← get).vals[v]!.getD x

/-- The value of a linear form, without the variable `skip` -/
def eval (e : Lin) (skip : Option Nat := none) : ModelM Rat :=
  e.vars.foldlM (init := e.const) fun a (v, c) => do
    if some v == skip then return a else return a + c * (← value v)

def setval (v : Nat) (x : Rat) : ModelM Unit :=
  modify fun m => { m with vals := m.vals.set! v (some x) }

/-- The value of a polynomial, given as a term -/
def evalTerm (tm : Term) : ModelM Rat := do
  let vs := (← get).vars
  let (l, k) := lin_of_hol tm ([], 0)
  if l.all fun (t, _) => vs.index.contains t then eval (vs.lin (l, k)) else
  -- as upstream, in the order of the trees
  let vs' := Vars.make (fun _ => 0) [(l, k)]
  (vs'.lin (l, k)).vars.foldlM (init := k) fun a (i, c) => do
    let t := vs'.terms[i]!
    match vs.index[t]? with
    | some v => return a + c * (← value v)
    | none =>
      match (← get).extra[t]? with
      | some x => return a + c * x
      | none =>
        let x ← newgen
        modify fun m => { m with extra := m.extra.insert t x }
        return a + c * x

/-- A constraint with its certificate -/
abbrev LinC := Lin × Thunk Sum

/-- A constraint with no variables whose constant fails the test `p` -/
def contradictory (p : Rat → Bool) : LinC → Bool := fun (e, _) => e.vars.isEmpty && !p e.const

/-- The certificate of an inequality in `les` or `lts` that is false as it stands -/
def refuted (les lts : List LinC) : Option (Thunk Sum) :=
  match lts.find? (contradictory (· > 0)) with
  | some r => some r.2
  | none => (les.find? (contradictory (· ≥ 0))).map (·.2)

/-- A value between the bounds `lo` and `hi`, if any, each (value, strict): the least possible if
`k = 1` and the greatest if `k = 2` -/
def pick (k : Nat) (lo hi : List (Rat × Bool)) (off : Rat) : Rat :=
  match k, lo, hi with
  | 1, (l, false) :: _, _ => l
  | 2, _, (h, false) :: _ => h
  | _, [], [] => off
  | _, (l, _) :: _, [] => (l.floor : Rat) + 1 + off
  | _, [], (h, _) :: _ => (h.ceil : Rat) - 1 - off
  | _, (l, sl) :: _, (h, sh) :: _ =>
    let ok (x : Rat) : Bool := (if sl then x > l else x ≥ l) && (if sh then x < h else x ≤ h)
    let m := (l + h) / 2
    let c : Rat := m.floor
    if ok c then c else if ok (c + 1) then c + 1 else m

/-- The numbers of inequalities in which each variable occurs positively and negatively -/
abbrev Counts := Array (Int × Int)

def count (counts : Counts) (d : Int) (l : List LinC) : Counts :=
  l.foldl (init := counts) fun cs (e, _) =>
    e.vars.foldl (init := cs) fun cs (x, c) =>
      cs.modify x fun (p, n) => if c > 0 then (p + d, n) else (p, n + d)

/-- The certificate of a refutation, or nothing if a model has been found: that is left in the
state. -/
partial def inequalities (vs : Vars) (counts : Counts) (vars : List Nat) (les lts : List LinC) :
    ModelM (Option (Thunk Sum)) := do
  let v0 :: vars' := vars | return none
  if les.length + lts.length > 5000 then failwith "too many inequalities" else
  -- Eliminate the variable giving fewest new inequalities
  let blowup (v : Nat) : Int := let (p, n) := counts[v]!; p * n
  let special := vars.filter fun v => vs.kind[v]! != 0
  let v ← if !special.isEmpty then
      find (fun v => !special.any fun w => w != v && free_in vs.terms[v]! vs.terms[w]!) special
    else pure (itlist (fun v b => if blowup v < blowup b then v else b) vars' v0)
  let addup : LinC → LinC → List LinC → List LinC := fun (e1, p1) (e2, p2) acc =>
    let c1 := (e2.coeff v).abs
    let c2 := (e1.coeff v).abs
    (.mix c1 e1 c2 e2, Thunk.mk fun _ => .mix c1 p1.get c2 p2.get) :: acc
  let (les0, les1) := les.partition fun (e, _) => e.coeff v = 0
  let (lts0, lts1) := lts.partition fun (e, _) => e.coeff v = 0
  let (lesp, lesn) := les1.partition fun (e, _) => e.coeff v > 0
  let (ltsp, ltsn) := lts1.partition fun (e, _) => e.coeff v > 0
  let les' := itlist (fun ep1 => itlist (addup ep1) lesp) lesn []
  let lts' := itlist (fun ep1 => itlist (addup ep1) (lesp ++ ltsp)) ltsn
                    (itlist (fun ep1 => itlist (addup ep1) lesn) ltsp [])
  if let some r := refuted les' lts' then return some r
  -- Only the new ones with variables in them need be kept
  let proper (l : List LinC) := l.filter fun (e, _) => !e.vars.isEmpty
  let les' := proper les'
  let lts' := proper lts'
  let counts := count (count (count (count counts (-1) les1) (-1) lts1) 1 les') 1 lts'
  match ← inequalities vs counts (vars.filter (· != v)) (les' ++ les0) (lts' ++ lts0) with
  | some r => return some r
  | none =>
    let bounds (strict : Bool) (l : List LinC) : ModelM (List (Rat × Bool)) :=
      l.mapM fun (e, _) => return (-(← eval e (some v)) / e.coeff v, strict)
    let lo2 ← bounds true ltsp
    let lo1 ← bounds false lesp
    let hi2 ← bounds true ltsn
    let hi1 ← bounds false lesn
    let lo := sort (fun (x, s) (y, _) => x > y || x == y && s) (lo1 ++ lo2)
    let hi := sort (fun (x, s) (y, _) => x < y || x == y && s) (hi1 ++ hi2)
    let off ← gen v
    setval v (pick vs.kind[v]! lo hi off)
    return none

partial def equations (vs : Vars) (eqs les lts : List LinC) : ModelM (Option (Thunk Sum)) := do
  match eqs with
  | [] =>
    if let some r := refuted les lts then return some r
    let n := vs.terms.size
    let (vars, _) := (les ++ lts).foldr (init := (([] : List Nat), Array.replicate n false))
      fun (e, _) acc =>
        (sort (fun i j => vs.rank[i]! ≤ vs.rank[j]!) (e.vars.map (·.1))).foldr (init := acc)
          fun v (l, seen) => if seen[v]! then (l, seen) else (v :: l, seen.set! v true)
    inequalities vs (count (Array.replicate n (0, 0)) 1 (les ++ lts)) vars les lts
  | (e, p) :: es =>
    match e.vars with
    | [] =>
      if e.const = 0 then equations vs es les lts else
      -- A false equation between numbers: make the constant negative
      return some (Thunk.mk fun _ => p.get.scale (-e.const))
    | (x, c) :: _ =>
      let xform : LinC → LinC := fun (t, q) =>
        let d := t.coeff x
        if d = 0 then (t, q) else
        let k := -d * c.abs / c
        let c' := c.abs
        (.mix k e c' t, Thunk.mk fun _ => .mix k p.get c' q.get)
      match ← equations vs (es.map xform) (les.map xform) (lts.map xform) with
      | some r => return some r
      | none =>
        setval x (-(← eval e (some x)) / c)
        return none

/-- The theorems `ths[i]` multiplied by the numbers in the certificate, positive except perhaps for
equations, add up to a false constraint `k >= &0`, or `k > &0` if some inequality among them is
strict.  The numbers are made integers first, and one strict inequality (if any) is added last. -/
def refutation (pths ths : Array Thm) (cert : Sum) : HolM Thm := do
  let d : Nat := cert.foldl (fun a (_, c) => a.lcm c.den) 1
  let add (strict : Bool) : Nat × Rat → HolM Thm → HolM Thm := fun (i, c) acc => do
    let acc ← acc
    let th := ths[i]!
    let k := c * (d : Rat)
    let n (k : Rat) : HolM (Term × Term) := return (← mk_numeral k.num.toNat, .var "n" num)
    let (pth, inst) ← match concl th with
      | .comb (.comb (.const "=" _) _) _ => pure (pths[2]!, (← term_of_rat k, .var "c" real))
      | .comb (.comb (.const "real_ge" _) _) _ => pure (pths[3]!, ← n k)
      | _ => if strict then pure (pths[5]!, ← n (k - 1)) else pure (pths[4]!, ← n k)
    MP (MP (INST [(← lhand (concl th), Term.var "x" real), (← lhand (concl acc), Term.var "y" real), inst] pth)
      th) acc
  let (lts, rest) := cert.partition fun (i, _) =>
    concl ths[i]! matches .comb (.comb (.const "real_gt" _) _) _
  let th := match lts with
    | [] => itlist (add false) rest (pure pths[1]!)
    | l :: ls => add true l (itlist (add false) (ls ++ rest) (pure pths[1]!))
  CONV_RULE (LAND_CONV SMT_POLY_CONV THENC REAL_RAT_REDUCE_CONV) th

end SmtLinear

open SmtLinear in
/-- A refutation, or a model, for the evaluation of terms with `evalTerm` -/
def smt_linear (kind : Term → Nat) (ths : List Thm) : HolM (Thm ⊕ Assignment) := do
  let pths ← thm_table "smt_linear"
  let (eq, ineq) := ths.partition fun th => is_eq (concl th)
  let (le, lt) := ineq.partition fun th => concl th matches .comb (.comb (.const "real_ge" _) _) _
  let pols (l : List Thm) := l.mapM fun th => return lin_of_hol (← lhand (concl th)) ([], 0)
  let eq_pols ← pols eq
  let le_pols ← pols le
  let lt_pols ← pols lt
  let all := eq_pols ++ le_pols ++ lt_pols
  let vs := Vars.make kind all
  let n := vs.terms.size
  let dom (p : List (Term × Rat) × Rat) : List Nat :=
    sort (fun i j => vs.rank[i]! ≤ vs.rank[j]!) (p.1.map fun (t, _) => vs.index.getD t 0)
  let (aliens, _) := all.foldr (init := (([] : List Nat), Array.replicate n false)) fun p acc =>
    (dom p).foldr (init := acc) fun v (l, seen) =>
      if seen[v]! then (l, seen) else
      (if RealArith.Linear.is_alien vs.terms[v]! then v :: l else l, seen.set! v true)
  let le' ← aliens.mapM fun v => do INST [(← rand vs.terms[v]!, Term.var "n" num)] pths[0]!
  let le := le ++ le'
  let le_lins := le_pols.map vs.lin ++ aliens.map fun v => ⟨0, [(v, 1)]⟩
  let number (k : Nat) (l : List Lin) : List LinC :=
    l.zipIdx k |>.map fun (p, i) => (p, Thunk.mk fun _ => [(i, 1)])
  let (r, m) ← (equations vs (number 0 (eq_pols.map vs.lin)) (number eq.length le_lins)
    (number (eq.length + le.length) (lt_pols.map vs.lin))).run
      { vars := vs, vals := .replicate n none, gens := .replicate n none }
  match r with
  | some cert => return .inl (← refutation pths (eq ++ le ++ lt).toArray cert.get)
  | none => return .inr m

/-! ### The theory solver for linear arithmetic

This is over the reals and over other types by way of the reals.  It uses the tables describing
the types and their operations in the field `smt_arith` of the state, which `extend_smt_arith`
(below, where they are explained) builds up: for the reals and the natural numbers in this file, and
for the integers later.  Each literal is mapped to a normalized inequality or equation over the
reals (using discreteness for `num` and `int`, where `x < y` becomes `x + 1 <= y`), and the
resulting set is passed to the solver above.  The hypotheses of a refutation are the literals actually
used.

Maximal non-arithmetic subterms ("aliens") are treated as variables, but those in the same
congruence class are all replaced by one term before a literal is normalized, which is how
equalities found by congruence closure reach this solver.  Products of aliens are variables to it
as well, so it is also told that such a product is equal to the result of replacing the terms in
it by sums or products that they are equated with.

In the other direction, suppose terms `s` and `t` are arguments of functions in the same
congruence class (e.g. of the same function, with any earlier arguments equal) and are equal in the
model found.  If the literals in fact imply `s = t`, that is returned.  A false equation `s = t` is
handled similarly if it fails in the model.  Whether `s = t` is implied is found by trying to refute
`s < t` and `t < s`, using just the constraints that hold with equality in the model and are
connected with those terms by way of the variables in them; for `num` and `int` the result may
also be a case split to be explored by the SAT solver.

The model is over the reals, though integers are chosen where possible.  For `num` and `int` two
more case splits allow for that.  If the sides of a false equation differ by a fraction in the model,
one must be less than the other.  Failing all else, if a term has a value `v` in the model that is not
an integer, it is either at most the integer part of `v` or greater ("branch and bound"); such
splits need not come to an end, so at most `smt_max_branches` of them are made in a call.

The functions `abs`, `max` and `min` are also treated as atomic, but with the obvious bounds (e.g.
`x <= abs x` and `--x <= abs x`) as extra constraints.  Only if such a term gets a wrong value in the
model is the case split (e.g. `abs x = x \/ abs x = --x`) returned for the SAT solver to explore. -/

hol_step freeze_net "SMT_ARITH.pth_real" [prove
   (hol!`(x < y <=> y - x > &0) /\ (x <= y <=> y - x >= &0) /\
     (x > y <=> x - y > &0) /\ (x >= y <=> x - y >= &0) /\
     (x:real = y <=> x - y = &0) /\
     (~(x < y) <=> x - y >= &0) /\ (~(x <= y) <=> x - y > &0) /\
     (~(x > y) <=> y - x >= &0) /\ (~(x >= y) <=> y - x > &0)`,
    REAL_ARITH_TAC)]

namespace SmtArith

/-- The tables in the form that the solver uses -/
structure Ctx where
  relations : List String
  binops : List String
  muls : List String
  pows : List String
  unops : List String
  /-- for each type: the conversion to the reals, `|- x = y \/ x < y \/ y < x`, the term for
  zero, and for a discrete type `|- x <= k \/ k < x` and how constants are written -/
  types : List (String × Conv × Thm × Term × Option (Thm × IntSyntax))
  /-- for each function given by cases the bounds, the cases and the kind -/
  specials : List (String × List Thm × Thm × Nat)

def Ctx.make [b : BasicConvs] : HolM Ctx := do
  let s := (← get).smt_arith
  let types ← s.types.mapM fun ty => do
    let some conv := b.find? ty.conv | failwith s!"no instance of BasicConvs has {ty.conv}"
    let ths ← thm_table ("SMT_ARITH " ++ ty.name)
    return (ty.name, conv, ths[0]!, ty.zero, ty.ints.map fun ints => (ths[1]!, ints))
  let specials ← s.specials.mapM fun (c, k) => do
    let ths ← thm_table ("SMT_ARITH " ++ c)
    return (c, ← CONJUNCTS ths[0]!, ths[1]!, k)
  return { relations := "=" :: s.rels, binops := s.bins ++ s.muls, muls := s.muls,
           pows := s.pows, unops := s.unops, types, specials }

variable (c : Ctx)

def Ctx.type? (ty : Ty) : Option (Conv × Thm × Term × Option (Thm × IntSyntax)) :=
  match ty with
  | .app s [] => c.types.lookup s
  | _ => none

/-- An arithmetic literal: negated?, relation, the two sides, type -/
def Ctx.dest_arith? (tm : Term) : Option (Bool × String × Term × Term × Ty) :=
  let (neg, atm) := match tm with
    | .comb (.const "~" _) p => (true, p)
    | _ => (false, tm)
  match atm with
  | .comb (.comb (.const r (.fn ty _)) s) t =>
    if c.relations.elem r && (c.type? ty).isSome then some (neg, r, s, t, ty) else none
  | _ => none

def Ctx.special? (tm : Term) : Option (List Thm × Thm × Nat) :=
  match headOf tm with
  | .const s _ => c.specials.lookup s
  | _ => none
def Ctx.is_special (tm : Term) : Bool := (c.special? tm).isSome

/-- Is it a constant for a number that is written with a function? -/
def is_literal : Term → Bool
  | .comb (.const "NUMERAL" _) _ | .comb (.comb (.const "DECIMAL" _) _) _ => true
  | _ => false

mutual
partial def Ctx.aliens {α : Type} (ins : Term → α → α) (tm : Term) (acc : α) : α :=
  match tm with
  | .comb (.comb (.const op _) l) r =>
    if c.binops.elem op then
      let acc' := Ctx.aliens ins l (Ctx.aliens ins r acc)
      if c.muls.elem op && Ctx.has_aliens l && Ctx.has_aliens r then ins tm acc' else acc'
    else if c.pows.elem op && is_numeral r then Ctx.aliens ins l acc
    else if op == "DECIMAL" then acc else Ctx.alien ins tm acc
  | .comb (.const op _) x =>
    if c.unops.elem op then if op == "NUMERAL" then acc else Ctx.aliens ins x acc
    else Ctx.alien ins tm acc
  | _ => Ctx.alien ins tm acc
partial def Ctx.alien {α : Type} (ins : Term → α → α) (tm : Term) (acc : α) : α :=
  ins tm (if c.is_special tm then itlist (Ctx.aliens ins) (strip_comb tm).2 acc else acc)
partial def Ctx.has_aliens (tm : Term) : Bool := Ctx.aliens (fun _ _ => true) tm false
end

/-- For the linear solver: the kind of the special function, if any, at the head of an atom, or of
the term whose embedding the atom is -/
def Ctx.kind (tm : Term) : Nat :=
  let tm' := match tm with
    | .comb (.const op _) t => if c.unops.elem op then t else tm
    | _ => tm
  match c.special? tm' with
  | some (_, _, k) => k
  | none => 0

def real_conv : Conv :=
  FROZEN_REWRITE_CONV "SMT_ARITH.pth_real" I THENC
  FROZEN_REWRITE_CONV "SMT_ARITH.pushes" TOP_DEPTH_CONV THENC LAND_CONV SMT_POLY_CONV

/-- From `A |- lit` to `A |- p = &0`, `p >= &0` or `p > &0`; fails if the literal is not an
arithmetic one -/
def Ctx.norm_rule (th : Thm) : HolM Thm := do
  let tm := concl th
  let some (neg, r, _, _, ty) := c.dest_arith? tm | failwith "dest_arith"
  if neg && r == "=" then failwith "norm" else
  let some (conv, _) := c.type? ty | failwith "find"
  EQ_MP ((← conv THENC real_conv) tm) th

def Ctx.norm (tm : Term) : HolM Thm := do
  match (← getThe HolState).smt_memo.norm[tm]? with
  | some th => return th
  | none =>
    let th ← c.norm_rule (← ASSUME tm)
    modifyThe HolState fun st => { st with
      smt_memo := { st.smt_memo with norm := st.smt_memo.norm.insert tm th } }
    return th

/-- The bounds for a term built by one of the special functions -/
def Ctx.special_bounds (tm : Term) : HolM (List Thm) := do
  match (← getThe HolState).smt_memo.bounds[tm]? with
  | some ths => return ths
  | none =>
    let some (bths, _) := c.special? tm | failwith "find"
    let ths ← bths.mapM fun th => do (← PART_MATCH rand th) tm
    modifyThe HolState fun st => { st with
      smt_memo := { st.smt_memo with bounds := st.smt_memo.bounds.insert tm ths } }
    return ths

/-- The theorem giving its possible values -/
def Ctx.special_cases (tm : Term) : HolM Thm := do
  let some (_, cth, _) := c.special? tm | failwith "find"
  (← PART_MATCH (fun tm => do lhand (← lhand tm)) cth) tm

/-- The atoms of a polynomial over the reals -/
partial def poly_atoms (tm : Term) (acc : List Term) : List Term :=
  if is_ratconst tm then acc else
  match tm with
  | .comb (.comb (.const "real_add" _) l) r | .comb (.comb (.const "real_mul" _) l) r
  | .comb (.comb (.const "real_sub" _) l) r | .comb (.comb (.const "real_div" _) l) r =>
    poly_atoms l (poly_atoms r acc)
  | .comb (.comb (.const "real_pow" _) l) _ | .comb (.const "real_neg" _) l => poly_atoms l acc
  | _ => insert tm acc

/-- The pairs `(f,x)` such that `f` is applied to `x` somewhere in `tm`, where `x` is of an
arithmetic type and the function at the head is not arithmetic -/
partial def Ctx.apps' (tm : Term) (acc : List (Term × Term)) : List (Term × Term) :=
  match tm with
  | .comb _ _ =>
    if is_numeral tm then acc else
    let free := match headOf tm with
      | .const s _ => !(c.binops.elem s || c.unops.elem s || c.relations.elem s)
      | .var .. => true
      | _ => false
    let acc := inside tm acc
    if free then pairs tm acc else acc
  | _ => acc
where
  inside : Term → List (Term × Term) → List (Term × Term)
    | .comb f x, acc => inside f (Ctx.apps' x acc)
    | _, acc => acc
  pairs : Term → List (Term × Term) → List (Term × Term)
    | .comb f x, acc =>
      let acc := pairs f acc
      if (c.type? (type_of x)).isSome && !acc.any (fun (g, y) => g == f && y == x)
      then (f, x) :: acc else acc
    | _, acc => acc

def Ctx.apps (tm : Term) : HolM (List (Term × Term)) := do
  match (← getThe HolState).smt_memo.apps[tm]? with
  | some l => return l
  | none =>
    let l := c.apps' tm []
    modifyThe HolState fun st => { st with
      smt_memo := { st.smt_memo with apps := st.smt_memo.apps.insert tm l } }
    return l

/-- Apply a conversion to both arguments of a binary operator, the second one first.  It gives
nothing if it would change nothing, and so does this. -/
@[specialize] def binary {m : Type → Type} [Monad m] [MonadLiftT HolM m]
    (conv : Term → m (Option Thm)) (tm : Term) : m (Option Thm) := do
  match tm with
  | .comb fl@(.comb op l) r =>
    let rth ← conv r
    let lth ← conv l
    match lth, rth with
    | some lth, some rth => return some (← (MK_COMB (AP_TERM op lth, rth) : HolM Thm))
    | none, some rth => return some (← (AP_TERM fl rth : HolM Thm))
    | some lth, none => return some (← (AP_THM (AP_TERM op lth) r : HolM Thm))
    | none, none => return none
  | _ => return none

/-- `mapfilter` in a state: the last element is processed first. -/
@[specialize] def mapfilterS {σ α β : Type} (f : α → StateT σ HolM β) (l : List α) :
    StateT σ HolM (List β) :=
  l.foldrM (init := []) fun a acc => do
    match ← (fun s => tryCatch (do let (b, s) ← f a s; return (some b, s)) fun _ => pure (none, s))
      with
    | none => return acc
    | some b => return b :: acc

/-- The term put for the aliens of each congruence class, by the representative -/
abbrev Firsts := TermMap Term
abbrev M := StateT Firsts HolM

variable (rep : Term → Term)

/-- `|- tm = tm'` with one term for all the aliens of each class throughout the literal or
arithmetic term `tm`: a constant that they are equated with, or else the first of them met.
Nothing if there is no change. -/
partial def Ctx.reduce (tm : Term) : M (Option Thm) := do
  if is_literal tm then return none else
  match tm with
  | .comb (.comb (.const op _) _) r =>
    if c.binops.elem op || c.relations.elem op || c.pows.elem op && is_numeral r then
      binary Ctx.reduce tm
    else alien
  | .comb f@(.const op _) x =>
    if op == "~" || c.unops.elem op then
      match ← Ctx.reduce x with
      | some th => return some (← (AP_TERM f th : HolM Thm))
      | none => return none
    else alien
  | _ => alien
where
  alien : M (Option Thm) := do
    let r := rep tm
    match (← getThe Firsts)[r]? with
    | none =>
      modifyThe Firsts (·.insert r tm)
      return none
    | some a =>
      if a == tm then return none
      else return some (← (do ASSUME (mk_eq (tm, a)) : HolM Thm))

/-- From `A |- lit` to `A' |- p = &0`, `p >= &0` or `p > &0` after that -/
def Ctx.normal (th : Thm) : M Thm := do
  let th' : Thm ← match ← c.reduce rep (concl th) with
    | some eq => (EQ_MP eq th : HolM Thm)
    | none => pure th
  (do PROVE_HYP th' (c.norm (concl th')) : HolM Thm)

/-- The polynomial `p` alone, for a literal -/
def Ctx.poly (tm : Term) : M Term := do
  let tm' : Term ← match ← c.reduce rep tm with
    | some eq => (rand (concl eq) : HolM Term)
    | none => pure tm
  (do lhand (concl (← c.norm tm')) : HolM Term)

/-- The state while a model is examined -/
structure S where
  firsts : Firsts
  model : SmtLinear.Assignment
  /-- groups of constraints that hold with equality in the model, by the atoms in them -/
  groups : Option (List (List Term × List Thm)) := none

abbrev MM := StateT S HolM

def liftM {α : Type} (x : M α) : MM α := fun s => do
  let (a, f) ← x s.firsts
  return (a, { s with firsts := f })
def valueOf (p : Term) : MM Rat := fun s => do
  let (a, m) ← SmtLinear.evalTerm p s.model
  return (a, { s with model := m })

/-- The value of a term in the model -/
def Ctx.valof (tm : Term) : MM Rat := do
  let some (_, _, zero, _) := c.type? (type_of tm) | failwith "find"
  valueOf (← liftM (c.poly rep (← (mk_eq (tm, zero) : HolM Term))))

/-- The cases for those of the special functions that have the wrong value in the model -/
def Ctx.wrong (specials : List (Term × List Thm)) : MM (List Thm) :=
  mapfilterS (l := specials) fun (tm, _) => do
    let th ← c.special_cases tm
    for eq in disjuncts (concl th) do
      if (← valueOf (← liftM (c.poly rep eq))) = 0 then fail
    return th

/-- The constraints that hold with equality fall into groups with no atoms in common, of which only
the ones sharing atoms with `s < t` matter for a refutation of that, given that `s = t` in the
model: it can only use constraints `p >= &0` with `p` zero there, since the sum of multiples of them
that it has to bound `s - t` is zero there as well.  (At least that is so for the real numbers:
for the other types this may lose a refutation that relies on the values being integers, which the
case split still covers.) -/
def connected (cs : List Thm) (th : Thm) : MM (List Thm) := do
  let gs ← match (← get).groups with
    | some gs => pure gs
    | none =>
      let zeros ← cs.foldrM (init := []) fun th acc => do
        if (← valueOf (← lhand (concl th))) = 0 then return th :: acc else return acc
      let gs ← zeros.foldrM (init := ([] : List (List Term × List Thm))) fun th gs => do
        let a := poly_atoms (← lhand (concl th)) []
        let (yes, no) := gs.partition fun (b, _) => a.any (mem · b)
        return (itlist (union ∘ (·.1)) yes a, th :: yes.flatMap (·.2)) :: no
      modify fun s => { s with groups := some gs }
      pure gs
  let a := poly_atoms (← lhand (concl th)) []
  if a.isEmpty then return [th] else
  return th :: gs.flatMap fun (b, ths) => if a.any (mem · b) then ths else []

mutual
/-- A product is equal to the same thing with each term in it that is equated with a sum or product
replaced by that, and so on inside it (but not for a class within its own replacement): this is
how the equalities reach nonlinear terms.  Nothing if there is no change. -/
partial def Ctx.replace (sums : TermMap Term) (path : List Term) (tm : Term) :
    HolM (Option Thm) := do
  let cl := rep tm
  match sums[cl]? with
  | some r =>
    if r == tm || mem cl path then Ctx.descend sums path tm else
    let th ← ASSUME (mk_eq (tm, r))
    match ← Ctx.descend sums (cl :: path) r with
    | some th' => return some (← TRANS th th')
    | none => return some th
  | none => Ctx.descend sums path tm
partial def Ctx.descend (sums : TermMap Term) (path : List Term) (tm : Term) :
    HolM (Option Thm) := do
  match tm with
  | .comb (.comb (.const op _) _) _ =>
    if c.binops.elem op then binary (Ctx.replace sums path) tm else return none
  | .comb f@(.const op _) x =>
    if c.unops.elem op && op != "NUMERAL" then
      match ← Ctx.replace sums path x with
      | some th => return some (← AP_TERM f th)
      | none => return none
    else return none
  | _ => return none
end

def pairLt (p q : Term × Term) : Ordering := (compare_term p.1 q.1).then (compare_term p.2 q.2)

def mk_const (n : Int) : IntSyntax → HolM Term
  | .numeral => if n < 0 then failwith "mk_numeral" else mk_numeral n.toNat
  | .embedded amp neg => do
    let tm ← mk_comb (amp, ← mk_numeral n.natAbs)
    if n < 0 then mk_comb (neg, tm) else return tm

def Ctx.solve (lits : List Term) : HolM (List Thm) := do
  let arith := lits.filterMap fun l => (c.dest_arith? l).map fun p => (l, p)
  let (pos, neqs) := arith.partition fun (_, neg, r, _) => !(neg && r == "=")
  let mut firsts' : Firsts := {}
  let mut sums' : TermMap Term := {}
  for (_, _, r, s, t, _) in pos do
    if r == "=" then
      for u in [s, t] do
        let al := c.aliens insert u []
        if al.isEmpty then firsts' := firsts'.insert (rep u) u
        else if al != [u] then sums' := sums'.insert (rep u) u
  -- Terms whose equality matters: the sides of false equations, and the arguments of
  -- functions in the same congruence class (so with any earlier arguments equal), one for
  -- each class of argument
  let neqpairs := neqs.map fun (_, _, _, s, t, _) => (s, t)
  let (args, _) ← lits.foldrM (init := (([] : List (Term × Term)), ({} : TermMap (TermMap Unit))))
    fun lit acc => do
      return (← c.apps lit).foldr (init := acc) fun (f, x) (acc, seen) =>
        let rf := rep f
        let rx := rep x
        let row := seen.getD rf {}
        if row.contains rx then (acc, seen)
        else ((rf, x) :: acc, seen.insert rf (row.insert rx ()))
  let ins (tm : Term) (acc : List Term × TermMap Unit) :=
    if acc.2.contains tm then acc else (tm :: acc.1, acc.2.insert tm ())
  let (als, _) :=
    itlist (fun (s, t) acc => c.aliens ins s (c.aliens ins t acc))
      (pos.map (fun (_, _, _, s, t, _) => (s, t)) ++ neqpairs)
      (itlist (fun (_, x) acc => c.aliens ins x acc) args ([], {}))
  let sums := sums'
  let build : M (List Thm × List (Term × List Thm)) := do
    let products ← if sums.isEmpty then pure [] else
      mapfilterS (l := als) fun tm => do
        match ← (c.descend rep sums [] tm : HolM (Option Thm)) with
        | some th => c.normal rep th
        | none => fail
    -- The special functions with their bounds
    let specials ← (als.filter c.is_special).mapM fun tm => do
      return (tm, ← (← (c.special_bounds tm : HolM (List Thm))).mapM (c.normal rep))
    let ps ← pos.mapM fun (l, _) => do c.normal rep (← (ASSUME l : HolM Thm))
    return (ps ++ products ++ specials.flatMap (·.2), specials)
  let ((cs, specials), firsts) ← build firsts'
  match ← smt_linear c.kind cs with
  | .inl th => return [th]
  | .inr model =>
  let examine : MM (List Thm) := do
    let ths ← c.wrong rep specials
    if !ths.isEmpty then return ths else
    let litset : TermMap Unit := lits.foldl (fun m l => m.insert l ()) {}
    let known (x y : Term) : HolM Bool := return litset.contains (← mk_neg (← mk_eq (x, y)))
    -- Pairs of such arguments with the same value in the model, not yet known to be different
    let (argpairs, _) ← args.foldrM
      (init := (([] : List (Term × Term)), ({} : TermMap (List (Rat × List Term)))))
      fun (rf, x) (acc, table) => do
        let v ← c.valof rep x
        let row := table.getD rf []
        let xs := (row.lookup v).getD []
        let table := table.insert rf ((v, x :: xs) :: row.filter (·.1 != v))
        let acc ← xs.foldrM (init := acc) fun x' acc => do
          if (← known x x') || (← known x' x) then return acc else
          return (if compare_term x x' == .lt then (x, x') else (x', x)) :: acc
        return (acc, table)
    let argpairs := setify pairLt argpairs
    -- For each such pair that the model makes equal consider s < t and t < s.  If both are
    -- impossible, or the type is discrete (when ruling out one sharpens the other), return a
    -- trichotomy together with whatever was ruled out.  But a case that is possible only with a
    -- wrong value for a special function settles nothing
    let ths ← (neqpairs ++ argpairs).foldrM (init := []) fun (s, t) acc => do
      let some (_, tri, _, branch) := c.type? (type_of s) | failwith "find"
      let dense := branch.isNone
      let vt ← c.valof rep t
      let d := (← c.valof rep s) - vt
      -- The sides differ in the model: but if those of a false equation over num or int
      -- differ by a fraction, one must be less
      if d != 0 && (dense || d.den == 1 || !neqpairs.any fun (s', t') => s' == s && t' == t)
      then return acc else
      let (x, y) ← dest_eq (← lhand (concl tri))
      let th ← INST [(s, x), (t, y)] tri
      let (lt1, lt2) ← dest_disj (← rand (concl th))
      if litset.contains lt1 || litset.contains lt2 then return acc else
      if d != 0 then return th :: acc else
      let rule (lt : Term) : MM (List Thm × List Thm) := do
        let ths ← connected cs (← liftM (c.normal rep (← (ASSUME lt : HolM Thm))))
        match ← smt_linear c.kind ths with
        | .inl th => return ([← (NOT_INTRO (DISCH lt th) : HolM Thm)], [])
        | .inr model' =>
          -- Only the special functions constrained here matter
          let relevant := specials.filter fun (_, bs) => bs.any fun b => ths.any (equals_thm b)
          if relevant.isEmpty then return ([], []) else
          let s ← get
          let (ws, s') ← (c.wrong rep relevant { s with model := model' } : HolM _)
          set { s with firsts := s'.firsts }
          return ([], ws)
      let (ths1, ws1) ← rule lt1
      let (ths2, ws2) ← rule lt2
      let ths := ths1 ++ ths2
      if !ws1.isEmpty || !ws2.isEmpty then return ws1 ++ ws2 ++ acc
      else if dense && ths.length < 2 then return acc else
      return th :: ths ++ acc
    let st ← getThe HolState
    if !ths.isEmpty || st.smt_branches ≥ st.smt_max_branches then return ths else
    -- Otherwise, if some term of type num or int has a value v in the model that is not an
    -- integer, split on whether it is at most the integer part of v ("branch and bound").  Only a
    -- term with no such term inside it is used, and the candidates are taken in turn, starting
    -- with those of least absolute value, since which of them has a fraction forced on it cannot
    -- be seen
    let branch (a : Term) : Option (Thm × IntSyntax) := do
      let (_, _, _, b) ← c.type? (type_of a)
      b
    let fracs ← mapfilterS (l := als) fun a => do
      if (branch a).isNone then fail else
      let v ← c.valof rep a
      if v.den == 1 then fail else return (a, v)
    let fracs := sort (fun (_, v) (_, w) => v.abs < w.abs)
      (fracs.filter fun (a, _) => !fracs.any fun (b, _) => b != a && free_in b a)
    let some (a, v) := fracs[st.smt_branches % fracs.length]? | return []
    let some (th, ints) := branch a | return []
    modifyThe HolState fun st => { st with smt_branches := st.smt_branches + 1 }
    let split : HolM (List Thm) := do
      let le ← lhand (concl th)
      return [← INST [(a, ← lhand le), (← mk_const v.floor ints, ← rand le)] th]
    tryCatch split fun _ => return []
  return (← examine { firsts, model }).1

end SmtArith

/-- The solver, for `extend_smt_theories` -/
def SMT_ARITH [BasicConvs] (rep : Term → Term) (lits : List Term) : HolM (List Thm) := do
  SmtArith.Ctx.solve (← SmtArith.Ctx.make) rep lits

instance : BasicConvs := BasicConvs.extendTheory inferInstance "arith" SMT_ARITH

/-! ### Add a type to those that the solver deals with

Besides the name of the type, this is given:

* the names of the constants over it that are to be interpreted: the relations `<`, `<=`, `>`
  and `>=`; the binary operations other than multiplication; multiplication; powers (interpreted
  when the exponent is a numeral); and the unary operations, among them the embedding of the type
  in the reals and any embeddings of other types in it;
* a conversion, by its name in the current instance of `BasicConvs`, taking a literal over the type
  (an equation, or one of those relations or its negation) to an equivalent literal over the reals,
  and theorems to be used as rewrite rules on the result, which push the embedding in the reals
  through the operations;
* a theorem `|- x = y \/ x < y \/ y < x`, the term for zero and, if the type is discrete, a theorem
  `|- x <= k \/ k < x` with the way of writing the constant for an integer to put for `k`;
* functions given by cases, such as `abs`: for each its name, bounds that always hold, the cases,
  and whether the value is the least (1) or the greatest (2) allowed by the bounds. -/

def extend_smt_arith [b : BasicConvs] (name : String) :
    List String × List String × List String × List String × List String →
    String × List (HolM Thm) →
    HolM Thm × HolM Term × Option (HolM Thm × HolM IntSyntax) →
    List (String × HolM Thm × HolM Thm × Nat) → HolM Unit
  | (rels, bins, muls, pows, unops), (conv, push), (tri, zero, branch), special => do
    if (b.find? conv).isNone then failwith s!"no instance of BasicConvs has {conv}"
    let old := (← get).smt_arith
    -- those of `thm_table` do not have their proofs
    let st ← get
    let pushes ← ((st.thm_tables["SMT_ARITH.pushes"]?.map (·.full)).getD #[]).mapM (·.lift st.theory)
    let push ← runAll push
    save_table "SMT_ARITH.pushes" (pushes ++ push)
    freeze_net "SMT_ARITH.pushes" ((← thm_table "SMT_ARITH.pushes").toList.map pure)
    let tri ← tri
    let zero ← zero
    let ints ← match branch with
      | none => save_table ("SMT_ARITH " ++ name) #[tri]; pure none
      | some (th, ints) => save_table ("SMT_ARITH " ++ name) #[tri, ← th]; pure (some (← ints))
    for (c, bth, cth, _) in special do
      save_table ("SMT_ARITH " ++ c) #[← bth, ← cth]
    modify fun st => { st with
      smt_arith := {
        rels := old.rels ++ rels, bins := old.bins ++ bins, muls := old.muls ++ muls
        pows := old.pows ++ pows, unops := old.unops ++ unops
        types := old.types ++ [{ name, conv, zero, ints }]
        specials := old.specials ++ special.map fun (c, _, _, k) => (c, k) }
      smt_interpreted := rels ++ bins ++ muls ++ pows ++ unops ++ st.smt_interpreted }
    extend_smt_theories "arith"

/-! ### The reals themselves, where the only rewriting needed is to write
decimals as fractions. -/

instance : BasicConvs := BasicConvs.extend inferInstance "SMT_ARITH real" ALL_CONV

hol_step extend_smt_arith "real"
 (["real_lt", "real_le", "real_gt", "real_ge"],
  ["real_add", "real_sub", "real_div"], ["real_mul"], ["real_pow"],
  ["real_neg", "real_of_num"])
 ("SMT_ARITH real", [DECIMAL])
 (REAL_ARITH hol!`x:real = y \/ x < y \/ y < x`, hol!`&0:real`, none)
 [("real_abs", REAL_ARITH hol!`x:real <= abs x /\ --x <= abs x`,
               REAL_ARITH hol!`abs x:real = x \/ abs x = --x`, 1),
  ("real_max", REAL_ARITH hol!`x:real <= max x y /\ y <= max x y`,
               REAL_ARITH hol!`max x y:real = x \/ max x y = y`, 1),
  ("real_min", REAL_ARITH hol!`x:real >= min x y /\ y >= min x y`,
               REAL_ARITH hol!`min x y:real = x \/ min x y = y`, 2)]

/-! ### The natural numbers

Both sides of a literal are normalized before they are embedded in the reals, with `SUC x` written
`x + 1` first, so that a product such as `SUC x * y` is multiplied out.  The embedding is then
pushed through sums and multiplication by numerals, but other products stay inside it, as atoms
that the linear solver above knows are not negative. -/

hol_step freeze_net "SMT_ARITH num" [prove
 (hol!`(m < n <=> real_of_num m + &1 <= real_of_num n) /\
   (m <= n <=> real_of_num m <= real_of_num n) /\
   (m > n <=> real_of_num n + &1 <= real_of_num m) /\
   (m >= n <=> real_of_num n <= real_of_num m) /\
   (m = n <=> real_of_num m = real_of_num n) /\
   (~(m < n) <=> real_of_num n <= real_of_num m) /\
   (~(m <= n) <=> real_of_num n + &1 <= real_of_num m) /\
   (~(m > n) <=> real_of_num m <= real_of_num n) /\
   (~(m >= n) <=> real_of_num m + &1 <= real_of_num n)`,
  REWRITE_TAC [REAL_OF_NUM_ADD, REAL_OF_NUM_LE, REAL_OF_NUM_EQ] THEN
  REWRITE_TAC [GSYM ADD1, LE_SUC_LT, GT, GE, NOT_LT, NOT_LE])]
hol_step freeze_net "ADD1" [ADD1]

namespace SmtArith

partial def suc_conv : TermConv := fun tm =>
  match tm with
  | .comb (.const "SUC" _) _ => do
    (← RAND_CONV suc_conv THENC FROZEN_REWRITE_CONV "ADD1" I) tm
  | .comb (.comb (.const "+" _) _) _ | .comb (.comb (.const "*" _) _) _ => do
    (← BINOP_CONV suc_conv) tm
  | _ => REFL tm

def num_conv : TermConv := fun tm => do
  let conv := BINOP_CONV (suc_conv THENC NUM_NORMALIZE_CONV)
  (← (if is_neg tm then RAND_CONV conv else conv) THENC FROZEN_REWRITE_CONV "SMT_ARITH num" I) tm

end SmtArith

instance : BasicConvs := BasicConvs.extend inferInstance "SMT_ARITH num" SmtArith.num_conv

hol_step do
  let pth_mul ← prove
   (hol!`real_of_num(NUMERAL k * n) = real_of_num(NUMERAL k) * real_of_num n /\
     real_of_num(n * NUMERAL k) = real_of_num n * real_of_num(NUMERAL k)`,
    REWRITE_TAC [REAL_OF_NUM_MUL])
  extend_smt_arith "num"
   (["<", "<=", ">", ">="], ["+"], ["*"], [], ["SUC", "NUMERAL"])
   ("SMT_ARITH num", [GSYM REAL_OF_NUM_ADD, GSYM REAL_OF_NUM_SUC, pth_mul])
   (prove (hol!`x:num = y \/ x < y \/ y < x`, MESON_TAC [LT_CASES]), hol!`0`,
    some (prove (hol!`x:num <= k \/ k < x`, REWRITE_TAC [LET_CASES]), return .numeral))
   [("MAX", prove (hol!`x <= MAX x y /\ y <= MAX x y`,
                 REWRITE_TAC [MAX] THEN MESON_TAC [LE_CASES, LE_REFL]),
            prove (hol!`MAX x y = x \/ MAX x y = y`,
                 REWRITE_TAC [MAX] THEN MESON_TAC []), 1),
    ("MIN", prove (hol!`x >= MIN x y /\ y >= MIN x y`,
                 REWRITE_TAC [MIN, GE] THEN MESON_TAC [LE_CASES, LE_REFL]),
            prove (hol!`MIN x y = x \/ MIN x y = y`,
                 REWRITE_TAC [MIN] THEN MESON_TAC []), 2)]

hol_step modify fun st => { st with
  smt_commutative := ["real_add", "real_mul", "+", "*"] ++ st.smt_commutative }

/-! ### Lemmas for the SMT rule to instantiate by matching, about the operations
on natural numbers that the solver sees as atomic: these constrain them. -/

hol_step extend_smt_lemmas
 [prove (hol!`!m n:num. (n <= m ==> (m - n) + n = m) /\ (m <= n ==> m - n = 0)`,
        REWRITE_TAC [SUB_ADD, SUB_EQ_0]),
  prove (hol!`!n. (n = 0 ==> PRE n = 0) /\ (~(n = 0) ==> PRE n + 1 = n)`,
        INDUCT_TAC THEN REWRITE_TAC [PRE, NOT_SUC, ADD1]),
  DIVISION, DIV_ZERO, MOD_ZERO, EVEN_MOD, ODD_MOD]

hol_load loadSmtArith

/-- Load everything up to `calc_rat.ml`. -/
def loadCalcRat : HolM Unit := do
  loadReal
  loadCalcRatMl
  loadSmtArith

end HOL
