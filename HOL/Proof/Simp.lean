import HOL.Proof.Itab
/-
Simplification and rewriting: `simp.ml` of HOL Light (John Harrison, University of
Cambridge Computer Laboratory; copyright University of Cambridge 1998, John Harrison
1998-2007; see its LICENSE).

The nets of upstream contain conversions, i.e. closures.  Here the basic net is part of
the state, which is pure data, so nets contain descriptions of conversions (`Gconv`):
theorems prepared for matching, and names of basic conversions like `GEN_BETA_CONV`.
Other conversions, which a user enters with `net_of_conv` or `ss_of_conv`, are kept in a
list beside the net (`ConvNet`).
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq

/-! ### Basic conversions -/

/-- The conversions that `extend_basic_convs` can refer to by name.  The functions that use
the basic net (`REWRITE_TAC`, `SIMP_TAC`, ...) have an instance of this class as an
implicit argument.  A file that defines a new basic conversion declares

  instance : BasicConvs := BasicConvs.extend inferInstance "NAME" NAME

and executes `extend_basic_convs ("NAME", pattern)`, and everything after it finds the
new instance.  A function that is used before and after that and calls the rewriter
should have `[BasicConvs]` as an argument too; otherwise it ignores later conversions. -/
structure ConvTable where
  find? : String → Option Conv
  /-- the functions that recognize values for the rule `SMT`; see `extend_smt_values` -/
  value? : String → Option (Term → Bool) := fun _ => none

@[inherit_doc ConvTable]
class BasicConvs extends ConvTable where
  /-- the theory solvers of the rule `SMT`; see `Smt.lean` -/
  theory? : String → Option (ConvTable → (Term → Term) → List Term → HolM (List Thm)) :=
    fun _ => none

@[instance_reducible] def BasicConvs.extend (old : BasicConvs) (name : String) (conv : Conv) : BasicConvs :=
  { old with find? := fun s => if s == name then some conv else old.find? s }

/-- Add a function recognizing values, with a name for `extend_smt_values`. -/
@[instance_reducible] def BasicConvs.extendValue (old : BasicConvs) (name : String)
    (p : Term → Bool) : BasicConvs :=
  { old with value? := fun s => if s == name then some p else old.value? s }

/-- Add a theory solver, with a name for the list `smt_theories`. -/
@[instance_reducible] def BasicConvs.extendTheory (old : BasicConvs) (name : String)
    (f : [BasicConvs] → (Term → Term) → List Term → HolM (List Thm)) : BasicConvs :=
  { old with theory? := fun s =>
      if s == name then some fun t => @f { toConvTable := t } else old.theory? s }

/-- No basic conversions, the state in `simp.ml`. -/
instance BasicConvs.empty : BasicConvs := { find? := fun _ => none }

/-- Is the term one of the constants of a type, like a numeral or a truth value?
`smt_value` of `smt.ml`. -/
def ConvTable.isValue (t : ConvTable) (names : List String) (tm : Term) : Bool :=
  tm == .const "T" .bool || tm == .const "F" .bool ||
    names.any fun n => match t.value? n with
      | some p => p tm
      | none => false

/-- `gconv net` upstream. -/
structure ConvNet where
  net : Net PGconv := empty_net
  /-- the conversions `.loc i` -/
  convs : Array TermConv := #[]
  /-- the conversions `.named s` -/
  basic : BasicConvs := .empty
  deriving Inhabited

/-- The net without elements. -/
def empty_convnet : ConvNet := {}

/-! ### Primitive rewriting conversions: unconditional and conditional equations -/

private def impLhs (tm : Term) : HolM Term := do lhs (← dest_imp tm).2

def REWR_CONV : HolM Thm → Conv := PART_MATCH lhs

def IMP_REWR_CONV : HolM Thm → Conv := PART_MATCH impLhs

/-! ### Versions with ordered rewriting

We must have `l' > r'` for the rewrite `|- l = r` (or `|- c ==> (l = r)`) to apply. -/

private def ordered (ord : Term → Term → Bool) (conv : TermConv) : TermConv := fun tm => do
  let thm ← conv tm
  let (l, r) ← dest_eq (concl thm)
  if ord l r then return thm else failwith "ORDERED_REWR_CONV: wrong orientation"

private def orderedImp (ord : Term → Term → Bool) (conv : TermConv) : TermConv := fun tm => do
  let thm ← conv tm
  let (l, r) ← dest_eq (← rand (concl thm))
  if ord l r then return thm else failwith "ORDERED_IMP_REWR_CONV: wrong orientation"

def ORDERED_REWR_CONV (ord : Term → Term → Bool) (th : HolM Thm) : Conv := do
  return ordered ord (← REWR_CONV th)

def ORDERED_IMP_REWR_CONV (ord : Term → Term → Bool) (th : HolM Thm) : Conv := do
  return orderedImp ord (← IMP_REWR_CONV th)

/-- Standard AC-compatible term ordering: a "dynamic" lexicographic ordering.

This is a slight hack to make AC normalization work.  However I *think* it's properly AC
compatible, i.e. monotonic and total, WF on ground terms (over necessarily finite
signature) and with the properties for any binary operator `+`:

        (x + y) + z > x + (y + z)
        x + y > y + x                   iff x > y
        x + (y + z) > y + (x + z)       iff x > y

The idea is that when invoking lex ordering with identical head operator "f", one sticks
"f" at the head of an otherwise arbitrary ordering on subterms (the built-in CAML one).
This avoids the potentially inefficient calculation of term size in the standard
orderings. -/
partial def term_order : Term → Term → Bool := dyn_order (.const "T" .bool)
where
  lexify (ord : Term → Term → Bool) : List Term → List Term → Bool
    | [], _ => false
    | _, [] => true
    | h1 :: t1, h2 :: t2 => ord h1 h2 || (h1 == h2 && lexify ord t1 t2)
  dyn_order (top tm1 tm2 : Term) : Bool :=
    let (f1, args1) := strip_comb tm1
    let (f2, args2) := strip_comb tm2
    if f1 == f2 then lexify (dyn_order f1) args1 args2
    else if f2 == top then false
    else if f1 == top then true
    else compare_term f1 f2 == .gt

/-! ### Interpretation of the elements of nets -/

private def etaVar (th : Thm) : HolM Term := do rand (concl th)

def runGconv (net : ConvNet) : Gconv → TermConv
  | .rewr m => runMatch lhs m
  | .orderedRewr m => ordered term_order (runMatch lhs m)
  | .impRewr m => runMatch impLhs m
  | .orderedImpRewr m => orderedImp term_order (runMatch impLhs m)
  | .eta th => fun tm => do
    match tm with
    | .abs y ty (.comb t y') =>
      let v : Term := .var y ty
      if v == y' && !free_in v t then INSTANTIATE (← term_match [] (← etaVar th) t) (th.lift (← get).theory)
      else failwith "REWR_CONV (ETA_AX special case)"
    | _ => failwith "REWR_CONV (ETA_AX special case)"
  | .cong n m => runMatch (fun tm => do lhand (← funpowM n rand tm)) m
  | .named s => fun tm => do
    match net.basic.find? s with
    | some conv => (← conv) tm
    | none => failwith s!"no basic conversion {s}"
  | .valued s => fun tm => do
    match net.basic.find? s with
    | some conv =>
      if (strip_comb tm).2.all (net.basic.isValue (← get).smt_values) then (← conv) tm else fail
    | none => failwith s!"no basic conversion {s}"
  | .loc i => fun tm => do
    match net.convs[i]? with
    | some conv => conv tm
    | none => failwith "runGconv"

/-- Elements are ordered by priority; equal ones are kept in the order of insertion. -/
private def cmpGconv (a b : PGconv) : Ordering := if a.1 < b.1 then .lt else .gt

/-- `enter`, for nets of conversions -/
def enterGconv (lconsts : List Term) (p : Term × PGconv) (net : ConvNet) : ConvNet :=
  { net with net := enter cmpGconv lconsts p net.net }

/-! ### Making nets -/

/-- Create a gconv net for a theorem as a (cond) rewrite.  The `rep` flag will cause any
trivially looping rewrites to be modified, and any that are permutative to be ordered
w.r.t. the standard order.  The idea is that this flag will be set iff the conversion is
going to get repeated.  This includes a completely ad hoc but useful special case for
`ETA_AX`, which forces a first order match (otherwise it would loop on a lambda). -/
def net_of_thm (rep : Bool) (th : HolM Thm) (net : ConvNet) : HolM ConvNet := do
  let th ← th
  let tm := concl th
  let lconsts := freesl (hyp th)
  let matchable (s t : Term) : HolM Bool := can (term_match lconsts s t)
  let rewr (l : Term) (th : HolM Thm) (f : PreMatch → Gconv) : HolM ConvNet := do
    return enterGconv lconsts (l, (1, f (← prepMatch false lhs th))) net
  let impRewr (l : Term) (th : HolM Thm) (f : PreMatch → Gconv) : HolM ConvNet := do
    return enterGconv lconsts (l, (3, f (← prepMatch false impLhs th))) net
  let equation (l r : Term) : HolM ConvNet := do
    if rep && free_in l r then rewr l (EQT_INTRO th) .rewr
    else if ← (if rep then (do return (← matchable l r) && (← matchable r l)) else pure false) then
      rewr l th .orderedRewr
    else rewr l th .rewr
  match tm with
  | .comb (.comb (.const "=" _) l) r =>
    match l, r with
    | .abs x ty (.comb v x'), .var .. =>
      if x' == .var x ty && v == r && x' != v then
        return enterGconv lconsts (l, (1, .eta th)) net
      else equation l r
    | _, _ => equation l r
  | .comb (.comb _ t) (.comb (.comb (.const "=" _) l) r) =>
    if rep && free_in l r then
      impRewr l (DISCH t (EQT_INTRO (UNDISCH th))) .impRewr
    else if ← (if rep then (do return (← matchable l r) && (← matchable r l)) else pure false) then
      impRewr l th .orderedImpRewr
    else impRewr l th .impRewr
  | _ => failwith "net_of_thm"

/-- Create a gconv net for a conversion with a term index. -/
def net_of_conv (tm : HolM Term) (conv : Conv) (sofar : ConvNet) : HolM ConvNet := do
  let tm ← tm
  let conv ← conv
  return enterGconv [] (tm, (2, .loc sofar.convs.size)) { sofar with convs := sofar.convs.push conv }

/-- Create a gconv net for a congruence rule (in canonical form!) -/
def net_of_cong (th : HolM Thm) (sofar : ConvNet) : HolM ConvNet := do
  let th ← th
  let (conc, n) ← repeatM (fun (tm, m) => return ((← dest_imp tm).2, m + 1)) (concl th, 0)
  if n = 0 then failwith "net_of_cong: Non-implicational congruence" else
  let pat ← lhs conc
  let m ← prepMatch true (fun tm => do lhand (← funpowM n rand tm)) th
  return enterGconv [] (pat, (4, .cong n m)) sofar

/-! ### Rewrite maker for ordinary and conditional rewrites (via `cf` flag)

We follow Don in going from `~(s = t)` to `(s = t) = F` *and* `(t = s) = F`.  Well, why not?
However, we don't abandon `s = t` where FV(t) is not a subset of FV(s) in favour of
`(s = t) = T`, as he does.  Note: looping rewrites are not discarded here, only when
netted. -/

hol_thm mk_rewrites.IMP_CONJ := ITAUT hol!`p ==> q ==> r <=> p /\ q ==> r`
hol_thm mk_rewrites.IMP_EXISTS := ITAUT hol!`(!x. P x ==> Q) <=> (?x. P x) ==> Q`

namespace mk_rewrites

def IMP_EXISTS_RULE (v : Term) (th : HolM Thm) : HolM Thm :=
  CONV_RULE (REWR_CONV IMP_EXISTS) (GEN v th)

def collect_condition (oldhyps : List Term) (th : Thm) : HolM Thm := do
  let conds := subtract (hyp th) oldhyps
  if conds.isEmpty then return th else
  let jth ← itlistM (fun h th => DISCH h th) conds th
  let kth ← CONV_RULE (REPEATC (REWR_CONV IMP_CONJ)) jth
  let (cond, eqn) ← dest_imp (concl kth)
  let fvs := subtract (subtract (frees cond) (frees eqn)) (freesl oldhyps)
  itlistM (fun v th => IMP_EXISTS_RULE v th) fvs kth

partial def split_rewrites (oldhyps : List Term) (cf : Bool) (th : HolM Thm)
    (sofar : List Thm) : HolM (List Thm) := do
  let th ← th
  let tm := concl th
  if is_forall tm then split_rewrites oldhyps cf (SPEC_ALL th) sofar
  else if is_conj tm then
    let rest ← split_rewrites oldhyps cf (CONJUNCT2 th) sofar
    split_rewrites oldhyps cf (CONJUNCT1 th) rest
  else if is_imp tm && cf then split_rewrites oldhyps cf (UNDISCH th) sofar
  else if is_eq tm then
    return (← if cf then collect_condition oldhyps th else pure th) :: sofar
  else if is_neg tm then
    let ths ← split_rewrites oldhyps cf (EQF_INTRO th) sofar
    if is_eq (← rand tm) then split_rewrites oldhyps cf (EQF_INTRO (GSYM th)) ths
    else return ths
  else split_rewrites oldhyps cf (EQT_INTRO th) sofar

end mk_rewrites

def mk_rewrites (cf : Bool) (th : HolM Thm) (sofar : List Thm) : HolM (List Thm) := do
  let th ← th
  mk_rewrites.split_rewrites (hyp th) cf th sofar

/-! ### Rewriting (and application of other conversions) based on a convnet -/

def REWRITES_CONV (net : ConvNet) : TermConv := fun tm => withFailure "REWRITES_CONV" do
  tryfind (fun (_, cnv) => runGconv net cnv tm) (lookup tm net.net)

/-! ### Provers

Decision procedures may accumulate their state in different ways (e.g. term nets and
predicate-indexed lists of Horn clauses).  To allow mixing of arbitrary types for state
storage, we use a trick due to RJB via DRS. -/

/-- The type `Prover of conv * (thm list -> prover)` of upstream has no finite elements, so it
cannot be an inductive type here.  Instead a prover keeps the lists of theorems that it
was augmented with. -/
structure Prover where
  /-- the conversion for given lists of theorems, newest first -/
  conv : List (List Thm) → TermConv
  thms : List (List Thm) := []

/-- `mk_prover applicator augmentor state`.  The state of the prover is computed when it is
applied. -/
def mk_prover {σ : Type} (applicator : σ → TermConv) (augmentor : σ → List Thm → HolM σ)
    (state : σ) : Prover where
  conv thms := fun tm => do applicator (← thms.foldrM (fun thl s => augmentor s thl) state) tm

def augment (p : Prover) (thms : List Thm) : Prover := { p with thms := thms :: p.thms }

def apply_prover (p : Prover) : TermConv := p.conv p.thms

namespace satisfy_prover

partial def facts_of (th : HolM Thm) (acc : List Thm) : HolM (List Thm) := do
  let th ← th
  let tm := concl th
  if is_forall tm then facts_of (SPEC_ALL th) acc
  else if is_conj tm then do facts_of (CONJUNCT1 th) (← facts_of (CONJUNCT2 th) acc)
  else if is_imp tm || tm == .const "T" .bool then return acc else return th :: acc

/-- Whether an instantiation of types is trivial. -/
def tyTrivial (tyin : TyInst) : Bool := tyin.all fun (ty, v) => ty == v

def satisfy (facts : List Thm) (vs : List Term) (i : Instantiation) :
    List Term → HolM Instantiation
  | [] => return i
  | c :: ocjs => do
    let (bcs, insts, _) := i
    let c' ← instantiate i c
    let lconsts := subtract (frees c') vs
    tryfind (fun th => do
      let (bcs', insts', tyin) ← term_match lconsts c' (concl th)
      if !tyTrivial tyin then fail else
      satisfy facts vs (bcs' ++ bcs, insts' ++ insts, []) ocjs) facts

partial def prove (facts : List Thm) (tm : Term) : HolM Thm := do
  if is_conj tm then CONJ (prove facts (← lhand tm)) (prove facts (← rand tm))
  else find (fun th => aconv (concl th) tm) facts

def apply (thms : List (List Thm)) : TermConv := fun tm => do
  let (vs, bod) := strip_exists tm
  if vs.isEmpty then failwith "satisfy_prover" else
  let facts ← thms.foldrM (itlistM fun (th : Thm) => facts_of th) []
  -- The vs are renamed apart from the term and the facts, so that the matching cannot
  -- confuse them with variables of the facts.
  let gvs := genvars (tm :: facts.map concl) (vs.map type_of)
  let gbod ← vsubst (← zip gvs vs) bod
  let i ← satisfy facts gvs ([], [], []) (conjuncts gbod)
  prove facts (← instantiate i gbod)

end satisfy_prover

/-- A prover for existential goals `?x1 ... xn. p1 /\ ... /\ pk` that picks the witnesses so
that each `pi` is a fact from the context, in the style of Don Syme's SATISFY in hol98.
It works constructively: the theorem it returns is the instance `|- p1' /\ ... /\ pk'` with
the witnesses plugged in, not the existential itself, so the witnesses can be read off
by matching.  This is used to instantiate extra variables in conditions.  The facts are
only extracted from the context theorems when needed. -/
def satisfy_prover : Prover :=
  mk_prover satisfy_prover.apply (fun thms thl => return thl :: thms) []

/-- Find an instantiation of the variables `vs` in a term `tm` by getting one of the provers
to prove "`?vs.` the conjuncts of `tm` involving `vs`" in that constructive way.  Any
existential quantifiers round `tm` are treated in the same way, so they can be "seen
through" when choosing the instantiation.  Proving the instance of `tm` is left to the
caller. -/
def find_witnesses (provers : List Prover) (vs : List Term) (tm : Term) :
    HolM Instantiation := do
  let (evs, bod) := strip_exists tm
  let avs := vs ++ evs
  let p ← list_mk_conj ((conjuncts bod).filter fun c => avs.any (vfree_in · c))
  let q ← list_mk_exists (avs, p)
  let lconsts := subtract (frees p) avs
  tryfind (fun pr => do
    let (bcs, insts, tyin) ← term_match lconsts p (concl (← apply_prover pr q))
    if !satisfy_prover.tyTrivial tyin then fail else
    return (bcs.filter fun (_, v) => mem v vs, insts.filter fun (_, v) => mem v vs, [])) provers

/-! ### Type of simpsets

We have a convnet containing rewrites (implicational and otherwise), other term-indexed
context-free conversions like `BETA_CONV`, and congruence rules.  Then there is a list of
provers that have their own way of storing and using context, and finally a rewrite maker
function, to allow customization.

We also have a type of (traversal) strategy, following Konrad.

Upstream the prover for conditions is a function from strategies to strategies, where a
strategy takes a whole simpset.  Such a recursive type does not exist here.  Instead the
prover gets and returns functions that take the other components, `SimpsetData`; the
prover itself stays the same in recursive calls. -/

structure SimpsetData where
  /-- Rewrites & congruences -/
  net : ConvNet
  /-- Subprovers for prover -/
  provers : List Prover
  /-- Rewrite maker -/
  rewmaker : Thm → List Thm → HolM (List Thm)

abbrev SubStrategy := SimpsetData → Nat → TermConv

structure Simpset extends SimpsetData where
  /-- Prover for conditions -/
  prover : SubStrategy → SubStrategy

instance : Coe Simpset (HolM Simpset) := ⟨pure⟩

abbrev Strategy := Simpset → Nat → TermConv

namespace basic_prover

partial def EXISTS_INSTANCE (tm : Term) (th : Thm) : HolM Thm := do
  if aconv (concl th) tm then return th else
  let (vs, bod) := strip_exists tm
  let i ← term_match (subtract (frees bod) vs) bod (concl th)
  let rec build (tm : Term) (ws : List Term) : HolM Thm := do
    match ws with
    | [] => if aconv (concl th) tm then return th else fail
    | w :: ows =>
      let (v, b) ← dest_exists tm
      EXISTS (tm, w) (build (← vsubst [(w, v)] b) ows)
  build tm (← vs.mapM (instantiate i))

end basic_prover

/-- Very simple prover: recursively simplify then try provers.  For a goal `?x1 ... xn. p` we
first try to find witnesses using the provers and then prove the instance of `p`
recursively.  Since provers may return instances for existential goals, `EXISTS_INSTANCE`
turns these into the existential. -/
partial def basic_prover (strat : SubStrategy) : SubStrategy := fun ss lev tm => do
  let witnesses : HolM Thm := do
    let (vs, bod) := strip_exists tm
    if vs.isEmpty then fail else
    let i ← find_witnesses ss.provers vs bod
    basic_prover.EXISTS_INSTANCE tm (← basic_prover strat ss lev (← instantiate i bod))
  tryCatch witnesses fun _ => do
  let sth ← tryCatch (strat ss lev tm) fun _ => REFL tm
  tryCatch (EQT_ELIM sth) fun _ => do
  let tm' ← rand (concl sth)
  let tth ← tryfind (fun pr => do basic_prover.EXISTS_INSTANCE tm' (← apply_prover pr tm'))
    ss.provers
  EQ_MP (SYM sth) tth

/-! ### Functions for changing or augmenting components of simpsets -/

private def rewmakers (ss : Simpset) (thms : List (HolM Thm)) : HolM (List Thm) := do
  itlistM ss.rewmaker (← runAll thms) []

/-- `itlist (net_of_thm rep) thms net` -/
def nets_of_thms (rep : Bool) (thms : List Thm) (net : ConvNet) : HolM ConvNet :=
  itlistM (fun th => net_of_thm rep th) thms net

def ss_of_thms (thms : List (HolM Thm)) (ss : HolM Simpset) : HolM Simpset := do
  let ss ← ss
  return { ss with net := ← nets_of_thms true (← rewmakers ss thms) ss.net }

def ss_of_conv (keytm : HolM Term) (conv : Conv) (ss : HolM Simpset) : HolM Simpset := do
  let ss ← ss
  return { ss with net := ← net_of_conv keytm conv ss.net }

def ss_of_congs (thms : List (HolM Thm)) (ss : HolM Simpset) : HolM Simpset := do
  let ss ← ss
  return { ss with net := ← itlistM (fun th => net_of_cong th) thms ss.net }

def ss_of_prover (newprover : SubStrategy → SubStrategy) (ss : HolM Simpset) : HolM Simpset :=
  return { ← ss with prover := newprover }

def ss_of_provers (newprovers : List Prover) (ss : HolM Simpset) : HolM Simpset := do
  let ss ← ss
  return { ss with provers := newprovers ++ ss.provers }

def ss_of_maker (newmaker : Thm → List Thm → HolM (List Thm)) (ss : HolM Simpset) :
    HolM Simpset := return { ← ss with rewmaker := newmaker }

/-- Perform a context-augmentation operation on a simpset. -/
def AUGMENT_SIMPSET (cth : HolM Thm) (ss : HolM Simpset) : HolM Simpset := do
  let cth ← cth
  let ss ← ss
  let provers := ss.provers.map (augment · [cth])
  let cthms ← ss.rewmaker cth []
  return { ss with net := ← nets_of_thms true cthms ss.net, provers }

/-! ### Depth conversions

When a conditional rewrite is applied, any variables in the condition that are not fixed by
matching the LHS (and are not free in the term or the hypotheses) are first
instantiated, if possible, using `find_witnesses`, before the prover is called on the
condition.  Since that can fix the RHS late, such an instance is checked much as
`net_of_thm` checks rewrites: the LHS must not occur in the RHS, and if the instance is
permutative it must decrease in the term ordering.

The body of an abstraction `\v. b` is simplified with `v` as it is and, if the result has a
hypothesis in which `v` is free (a fact of the context about a free variable named like
`v`) so that `ABS` fails, again with a variable `_vk` for `v`, numbered apart from the
variables of `b` and of the hypotheses at hand (as in `ABS_CONV`).  The first pass is
abandoned as soon as a step that is sure to be part of its result has such a hypothesis.
The passes under way are kept on a stack of frames, and a step is sure to reach a frame
unless a frame in between can still discard it: a congruence rule may fail after a
successful simplification, by `GENL` for the bound variables of an antecedent, or by
`GEN_PART_MATCH` when its right-hand side is not a variable.  (An abstraction in between
that takes the renaming route also discards its first pass, but it does so at the first
step with a hypothesis in which its own variable is free, and the steps before that one
are made again in its second pass, so they do reach the frames around it.)  Steps in
side-condition proofs and witness searches do not count.  An antecedent fails at once in
the same way when its bound variables are free in a hypothesis that is sure to reach it,
as `GENL` would then make it fail.

Upstream the stack is a reference; here it is an argument.  Where upstream puts a barrier
on the stack, the stack is empty here. -/

namespace SQConv

structure Frame where
  vs : List Term
  cxts : List Term
  stop : Bool

/-- Computations that can be abandoned.  Upstream's exception `Simp_abandon f` is
represented by the height of the stack below the frame `f`. -/
abbrev SM := ExceptT Nat HolM

/-- A strategy with a stack of frames, innermost first. -/
abbrev Strat := List Frame → Simpset → Nat → Term → SM Thm

/-- `try x with Failure _ -> y` -/
@[inline] def orFail {α : Type} (x y : SM α) : SM α :=
  ExceptT.mk (tryCatch x.run fun _ => y.run)

def tryfindS {α β : Type} (f : α → SM β) : List α → SM β
  | [] => failwith (α := β) "tryfind"
  | a :: l => orFail (f a) (tryfindS f l)

/-- Abandon a pass if `th`, which is sure to be a part of its result, makes it fail. -/
def commit (frames : List Frame) (th : Thm) : SM Unit :=
  let hs := hyp th
  if hs.isEmpty then return else scan hs [] frames
where
  scan (hs inner : List Term) : List Frame → SM Unit
    | [] => return
    | f :: ofs => do
      let inner' := f.cxts ++ inner
      if hs.any fun h => f.vs.any (vfree_in · h) && !inner'.any (aconv h) then
        throwThe Nat ofs.length
      else if f.stop then return else scan hs inner' ofs

/-- A strategy to be called from outside. -/
def shield (strat : Strat) : Strategy := fun ss lev tm => do
  match ← (strat [] ss lev tm).run with
  | .ok th => return th
  | .error _ => failwith "Simp_abandon"

def nonlooping (th : Thm) : HolM Bool := do
  let (l, r) ← dest_eq (← rand (concl th))
  let fvs := freesl (hyp th)
  let matchable (s t : Term) : HolM Bool := can (term_match fvs s t)
  if free_in l r then return false
  else if (← matchable l r) && (← matchable r l) then return term_order l r
  else return true

def IMP_REWRITES_CONV (strat : Strat) (fr : List Frame) (ss : Simpset) (lev : Nat)
    (pconvs : List PGconv) (tm : Term) : SM Thm :=
  tryfindS (fun (n, cnv) => do
    if n ≥ 4 then fail (α := Thm) else
    let th ← runGconv ss.net cnv tm
    let etm := concl th
    if is_eq etm then
      commit fr th
      return th
    else
    if lev == 0 then failwith (α := Thm) "IMP_REWRITES_CONV: Too deep" else
    let cnd ← lhand etm
    let mvs := subtract (frees cnd) (union (frees tm) (freesl (hyp th)))
    let th' ←
      if mvs.isEmpty then pure th else do
        match ← attempt? (do INSTANTIATE (← find_witnesses ss.provers mvs cnd) th) with
        | some th1 =>
          if ← nonlooping th1 then pure th1
          else if ← nonlooping th then pure th
          else failwith (α := Thm) "IMP_REWRITES_CONV: looping instance"
        | none =>
          if ← nonlooping th then pure th
          else failwith (α := Thm) "IMP_REWRITES_CONV: looping instance"
    let cth ← ss.prover (fun d => shield strat { ss with toSimpsetData := d }) ss.toSimpsetData
      (lev - 1) (← lhand (concl th'))
    let th'' ← MP th' cth
    commit fr th''
    return th'') pconvs

/-- An antecedent of a congruence rule: bound variables, context and equation. -/
def dest_antecedent (ant : Term) : HolM (List Term × Option Term × Term × Term) := do
  let (avs, bod) := strip_forall ant
  match ← attempt? (dest_eq bod) with
  | some deq => return (avs, none, deq)
  | none =>
    let (cxt, deq) ← dest_imp bod
    return (avs, some cxt, ← dest_eq deq)

/-- Fails unless the right hand sides of all antecedents are variables.  (Upstream does not
use the result, whether they are distinct.) -/
def safe_antecedents (th : Thm) : HolM Unit := do
  let (ants, _) ← splitlist dest_imp (concl th)
  ants.forM fun a => do
    let (avs, _, (_, t')) ← dest_antecedent a
    if avs.isEmpty && is_var t' then return else fail

partial def RUN_SUB_CONV (strat : Strat) (fr : List Frame) (ss : Simpset) (lev : Nat)
    (safe triv : Bool) (th : Thm) : SM Thm := do
  let tm := concl th
  if is_imp tm then
    let (avs, cxto, (t, t')) ← dest_antecedent (← lhand tm)
    let (ss', mk_fun, cxts) : Simpset × (HolM Thm → HolM Thm) × List Term ← match cxto with
      | none => pure (ss, I, [])
      | some cxt => do pure (← AUGMENT_SIMPSET (ASSUME cxt) ss, (DISCH cxt ·), [cxt])
    let f : Frame := ⟨avs, cxts, !safe⟩
    let (eth, triv') ← tryCatchThe Nat
      (orFail (do return (← strat (f :: fr) ss' lev t, false)) (do return (← REFL t, triv)))
      fun d => do
        if d == fr.length then
          failwith (α := Thm × Bool) "RUN_SUB_CONV: bound variable free in a hypothesis"
        else throwThe Nat d
    let eth' ← GENL avs (mk_fun eth)
    let th' ← if is_var t' then INST [(rand (concl eth), t')] th
      else apply_conv (GEN_PART_MATCH lhand th) (concl eth')
    let th'' ← MP th' eth'
    RUN_SUB_CONV strat fr ss lev safe triv' th''
  else if triv then fail (α := Thm) else return th

def GEN_SUB_CONV (strat : Strat) (fr : List Frame) (ss : Simpset) (lev : Nat)
    (pconvs : List PGconv) (tm : Term) : SM Thm := do
  let congs : SM Thm := tryfindS (fun (n, cnv) => do
    if n < 4 then fail (α := Thm) else
    let th ← runGconv ss.net cnv tm
    let safe ← can (safe_antecedents th)
    let th' ← RUN_SUB_CONV strat fr ss lev safe true th
    commit fr th'
    return th') pconvs
  orFail congs do
  match tm with
  | .comb l r =>
    orFail (do
      let th1 ← strat fr ss lev l
      orFail (do
        let th2 ← strat fr ss lev r
        MK_COMB (th1, th2)) (AP_THM th1 r)) (do
      let th2 ← strat fr ss lev r
      AP_TERM l th2)
  | .abs x ty bod =>
    let v : Term := .var x ty
    let via_fresh (avoid : List Term) : SM Thm := do
      let attempt (avoid : List Term) : SM (Term × Thm) := do
        let gv := mk_genvar (genvar_index avoid, ty)
        return (gv, ← strat fr ss lev (← vsubst [(gv, v)] bod))
      let (gv, gth) ← attempt avoid
      let gth ← orFail (ABS gv gth) do
        let (gv', gth') ← attempt (avoid ++ hyp gth)
        ABS gv' gth'
      renameBack v gth
    let first : SM (Option Thm) := do return some (← strat (⟨[v], [], false⟩ :: fr) ss lev bod)
    let th ← match ← tryCatchThe Nat first fun d =>
        if d == fr.length then return none else throwThe Nat d with
      | some th => orFail (ABS v th) (via_fresh (bod :: hyp th))
      | none => via_fresh [bod]
    commit fr th
    return th
  | _ => failwith (α := Thm) "GEN_SUB_CONV"

partial def ONCE_DEPTH : Strat := fun fr ss lev tm => do
  let pconvs := lookup tm ss.net.net
  orFail (IMP_REWRITES_CONV ONCE_DEPTH fr ss lev pconvs tm)
    (GEN_SUB_CONV ONCE_DEPTH fr ss lev pconvs tm)

/-- Simplify subterms and then try a rewrite at the top. -/
def bottomUp (strat : Strat) : Strat := fun fr ss lev tm => do
  let pconvs := lookup tm ss.net.net
  orFail (do
    let th1 ← GEN_SUB_CONV strat fr ss lev pconvs tm
    let tm1 ← rand (concl th1)
    let pconvs1 := lookup tm1 ss.net.net
    orFail (do
      let th2 ← IMP_REWRITES_CONV strat fr ss lev pconvs1 tm1
      TRANS th1 th2) (pure th1))
    (IMP_REWRITES_CONV strat fr ss lev pconvs tm)

partial def DEPTH : Strat := fun fr ss lev tm => bottomUp DEPTH fr ss lev tm

partial def REDEPTH : Strat := fun fr ss lev tm => do
  let th ← bottomUp REDEPTH fr ss lev tm
  orFail (do
    let th' ← REDEPTH fr ss lev (← rand (concl th))
    TRANS th th') (pure th)

partial def TOP_DEPTH : Strat := fun fr ss lev tm => do
  let pconvs := lookup tm ss.net.net
  orFail (do
    let th1 ← IMP_REWRITES_CONV TOP_DEPTH fr ss lev pconvs tm
    orFail (do
      let th2 ← TOP_DEPTH fr ss lev (← rand (concl th1))
      TRANS th1 th2) (pure th1)) do
  let th1 ← GEN_SUB_CONV TOP_DEPTH fr ss lev pconvs tm
  let tm1 ← rand (concl th1)
  let pconvs1 := lookup tm1 ss.net.net
  -- If no congruence rule is stored for a combination or for the result of simplifying its
  -- operator and operand, then the operator and operand of the result are already
  -- simplified, so only the rewrites at its top are tried.  Otherwise the result is
  -- simplified again from the top: a congruence rule may leave a subterm such as the range
  -- of a sum alone or give it a new context.
  if is_comb tm && (pconvs ++ pconvs1).all fun (n, _) => n < 4 then
    orFail (do
      let th2 ← IMP_REWRITES_CONV TOP_DEPTH fr ss lev pconvs1 tm1
      orFail (do
        let th3 ← TOP_DEPTH fr ss lev (← rand (concl th2))
        TRANS th1 (TRANS th2 th3)) (TRANS th1 th2)) (pure th1)
  else
    orFail (do
      let th2 ← TOP_DEPTH fr ss lev tm1
      TRANS th1 th2) (pure th1)

partial def TOP_SWEEP : Strat := fun fr ss lev tm => do
  let pconvs := lookup tm ss.net.net
  orFail (do
    let th1 ← IMP_REWRITES_CONV TOP_SWEEP fr ss lev pconvs tm
    orFail (do
      let th2 ← TOP_SWEEP fr ss lev (← rand (concl th1))
      TRANS th1 th2) (pure th1))
    (GEN_SUB_CONV TOP_SWEEP fr ss lev pconvs tm)

end SQConv

def ONCE_DEPTH_SQCONV : Strategy := SQConv.shield SQConv.ONCE_DEPTH
def DEPTH_SQCONV : Strategy := SQConv.shield SQConv.DEPTH
def REDEPTH_SQCONV : Strategy := SQConv.shield SQConv.REDEPTH
def TOP_DEPTH_SQCONV : Strategy := SQConv.shield SQConv.TOP_DEPTH
def TOP_SWEEP_SQCONV : Strategy := SQConv.shield SQConv.TOP_SWEEP

/-! ### Maintenance of basic rewrites and conv nets for rewriting

The nets are made again when the rewrites, conversions or congruences change. -/

private def rehash_congs : HolM Unit := do
  let st ← get
  let net ← itlistM (fun th => net_of_cong th) st.the_congs { net := st.the_basic_net }
  modify fun st => { st with the_cong_net := net.net }

private def rehash_convnet : HolM Unit := do
  let st ← get
  let convs := itlist (fun (s, pat) => enterGconv [] (pat, (2, .named s))) st.the_basic_convs {}
  let net ← nets_of_thms true st.the_rewrites convs
  modify fun st => { st with the_basic_net := net.net }
  rehash_congs

/-- `itlist (mk_rewrites false) thl []` -/
private def canon_thl (thl : List (HolM Thm)) : HolM (List Thm) := do
  itlistM (fun th => mk_rewrites false th) (← runAll thl) []

def set_basic_rewrites (thl : List (HolM Thm)) : HolM Unit := do
  let ths ← canon_thl thl
  modify fun st => { st with the_rewrites := ths }
  rehash_convnet

def extend_basic_rewrites (thl : List (HolM Thm)) : HolM Unit := do
  let ths ← canon_thl thl
  -- The rewrites are entered from the last to the first, so the net can be extended.
  let net ← nets_of_thms true ths { net := (← get).the_basic_net }
  modify fun st => { st with the_rewrites := ths ++ st.the_rewrites, the_basic_net := net.net }
  rehash_congs

def basic_rewrites : HolM (List Thm) := return (← get).the_rewrites

def check_conv [b : BasicConvs] (name : String) : HolM Unit :=
  if (b.find? name).isNone then failwith s!"no instance of BasicConvs has {name}" else return

/-- Set the basic conversions, given by names and patterns; see `BasicConvs`. -/
def set_basic_convs [BasicConvs] (cnvs : List (String × HolM Term)) : HolM Unit := do
  cnvs.forM (check_conv ·.1)
  let cnvs ← cnvs.mapM fun (s, t) => return (s, ← t)
  modify fun st => { st with the_basic_convs := cnvs }
  rehash_convnet

/-- `extend_basic_convs (name, pattern)`, for a conversion with this name in the current
instance of `BasicConvs`. -/
def extend_basic_convs [BasicConvs] : String × HolM Term → HolM Unit
  | (name, pat) => do
    check_conv name
    let pat ← pat
    modify fun st => { st with
      the_basic_convs := (name, pat) :: st.the_basic_convs.filter (·.1 != name) }
    rehash_convnet

def basic_convs : HolM (List (String × Term)) := return (← get).the_basic_convs

def basic_net [b : BasicConvs] : HolM ConvNet :=
  return { net := (← get).the_basic_net, basic := b }

/-! Same thing for the default congruences. -/

def set_basic_congs (thl : List (HolM Thm)) : HolM Unit := do
  let thl ← runAll thl
  modify fun st => { st with the_congs := thl }
  rehash_congs

def extend_basic_congs (thl : List (HolM Thm)) : HolM Unit := do
  let thl ← runAll thl
  modify fun st => { st with
    the_congs := itlist (fun th l => if l.any (equals_thm th) then l else th :: l) thl st.the_congs }
  rehash_congs

def basic_congs : HolM (List Thm) := return (← get).the_congs

/-! ### Main rewriting conversions -/

/-- `thl` and `net` are evaluated once. -/
def GENERAL_REWRITE_CONV (rep : Bool) (cnvl : Conv → Conv) (builtin_net : HolM ConvNet)
    (thl : List (HolM Thm)) : Conv := do
  let net ← builtin_net
  let final_net ← nets_of_thms rep (← canon_thl thl) net
  cnvl (REWRITES_CONV final_net)

/-- Make a net of rewrites once and store it.  Where upstream defines a conversion
`let CONV = GEN_REWRITE_CONV cnvl thl`, the net is made at that moment.  Here `CONV` is a
computation that would make it again at each use.  So the file executes
`freeze_net "CONV" thl` and defines `CONV` as `FROZEN_REWRITE_CONV "CONV" cnvl`.  The flag
`rep` is `true` for `PURE_REWRITE_CONV`. -/
def freeze_net (name : String) (thl : List (HolM Thm)) (rep : Bool := false) : HolM Unit := do
  let net ← nets_of_thms rep (← canon_thl thl) empty_convnet
  modify fun st => { st with the_nets := st.the_nets.insert name net.net }

/-- Store a net without conversions that have no name. -/
def save_net (name : String) (net : ConvNet) : HolM Unit := do
  if net.convs.isEmpty then
    modify fun st => { st with the_nets := st.the_nets.insert name net.net }
  else failwith "save_net"

/-- The net that `ONCE_REWRITE_CONV thl` has at the moment, for `FROZEN_CONV`, or that of
`REWRITE_CONV thl` if `rep` is `true`. -/
def freeze_rewrite_net [BasicConvs] (name : String) (thl : List (HolM Thm)) (rep : Bool := false) :
    HolM Unit := do
  save_net name (← nets_of_thms rep (← canon_thl thl) (← basic_net))

/-- A net stored by `freeze_net`. -/
def frozen_net (name : String) : HolM ConvNet := do
  match (← get).the_nets[name]? with
  | some net => return { net }
  | none => failwith s!"there is no net {name}"

def FROZEN_REWRITE_CONV (name : String) (cnvl : Conv → Conv) : Conv := do
  cnvl (REWRITES_CONV (← frozen_net name))

/-- The same for a net of conversions, given by names in the current instance of `BasicConvs`,
together with the basic net: `REWRITES_CONV (itlist (uncurry net_of_conv) l (basic_net()))`.
It is used by `FROZEN_CONV`. -/
def freeze_convs [BasicConvs] (name : String) (l : List (String × HolM Term)) : HolM Unit := do
  l.forM (check_conv ·.1)
  let net ← itlistM (fun (s, pat) net => return enterGconv [] (← pat, (2, .named s)) net) l
    (← basic_net)
  modify fun st => { st with the_nets := st.the_nets.insert name net.net }

/-- `REWRITES_CONV` for a net stored by `freeze_convs`. -/
def FROZEN_CONV [b : BasicConvs] (name : String) : Conv := do
  return REWRITES_CONV { ← frozen_net name with basic := b }

def GEN_REWRITE_CONV (cnvl : Conv → Conv) (thl : List (HolM Thm)) : Conv :=
  GENERAL_REWRITE_CONV false cnvl (pure empty_convnet) thl

def PURE_REWRITE_CONV (thl : List (HolM Thm)) : Conv :=
  GENERAL_REWRITE_CONV true TOP_DEPTH_CONV (pure empty_convnet) thl

def REWRITE_CONV [BasicConvs] (thl : List (HolM Thm)) : Conv :=
  GENERAL_REWRITE_CONV true TOP_DEPTH_CONV basic_net thl

def PURE_ONCE_REWRITE_CONV (thl : List (HolM Thm)) : Conv :=
  GENERAL_REWRITE_CONV false ONCE_DEPTH_CONV (pure empty_convnet) thl

def ONCE_REWRITE_CONV [BasicConvs] (thl : List (HolM Thm)) : Conv :=
  GENERAL_REWRITE_CONV false ONCE_DEPTH_CONV basic_net thl

/-! ### Rewriting rules and tactics -/

def GEN_REWRITE_RULE (cnvl : Conv → Conv) (thl : List (HolM Thm)) (th : HolM Thm) : HolM Thm :=
  CONV_RULE (GEN_REWRITE_CONV cnvl thl) th
def PURE_REWRITE_RULE (thl : List (HolM Thm)) (th : HolM Thm) : HolM Thm :=
  CONV_RULE (PURE_REWRITE_CONV thl) th
def REWRITE_RULE [BasicConvs] (thl : List (HolM Thm)) (th : HolM Thm) : HolM Thm :=
  CONV_RULE (REWRITE_CONV thl) th
def PURE_ONCE_REWRITE_RULE (thl : List (HolM Thm)) (th : HolM Thm) : HolM Thm :=
  CONV_RULE (PURE_ONCE_REWRITE_CONV thl) th
def ONCE_REWRITE_RULE [BasicConvs] (thl : List (HolM Thm)) (th : HolM Thm) : HolM Thm :=
  CONV_RULE (ONCE_REWRITE_CONV thl) th

private def asmRule (rule : List (HolM Thm) → HolM Thm → HolM Thm) (thl : List (HolM Thm))
    (th : HolM Thm) : HolM Thm := do
  let th ← th
  rule ((hyp th).map (fun h => ASSUME h) ++ thl) th

def PURE_ASM_REWRITE_RULE : List (HolM Thm) → HolM Thm → HolM Thm := asmRule PURE_REWRITE_RULE
def ASM_REWRITE_RULE [BasicConvs] : List (HolM Thm) → HolM Thm → HolM Thm := asmRule REWRITE_RULE
def PURE_ONCE_ASM_REWRITE_RULE : List (HolM Thm) → HolM Thm → HolM Thm :=
  asmRule PURE_ONCE_REWRITE_RULE
def ONCE_ASM_REWRITE_RULE [BasicConvs] : List (HolM Thm) → HolM Thm → HolM Thm :=
  asmRule ONCE_REWRITE_RULE

def GEN_REWRITE_TAC (cnvl : Conv → Conv) (thl : List (HolM Thm)) : Tactic :=
  CONV_TAC (GEN_REWRITE_CONV cnvl thl)
def PURE_REWRITE_TAC (thl : List (HolM Thm)) : Tactic := CONV_TAC (PURE_REWRITE_CONV thl)
def REWRITE_TAC [BasicConvs] (thl : List (HolM Thm)) : Tactic := CONV_TAC (REWRITE_CONV thl)
def PURE_ONCE_REWRITE_TAC (thl : List (HolM Thm)) : Tactic :=
  CONV_TAC (PURE_ONCE_REWRITE_CONV thl)
def ONCE_REWRITE_TAC [BasicConvs] (thl : List (HolM Thm)) : Tactic :=
  CONV_TAC (ONCE_REWRITE_CONV thl)

def PURE_ASM_REWRITE_TAC : List (HolM Thm) → Tactic := ASM PURE_REWRITE_TAC
def ASM_REWRITE_TAC [BasicConvs] : List (HolM Thm) → Tactic := ASM REWRITE_TAC
def PURE_ONCE_ASM_REWRITE_TAC : List (HolM Thm) → Tactic := ASM PURE_ONCE_REWRITE_TAC
def ONCE_ASM_REWRITE_TAC [BasicConvs] : List (HolM Thm) → Tactic := ASM ONCE_REWRITE_TAC

/-! ### Simplification functions -/

def GEN_SIMPLIFY_CONV (strat : Strategy) (ss : HolM Simpset) (lev : Nat)
    (thl : List (HolM Thm)) : Conv := do
  let ss ← ss
  let ss' ← itlistM (fun th ss => AUGMENT_SIMPSET th ss) (← runAll thl) ss
  TRY_CONV (strat ss' lev)

def ONCE_SIMPLIFY_CONV (ss : HolM Simpset) : List (HolM Thm) → Conv :=
  GEN_SIMPLIFY_CONV ONCE_DEPTH_SQCONV ss 1

def SIMPLIFY_CONV (ss : HolM Simpset) : List (HolM Thm) → Conv :=
  GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV ss 3

/-! ### Simple but useful default version -/

def empty_ss : Simpset where
  net := empty_convnet
  prover := basic_prover
  provers := [satisfy_prover]
  rewmaker th := mk_rewrites true th

def basic_ss [b : BasicConvs] (thl : List (HolM Thm)) : HolM Simpset := do
  let ss : Simpset := { empty_ss with net := { net := (← get).the_cong_net, basic := b } }
  let cthms ← rewmakers ss thl
  return { ss with net := ← nets_of_thms true cthms ss.net }

def SIMP_CONV [BasicConvs] (thl : List (HolM Thm)) : Conv := SIMPLIFY_CONV (basic_ss []) thl
def PURE_SIMP_CONV (thl : List (HolM Thm)) : Conv := SIMPLIFY_CONV empty_ss thl
def ONCE_SIMP_CONV [BasicConvs] (thl : List (HolM Thm)) : Conv :=
  ONCE_SIMPLIFY_CONV (basic_ss []) thl

def SIMP_RULE [BasicConvs] (thl : List (HolM Thm)) (th : HolM Thm) : HolM Thm :=
  CONV_RULE (SIMP_CONV thl) th
def PURE_SIMP_RULE (thl : List (HolM Thm)) (th : HolM Thm) : HolM Thm :=
  CONV_RULE (PURE_SIMP_CONV thl) th
def ONCE_SIMP_RULE [BasicConvs] (thl : List (HolM Thm)) (th : HolM Thm) : HolM Thm :=
  CONV_RULE (ONCE_SIMP_CONV thl) th

def SIMP_TAC [BasicConvs] (thl : List (HolM Thm)) : Tactic := CONV_TAC (SIMP_CONV thl)
def PURE_SIMP_TAC (thl : List (HolM Thm)) : Tactic := CONV_TAC (PURE_SIMP_CONV thl)
def ONCE_SIMP_TAC [BasicConvs] (thl : List (HolM Thm)) : Tactic := CONV_TAC (ONCE_SIMP_CONV thl)

def ASM_SIMP_TAC [BasicConvs] : List (HolM Thm) → Tactic := ASM SIMP_TAC
def PURE_ASM_SIMP_TAC : List (HolM Thm) → Tactic := ASM PURE_SIMP_TAC
def ONCE_ASM_SIMP_TAC [BasicConvs] : List (HolM Thm) → Tactic := ASM ONCE_SIMP_TAC

/-! ### Abbreviation tactics -/

def ABBREV_TAC (tm : HolM Term) : Tactic := do
  let (cvs, t) ← dest_eq (← tm)
  let (v, vs) := strip_comb cvs
  let rs ← list_mk_abs (vs, t)
  let eq ← mk_eq (rs, v)
  let th1 ← itlistM (fun v th => CONV_RULE (LAND_CONV BETA_CONV) (AP_THM th v)) vs.reverse
    (← ASSUME eq)
  let th2 ← SIMPLE_CHOOSE v (SIMPLE_EXISTS v (GENL vs th1))
  let th3 ← PROVE_HYP (EXISTS (mk_exists (v, eq), rs) (REFL rs)) th2
  return fun (asl, w) => do
    let avoids := itlist (fun (_, th) => union (frees (concl th))) asl (frees w)
    if mem v avoids then failwith "ABBREV_TAC: variable already used" else
    (← CHOOSE_THEN (fun th => do
        let th ← th
        RULE_ASSUM_TAC (PURE_ONCE_REWRITE_RULE [th]) THEN
        PURE_ONCE_REWRITE_TAC [th] THEN
        ASSUME_TAC th) th3) (asl, w)

def EXPAND_TAC (s : String) : Tactic :=
  FIRST_ASSUM (fun th => do
    let th ← SYM do
      let th ← th
      if (← dest_var (← rhs (concl th))).1 == s then return th else failwith "check"
    SUBST1_TAC th) THEN BETA_TAC

hol_load loadSimp

end HOL
