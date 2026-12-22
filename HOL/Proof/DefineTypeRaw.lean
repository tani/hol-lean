import HOL.Proof.Recspace
/-
Inductive (or free recursive) types, second part: `ind_types.ml` of HOL Light (John Harrison,
University of Cambridge Computer Laboratory; copyright University of Cambridge 1998, John
Harrison 1998-2007; see its LICENSE), the first version of `define_type_raw`, for types
that are not nested and with a recursion theorem in which all functions have the same range,
and the parser for specifications.
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq

/-- The specification of some types: for each its name, as a type variable, and its
constructors with their argument types. -/
abbrev TypeSpec := List (Ty × List (String × List Ty))

namespace define_type_raw

/-- `repeat rator` -/
abbrev head (tm : Term) : Term := headOf tm
/-- `end_itlist CONJ` -/
def conjs (ths : List Thm) : HolM Thm := end_itlistM (fun a b => CONJ a b) ths
/-- `itlist f l th`, for a rule -/
def itlistR {α : Type} (f : α → HolM Thm → HolM Thm) (l : List α) (th : HolM Thm) : HolM Thm := do
  itlistM (fun a th => f a th) l (← th)
/-- `hd o snd o dest_type` -/
def ty1 (ty : Ty) : HolM Ty := do hd (← dest_type ty).2
/-- `hd o tl o snd o dest_type` -/
def ty2 (ty : Ty) : HolM Ty := do hd (← tl (← dest_type ty).2)
/-- The elements with their numbers, `zip (0--(length l - 1)) l` -/
def zipIdx' {α : Type} (l : List α) : List (Nat × α) := l.zipIdx.map fun (a, i) => (i, a)
/-- Is it a predicate of the list, i.e. `mem (lhand t) preds`? -/
def isDefOf (preds : List Term) (t : Term) : HolM Bool := return mem (← lhand t) preds
/-- `filter`, for a test that may fail -/
def filterM (p : Term → HolM Bool) (l : List Term) : HolM (List Term) := List.filterM p l

/-! ### Handy utility to produce "SUC o SUC o SUC ..." form of numeral. -/

def sucivate (n : Nat) : HolM Term := do
  let suc ← hol!`SUC`
  funpowM n (fun t => mk_comb (suc, t)) (← hol!`0`)

/-- Eliminate local "definitions" v1 = t1, ..., vn = tn in hyps, with no vi free in any tj, by
a single instantiation, and check that the hyps left are "hs".  This applies to the
definitions of the representing predicates and then to the definitions of the
pseudo-constructors. -/
def SCRUB_EQUATIONS (eqs hs : List Term) (th : HolM Thm) : HolM Thm := do
  let theta : TmInst ← eqs.mapM fun eq => do let (l, r) ← dest_eq eq; return (r, l)
  let th1 ← INST theta (itlistR (fun e th => DISCH e th) eqs th)
  let th2 ← rev_itlistM (fun (r, _) th => MP th (REFL r)) theta th1
  if set_eq (hyp th2) hs then return th2 else failwith "SCRUB_EQUATIONS"

/-! ### Proves existence of model (inductively); use pseudo-constructors.

Returns suitable definitions of constructors in terms of CONSTR, and the rule and
induction theorems from the inductive relation package. -/

def munion : List Ty → List Ty → List Ty
  | [], s2 => s2
  | h1 :: s1', s2 => h1 :: munion s1' (s2.erase h1)

def justify_inductive_type_model [BasicConvs] (def_ : TypeSpec) : HolM (List Thm × Thm × Thm) := do
  let t_tm ← hol!`T`
  let n_tm ← hol!`n:num`
  let beps_tm ← hol!`@x:bool. T`
  let (newtys, rights) := def_.unzip
  let tyargls := itlist (fun r acc => r.map (·.2) ++ acc) rights []
  let alltys := itlist (fun l acc => munion (subtract l newtys) acc) tyargls []
  let epstms ← alltys.mapM fun ty => mk_select (mk_var ("v", ty), t_tm)
  let pty ← if alltys.isEmpty then pure bool_ty
    else end_itlistM (fun ty1 ty2 => mk_type ("prod", [ty1, ty2])) alltys
  let recty ← mk_type ("recspace", [pty])
  let constr ← mk_const ("CONSTR", [(pty, aty)])
  let fcons ← mk_const ("FCONS", [(recty, aty)])
  let bot ← mk_const ("BOTTOM", [(pty, aty)])
  let bottail ← mk_abs (n_tm, bot)
  let rec mk_injector : List Term → List Ty → List Term → HolM (List Term)
    | e :: epstms, ty :: alltys, iargs => do
      match iargs.find? fun t => type_of t == ty with
      | some a => return a :: (← mk_injector epstms alltys (iargs.erase a))
      | none => return e :: (← mk_injector epstms alltys iargs)
    | _, _, _ => return []
  let mk_constructor (n : Nat) (con : String × List Ty) : HolM Term := do
    let (cname, cargs) := con
    let ttys := cargs.map fun ty => if mem ty newtys then recty else ty
    let args := make_args "a" [] ttys
    let (rargs, iargs) := args.partition fun t => type_of t == recty
    let inj ← mk_injector epstms alltys iargs
    let iarg ← if inj.isEmpty then pure beps_tm
      else end_itlistM (fun a b => mk_pair (a, b)) inj
    let rarg ← itlistM (mk_binop fcons) rargs bottail
    let conty := itlist mk_fun_ty (args.map type_of) recty
    let condef ← list_mk_comb (constr, [← mk_small_numeral n, iarg, rarg])
    mk_eq (mk_var (cname, conty), ← list_mk_abs (args, condef))
  let condefs : List Term ← (zipIdx' rights.flatten).mapM fun (n, c) => mk_constructor n c
  let conths ← condefs.mapM fun t => ASSUME t
  let predty := mk_fun_ty recty bool_ty
  let edefs := def_.flatMap fun (x, l) => l.map fun t => (x, t)
  let idefs := (edefs.zip condefs).map fun ((r, (_, atys)), d) => ((r, atys), d)
  let mk_rule (idef : (Ty × List Ty) × Term) : HolM Term := do
    let ((r, a), condef) := idef
    let (left, right) ← dest_eq condef
    let (args, _) := strip_abs right
    let lapp ← list_mk_comb (left, args)
    let conds ← itlist2M (fun arg argty sofar => do
      if mem argty newtys then
        return (← mk_comb (mk_var (← dest_vartype argty, predty), arg)) :: sofar
      else return sofar) args a []
    let conc ← mk_comb (mk_var (← dest_vartype r, predty), lapp)
    let rule ← if conds.isEmpty then pure conc else mk_imp (← list_mk_conj conds, conc)
    list_mk_forall (args, rule)
  let rules ← list_mk_conj (← idefs.mapM mk_rule)
  let th0 ← derive_nonschematic_inductive_relations rules
  let th1 ← prove_monotonicity_hyps th0
  let (th2a, th2bc) ← CONJ_PAIR th1
  let th2b ← CONJUNCT1 th2bc
  return (conths, th2a, th2b)

/-! ### Shows that the predicates defined by the rules are all nonempty.

(This could be done much more efficiently/cleverly, but it's OK.)  The rules have the
predicate definitions as hypotheses, which mention all the pseudo-constructors, so we avoid
finding their free variables for every rule (as SPEC_ALL and MATCH_MP would do). -/

partial def exhaust_inhabitations (ths sofar : List Thm) : HolM (List Thm) := do
  let dunnit := sofar.map fun th => head (concl th)
  let useful ← ths.filterM fun th => return !mem (head (← rand (concl th))) dunnit
  if useful.isEmpty then return sofar else
  let follow_horn (thm : Thm) : HolM Thm := do
    let ant ← lhand (concl thm)
    let preds := (conjuncts ant).map head
    let asms ← preds.mapM fun p => find (fun th => head (concl th) == p) sofar
    let ath ← conjs asms
    MP (INSTANTIATE (← term_match [] ant (concl ath)) thm) ath
  let newth ← tryfind follow_horn useful
  exhaust_inhabitations ths (newth :: sofar)

def prove_model_inhabitation (rth : Thm) : HolM (List Thm) := do
  let hvs := freesl (hyp rth)
  let rec SPEC_ALL_RULE (fuel : Nat) (th : Thm) : HolM Thm := do
    match fuel, is_forall (concl th) with
    | n+1, true =>
      let v ← bndvar (← rand (concl th))
      SPEC_ALL_RULE n (← SPEC (variant (hvs ++ frees (concl th)) v) th)
    | _, _ => return th
  let srules ← (← CONJUNCTS rth).mapM fun th =>
    SPEC_ALL_RULE (strip_forall (concl th)).1.length th
  let (imps, bases) := srules.partition fun th => is_imp (concl th)
  let concs := bases.map concl ++ (← imps.mapM fun th => rand (concl th))
  let preds := setify compare_term (concs.map head)
  let ithms ← exhaust_inhabitations imps bases
  preds.mapM fun p => find (fun th => head (concl th) == p) ithms

/-! ### Makes a type definition for one of the defined subsets. -/

def define_inductive_type (cdefs : List Thm) (exth : Thm) : HolM (Thm × Thm) := do
  let extm := concl exth
  let epred := head extm
  let (ename, _) ← dest_var epred
  let th1 ← ASSUME (findM (fun eq => return (← lhand eq) == epred) (hyp exth))
  let th2 ← TRANS th1 (do (← SUBS_CONV cdefs) (← rand (concl th1)))
  let th3 ← EQ_MP (AP_THM th2 (rand extm)) exth
  let ceqs := cdefs.map concl
  let peqs := subtract (hyp th3) ceqs
  let th4 ← SCRUB_EQUATIONS ceqs [] (SCRUB_EQUATIONS peqs ceqs th3)
  let (bij1, bij2) ← new_basic_type_definition ename ("_mk_" ++ ename, "_dest_" ++ ename) th4
  let bij2a ← AP_THM th2 (do rand (← rand (concl bij2)))
  let bij2b ← TRANS bij2a bij2
  return (bij1, bij2b)

/-- For each of the predicates the type bijections `mk` and `dest` -/
abbrev ConsIndex := List (Term × Term × Term)

/-! ### Defines a type constructor corresponding to current pseudo-constructor. -/

def define_inductive_type_constructor (defs : List Thm) (consindex : ConsIndex) (th : Thm) :
    HolM Thm := do
  let (_, bod) := strip_forall (concl th)
  let (asms, conc) ← if is_imp bod then pure (conjuncts (← lhand bod), ← rand bod)
    else pure ([], bod)
  let asmlist ← asms.mapM dest_comb
  let (cpred, cterm) ← dest_comb conc
  let (oldcon, oldargs) := strip_comb cterm
  let modify_arg (v : Term) : HolM (Term × Term) := do
    match (rev_assoc? v asmlist).bind fun p => assoc? p consindex with
    | none => return (v, v)
    | some (_, dest) =>
      let v' := mk_var ((← dest_var v).1, ← ty1 (type_of dest))
      return (← mk_comb (dest, v'), v')
  let (newrights, newargs) := (← oldargs.mapM modify_arg).unzip
  let (retmk, _) ← assoc cpred consindex
  let defbod ← mk_comb (retmk, ← list_mk_comb (oldcon, newrights))
  let defrt ← list_mk_abs (newargs, defbod)
  let expth ← findM (fun th => return (← lhand (concl th)) == oldcon) defs
  let rexpth ← (← SUBS_CONV [expth]) defrt
  let deflf := mk_var ((← dest_var oldcon).1, type_of defrt)
  let defth ← new_definition (mk_eq (deflf, ← rand (concl rexpth)))
  TRANS defth (SYM rexpth)

/-! ### Instantiate the induction theorem on the representatives to transfer it to the new
type(s).  Uses "\x. rep-pred(x) /\ P(mk x)" for "P". -/

def instantiate_induction_theorem (consindex : ConsIndex) (ith : Thm) : HolM Thm := do
  let (avs, bod) := strip_forall (concl ith)
  let corlist ← (conjuncts (← rand bod)).mapM fun t => do
    let (a, c) ← dest_imp (← body (← rand t))
    return (head a, head c)
  let consindex' ← avs.mapM fun v => do
    let w ← rev_assoc v corlist
    return (w, ← assoc w consindex)
  let recty ← ty1 (type_of (← hd consindex).2.1)
  let newtys ← consindex'.mapM fun c => ty1 (type_of c.2.2)
  let preds := make_args "P" [] (newtys.map (mk_fun_ty · bool_ty))
  let args := make_args "x" [] (preds.map fun _ => recty)
  let lambs ← map2M (fun (r, (m, _)) (p, a) => do
      mk_abs (a, ← mk_conj (← mk_comb (r, a), ← mk_comb (p, ← mk_comb (m, a)))))
    consindex' (← zip preds args)
  SPECL lambs ith

/-- Instantiate a rule !x1 .. xn. [A ==>] P (c x1 .. xn) to the pattern c t1 .. tn.  This is
done once per clause on theorems with all the predicate definitions as hypotheses, so it
uses SPECL rather than matching, which computes the free variables of the hypotheses. -/
def RULE_INSTANCE (rthm : Thm) (pat : Term) : HolM Thm := do
  let (avs, bod) := strip_forall (concl rthm)
  let cpat ← rand (← if is_imp bod then rand bod else pure bod)
  if (strip_comb cpat).2 == avs && head cpat == head pat
  then SPECL (strip_comb pat).2 rthm
  else failwith "RULE_INSTANCE"

/-- Quantified forms !r. P r <=> dest(mk r) = r and !a. P(dest a) of the type bijections, with
the type predicate (a variable) as a key, so that instances are obtained by SPEC instead of
rewriting, which would instantiate the hypotheses (pseudo-constructor definitions) each
time. -/
def quantified_tybijs (tybijpairs : List (Thm × Thm)) : HolM (List (Term × Thm × Thm)) :=
  tybijpairs.mapM fun (th1, th2) => do
    let l ← lhand (concl th2)
    let x ← rand l
    let th3 ← INST [(← rand (← lhand (concl th1)), x)] th2
    let th4 ← AP_TERM (do rator (← lhand (← rand (concl th2)))) th1
    return (← rator l, ← GEN x th2, ← GEN (rand (concl th1)) (EQ_MP (SYM th3) th4))

def TYBIJ_RULE (qbijs : List (Term × Thm × Thm)) (th : HolM Thm) : HolM Thm := do
  let th ← th
  let (p, x) ← dest_comb (concl th)
  EQ_MP (SPEC x (← assoc p qbijs).1) th

/-! ### Reduce a single clause of the postulated induction theorem (old_ver) back to the kind
wanted for the new type (new_ver); |- new_ver ==> old_ver -/

def pullback_induction_clause (tybijpairs : List (Thm × Thm)) (conthms : List Thm) :
    HolM (Thm → Term → HolM Thm) := do
  let RAND_CONV_3 (c : Conv) : Conv := RAND_CONV (RAND_CONV (RAND_CONV c))
  let PRECONV ← GEN_REWRITE_CONV RAND_CONV_3 (conthms.map fun th => SYM th)
  let PRERULE (th : HolM Thm) : HolM Thm := CONV_RULE PRECONV th
  let qbijs ← quantified_tybijs tybijpairs
  let IPRULE (th : Thm) : HolM Thm := SYM (TYBIJ_RULE qbijs th)
  return fun rthm tm => do
    let (avs, bimp) := strip_forall tm
    if is_imp bimp then
      let (ant, con) ← dest_imp bimp
      let ths ← (← CONJUNCTS (ASSUME ant)).mapM fun th => CONV_RULE BETA_CONV th
      let (tths, pths) := (← ths.mapM fun th => CONJ_PAIR th).unzip
      let tth ← MP (SPECL avs rthm) (conjs tths)
      let ipths ← tths.mapM IPRULE
      let conth1 ← BETA_CONV con
      let contm1 ← rand (concl conth1)
      let conth2 ← TRANS conth1
        (AP_TERM (rator contm1) (do (← SUBS_CONV ipths) (← rand contm1)))
      let conth3 ← PRERULE conth2
      let lctms := pths.map concl
      let asmin ← mk_imp (← list_mk_conj lctms, ← rand (← rand (concl conth3)))
      let argsin ← (conjuncts (← lhand asmin)).mapM rand
      let argsgen ← argsin.mapM fun tm => return mk_var ((← dest_var (← rand tm)).1, type_of tm)
      let asmgen ← subst (← zip argsgen argsin) asmin
      let asmquant ← list_mk_forall ((strip_comb (← rand (← rand asmgen))).2, asmgen)
      let th1 ← INST (← zip argsin argsgen) (SPEC_ALL (ASSUME asmquant))
      let th2 ← MP th1 (conjs pths)
      let th3 ← EQ_MP (SYM conth3) (CONJ tth th2)
      DISCH asmquant (GENL avs (DISCH ant th3))
    else
      let con := bimp
      let conth2 ← BETA_CONV con
      let tth ← SPECL avs rthm
      if concl tth != (← lhand (← rand (concl conth2))) then
        failwith "pullback_induction_clause"
      let conth3 ← PRERULE conth2
      let asmgen ← rand (← rand (concl conth3))
      let asmquant ← list_mk_forall ((strip_comb (← rand asmgen)).2, asmgen)
      let th2 ← SPEC_ALL (ASSUME asmquant)
      let th3 ← EQ_MP (SYM conth3) (CONJ tth th2)
      DISCH asmquant (GENL avs th3)

/-! ### Finish off a consequence of the induction theorem. -/

def finish_induction_conclusion (consindex : ConsIndex) (tybijpairs : List (Thm × Thm)) :
    HolM (Thm → HolM Thm) := do
  let (tybij1, tybij2) := tybijpairs.unzip
  let PRECONV1 ← GEN_REWRITE_CONV (LAND_CONV ∘ LAND_CONV ∘ RAND_CONV) tybij1
  let PRECONV2 ← GEN_REWRITE_CONV LAND_CONV tybij2
  let FINCONV ← GEN_REWRITE_CONV RAND_CONV tybij1
  return fun th => do
    let (_, bimp) ← dest_forall (concl th)
    let pv ← lhand (← body (← rator (← rand bimp)))
    let (p, v) ← dest_comb pv
    let (_, dest) ← assoc p consindex
    let v' := mk_var ((← dest_var v).1, ← ty1 (type_of dest))
    let dv ← mk_comb (dest, v')
    let th1 ← CONV_RULE PRECONV1 (CONV_RULE PRECONV2 (SPEC dv th))
    let th2 ← MP th1 (REFL (do rand (← lhand (concl th1))))
    let th3 ← CONV_RULE BETA_CONV th2
    GEN v' (CONV_RULE FINCONV (CONJUNCT2 th3))

/-! ### Derive the induction theorem. -/

def derive_induction_theorem (consindex : ConsIndex) (tybijpairs : List (Thm × Thm))
    (conthms : List Thm) (iith rth : Thm) : HolM Thm := do
  let bths ← map2M (← pullback_induction_clause tybijpairs conthms)
    (← CONJUNCTS rth) (conjuncts (← lhand (concl iith)))
  let asm ← list_mk_conj (← bths.mapM fun th => lhand (concl th))
  let ths ← map2M (fun a b => MP a b) bths (← CONJUNCTS (ASSUME asm))
  let th1 ← MP iith (conjs ths)
  let th2 ← conjs (← (← CONJUNCTS th1).mapM (← finish_induction_conclusion consindex tybijpairs))
  let th3 ← DISCH asm th2
  let preds ← (conjuncts (← rand (concl th3))).mapM fun t => do rator (← body (← rand t))
  let th4 ← GENL preds th3
  let pasms ← filterM (isDefOf (consindex.map (·.1))) (hyp th4)
  let ceqs := subtract (hyp th4) pasms
  SCRUB_EQUATIONS ceqs [] (SCRUB_EQUATIONS pasms ceqs th4)

/-- A type variable with the given name, or with primes added to it, that is not in the list. -/
partial def freshTyvar (tvs : List Ty) (s : String) : Ty :=
  if mem (mk_vartype s) tvs then freshTyvar tvs (s ++ "'") else mk_vartype s

/-- The range type of the recursive functions: Z, with primes added if this is the name of a
type variable of the new types. -/
def range_tyvar (consindex : ConsIndex) : Ty :=
  freshTyvar (itlist (fun c => union (tyvars (type_of c.2.1))) consindex []) "Z"

/-! ### Create the recursive functions and eliminate pseudo-constructors.

(These are kept just long enough to derive the key property.) -/

def create_recursive_functions (tybijpairs : List (Thm × Thm)) (consindex : ConsIndex)
    (conthms : List Thm) (rth : Thm) : HolM Thm := do
  let domtys ← consindex.mapM fun c => ty1 (type_of c.2.2)
  let recty ← ty1 (type_of (← hd consindex).2.1)
  let ranty := range_tyvar consindex
  let fn := mk_var ("fn", mk_fun_ty recty ranty)
  let fns := make_args "fn" [] (domtys.map (mk_fun_ty · ranty))
  let args := make_args "a" [] domtys
  let rights ← map2M (fun (_, (_, d)) a => do mk_abs (a, ← mk_comb (fn, ← mk_comb (d, a))))
    consindex args
  let eqs ← map2M (fun a b => mk_eq (a, b)) fns rights
  let fdefs ← eqs.mapM fun t => ASSUME t
  let fxths1 ← conthms.mapM fun th1 => tryfind (fun th2 => MK_COMB (th2, th1)) fdefs
  let fxths2 ← fxths1.mapM fun th => do TRANS th (BETA_CONV (← rand (concl th)))
  let qbijs ← quantified_tybijs tybijpairs
  let ERULE := TYBIJ_RULE qbijs
  let SRULE (t : Term) : HolM Thm := do
    let (p, x) ← dest_comb t
    SPEC (rand x) (← assoc p qbijs).2
  let simplify_fxthm (rthm fxth : Thm) : HolM Thm := do
    let pat ← funpowM 4 rand (concl fxth)
    if is_imp (strip_forall (concl rthm)).2 then
      let th1 ← RULE_INSTANCE rthm pat
      let tms1 := conjuncts (← lhand (concl th1))
      let ths2 ← tms1.mapM SRULE
      ERULE (MP th1 (conjs ths2))
    else ERULE (RULE_INSTANCE rthm pat)
  let fxths3 ← map2M simplify_fxthm (← CONJUNCTS rth) fxths2
  let fxths4 ← map2M (fun th1 th => TRANS th1 (AP_TERM fn th)) fxths2 fxths3
  let cleanup_fxthm (cth fxth : Thm) : HolM Thm := do
    let tms := (strip_comb (← rand (← rand (concl fxth)))).2
    let kth ← RIGHT_BETAS tms (ASSUME (hd (hyp cth)))
    TRANS fxth (AP_TERM fn kth)
  let fxth5 ← conjs (← map2M cleanup_fxthm conthms fxths4)
  let pasms ← filterM (isDefOf (consindex.map (·.1))) (hyp fxth5)
  let rest := subtract (hyp fxth5) pasms
  SCRUB_EQUATIONS (subtract rest eqs) eqs (SCRUB_EQUATIONS pasms rest fxth5)

/-! ### Create a function for recursion clause. -/

partial def extract_arg (tup v : Term) : HolM Thm := do
  if v == tup then REFL tup else
  let (t1, t2) ← dest_pair tup
  let PAIR_th ← ISPECL [t1, t2] (if free_in v t1 then FST else SND)
  let tup' ← rand (concl PAIR_th)
  if tup' == v then return PAIR_th else
  let th ← extract_arg tup' v
  SUBS [SYM PAIR_th] th

def create_recursion_iso_constructor (consindex : ConsIndex) : HolM (Thm → HolM Term) := do
  let numty ← hol!`:num`
  let zty := range_tyvar consindex
  let s := mk_var ("s", mk_fun_ty numty zty)
  let recty ← ty1 (type_of (← hd consindex).1)
  let domty ← ty1 recty
  let i := mk_var ("i", domty)
  let r := mk_var ("r", mk_fun_ty numty recty)
  let mkindex ← consindex.mapM fun (_, (t, _)) => return (← ty2 (type_of t), t)
  return fun cth => do
    let artms := (strip_comb (← rand (← rand (concl cth)))).2
    let artys ← mapfilter (fun t => return type_of (← rand t)) artms
    let (args, bod) := strip_abs (← rand (← hd (hyp cth)))
    let (ccitm, rtm) ← dest_comb bod
    let (_, itm) ← dest_comb ccitm
    let (rargs, iargs) := args.partition (free_in · rtm)
    let xths ← iargs.mapM (extract_arg itm)
    let cargs' ← xths.mapM fun th => do subst [(i, itm)] (← lhand (concl th))
    let indices ← (List.range rargs.length).mapM sucivate
    let rindexed ← indices.mapM fun t => mk_comb (r, t)
    let rargs' ← map2M (fun a rx => do mk_comb (← assoc a mkindex, rx)) artys rindexed
    let sargs' ← indices.mapM fun t => mk_comb (s, t)
    let allargs := cargs' ++ rargs' ++ sargs'
    let funty := itlist (fun t ty => mk_fun_ty (type_of t) ty) allargs zty
    let funname := (← dest_const (head (← lhand (concl cth)))).1 ++ "'"
    let funarg := mk_var (funname, funty)
    list_mk_abs ([i, r, s], ← list_mk_comb (funarg, allargs))

/-! ### Derive the recursion theorem.

The function used in CONSTR_REC, mapping the k'th constructor number to the k'th function, is
a balanced tree of conditionals "if c < m then .. else ..", so evaluating it at numeral k
takes logarithmically many steps.  It is only substituted for a variable at the end, so that
the clauses never contain the whole tree. -/

hol_step freeze_net "define_type_raw.COND_CONV" [COND_CLAUSES]

partial def TREE_CONV (tm : Term) : HolM Thm := do
  let th1 ← BETA_CONV tm
  let r ← rand (concl th1)
  if !is_cond r then return th1 else
  let th2 ← TRANS th1 (apply_conv (RATOR_CONV (RATOR_CONV (RAND_CONV NUM_LT_CONV))) r)
  let th3 ← TRANS th2
    (apply_conv (FROZEN_REWRITE_CONV "define_type_raw.COND_CONV" I) (rand (concl th2)))
  TRANS th3 (do TREE_CONV (← rand (concl th3)))

def mk_tree (fs : List Term) : HolM Term := do
  let num_ty ← hol!`:num`
  let lt_tm ← hol!`(<):num->num->bool`
  let c := mk_genvar (genvar_index fs, num_ty)
  let rec tree (fuel k : Nat) (fs : List Term) : HolM Term := do
    let n := fs.length
    match fuel with
    | 0 => failwith "mk_tree"
    | fuel+1 =>
    if n = 1 then mk_abs (c, ← hd fs) else
    let (fs1, fs2) ← chop_list (n / 2) fs
    let m := k + n / 2
    mk_abs (c, ← mk_cond (← list_mk_comb (lt_tm, [c, ← mk_small_numeral m]),
      ← mk_comb (← tree fuel k fs1, c), ← mk_comb (← tree fuel m fs2, c)))
  tree (fs.length + 1) 0 fs

def derive_recursion_theorem (tybijpairs : List (Thm × Thm)) (consindex : ConsIndex)
    (conthms : List Thm) (rath : Thm) : HolM Thm := do
  let num_ty ← hol!`:num`
  let isocons ← conthms.mapM (← create_recursion_iso_constructor consindex)
  let nums ← (List.range isocons.length).mapM mk_small_numeral
  -- A function variable for the constructor numbers, fresh for all the terms it is combined
  -- with.
  let gv := mk_genvar (genvar_index (concl rath :: hyp rath ++ isocons ++
    tybijpairs.map fun p => concl p.1), mk_fun_ty num_ty (type_of (← hd isocons)))
  let gths ← map2M (fun k f => do ASSUME (mk_eq (← mk_comb (gv, k), f))) nums isocons
  let eth ← ISPEC gv CONSTR_REC
  let fn ← rator (← rand (← hd (conjuncts (concl rath))))
  let betm ← do
    let (v, bod) ← dest_abs (← rand (concl eth))
    vsubst [(fn, v)] bod
  let bth ← ASSUME betm
  let fnths ← (hyp rath).mapM fun t => do RIGHT_BETAS [← bndvar (← rand t)] (ASSUME t)
  let SIMPCONV ← PURE_REWRITE_CONV (fnths.map (fun th => SYM th) ++
    tybijpairs.map (fun p => pure p.1) ++ [FST, SND, FCONS, BETA_THM])
  let hackdown_rath (th gth : Thm) : HolM Thm := do
    let (ltm, rtm) ← dest_eq (concl th)
    let wargs := (strip_comb (← rand ltm)).2
    let th1 ← TRANS th (SPECL (strip_comb (← rand rtm)).2 bth)
    let GCONV : TermConv := fun tm => do
      if aconv tm (← lhs (concl gth)) then return gth else failwith "derive_recursion_theorem"
    let th2 ← TRANS th1
      (apply_conv (RATOR_CONV (RATOR_CONV (RATOR_CONV GCONV))) (rand (concl th1)))
    let th3 ← TRANS th2 (apply_conv (RATOR_CONV (RATOR_CONV BETA_CONV)) (rand (concl th2)))
    let th4 ← TRANS th3 (apply_conv (RATOR_CONV BETA_CONV) (rand (concl th3)))
    let th5 ← TRANS th4 (do BETA_CONV (← rand (concl th4)))
    GENL wargs (CONV_RULE SIMPCONV th5)
  let rthm ← conjs (← map2M hackdown_rath (← CONJUNCTS rath) gths)
  let unseqs := (hyp rthm).filter fun t => is_eq t && !free_in gv t
  let tys ← consindex.mapM fun c => ty1 (type_of c.2.2)
  let seqs ← tys.mapM fun ty =>
    findM (fun t => return (← ty1 (type_of (← lhand t))) == ty) unseqs
  let rethm ← itlistR (fun t th => EXISTS_EQUATION t th) seqs rthm
  let fethm ← CHOOSE (fn, eth) rethm
  let bigfun ← mk_tree isocons
  let fethm' ← itlistR (fun k th => PROVE_HYP (do TREE_CONV (← mk_comb (bigfun, k))) th)
    nums (INST [(bigfun, gv)] fethm)
  let pcons ← (conjuncts (concl rthm)).mapM fun t => return head (← rand (strip_forall t).2)
  GENL pcons fethm'

/-- Basic function: returns induction and recursion separately.  No parser.  This is
`define_type_raw` as first defined upstream. -/
def basic [BasicConvs] (def_ : TypeSpec) : HolM (Thm × Thm) := do
  let (defs, rth, ith) ← justify_inductive_type_model def_
  let neths ← prove_model_inhabitation rth
  let tybijpairs ← neths.mapM (define_inductive_type defs)
  let preds := neths.map fun th => head (concl th)
  let mkdests ← tybijpairs.mapM fun (th, _) => do
    let tm ← lhand (concl th)
    return (← rator tm, ← rator (← rand tm))
  let consindex ← zip preds mkdests
  let condefs ← (← CONJUNCTS rth).mapM (define_inductive_type_constructor defs consindex)
  let conthms ← condefs.mapM fun th => do
    RIGHT_BETAS (strip_abs (← rand (concl th))).1 th
  let iith ← instantiate_induction_theorem consindex ith
  let fth ← derive_induction_theorem consindex tybijpairs conthms iith rth
  let rath ← create_recursive_functions tybijpairs consindex conthms rth
  let kth ← derive_recursion_theorem tybijpairs consindex conthms rath
  return (fth, kth)

end define_type_raw

/-! ### Parser to present a nice interface a la Melham. -/

namespace parse_inductive_type_specification
open Parse

/-- Upstream takes the pretype at once to a type. -/
def parse_type_loc (st : HolState) : P Ty := do
  let pty ← pretype st
  match (type_of_pretype pty).eval st with
  | .ok ty => return ty
  | .error e => failP e

/-- A missing name is a failure without a message, not a `Noparse`. -/
def name : P String := ident (fun _ => true) <|> failP ""

def parse_type_conapp (st : HolState) : P (String × List Ty) := do
  let cn ← name
  let tys ← many (parse_type_loc st)
  return (cn, tys)

def parse_type_clause (st : HolState) : P (Ty × List (String × List Ty)) := do
  let tn ← name
  idt "="
  let tys ← listof (parse_type_conapp st) (res "|") "type definition clauses"
  return (mk_vartype tn, tys)

def parse_type_definition (st : HolState) : P TypeSpec :=
  listof (parse_type_clause st) (res ";") "type definition"

end parse_inductive_type_specification

open parse_inductive_type_specification in
def parse_inductive_type_specification (s : String) : HolM TypeSpec := do
  let toks ← lex s
  Parse.runAll (parse_type_definition (← get)) toks
    "parse_inductive_type_specification: junk after def"

hol_load loadDefineTypeRaw

end HOL
