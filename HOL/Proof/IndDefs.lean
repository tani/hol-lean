import HOL.Proof.Theorems
/-
Mutually inductively and coinductively defined relations: `ind_defs.ml` of HOL Light
(John Harrison, University of Cambridge Computer Laboratory; copyright University of
Cambridge 1998, John Harrison 1998-2007; see its LICENSE).
-/
namespace HOL
open Drule (new_definition)
attribute [local instance 10000] Ty.fastEq Term.fastEq

/-! ### Auxiliary functions -/

/-- `repeat rator` -/
private def head (tm : Term) : Term := headOf tm

/-- `itlist f l th`, for a rule -/
private def itlistR {α : Type} (f : α → HolM Thm → HolM Thm) (l : List α) (th : HolM Thm) :
    HolM Thm := do itlistM (fun a th => f a th) l (← th)

/-- `end_itlist CONJ` -/
private def conjs (ths : List Thm) : HolM Thm := end_itlistM (fun a b => CONJ a b) ths
/-- `end_itlist MK_CONJ` -/
private def mkConjs (ths : List Thm) : HolM Thm := end_itlistM (fun a b => MK_CONJ a b) ths

/-- `try snd(dest_imp bod) with Failure _ -> bod` -/
private def conclusionOf (bod : Term) : Term := ((dest_binary? "==>" bod).map (·.2)).getD bod

/-- Strip off exactly `n` arguments from combination. -/
def strip_ncomb (n : Nat) (tm : Term) : HolM (Term × List Term) := strip n tm []
where
  strip : Nat → Term → List Term → HolM (Term × List Term)
    | 0, tm, acc => return (tm, acc)
    | n+1, tm, acc => do
      let (l, r) ← dest_comb tm
      strip n l (r :: acc)

/-- Expand lambda-term function definition with its arguments. -/
def RIGHT_BETAS (args : List Term) (th : HolM Thm) : HolM Thm := do
  rev_itlistM (fun a th => CONV_RULE (RAND_CONV BETA_CONV) (AP_THM th a)) args (← th)

hol_thm EXISTS_EQUATION.pth := prove
 (hol!`!P t. (!x:A. (x = t) ==> P x) ==> (?) P`,
  REWRITE_TAC [EXISTS_DEF] THEN BETA_TAC THEN
  REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC hol!`t:A` THEN FIRST_ASSUM MATCH_MP_TAC THEN
  REFL_TAC)

/--
```
      A, x = t |- P[x]
     ------------------ EXISTS_EQUATION
        A |- ?x. P[x]
``` -/
def EXISTS_EQUATION (tm : HolM Term) (th : HolM Thm) : HolM Thm := do
  let tm ← tm
  let th ← th
  let (l, r) ← dest_eq tm
  let P ← mk_abs (l, concl th)
  let th1 ← BETA_CONV (← mk_comb (P, l))
  let th2 ← ISPECL [P, r] EXISTS_EQUATION.pth
  let th3 ← EQ_MP (SYM th1) th
  let th4 ← GEN l (DISCH tm th3)
  MP th2 th4

/-! ## Part 1

The main part of the inductive and coinductive definitions packages.  This proves that a
certain definition yields the required theorems, the coinductive case being the dual of
the inductive one. -/

namespace InductiveRelations

def getconcl (tm : Term) : Term := conclusionOf (strip_forall tm).2

def SIMPLE_DISJ_PAIR (th : Thm) : HolM (Thm × Thm) := do
  let (l, r) ← dest_disj (← hd (hyp th))
  return (← PROVE_HYP (DISJ1 (ASSUME l) r) th, ← PROVE_HYP (DISJ2 l (ASSUME r)) th)

def HALF_BETA_EXPAND (args : List Term) (th : HolM Thm) : HolM Thm :=
  GENL args (RIGHT_BETAS args th)

def AND_IMPS_CONV : TermConv := fun tm => do
  let ths ← CONJUNCTS (ASSUME tm)
  let avs := (strip_forall (concl (← hd ths))).1
  let thl ← ths.mapM fun th => DISCH tm (UNDISCH (SPEC_ALL th))
  let th1 ← end_itlistM (fun a b => SIMPLE_DISJ_CASES a b) thl
  let tm1 ← hd (hyp th1)
  let th2 ← GENL avs (DISCH tm1 (UNDISCH th1))
  let tm2 := concl th2
  let th3 ← DISCH tm2 (UNDISCH (SPEC_ALL (ASSUME tm2)))
  let (thts, tht) ← nsplit SIMPLE_DISJ_PAIR (← tl ths) th3
  let proc_fn (th : Thm) : HolM Thm := do
    let t ← hd (hyp th)
    GENL avs (DISCH t (UNDISCH th))
  let th4 ← itlistR (fun th acc => CONJ (proc_fn th) acc) thts (proc_fn tht)
  IMP_ANTISYM_RULE (DISCH_ALL th2) (DISCH_ALL th4)

def calculate_simp_sequence (avs : List Term) (plis : List (Term × Term)) :
    List (Term × Term) × List (Term × Term) :=
  let oks := getequs plis.length plis
  (oks, subtract plis oks)
where
  getequs : Nat → List (Term × Term) → List (Term × Term)
    | n+1, h :: t =>
      if mem h.2 avs then h :: getequs n (t.filter fun p => p.2 != h.2) else getequs n t
    | _, _ => []

def FORALL_IMPS_CONV : TermConv := fun tm => do
  let (avs, bod) := strip_forall tm
  let th1 ← DISCH tm (UNDISCH (SPEC_ALL (ASSUME tm)))
  let th2 ← itlistR (fun v th => SIMPLE_CHOOSE v th) avs th1
  let tm2 ← hd (hyp th2)
  let th3 ← DISCH tm2 (UNDISCH th2)
  let th4 ← ASSUME (concl th3)
  let ant ← lhand bod
  let th5 ← itlistR (fun v th => SIMPLE_EXISTS v th) avs (ASSUME ant)
  let th6 ← GENL avs (DISCH ant (MP th4 th5))
  IMP_ANTISYM_RULE (DISCH_ALL th3) (DISCH_ALL th6)

/-- Strip `n` universal quantifiers. -/
def quantBody (n : Nat) (tm : Term) : HolM Term := funpowM n (fun t => do body (← rand t)) tm

def canonicalize_clause (cls : Term) (args : List Term) : HolM Thm := do
  let (avs, bimp) := strip_forall cls
  let (ant, con) := (dest_binary? "==>" bimp).getD (.const "T" .bool, bimp)
  let (rel, xargs) := strip_comb con
  let plis ← zip args xargs
  let (yes, no) := calculate_simp_sequence avs plis
  let nvs := avs.filter fun v => !mem v (yes.map (·.2))
  -- The actual arguments contain the variables nvs free, so rename the bound nvs of
  -- `|- !args nvs. ...` apart before SPECL: substituting under binders capturing them takes
  -- time exponential in the number of nvs.
  let SPEC_CLAUSE (th5 : Thm) : HolM Thm := do
    let c5 := concl th5
    let nvs' := variants (variables c5) nvs
    let bod ← quantBody (args.length + nvs.length) c5
    let c5' ← list_mk_forall (args, ← list_mk_forall (nvs', ← vsubst (← zip nvs' nvs) bod))
    SPECL nvs (SPECL (plis.map (·.2)) (EQ_MP (ALPHA c5 c5') (ASSUME c5)))
  let implicational := is_imp bimp
  let atm ← if implicational then
      itlistM (fun p t => do mk_conj (← mk_eq p, t)) (yes ++ no) ant
    else list_mk_conj (← (yes ++ no).mapM mk_eq)
  let (ths, th0) ← if implicational then do
      let (ths, tth) ← nsplit (fun th => CONJ_PAIR th) plis (← ASSUME atm)
      pure (ths, ← MP (SPECL avs (ASSUME cls)) tth)
    else pure (← CONJUNCTS (ASSUME atm), ← SPECL avs (ASSUME cls))
  let thl ← args.mapM fun t => findM (fun th => return (← lhs (concl th)) == t) ths
  let th1 ← rev_itlistM (fun th acc => MK_COMB (acc, th)) thl (← REFL rel)
  let th2 ← EQ_MP (SYM th1) th0
  let th3 ← INST yes (DISCH atm th2)
  let tm4 ← funpowM yes.length rand (← lhand (concl th3))
  let th4 ← itlistR (fun p th => CONJ (REFL p.1) th) yes (ASSUME tm4)
  let th5 ← GENL args (GENL nvs (DISCH tm4 (MP th3 th4)))
  let th6 ← SPEC_CLAUSE th5
  let th8 ← if implicational then do
      let th7 ← itlistR (fun p th => CONJ (REFL p.2) th) no (ASSUME ant)
      GENL avs (DISCH ant (MP th6 th7))
    else do
      let th7 ← conjs (← no.mapM fun p => REFL p.2)
      GENL avs (MP th6 th7)
  let eth ← IMP_ANTISYM_RULE (DISCH_ALL th5) (DISCH_ALL th8)
  let ftm ← quantBody args.length (← rand (concl eth))
  TRANS eth (itlistR (fun v th => MK_FORALL v th) args (FORALL_IMPS_CONV ftm))

/-- Conjoin the first theorems of a list with the bracketing of the term. -/
partial def build (ths : List Thm) (t : Term) : HolM (Thm × List Thm) := do
  if is_conj t then
    let (l, r) ← dest_conj t
    let (lth, ths') ← build ths l
    let (rth, ths'') ← build ths' r
    return (← CONJ lth rth, ths'')
  else return (← hd ths, ← tl ths)

def canonicalize_clauses (clauses : List Term) : HolM Thm := do
  let concls := clauses.map getconcl
  let uncs := concls.map strip_comb
  let rels := itlist (fun p => insert p.1) uncs []
  let xargs ← rels.mapM fun r => assoc r uncs
  let closed ← list_mk_conj clauses
  let avoids := variables closed
  let flargs := make_args "a" avoids (xargs.flatten.map type_of)
  let zargs ← zip rels (← shareout xargs flargs)
  let cargs ← uncs.mapM fun (r, _) => assoc r zargs
  let cthms ← map2M canonicalize_clause clauses cargs
  let pclauses ← cthms.mapM fun th => rand (concl th)
  let tagged ← zip (uncs.map (·.1)) pclauses
  let clausell := rels.map fun tm => tagged.filterMap fun t => if t.1 == tm then some t.2 else none
  let cclausel ← clausell.mapM list_mk_conj
  let cclauses ← list_mk_conj cclausel
  let oclauses ← list_mk_conj pclauses
  -- When the clauses are already grouped by relation, as for the types of define_type,
  -- only the bracketing changes, and the conjunctions are regrouped directly instead of by
  -- AC normalization, whose cost depends on how the clauses happen to be ordered by the
  -- term ordering.
  let eth ← do
    let oths ← CONJUNCTS (ASSUME oclauses)
    let cths ← CONJUNCTS (ASSUME cclauses)
    if clausell.flatten == pclauses && oths.map concl == pclauses && cths.map concl == pclauses
    then DEDUCT_ANTISYM_RULE (← build cths oclauses).1 (← build oths cclauses).1
    else apply_conv (AC CONJ_ACI) (mk_eq (oclauses, cclauses))
  let pth ← TRANS (mkConjs cthms) eth
  TRANS pth (mkConjs (← cclausel.mapM AND_IMPS_CONV))

/-- What the two kinds of relations have in common: from canonical clauses, the bound
variables, antecedents, conclusions and relations, and the relations with new names. -/
structure Canon where
  clauses : List Term
  vargs : List (List Term)
  ants : List Term
  concs : List Term
  rels : List Term
  rels' : List Term
  closed : Term
  /-- `prime_fn` -/
  prime : Term → HolM Term
  /-- `!args. ant ==> ant'` -/
  mconcs : List Term

def Canon.of (clauses : List Term) : HolM Canon := do
  let closed ← list_mk_conj clauses
  let clauses := conjuncts closed
  let (vargs, bodies) := (clauses.map strip_forall).unzip
  let (ants, concs) := (← bodies.mapM dest_imp).unzip
  let rels := concs.map head
  let avoids := variables closed
  let rels' := variants avoids rels
  let crels ← zip rels' rels
  let prime := subst crels
  let mconcs ← map2M (fun a t => do list_mk_forall (a, ← mk_imp (t, ← prime t))) vargs ants
  return { clauses, vargs, ants, concs, rels, rels', closed, prime, mconcs }

/-- `|- !args. l <=> r` from the two implications -/
def mk_case (th1 th2 : Thm) : HolM Thm := do
  let avs := (strip_forall (concl th1)).1
  GENL avs (IMP_ANTISYM_RULE (SPEC_ALL th1) (SPEC_ALL th2))

def derive_canon_inductive_relations (clauses : List Term) : HolM Thm := do
  let { clauses, vargs, ants, concs, rels, rels', closed, prime, mconcs } ← Canon.of clauses
  let closed' ← prime closed
  let mk_def (arg : List Term) (con : Term) : HolM Term := do
    mk_eq (head con,
      ← list_mk_abs (arg, ← list_mk_forall (rels', ← mk_imp (closed', ← prime con))))
  let deftms ← map2M mk_def vargs concs
  let defthms ← map2M (fun a t => HALF_BETA_EXPAND a (ASSUME t)) vargs deftms
  let mk_ind (args : List Term) (th : Thm) : HolM Thm := do
    let th1 ← EQ_IMP_RULE_fst (SPEC_ALL th)
    let ant ← lhand (concl th1)
    let th2 ← SPECL rels' (UNDISCH th1)
    GENL args (DISCH ant (UNDISCH th2))
  let indthms ← map2M mk_ind vargs defthms
  let indthmr ← conjs indthms
  let indthm ← GENL rels' (DISCH closed' indthmr)
  let monotm ← mk_imp (concl indthmr, ← list_mk_conj mconcs)
  let monothm ← ASSUME (list_mk_forall (rels, ← list_mk_forall (rels', monotm)))
  let closthm ← ASSUME closed'
  let monothms ← CONJUNCTS (MP (SPEC_ALL monothm) (MP (SPECL rels' indthm) closthm))
  let closthms ← CONJUNCTS closthm
  let prove_rule (mth : Thm) (cdth : Thm × Thm) : HolM Thm := do
    let (cth, dth) := cdth
    let (avs, bod) := strip_forall (concl mth)
    let th1 ← IMP_TRANS (SPECL avs mth) (SPECL avs cth)
    let th2 ← GENL rels' (DISCH closed' (UNDISCH th1))
    let th3 ← EQ_MP (SYM (SPECL avs dth)) th2
    GENL avs (DISCH (lhand bod) th3)
  let rulethms ← map2M prove_rule monothms (← zip closthms defthms)
  let rulethm ← conjs rulethms
  let dtms ← map2M (fun a t => list_mk_abs (a, t)) vargs ants
  let double_fn := subst (← zip dtms rels)
  let mk_unbetas (tm dtm : Term) : HolM (Thm × Thm × Thm) := do
    let (avs, bod) := strip_forall tm
    let (il, r) ← dest_comb bod
    let (i, l) ← dest_comb il
    let bth ← RIGHT_BETAS avs (REFL dtm)
    let munb ← AP_THM (AP_TERM i bth) r
    let iunb ← AP_TERM (mk_comb (i, ← double_fn l)) bth
    let junb ← AP_TERM (mk_comb (i, r)) bth
    let quantify (th : Thm) : HolM Thm := itlistR (fun v th => MK_FORALL v th) avs th
    return (← quantify munb, ← quantify iunb, ← quantify junb)
  let unths ← map2M mk_unbetas clauses dtms
  let irthm ← EQ_MP (SYM (mkConjs (unths.map (·.1)))) rulethm
  let mrthm ← MP (SPECL rels (SPECL dtms monothm)) irthm
  let imrth ← EQ_MP (SYM (mkConjs (unths.map (·.2.1)))) mrthm
  let ifthm ← MP (SPECL dtms indthm) imrth
  let fthm ← EQ_MP (mkConjs (unths.map (·.2.2))) ifthm
  let casethm ← conjs (← map2M mk_case (← CONJUNCTS fthm) (← CONJUNCTS rulethm))
  CONJ rulethm (CONJ indthm casethm)

def derive_canon_coinductive_relations (clauses : List Term) : HolM Thm := do
  let { vargs, ants, concs, rels, rels', prime, mconcs, .. } ← Canon.of clauses
  let closed' ← list_mk_conj (← map2M (fun a (t, c) => do
      list_mk_forall (a, ← mk_imp (← prime c, ← prime t))) vargs (← zip ants concs))
  let mk_def (arg : List Term) (con : Term) : HolM Term := do
    mk_eq (head con,
      ← list_mk_abs (arg, ← list_mk_exists (rels', ← mk_conj (closed', ← prime con))))
  let deftms ← map2M mk_def vargs concs
  let defthms ← map2M (fun a t => HALF_BETA_EXPAND a (ASSUME t)) vargs deftms
  let closthm ← ASSUME closed'
  let mk_coind (args : List Term) (cdth : Term × Thm) : HolM Thm := do
    let (con, dth) := cdth
    let pcon ← prime con
    let th1 ← itlistR (fun v th => SIMPLE_EXISTS v th) rels' (CONJ closthm (ASSUME pcon))
    GENL args (DISCH pcon (EQ_MP (SYM (SPECL args dth)) th1))
  let coindthmr ← conjs (← map2M mk_coind vargs (← zip concs defthms))
  let coindthm ← GENL rels' (DISCH closed' coindthmr)
  let sconcs ← map2M (fun a c => do list_mk_forall (a, ← mk_imp (c, ← prime c))) vargs concs
  let monotm ← mk_imp (← list_mk_conj sconcs, ← list_mk_conj mconcs)
  let monothm ← ASSUME (list_mk_forall (rels, ← list_mk_forall (rels', monotm)))
  let monothm' ← SPECL rels (SPECL rels' monothm)
  let rec choose_all (vs : List Term) (exth th : Thm) : HolM Thm := do
    match vs with
    | [] => PROVE_HYP exth th
    | _ :: ovs =>
      let (v', bod) ← dest_exists (concl exth)
      CHOOSE (v', exth) (choose_all ovs (← ASSUME bod) th)
  let prove_unfold (n : Nat) (args : List Term) (dth : Thm) : HolM Thm := do
    let sth ← SPECL args dth
    let rtm ← lhs (concl sth)
    let th0 ← UNDISCH (EQ_IMP_RULE_fst sth)
    let bod := (strip_exists (concl th0)).2
    let (cth, rth) ← CONJ_PAIR (ASSUME bod)
    let th1 ← MP (SPECL args (el n (← CONJUNCTS cth))) rth
    let th2 ← MP monothm' (MP (SPECL rels' coindthm) cth)
    let th3 ← MP (SPECL args (el n (← CONJUNCTS th2))) th1
    GENL args (DISCH rtm (choose_all rels' th0 th3))
  let unfoldthms ← map2M (fun (a, n) d => prove_unfold n a d) vargs.zipIdx defthms
  let dtms ← map2M (fun a t => list_mk_abs (a, t)) vargs ants
  let double_fn := subst (← zip dtms rels)
  let imp_tm ← hol!`(==>)`
  let mk_unbetas (args : List Term) (ant con dtm : Term) : HolM (Thm × Thm × Thm) := do
    let bth ← RIGHT_BETAS args (REFL dtm)
    let quantify (th : HolM Thm) : HolM Thm := itlistR (fun v th => MK_FORALL v th) args th
    return (← quantify (AP_TERM (mk_comb (imp_tm, con)) bth),
      ← quantify (AP_THM (AP_TERM imp_tm bth) (double_fn ant)),
      ← quantify (AP_THM (AP_TERM imp_tm bth) con))
  let unths ← map2M (fun (a, t) (c, d) => mk_unbetas a t c d) (← zip vargs ants) (← zip concs dtms)
  let th1 ← EQ_MP (SYM (mkConjs (unths.map (·.1)))) (conjs unfoldthms)
  let th2 ← MP (SPECL dtms (SPECL rels monothm)) th1
  let th3 ← EQ_MP (SYM (mkConjs (unths.map (·.2.1)))) th2
  let th4 ← MP (SPECL dtms coindthm) th3
  let rulethm ← EQ_MP (mkConjs (unths.map (·.2.2))) th4
  let casethm ← conjs (← map2M mk_case unfoldthms (← CONJUNCTS rulethm))
  CONJ rulethm (CONJ coindthm casethm)

def derive_nonschematic_relations (derive_canon : List Term → HolM Thm)
    (fix_induction : Thm → Thm → HolM Thm) (tm : Term) : HolM Thm := do
  let clauses := conjuncts tm
  let canonthm ← canonicalize_clauses clauses
  let canonthm' ← SYM canonthm
  let pclosed ← rand (concl canonthm)
  let pclauses := conjuncts pclosed
  let rawthm ← derive_canon pclauses
  let (rulethm, otherthms) ← CONJ_PAIR rawthm
  let (indthm, casethm) ← CONJ_PAIR otherthms
  let rulethm' ← EQ_MP canonthm' rulethm
  let indthm' ← fix_induction canonthm' indthm
  CONJ rulethm' (CONJ indthm' casethm)

end InductiveRelations

open InductiveRelations in
def derive_nonschematic_inductive_relations : Term → HolM Thm :=
  derive_nonschematic_relations derive_canon_inductive_relations fun th ith =>
    CONV_RULE (ONCE_DEPTH_CONV (REWR_CONV th)) ith

open InductiveRelations in
def derive_nonschematic_coinductive_relations : Term → HolM Thm :=
  derive_nonschematic_relations derive_canon_coinductive_relations fun _ th => return th

/-! ## Part 2: Tactic-integrated tools for proving monotonicity automatically -/

hol_step do
  let ths ← runAll [MONO_AND, MONO_OR, MONO_IMP, MONO_NOT, MONO_EXISTS, MONO_FORALL]
  modify fun st => { st with monotonicity_theorems := ths }

/-- `monotonicity_theorems := th :: !monotonicity_theorems` -/
def add_monotonicity_theorem (th : HolM Thm) : HolM Unit := do
  let th ← th
  modify fun st => { st with monotonicity_theorems := th :: st.monotonicity_theorems }

hol_thm MONO_TAC.IMP_REFL := ITAUT hol!`!p. p ==> p`

namespace MONO_TAC

def BACKCHAIN_TAC (th : Thm) : Tactic := do
  let match_fn ← PART_MATCH (fun tm => return (← dest_imp tm).2) th
  return fun (asl, w) => do
    let th1 ← match_fn w
    let (ant, _) ← dest_imp (concl th1)
    return (null_meta, [(asl, ant)], just1 fun i t => MATCH_MP (INSTANTIATE i th1) t)

def MONO_ABS_TAC : Tactic := return fun (asl, w) => do
  let (ant, con) ← dest_imp w
  let vars := (strip_comb con).2
  let rnum := vars.length - 1
  let (hd1, args1) ← strip_ncomb rnum ant
  let (hd2, _) ← strip_ncomb rnum con
  let th1 ← rev_itlistM (fun a th => AP_THM th a) args1 (← BETA_CONV hd1)
  let th2 ← rev_itlistM (fun a th => AP_THM th a) args1 (← BETA_CONV hd2)
  let th3 ← MK_COMB (AP_TERM hol!`(==>)` th1, th2)
  (← CONV_TAC (REWR_CONV th3)) (asl, w)

/-- The name of the head constant, or the empty string. -/
def headName (tm : Term) : String := match head tm with
  | .const c _ => c
  | _ => ""

def APPLY_MONOTAC (tacs : List (String × Tactic)) : Tactic := return fun (asl, w) => do
  let (a, c) ← dest_imp w
  if aconv a c then (← ACCEPT_TAC (SPEC a IMP_REFL)) (asl, w) else
  let cn := headName c
  tryfind (fun (k, t) => do if k == cn then (← t) (asl, w) else fail) tacs

end MONO_TAC

open MONO_TAC in
/-- Attempt to backchain through the monotonicity theorems. -/
def MONO_TAC [BasicConvs] : Tactic := return fun gl => do
  let ths := (← get).monotonicity_theorems
  let tacs ← ths.mapM fun th => do
    let c := headName (← funpowM 2 rand (concl th))
    return (c, (BACKCHAIN_TAC th THEN REPEAT CONJ_TAC : Tactic))
  let tacs := tacs ++ [("", MONO_ABS_TAC)]
  let MONO_STEP_TAC := REPEAT GEN_TAC THEN APPLY_MONOTAC tacs
  (← REPEAT MONO_STEP_TAC THEN ASM_REWRITE_TAC []) gl

/-- Attempt to dispose of the non-equational assumption(s) of a theorem. -/
def prove_monotonicity_hyps [BasicConvs] (th : HolM Thm) : HolM Thm := do
  let th ← th
  let tac : Tactic := REPEAT GEN_TAC THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    REPEAT CONJ_TAC THEN MONO_TAC
  let mths ← mapfilter (fun t => prove (t, tac)) ((hyp th).filter fun (t : Term) => !is_eq t : List Term)
  itlistR (fun a b => PROVE_HYP a b) mths th

/-! ## Part 3: The final user wrapper, with schematic variables added -/

namespace InductiveRelations

partial def pare_comb (qvs : List Term) (tm : Term) : HolM Term := do
  if (intersect (frees tm) qvs).isEmpty && (strip_comb tm).2.all is_var then return tm
  else pare_comb qvs (← rator tm)

def generalize_def (vs : List Term) (tm : Term) (th : Thm) : HolM Thm := do
  let (l, r) ← dest_eq tm
  let (lname, lty) ← dest_var l
  let l' := mk_var (lname, itlist (fun v ty => mk_fun_ty (type_of v) ty) vs lty)
  let r' ← list_mk_abs (vs, r)
  let tm' ← mk_eq (l', r')
  let th0 ← RIGHT_BETAS vs (ASSUME tm')
  let th1 ← INST [(lhs (concl th0), l)] (DISCH tm th)
  MP th1 th0

def generalize_schematic_variables (gflag : Bool) (vs : List Term) (th : Thm) : HolM Thm := do
  let (defs, others) := (hyp th).partition is_eq
  let th1 ← itlistM (generalize_def vs) defs th
  if gflag then
    let others' ← others.mapM fun t => do
      let fvs := frees t
      SPECL fvs (ASSUME (list_mk_forall (fvs, t)))
    GENL vs (itlistR (fun a b => PROVE_HYP a b) others' th1)
  else return th1

def derive_existence (th : Thm) : HolM Thm :=
  itlistR (fun (d : Term) th => EXISTS_EQUATION d th) ((hyp th).filter is_eq) th

def make_definitions (th : Thm) : HolM Thm := do
  let defs := (hyp th).filter is_eq
  let dths ← defs.mapM fun d => new_definition d
  let insts ← zip (← dths.mapM fun th => lhs (concl th)) (← defs.mapM lhs)
  let ith ← INST insts (itlistR (fun d th => DISCH d th) defs th)
  rev_itlistM (fun d th => MP th d) dths ith

def unschematize_clauses (clauses : List Term) : HolM (List Term × List Term) := do
  let schem ← clauses.mapM fun cls => do
    let (avs, bod) := strip_forall cls
    pare_comb avs (conclusionOf bod)
  let schems := setify compare_term schem
  if is_var (← hd schem) then return (clauses, []) else
  match setify (fun a b => cmpList a b) (schems.map fun t => (strip_comb t).2) with
  | [_] =>
    let avoids := variables (← list_mk_conj clauses)
    let hack_fn (tm : Term) : HolM Term := do
      return mk_var ((← dest_var (head tm)).1, type_of tm)
    let grels := variants avoids (← schems.mapM hack_fn)
    let crels ← zip grels schems
    let clauses' ← clauses.mapM (subst crels)
    return (clauses', (strip_comb (← hd schems)).2)
  | _ => failwith "Schematic variables not used consistently"
where
  cmpList : List Term → List Term → Ordering
    | [], [] => .eq
    | [], _ => .lt
    | _, [] => .gt
    | a :: l, b :: m => (compare_term a b).then (cmpList l m)

def prove_properties [BasicConvs] (derive : Term → HolM Thm) (tm : Term) :
    HolM (List Term × Thm) := do
  let clauses := conjuncts tm
  let (clauses', fvs) ← unschematize_clauses clauses
  let th ← derive (← list_mk_conj clauses')
  return (fvs, ← prove_monotonicity_hyps th)

def prove_relations_exist [BasicConvs] (derive : Term → HolM Thm) (tm : HolM Term) :
    HolM Thm := do
  let (fvs, th1) ← prove_properties derive (← tm)
  let th2 ← generalize_schematic_variables true fvs th1
  derive_existence th2

/-- `store` and `add` stand for a reference to a list of earlier definitions. -/
def new_definition_of [BasicConvs] (derive : Term → HolM Thm)
    (store : HolState → List (Thm × Thm × Thm)) (add : Thm × Thm × Thm → HolState → HolState)
    (kind : String) (tm : HolM Term) : HolM (Thm × Thm × Thm) := do
  let tm ← tm
  let redefinition : HolM (Thm × Thm × Thm) := do
    let tm' := (strip_forall tm).2
    let trip ← tryfind (fun trip => do
      discard <| apply_conv (PART_MATCH pure trip.1) tm'
      return trip) (store (← get))
    warn true ("Benign redefinition of " ++ kind ++ " predicate")
    return trip
  tryCatch redefinition fun _ => do
  let (fvs, th1) ← prove_properties derive tm
  let th2 ← generalize_schematic_variables true fvs th1
  let th3 ← make_definitions th2
  let avs := (strip_forall (concl th3)).1
  let (r, ic) ← CONJ_PAIR (SPECL avs th3)
  let (i, c) ← CONJ_PAIR ic
  let thtr := (← GENL avs r, ← GENL avs i, ← GENL avs c)
  modify (add thtr)
  return thtr

end InductiveRelations

open InductiveRelations in
def prove_inductive_relations_exist [BasicConvs] : HolM Term → HolM Thm :=
  prove_relations_exist derive_nonschematic_inductive_relations

open InductiveRelations in
/-- Returns the rules, the induction theorem and the cases theorem. -/
def new_inductive_definition [BasicConvs] : HolM Term → HolM (Thm × Thm × Thm) :=
  new_definition_of derive_nonschematic_inductive_relations (·.the_inductive_definitions)
    (fun t st => { st with the_inductive_definitions := t :: st.the_inductive_definitions })
    "inductive"

open InductiveRelations in
def prove_coinductive_relations_exist [BasicConvs] : HolM Term → HolM Thm :=
  prove_relations_exist derive_nonschematic_coinductive_relations

open InductiveRelations in
def new_coinductive_definition [BasicConvs] : HolM Term → HolM (Thm × Thm × Thm) :=
  new_definition_of derive_nonschematic_coinductive_relations (·.the_coinductive_definitions)
    (fun t st => { st with the_coinductive_definitions := t :: st.the_coinductive_definitions })
    "coinductive"

/-! ### Derivation of "strong induction" -/

namespace derive_strong_induction

def dest_ibod (tm : Term) : HolM (Nat × Term × Term) := do
  let (avs, ibod) := strip_forall tm
  let n := avs.length
  let (ant, con) ← dest_imp ibod
  return (n, ← funpowM n rator ant, ← funpowM n rator con)

partial def prove_triv (tm : Term) : HolM Thm := do
  if is_conj tm then CONJ (prove_triv (← lhand tm)) (prove_triv (← rand tm)) else
  let (avs, bod) := strip_forall tm
  let (a, c) ← dest_imp bod
  let ths ← CONJUNCTS (ASSUME a)
  let th ← find (fun th => aconv c (concl th)) ths
  GENL avs (DISCH a th)

partial def weaken_triv (th : Thm) : HolM Thm := do
  if is_conj (concl th) then
    CONJ (do weaken_triv (← CONJUNCT1 th)) (do weaken_triv (← CONJUNCT2 th))
  else
    let (avs, _) := strip_forall (concl th)
    let th1 ← SPECL avs th
    let (a, _) ← dest_imp (concl th1)
    GENL avs (DISCH a (CONJUNCT2 (UNDISCH th1)))

end derive_strong_induction

open derive_strong_induction in
/-- From the rules and the induction theorem, derive the induction theorem in which the
relations themselves may be assumed too. -/
def derive_strong_induction [BasicConvs] : HolM Thm × HolM Thm → HolM Thm
  | (rth, ith) => do
    let rth ← rth
    let ith ← ith
    let (ovs, ibod) := strip_forall (concl ith)
    let (iant, icon) ← dest_imp ibod
    let (ns, prrs) := (← (conjuncts icon).mapM dest_ibod).unzip
    let (rs, ps) := prrs.unzip
    let gs := variants (variables ibod) ps
    let (svs, _) ← chop_list (ovs.length - ns.length) ovs
    let sth ← SPECL svs rth
    let jth ← SPECL svs ith
    let gimps ← subst (← zip gs rs) icon
    let prs ← map2M (fun n (r, p) => do
      let (tys, _) ← nsplit dest_fun_ty (List.range n) (type_of r)
      let gvs := genvars [r, p] tys
      list_mk_abs (gvs, ← mk_conj (← list_mk_comb (r, gvs), ← list_mk_comb (p, gvs)))) ns prrs
    let gps ← zip gs ps
    let modify_rule (rcl : Thm) (itm : Term) : HolM Thm := do
      let (avs, bod) := strip_forall itm
      if is_imp bod then
        let (a, c) ← dest_imp bod
        let mgoal ← mk_imp (gimps, ← mk_imp (← vsubst gps a, a))
        let mth ← ASSUME (list_mk_forall (gs ++ ps ++ avs, mgoal))
        let ith_r ← BETA_RULE (SPECL (prs ++ rs ++ avs) mth)
        let jth_r ← MP ith_r (prove_triv (← lhand (concl ith_r)))
        let t ← lhand (concl jth_r)
        let kth_r ← UNDISCH jth_r
        let ntm ← list_mk_forall (avs, ← mk_imp (t, c))
        let lth_r ← MP (SPECL avs rcl) kth_r
        let lth_p ← UNDISCH (SPECL avs (ASSUME ntm))
        DISCH ntm (GENL avs (DISCH t (CONJ lth_r lth_p)))
      else DISCH itm (GENL avs (CONJ (SPECL avs rcl) (SPECL avs (ASSUME itm))))
    let mimps ← map2M modify_rule (← CONJUNCTS sth) (conjuncts iant)
    let MATCH_IMPS ← MATCH_MP' MONO_AND
    let th1 ← end_itlistM (fun th th' => MATCH_IMPS (CONJ th th')) mimps
    let th2 ← BETA_RULE (SPECL prs jth)
    let th3 ← IMP_TRANS th1 th2
    let nasm ← lhand (concl th3)
    let th4 ← GENL ps (DISCH nasm (do weaken_triv (← UNDISCH th3)))
    GENL svs (prove_monotonicity_hyps th4)

/-! ### Derivation of "strong coinduction"

From the cases and coinduction theorems, where the relations themselves may be used in
proving that the hypothesis is a post-fixpoint, i.e. `ant[\a. R' a \/ R a]` in place of
`ant[R']`. -/

def derive_strong_coinduction [BasicConvs] : HolM Thm × HolM Thm → HolM Thm
  | (cth, coth) => do
    let cth ← cth
    let coth ← coth
    let (ovs, cbod) := strip_forall (concl coth)
    let (chyp, ccon) ← dest_imp cbod
    let cconcs := conjuncts ccon
    let (svs, rvs) ← chop_list (ovs.length - cconcs.length) ovs
    let trips ← cconcs.mapM fun c => do
      let (avs, bod) := strip_forall c
      let (l, r) ← dest_imp bod
      let n := avs.length
      return (avs, ← funpowM n rator l, ← funpowM n rator r)
    let lams ← trips.mapM fun (avs, p, r) => do
      list_mk_abs (avs, ← mk_disj (← list_mk_comb (p, avs), ← list_mk_comb (r, avs)))
    let LAMS_CONV : TermConv := fun tm =>
      if mem (head tm) lams then BETAS_CONV tm else failwith "LAMS_CONV"
    let BCONV ← TOP_DEPTH_CONV LAMS_CONV
    let strengthen (cl : Term) : HolM Term := do
      let (avs, bod) := strip_forall cl
      let (l, r) ← dest_imp bod
      let r' ← rand (concl (← BCONV (← subst (← zip lams rvs) r)))
      list_mk_forall (avs, ← mk_imp (l, r'))
    let shyp ← list_mk_conj (← (conjuncts chyp).mapM strengthen)
    let sths ← CONJUNCTS (ASSUME shyp)
    let leafths ← trips.mapM fun (avs, p, r) => do
      let ptm ← list_mk_comb (p, avs)
      let rtm ← list_mk_comb (r, avs)
      GENL avs (DISCH rtm (DISJ2 ptm (ASSUME rtm)))
    let cths ← CONJUNCTS (SPECL svs cth)
    let mk_step (trip : List Term × Term × Term) (scth : Thm × Thm) : HolM Thm := do
      let (avs, p, r) := trip
      let (sth, cth) := scth
      let sth' ← SPECL avs sth
      let ant' ← rand (concl sth')
      let cth' ← EQ_IMP_RULE_fst (SPECL avs cth)
      let ant ← rand (concl cth')
      let mth ← withFailure "derive_strong_coinduction: can't prove monotonicity" do
        prove (mk_imp (ant, ant'), MAP_EVERY (fun th => ASSUME_TAC th) leafths THEN MONO_TAC)
      let rth ← IMP_TRANS cth' mth
      let ptm ← list_mk_comb (p, avs)
      let rtm ← list_mk_comb (r, avs)
      let dtm ← mk_disj (ptm, rtm)
      GENL avs (DISCH dtm (DISJ_CASES (ASSUME dtm) (MP sth' (ASSUME ptm)) (MP rth (ASSUME rtm))))
    let steps ← map2M mk_step trips (← zip sths cths)
    let th1 ← CONV_RULE BCONV (SPECL (svs ++ lams) coth)
    let th2 ← MP th1 (conjs steps)
    let mk_fin (trip : List Term × Term × Term) (th : Thm) : HolM Thm := do
      let (avs, p, r) := trip
      let ptm ← list_mk_comb (p, avs)
      let rtm ← list_mk_comb (r, avs)
      GENL avs (DISCH ptm (MP (SPECL avs th) (DISJ1 (ASSUME ptm) rtm)))
    let th3 ← conjs (← map2M mk_fin trips (← CONJUNCTS th2))
    GENL ovs (DISCH shyp th3)

hol_load loadIndDefsMl

end HOL
