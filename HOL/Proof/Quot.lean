import HOL.Proof.Thecops
/-
Tools for defining quotient types and lifting first order theorems: `quot.ml` of HOL Light
(John Harrison, University of Cambridge Computer Laboratory; copyright University of
Cambridge 1998, John Harrison 1998-2007; see its LICENSE).
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq

/-- Given a type name `ty` and a curried binary relation `R`, this defines a new type `ty` of
`R`-equivalence classes.  The abstraction and representation functions for the new type
are called `mk_ty` and `dest_ty`.  The type bijections (after beta-conversion) are returned:

    |- mk_ty (dest_ty a) = a
    |- (?x. r = R x) <=> (dest_ty (mk_ty r) = r) -/
def define_quotient_type (tyname : String) (absrep : String × String) (eqv : HolM Term) :
    HolM (Thm × Thm) := do
  let eqv ← eqv
  let ty ← hd (← dest_type (type_of eqv)).2
  let pty := mk_fun_ty ty bool_ty
  let s := mk_var ("s", pty)
  let x := mk_var ("x", ty)
  let eqvx ← mk_comb (eqv, x)
  let pred ← mk_abs (s, ← mk_exists (x, ← mk_eq (s, eqvx)))
  let th0 ← BETA_CONV (← mk_comb (pred, eqvx))
  let th1 ← EXISTS (rand (concl th0), x) (REFL eqvx)
  let th2 ← EQ_MP (SYM th0) th1
  let (abs, rep) ← new_basic_type_definition tyname absrep th2
  return (abs, ← CONV_RULE (LAND_CONV BETA_CONV) rep)

/-! ### Lifting functions -/

hol_thm lift_function.SELECT_LEMMA := prove
 (hol!`!x:A. (@y. x = y) = x`,
  GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV ∘ BINDER_CONV) [EQ_SYM_EQ] THEN
  MATCH_ACCEPT_TAC SELECT_REFL)

/-- Given a welldefinedness theorem for a curried function `f`, of the form

    |- !x1 x1' .. xn xn'. (x1 == x1') /\ ... /\ (xn == xn')
                          ==> (f x1 .. xn == f x1' .. f nx')

where each `==` is either equality or some fixed binary relation `R`, a new operator called
`fname` is introduced which lifts `f` up to the `R`-equivalence classes.  Two theorems are
returned: the actual definition and a useful consequence for lifting theorems.

The function also needs the second (more complicated) type bijection, and the reflexivity
and transitivity (not symmetry!) of the equivalence relation.  The use also gives a name
for the new function. -/
def lift_function (tybij2 : HolM Thm) : HolM Thm × HolM Thm → String → HolM Thm →
    HolM (Thm × Thm)
  | (refl_th, trans_th), fname, wth => do
    let tybij2 ← tybij2
    let (tybl, tybr) ← dest_comb (concl tybij2)
    let eqvx ← rand (← body (← rand (← rand tybl)))
    let (eqv, xtm) ← dest_comb eqvx
    let (dmr, rtm) ← dest_eq tybr
    let (dest, mrt) ← dest_comb dmr
    let mk ← rator mrt
    let ety := type_of mrt
    let refl_th ← refl_th
    let trans_th ← trans_th
    let wth ← wth
    let wtm := (strip_forall (concl wth)).2
    let wfvs := frees wtm
    let (hyps, con) ← tryCatch (do let (h, c) ← dest_imp wtm; return (conjuncts h, c))
      fun _ => return ([], wtm)
    let (eqs, rels) := hyps.partition is_eq
    let rvs ← rels.mapM fun t => lhand t
    let qvs ← eqs.mapM fun t => lhs t
    let evs := variants wfvs
      (← rvs.mapM fun v => return mk_var ((← dest_var v).1, ety))
    let mems ← map2M (fun rv ev => do mk_comb (← mk_comb (dest, ev), rv)) rvs evs
    let (lcon, rcon) ← dest_comb con
    let u := variant (evs ++ wfvs) (mk_var ("u", type_of rcon))
    let ucon ← mk_comb (lcon, u)
    let dbod ← list_mk_conj (ucon :: mems)
    let detm ← list_mk_exists (rvs, dbod)
    let datm ← mk_abs (u, detm)
    let df ← if is_eq con then list_mk_icomb "@" [datm] else mk_comb (mk, datm)
    let newargs ← hyps.mapM fun e =>
      tryCatch (lhs e) fun _ => do assoc (← lhand e) (← zip rvs evs)
    let rdef ← list_mk_abs (newargs, df)
    let ldef := mk_var (fname, type_of rdef)
    let dth ← Drule.new_definition (mk_eq (ldef, rdef))
    let eth ← rev_itlistM
      (fun v th => CONV_RULE (RAND_CONV BETA_CONV) (AP_THM th v)) newargs dth
    let targs ← rvs.mapM fun v => do mk_comb (mk, ← mk_comb (eqv, v))
    let dme_th ← do
      let th ← INST [(eqvx, rtm)] tybij2
      EQ_MP th (EXISTS (lhs (concl th), xtm) (REFL eqvx))
    let ith ← INST (← zip targs evs) eth
    let jth ← SUBS (rvs.map fun v => INST [(v, xtm)] dme_th) ith
    let (apop, uxtm) ← dest_comb (← rand (concl jth))
    let extm ← body uxtm
    let (evs, bod) := strip_exists extm
    let th1 ← ASSUME bod
    let th2 : Thm ← if evs.isEmpty then pure th1 else do
      let (th2a, th2b) ← CONJ_PAIR th1
      let ethlist := (← CONJUNCTS th2b) ++ (← qvs.mapM fun v => REFL v)
      let th2c ← end_itlistM (fun a b => CONJ a b) (← hyps.mapM fun v => do
        let l ← lhand v
        findM (fun th => return l == (← lhand (concl th))) ethlist)
      let th2d ← MATCH_MP wth th2c
      let th2e ← tryCatch (TRANS th2d th2a) fun _ => MATCH_MP trans_th (CONJ th2d th2a)
      itlistM (fun v th => SIMPLE_CHOOSE v th) evs th2e
    let th3 ← ASSUME (concl th2)
    let th4 ← end_itlistM (fun a b => CONJ a b) (th3 :: (← rvs.mapM fun v => SPEC v refl_th))
    let th5 ← itlistM (fun v th => SIMPLE_EXISTS v th) evs (← ASSUME bod)
    let th6 ← MATCH_MP (DISCH_ALL th5) th4
    let th7 ← IMP_ANTISYM_RULE (DISCH_ALL th2) (DISCH_ALL th6)
    let th8 ← TRANS jth (AP_TERM apop (ABS u th7))
    let fconv : Conv := if is_eq con then REWR_CONV lift_function.SELECT_LEMMA
      else RAND_CONV ETA_CONV
    let th9 ← CONV_RULE (RAND_CONV fconv) th8
    return (eth, ← GSYM th9)

/-! ### Lifting theorems

This can be done by higher order rewriting alone.

NB! All and only the first order variables must be bound by quantifiers. -/

hol_thm lift_theorem.pth := prove
   (hol!`(!x:Repty. R x x) /\
     (!x y. R x y <=> R y x) /\
     (!x y z. R x y /\ R y z ==> R x z) /\
     (!a. mk(dest a) = a) /\
     (!r. (?x. r = R x) <=> (dest(mk r) = r))
     ==> (!x y. R x y <=> (mk(R x) = mk(R y))) /\
         (!P. (!x. P(mk(R x))) <=> (!x. P x)) /\
         (!P. (?x. P(mk(R x))) <=> (?x. P x)) /\
         (!x:Absty. mk(R((@)(dest x))) = x)`,
    STRIP_TAC THEN
    SUBGOAL_THEN
     hol!`!x y. (mk((R:Repty->Repty->bool) x):Absty = mk(R y)) <=> (R x = R y)`
    ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN
    MATCH_MP_TAC (TAUT hol!`(a /\ b /\ c) /\ (b ==> a ==> d)
                       ==> a /\ b /\ c /\ d`) THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC [] THEN REWRITE_TAC [FUN_EQ_THM] THEN ASM_MESON_TAC [],
      ALL_TAC] THEN
    REPEAT (DISCH_THEN (fun th => REWRITE_TAC [GSYM th])) THEN
    X_GEN_TAC hol!`x:Repty` THEN
    SUBGOAL_THEN hol!`dest(mk((R:Repty->Repty->bool) x):Absty) = R x`
    SUBST1_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV ∘ RAND_CONV) [GSYM ETA_AX] THEN
    FIRST_ASSUM (fun th => GEN_REWRITE_TAC I [th]) THEN
    CONV_TAC SELECT_CONV THEN ASM_MESON_TAC [])

/-- Lift a theorem, given the type bijections, the theorems that the relation is an
equivalence, and the second results of `lift_function`. -/
def lift_theorem [BasicConvs] : HolM Thm × HolM Thm → HolM Thm × HolM Thm × HolM Thm →
    List (HolM Thm) → HolM Thm → HolM Thm
  | (tybij1, tybij2), (refl_th, sym_th, trans_th), trths, th => do
    let cth ← CONJ refl_th (CONJ sym_th (CONJ trans_th (CONJ (GEN_ALL tybij1) (GEN_ALL tybij2))))
    let ith ← MATCH_MP lift_theorem.pth cth
    REWRITE_RULE (pure ith :: trths) th

hol_load loadQuot

end HOL
