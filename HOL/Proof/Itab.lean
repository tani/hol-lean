import HOL.Proof.Tactics
/-
Intuitionistic theorem prover (complete for propositional fragment): `itab.ml` of HOL
Light (John Harrison, University of Cambridge Computer Laboratory; copyright University
of Cambridge 1998, John Harrison 1998-2007; see its LICENSE).
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq

/-- Accept a theorem modulo unification. -/
def UNIFY_ACCEPT_TAC (mvs : List (HolM Term)) : Thm_tactic := fun th => do
  let mvs ← runAll mvs
  let th ← th
  return fun (_, w) => do
    let insts ← term_unify mvs (concl th) w
    let th' ← INSTANTIATE insts th
    return (([], insts), [], just0 fun i => INSTANTIATE i th')

/-- `REFL` version of `UNIFY_ACCEPT_TAC`.  The conclusion must be `expr = x` where `x` is a
metavariable.  It can be `expr = f x y z` where `f` is a metavariable as well. -/
def UNIFY_REFL_TAC : Tactic := return fun (asl, w) => do
  let (w_lhs, w_rhs) ← dest_eq w
  let failed {α : Type} : HolM α := do
    failwith ("UNIFY_REFL_TAC: failed: `" ++ (← string_of_term w) ++ "`")
  if is_var w_rhs then
    if vfree_in w_rhs w_lhs then failed
    else (← UNIFY_ACCEPT_TAC [w_rhs] (REFL w_lhs)) (asl, w)
  else
    let (constr, rargs) := strip_comb w_rhs
    if !is_var constr then failwith "UNIFY_REFL_TAC: not variable" else
    if vfree_in constr w_lhs then failed else
    -- replace non-variable arguments of the RHS function with temporary variables,
    -- distinct from each other and from those of the goal
    let rargs_vars ← map2M (fun v gv => do
      if is_var v then return v else
      report ("UNIFY_REFL_TAC: warning: this isn't var: " ++ (← string_of_term v))
      return gv) rargs (genvars [w] (rargs.map type_of))
    let f ← list_mk_abs (rargs_vars, w_lhs)
    let the_goal ← mk_eq (w_lhs, ← list_mk_comb (f, rargs))
    let th ← prove (the_goal, CONV_TAC (RAND_CONV (DEPTH_CONV BETA_CONV)) THEN REFL_TAC)
    (← UNIFY_ACCEPT_TAC [constr] th) (asl, w)

/-! ### The actual prover, as a tactic

The metavariables are numbered upwards from the `genvar_index` of the initial goal (with
the hypotheses of its assumptions).  Every goal of the search is made from that goal and
these metavariables, so they are distinct from everything they meet.  Since the tactic
solves the goal completely, it need not return them or their instantiation, which could
otherwise reach other goals of an enclosing proof. -/

/-- A new metavariable of the current proof search. -/
def new_metavar (ty : Ty) : HolM Term := modifyGet fun st =>
  (mk_genvar (st.next_metavar, ty), { st with next_metavar := st.next_metavar + 1 })

namespace ITAUT_TAC

def CONJUNCTS_THEN' : Thm_tactical := fun ttac cth => do
  let cth ← cth
  ttac (CONJUNCT1 cth) THEN ttac (CONJUNCT2 cth)

def IMPLICATE (t : Term) : HolM Thm := do
  let th1 ← AP_THM NOT_DEF (dest_neg t)
  CONV_RULE (RAND_CONV BETA_CONV) th1

def RIGHT_REVERSIBLE_TAC : Tactic := FIRST
  [CONJ_TAC,  -- and
   GEN_TAC,   -- forall
   DISCH_TAC, -- implies, not
   EQ_TAC]    -- iff

def LEFT_REVERSIBLE_TAC : Thm_tactic := fun th => do
  let th ← th
  return fun gl => tryfind (fun ttac => do (← ttac th) gl)
    ([CONJUNCTS_THEN' ASSUME_TAC,                             -- and
      DISJ_CASES_TAC,                                         -- or
      CHOOSE_TAC,                                             -- exists
      fun th => ASSUME_TAC do
        let th ← th
        EQ_MP (IMPLICATE (concl th)) th,                      -- not
      fun th => do
        let (th1, th2) ← EQ_IMP_RULE th
        CONJUNCTS_THEN' MP_TAC (CONJ th1 th2)] : List Thm_tactic)  -- iff

partial def tac (mvs : List Term) (n : Nat) : Tactic := return fun gl => do
  if n == 0 then failwith "ITAUT_TAC: Too deep" else
  (← FIRST_ASSUM (UNIFY_ACCEPT_TAC mvs) ORELSE
     ACCEPT_TAC TRUTH ORELSE
     FIRST_ASSUM CONTR_TAC ORELSE
     (RIGHT_REVERSIBLE_TAC THEN TRY (tac mvs n)) ORELSE
     (FIRST_X_ASSUM LEFT_REVERSIBLE_TAC THEN TRY (tac mvs n)) ORELSE
     (FIRST_X_ASSUM fun th => do
        let th ← th
        ASSUME_TAC th THEN (do
          let v ← new_metavar (type_of (← dest_forall (concl th)).1)
          META_SPEC_TAC v th THEN tac (v :: mvs) (n - 2) THEN NO_TAC)) ORELSE
     (DISJ1_TAC THEN tac mvs n THEN NO_TAC) ORELSE
     (DISJ2_TAC THEN tac mvs n THEN NO_TAC) ORELSE
     (return fun gl => do
        let v ← new_metavar (type_of (← dest_exists gl.2).1)
        (← X_META_EXISTS_TAC v THEN tac (v :: mvs) (n - 2) THEN NO_TAC) gl) ORELSE
     (FIRST_ASSUM fun th => do
        let th ← th
        SUBGOAL_THEN (return (← dest_imp (concl th)).1) (fun ath => ASSUME_TAC (MP th ath)) THEN
          tac mvs (n - 1) THEN NO_TAC)) gl

partial def iterdeep (n : Nat) : Tactic := return fun gl => do
  remark s!"Searching with limit {n}"
  (← (tac [] n THEN NO_TAC) ORELSE iterdeep (n + 1)) gl

end ITAUT_TAC

def ITAUT_TAC : Tactic := return fun gl => do
  modify fun st => { st with next_metavar := genvar_index_goal gl }
  let (_, gls, just) ← (← ITAUT_TAC.iterdeep 0) gl
  return (null_meta, gls, just)

/-- Alternative interface. -/
def ITAUT (tm : HolM Term) : HolM Thm := prove (tm, ITAUT_TAC)

end HOL
