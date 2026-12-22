import HOL.Proof.Drule
/-
System of tactics: `tactics.ml` of HOL Light (John Harrison, University of Cambridge
Computer Laboratory; copyright University of Cambridge 1998, John Harrison 1998-2007,
Marco Maggesi 2012; see its LICENSE).

A tactic is a computation, `HolM (Goal → HolM Goalstate)`.  Its two stages are those of
an ML expression like `MATCH_MP_TAC (SPEC t th)`: first the expression is evaluated,
which may fail, and then the resulting function is applied to goals.  Hence, as
upstream, `ORELSE` and `TRY` catch only failures of the second stage, `ORELSE_TCL` only
those of the first, and `tac1 THEN tac2` evaluates `tac2` once for all subgoals.

Since a tactic is a computation, it can be written as a `do` block:
  FIRST_ASSUM fun th => do
    let th ← th
    if is_eq (concl th) then SUBST1_TAC th else NO_TAC
-/
namespace HOL
open Drule (new_definition)
attribute [local instance 10000] Ty.fastEq Term.fastEq

/-! ### Goals and goalstates -/

/-- The common case of trivial instantiations. -/
def null_inst : Instantiation := ([], [], [])
def null_meta : List Term × Instantiation := ([], null_inst)
/-- `meta = null_meta` -/
def is_null_meta : List Term × Instantiation → Bool
  | ([], [], [], []) => true
  | _ => false

/-- A goal has labelled assumptions, which are theorems. -/
abbrev Goal := List (String × Thm) × Term

def equals_goal : Goal → Goal → Bool
  | (a, w), (a', w') =>
    a.length == a'.length &&
    (a.zip a').all (fun ((s, th), (s', th')) => s == s' && equals_thm th th') && w == w'

/-- A justification function for a goalstate `[A1 ?- g1; ...; An ?- gn]`, starting from an
initial goal `A ?- g`, is a function `f` such that for any instantiation `@`:
`f(@) [A1@ |- g1@; ...; An@ |- gn@] = A@ |- g@`. -/
abbrev Justification := Instantiation → List Thm → HolM Thm

/-- The goalstate stores the subgoals, justification, current instantiation, and a list of
metavariables. -/
abbrev Goalstate := (List Term × Instantiation) × List Goal × Justification

/-- A goalstack is just a list of goalstates. -/
abbrev Goalstack := List Goalstate

/-- A refinement, applied to a goalstate `[A1 ?- g1; ...; An ?- gn]`, yields a new goalstate
with updated justification function, to give a possibly-more-instantiated version of the
initial goal. -/
abbrev Refinement := Goalstate → HolM Goalstate

/-- An evaluated tactic.  Applied to a goal `A ?- g`, it returns:
* a list of new metavariables introduced
* an instantiation (%)
* a list of subgoals
* a justification `f` such that for any instantiation `@` we have
  `f(@) [A1@  |- g1@; ...; An@ |- gn@] = A(%;@) |- g(%;@)` -/
abbrev GoalTactic := Goal → HolM Goalstate
abbrev Tactic := HolM GoalTactic
abbrev Thm_tactic := HolM Thm → Tactic
abbrev Thm_tactical := Thm_tactic → Thm_tactic

/-- A justification for no subgoals. -/
def just0 (f : Instantiation → HolM Thm) : Justification := fun i ths =>
  match ths with
  | [] => f i
  | _ => failwith "justification: wrong number of theorems"
/-- A justification for one subgoal. -/
def just1 (f : Instantiation → Thm → HolM Thm) : Justification := fun i ths =>
  match ths with
  | [th] => f i th
  | _ => failwith "justification: wrong number of theorems"
/-- A justification for two subgoals. -/
def just2 (f : Instantiation → Thm → Thm → HolM Thm) : Justification := fun i ths =>
  match ths with
  | [th1, th2] => f i th1 th2
  | _ => failwith "justification: wrong number of theorems"

/-- Apply instantiation to a goal. -/
def inst_goal (p : Instantiation) : Goal → HolM Goal
  | (thms, w) => return (← thms.mapM fun (s, th) => return (s, ← INSTANTIATE_ALL p th),
      ← instantiate p w)

/-- Perform a sequential composition (left first) of instantiations. -/
def compose_insts : Instantiation → Instantiation → HolM Instantiation
  | (pats1, tmin1, tyin1), i2@(pats2, tmin2, tyin2) => do
    let tmin ← tmin1.mapM fun (t, x) => return (← instantiate i2 t, inst tyin2 x)
    let tyin := tyin1.map fun (ty, a) => (type_subst tyin2 ty, a)
    let tmin' := tmin2.filter fun (_, x) => (rev_assoc? x tmin).isNone
    let tyin' := tyin2.filter fun (_, a) => (rev_assoc? a tyin).isNone
    return (pats1 ++ pats2, tmin ++ tmin', tyin ++ tyin')

/-! ### Validity checking of tactics -/

hol_thm _FALSITY_ := new_definition hol!`_FALSITY_ = F`

hol_thm mk_fthm.pth := UNDISCH (EQ_IMP_RULE_fst _FALSITY_)

/-- Construct `A,_FALSITY_ |- p`; contortion so falsity is the last element. -/
def mk_fthm : List Term × Term → HolM Thm
  | (asl, c) => do
    let th ← CONTR c mk_fthm.pth
    PROVE_HYP (ASSUME hol!`_FALSITY_`)
      (itlistM (fun tm th => ADD_ASSUM tm th) asl.reverse th)

/-- Check a tactic whenever it is applied.  This cannot be 100% accurate without making
arbitrary theorems, but `mk_fthm` brings us quite close. -/
def VALID (tac : Tactic) : Tactic := do
  let tac ← tac
  return fun (asl, w) => do
    let res@((_, i), gls, just) ← tac (asl, w)
    let ths ← gls.mapM fun (asl, w) =>
      mk_fthm (itlist (fun (_, th) => union (hyp th)) asl [], w)
    let (asl', w') := dest_thm (← just null_inst ths)
    let (asl'', w'') ← inst_goal i (asl, w)
    let maxasms := itlist (fun (_, th) => union (insert (concl th) (hyp th))) asl'' []
    let false_tm ← hol!`_FALSITY_`
    if aconv w' w'' && (subtract asl' [false_tm]).all fun t => maxasms.any (aconv t)
    then return res else failwith "VALID: Invalid tactic"

/-! ### Various simple combinators for tactics, identity tactic etc. -/

/-- Apply tactics to the goals at the same positions.  Here the justification returns a list
of theorems, one for each goal. -/
def seqapply : List GoalTactic → List Goal → HolM ((List Term × Instantiation) × List Goal ×
    (Instantiation → List Thm → HolM (List Thm)))
  | [], [] => return (null_meta, [], fun _ _ => return [])
  | tac :: tacs, goal :: goals => do
    let ((mvs1, insts1), gls1, just1) ← tac goal
    let goals' ← goals.mapM (inst_goal insts1)
    let ((mvs2, insts2), gls2, just2) ← seqapply tacs goals'
    let n := gls1.length
    let just (i : Instantiation) (ths : List Thm) : HolM (List Thm) := do
      let (ths1, ths2) ← chop_list n ths
      let th ← just1 (← compose_insts insts2 i) ths1
      return th :: (← just2 i ths2)
    return ((union mvs1 mvs2, ← compose_insts insts1 insts2),
      (← gls1.mapM (inst_goal insts2)) ++ gls2, just)
  | _, _ => failwith "seqapply: Length mismatch"

/-- Apply tactics to the subgoals of a goalstate. -/
def tacsequence : Goalstate → List GoalTactic → HolM Goalstate
  | ((mvs1, insts1), gls1, just1), tacl => do
    let ((mvs2, insts2), gls2, just2) ← seqapply tacl gls1
    let jst : Justification := fun i ths => do
      just1 (← compose_insts insts2 i) (← just2 i ths)
    let just ← if gls2.isEmpty then do
        let th ← jst null_inst []
        pure (just0 fun i => INSTANTIATE_ALL i th)
      else pure jst
    return ((union mvs1 mvs2, ← compose_insts insts1 insts2), gls2, just)

/-- `tac1 THEN tac2` -/
def then_ (tac1 tac2 : Tactic) : Tactic := do
  let tac1 ← tac1
  let tac2 ← tac2
  return fun g => do
    let gstate ← tac1 g
    tacsequence gstate (gstate.2.1.map fun _ => tac2)

/-- `tac1 THENL [tac2, ...]` -/
def thenl_ (tac1 : Tactic) (tac2l : List Tactic) : Tactic := do
  let tac1 ← tac1
  let tac2l ← runAll tac2l
  return fun g => do
    let gstate ← tac1 g
    if gstate.2.1.isEmpty then tacsequence gstate [] else tacsequence gstate tac2l

/-- `THEN` for a tactic that must give at most one subgoal. -/
def then1_ (tac1 tac2 : Tactic) : Tactic := thenl_ tac1 [tac2]

/-- `tac1 ORELSE tac2` -/
def orelse_ (tac1 tac2 : Tactic) : Tactic := do
  let tac1 ← tac1
  let tac2 ← tac2
  return fun g => tryCatch (tac1 g) fun _ => tac2 g

@[inherit_doc] scoped infixl:26 " THEN " => then_
@[inherit_doc] scoped infixl:26 " THENL " => thenl_
@[inherit_doc] scoped infixl:26 " ORELSE " => orelse_

def FAIL_TAC (tok : String) : Tactic := return fun _ => failwith tok
def NO_TAC : Tactic := FAIL_TAC "NO_TAC"
def ALL_TAC : Tactic := return fun g => return (null_meta, [g], just1 fun _ th => return th)

def TRY (tac : Tactic) : Tactic := tac ORELSE ALL_TAC

partial def REPEAT (tac : Tactic) : Tactic := do
  let tac ← tac
  return fun g => do (← (pure tac THEN REPEAT (pure tac)) ORELSE ALL_TAC) g

def EVERY (tacl : List Tactic) : Tactic := itlist (fun t1 t2 => t1 THEN t2) tacl ALL_TAC

def FIRST (tacl : List Tactic) : Tactic := do
  let tacl ← runAll tacl
  return fun g => do
    (← (← end_itlist (fun t1 t2 => t1 ORELSE t2) (tacl.map fun t => (pure t : Tactic)))) g

def MAP_EVERY {α : Type} (tacf : α → Tactic) (lst : List α) : Tactic := EVERY (lst.map tacf)
def MAP_FIRST {α : Type} (tacf : α → Tactic) (lst : List α) : Tactic := FIRST (lst.map tacf)

def CHANGED_TAC (tac : Tactic) : Tactic := do
  let tac ← tac
  return fun g => do
    let gstate@(mta, gl, _) ← tac g
    match gl with
    | [g'] => if is_null_meta mta && equals_goal g' g then failwith "CHANGED_TAC" else return gstate
    | _ => return gstate

def REPLICATE_TAC : Nat → Tactic → Tactic
  | 0, _ => ALL_TAC
  | n+1, tac => tac THEN REPLICATE_TAC n tac

/-! ### Combinators for theorem continuations / "theorem tacticals" -/

/-- `ttcl1 THEN_TCL ttcl2` -/
def then_tcl_ (ttcl1 ttcl2 : Thm_tactical) : Thm_tactical := fun ttac => ttcl1 (ttcl2 ttac)
/-- `ttcl1 ORELSE_TCL ttcl2` -/
def orelse_tcl_ (ttcl1 ttcl2 : Thm_tactical) : Thm_tactical := fun ttac th => do
  let th ← th
  tryCatch (ttcl1 ttac th) fun _ => ttcl2 ttac th

@[inherit_doc] scoped infixl:26 " THEN_TCL " => then_tcl_
@[inherit_doc] scoped infixl:26 " ORELSE_TCL " => orelse_tcl_

partial def REPEAT_TCL (ttcl : Thm_tactical) : Thm_tactical := fun ttac th =>
  ((ttcl THEN_TCL REPEAT_TCL ttcl) ORELSE_TCL id) ttac th

partial def REPEAT_GTCL (ttcl : Thm_tactical) : Thm_tactical := fun ttac th => do
  let th ← th
  return fun g => tryCatch (do (← ttcl (REPEAT_GTCL ttcl ttac) th) g) fun _ => do (← ttac th) g

def ALL_THEN : Thm_tactical := id
def NO_THEN : Thm_tactical := fun _ _ => failwith "NO_THEN"
def EVERY_TCL (ttcll : List Thm_tactical) : Thm_tactical :=
  itlist (fun t1 t2 => t1 THEN_TCL t2) ttcll ALL_THEN
def FIRST_TCL (ttcll : List Thm_tactical) : Thm_tactical := fun ttac th => do
  (← end_itlist (fun t1 t2 => t1 ORELSE_TCL t2) ttcll) ttac th

/-! ### Tactics to augment assumption list

To allow `ASSUME p` for any assumption `p`, these add a `PROVE_HYP` in the justification
function, just in case. -/

def LABEL_TAC (s : String) : Thm_tactic := fun thm => do
  let thm ← thm
  return fun (asl, w) => return (null_meta, [((s, thm) :: asl, w)],
    just1 fun i th => PROVE_HYP (INSTANTIATE_ALL i thm) th)

def ASSUME_TAC : Thm_tactic := LABEL_TAC ""

/-! ### Manipulation of assumption list -/

def FIND_ASSUM (ttac : Thm_tactic) (t : HolM Term) : Tactic := do
  let t ← t
  return fun g => do
    let (_, th) ← find (fun p => concl p.2 == t) g.1
    (← ttac th) g

def POP_ASSUM (ttac : Thm_tactic) : Tactic := return fun
  | ((_, th) :: asl, w) => do (← ttac th) (asl, w)
  | _ => failwith "POP_ASSUM: No assumption to pop"

/-- The assumptions of a goal, as computations. -/
def asms (g : Goal) : List (HolM Thm) := g.1.map fun p => pure p.2

def ASSUM_LIST (aslfun : List (HolM Thm) → Tactic) : Tactic := return fun g => do
  (← aslfun (asms g)) g

def POP_ASSUM_LIST (asltac : List (HolM Thm) → Tactic) : Tactic := return fun g => do
  (← asltac (asms g)) ([], g.2)

def EVERY_ASSUM (ttac : Thm_tactic) : Tactic := ASSUM_LIST (MAP_EVERY ttac)

def FIRST_ASSUM (ttac : Thm_tactic) : Tactic := return fun g => do
  tryfind (fun (_, th) => do (← ttac th) g) g.1

def RULE_ASSUM_TAC (rule : HolM Thm → HolM Thm) : Tactic := return fun (asl, w) => do
  (← POP_ASSUM_LIST (fun _ => ALL_TAC) THEN
     MAP_EVERY (fun (s, th) => LABEL_TAC s (rule (pure th))) asl.reverse) (asl, w)

/-! ### Operate on assumption identified by a label -/

def USE_THEN (s : String) (ttac : Thm_tactic) : Tactic := return fun gl => do
  let th ← getOrFail ("USE_TAC: didn't find assumption " ++ s) (assoc? s gl.1)
  (← ttac th) gl

def REMOVE_THEN (s : String) (ttac : Thm_tactic) : Tactic := return fun (asl, w) => do
  let th ← getOrFail ("USE_TAC: didn't find assumption " ++ s) (assoc? s asl)
  (← ttac th) (asl.eraseP (·.1 == s), w)

/-- Give names `H0`, `H1`, ... to the assumptions without a name. -/
def NAME_ASSUMS_TAC : Tactic := return fun (asl, g) => do
  let mut idx := 0
  let mut out : List (String × Thm) := []
  for (name, a) in asl do
    if name != "" then out := (name, a) :: out else
    while asl.any (·.1 == s!"H{idx}") do idx := idx + 1
    out := (s!"H{idx}", a) :: out
    idx := idx + 1
  (← ALL_TAC) (out.reverse, g)

/-! ### General tools to augment a required set of theorems with assumptions

`ASM` uses all current hypotheses of the goal, while `HYP` uses only those whose labels
are given in the string argument. -/

def ASM (tltac : List (HolM Thm) → Tactic) (ths : List (HolM Thm)) : Tactic := do
  let ths ← runAll ths
  return fun g => do (← tltac (asms g ++ ths.map pure)) g

def HYP (tac : List (HolM Thm) → Tactic) (s : String) (ths : List (HolM Thm)) : Tactic := do
  let toks ← lex s
  let l ← toks.mapM fun
    | .Ident s =>
      if s.all fun c => c.isAlphanum || c == '_' || c == '\'' then pure s
      else failwith "Invalid using pattern"
    | _ => failwith "Invalid using pattern"
  rev_itlist (fun s k l => USE_THEN s fun th => k (th :: l)) l tac ths

/-! ### Accepting theorems, and tactics from conversions -/

/-- Basic tactic to use a theorem equal to the goal.  Does *no* matching. -/
def ACCEPT_TAC : Thm_tactic := fun th => do
  let th ← th
  return fun (_, w) => do
    if aconv (concl th) w then return (null_meta, [], just0 fun i => INSTANTIATE_ALL i th)
    else failwith "ACCEPT_TAC"

/-- Create tactic from a conversion.  This allows the conversion to return `|- p` rather than
`|- p = T` on a term `p`.  It also eliminates any goals of the form `T` automatically. -/
def CONV_TAC (conv : Conv) : Tactic := do
  let conv ← conv
  return fun g@(asl, w) => do
    let th ← conv w
    let tm := concl th
    if aconv tm w then (← ACCEPT_TAC th) g else
    let (l, r) ← dest_eq tm
    if !aconv l w then failwith "CONV_TAC: bad equation" else
    if r == .const "T" .bool then (← ACCEPT_TAC (EQT_ELIM th)) g else
    let th' ← SYM th
    return (null_meta, [(asl, r)], just1 fun i th => EQ_MP (INSTANTIATE_ALL i th') th)

/-! ### Tactics for equality reasoning -/

/-- `try tac g with Failure _ -> failwith s` -/
def withFailureTac (s : String) (tac : Tactic) : Tactic := do
  let tac ← tac
  return fun g => withFailure s (tac g)

/-- The variables that are free in a goal. -/
def goal_frees : Goal → List Term
  | (asl, w) => itlist (fun (_, th) => union (thm_frees th)) asl (frees w)

def REFL_TAC : Tactic := return fun g => withFailure "REFL_TAC" do
  (← ACCEPT_TAC (REFL (rand g.2))) g

def ABS_TAC : Tactic := return fun (asl, w) => withFailure "ABS_TAC" do
  let (l, r) ← dest_eq w
  let (lv, lb) ← dest_abs l
  let (rv, rb) ← dest_abs r
  let v ← mk_primed_var (goal_frees (asl, w)) lv
  return (null_meta, [(asl, ← mk_eq (← vsubst [(v, lv)] lb, ← vsubst [(v, rv)] rb))],
    just1 fun i th => do
      let ath ← ABS v th
      EQ_MP (ALPHA (concl ath) (instantiate i w)) ath)

def MK_COMB_TAC : Tactic := return fun (asl, gl) => withFailure "MK_COMB_TAC" do
  let (l, r) ← dest_eq gl
  let (f, x) ← dest_comb l
  let (g, y) ← dest_comb r
  return (null_meta, [(asl, ← mk_eq (f, g)), (asl, ← mk_eq (x, y))],
    just2 fun _ th1 th2 => MK_COMB (th1, th2))

def AP_TERM_TAC : Tactic := withFailureTac "AP_TERM_TAC" <|
  MK_COMB_TAC THENL [REFL_TAC, ALL_TAC]
def AP_THM_TAC : Tactic := withFailureTac "AP_THM_TAC" <|
  MK_COMB_TAC THENL [ALL_TAC, REFL_TAC]
def BINOP_TAC : Tactic := withFailureTac "AP_THM_TAC" <|
  MK_COMB_TAC THENL [AP_TERM_TAC, ALL_TAC]

def SUBST1_TAC : Thm_tactic := fun th => do
  let th ← th
  CONV_TAC (SUBS_CONV [th])

def SUBST_ALL_TAC : Thm_tactic := fun rth => do
  let rth ← rth
  SUBST1_TAC rth THEN RULE_ASSUM_TAC (SUBS [rth])

def BETA_TAC : Tactic := CONV_TAC (REDEPTH_CONV BETA_CONV)

/-- Just use an equation to substitute if possible and uninstantiable. -/
def SUBST_VAR_TAC : Thm_tactic := fun th => do
  let th ← th
  withFailure "SUBST_VAR_TAC" do
    let (asm, eq) := dest_thm th
    let (l, r) ← dest_eq eq
    if aconv l r then ALL_TAC
    else if !subset (frees eq) (freesl asm) then fail
    else if (is_const l || is_var l) && !free_in l r then SUBST_ALL_TAC th
    else if (is_const r || is_var r) && !free_in r l then SUBST_ALL_TAC (SYM th)
    else fail

/-! ### Basic logical tactics -/

def DISCH_TAC : Tactic := return fun (asl, w) => withFailure "DISCH_TAC" do
  match dest_binary? "==>" w with
  | some (ant, c) =>
    let th1 ← ASSUME ant
    return (null_meta, [(("", th1) :: asl, c)], just1 fun i th => DISCH (instantiate i ant) th)
  | none =>
    let ant ← dest_neg w
    let th1 ← ASSUME ant
    return (null_meta, [(("", th1) :: asl, .const "F" .bool)],
      just1 fun i th => NOT_INTRO (DISCH (instantiate i ant) th))

def MP_TAC : Thm_tactic := fun thm => do
  let thm ← thm
  return fun (asl, w) => return (null_meta, [(asl, ← mk_imp (concl thm, w))],
    just1 fun i th => MP th (INSTANTIATE_ALL i thm))

def EQ_TAC : Tactic := return fun (asl, w) => withFailure "EQ_TAC" do
  let (l, r) ← dest_eq w
  return (null_meta, [(asl, ← mk_imp (l, r)), (asl, ← mk_imp (r, l))],
    just2 fun _ th1 th2 => IMP_ANTISYM_RULE th1 th2)

def UNDISCH_TAC (tm : HolM Term) : Tactic := do
  let tm ← tm
  return fun (asl, w) => withFailure "UNDISCH_TAC" do
    let ((_, thm), asl') ← remove (fun (_, asm) => aconv (concl asm) tm) asl
    return (null_meta, [(asl', ← mk_imp (tm, w))],
      just1 fun i th => MP th (INSTANTIATE_ALL i thm))

def SPEC_TAC : HolM Term × HolM Term → Tactic
  | (t, x) => do
    let t ← t
    let x ← x
    return fun (asl, w) => withFailure "SPEC_TAC" do
      return (null_meta, [(asl, ← mk_forall (x, ← subst [(x, t)] w))],
        just1 fun i th => SPEC (instantiate i t) th)

def tactic_type_compatibility_check (pfx : String) (e g : Term) : HolM Unit := do
  let et := type_of e
  let gt := type_of g
  if et != gt then
    failwith s!"{pfx}: expected type :{string_of_type et} but got :{string_of_type gt}"

/-- What `X_GEN_TAC x'` does, without the check that `x'` is not free in the goal. -/
private def genTac (x bod x' : Term) (asl : List (String × Thm)) : HolM Goalstate := do
  return (null_meta, [(asl, ← vsubst [(x', x)] bod)],
    just1 fun _ th => CONV_RULE (GEN_ALPHA_CONV x) (GEN x' th))

def X_GEN_TAC (x' : HolM Term) : Tactic := do
  let x' ← x'
  if !is_var x' then failwith "X_GEN_TAC: not a variable" else
  return fun (asl, w) => do
    let (x, bod) ← withFailure "X_GEN_TAC: Not universally quantified" do dest_forall w
    tactic_type_compatibility_check "X_GEN_TAC" x x'
    if mem x' (goal_frees (asl, w)) then failwith "X_GEN_TAC: invalid variable" else
    genTac x bod x' asl

def X_CHOOSE_TAC (x' : HolM Term) : Thm_tactic := fun xth => do
  let x' ← x'
  let xth ← xth
  let (x, bod) ← withFailure "X_CHOOSE_TAC: not existential" do dest_exists (concl xth)
  tactic_type_compatibility_check "X_CHOOSE_TAC" x x'
  let xth' ← ASSUME (vsubst [(x', x)] bod)
  return fun (asl, w) => do
    if mem x' (goal_frees (asl, w)) || mem x' (thm_frees xth) then
      failwith "X_CHOOSE_TAC: invalid variable" else
    return (null_meta, [(("", xth') :: asl, w)],
      just1 fun i th => CHOOSE (x', INSTANTIATE_ALL i xth) th)

def EXISTS_TAC (t : HolM Term) : Tactic := do
  let t ← t
  return fun (asl, w) => do
    let (v, bod) ← withFailure "EXISTS_TAC: Goal not existentially quantified" do dest_exists w
    tactic_type_compatibility_check "EXISTS_TAC" v t
    return (null_meta, [(asl, ← vsubst [(t, v)] bod)],
      just1 fun i th => EXISTS (instantiate i w, instantiate i t) th)

def GEN_TAC : Tactic := return fun (asl, w) => withFailure "GEN_TAC" do
  let (x, bod) ← dest_forall w
  genTac x bod (← mk_primed_var (goal_frees (asl, w)) x) asl

def CHOOSE_TAC : Thm_tactic := fun xth => do
  let xth ← xth
  let (x, _) ← withFailure "CHOOSE_TAC" do dest_exists (concl xth)
  return fun g => do
    let avoids := itlist (fun (_, th) => union (thm_frees th)) g.1
      (union (frees g.2) (thm_frees xth))
    (← X_CHOOSE_TAC (mk_primed_var avoids x) xth) g

def CONJ_TAC : Tactic := return fun (asl, w) => withFailure "CONJ_TAC" do
  let (l, r) ← dest_conj w
  return (null_meta, [(asl, l), (asl, r)], just2 fun _ th1 th2 => CONJ th1 th2)

def DISJ1_TAC : Tactic := return fun (asl, w) => withFailure "DISJ1_TAC" do
  let (l, r) ← dest_disj w
  return (null_meta, [(asl, l)], just1 fun i th => DISJ1 th (instantiate i r))

def DISJ2_TAC : Tactic := return fun (asl, w) => withFailure "DISJ2_TAC" do
  let (l, r) ← dest_disj w
  return (null_meta, [(asl, r)], just1 fun i th => DISJ2 (instantiate i l) th)

def DISJ_CASES_TAC : Thm_tactic := fun dth => do
  let dth ← dth
  withFailure "DISJ_CASES_TAC" do
    let (l, r) ← dest_disj (concl dth)
    let thl ← ASSUME l
    let thr ← ASSUME r
    return fun (asl, w) => return (null_meta, [(("", thl) :: asl, w), (("", thr) :: asl, w)],
      just2 fun i th1 th2 => DISJ_CASES (INSTANTIATE_ALL i dth) th1 th2)

def CONTR_TAC : Thm_tactic := fun cth => do
  let cth ← cth
  return fun (_, w) => withFailure "CONTR_TAC" do
    let th ← CONTR w cth
    return (null_meta, [], just0 fun i => INSTANTIATE_ALL i th)

def MATCH_ACCEPT_TAC : Thm_tactic := fun th => do
  let th ← th
  let rawtac : Tactic := return fun (_, w) => withFailure "ACCEPT_TAC" do
    let ith ← (← PART_MATCH pure th) w
    return (null_meta, [], just0 fun i => INSTANTIATE_ALL i ith)
  REPEAT GEN_TAC THEN rawtac

def MATCH_MP_TAC : Thm_tactic := fun th => do
  let th ← th
  let sth ← withFailure "MATCH_MP_TAC: Bad theorem" do
    let tm := concl th
    let (avs, bod) := strip_forall tm
    let (ant, con) ← dest_imp bod
    let th1 ← SPECL avs (ASSUME tm)
    let th2 ← UNDISCH th1
    let evs := avs.filter fun v => vfree_in v ant && !vfree_in v con
    let th3 ← itlistM (fun v th => SIMPLE_CHOOSE v th) evs (← DISCH tm th2)
    let tm3 ← hd (hyp th3)
    MP (DISCH tm (GEN_ALL (DISCH tm3 (UNDISCH th3)))) th
  let match_fun ← PART_MATCH (fun tm => return (← dest_imp tm).2) sth
  return fun (asl, w) => withFailure "MATCH_MP_TAC: No match" do
    let xth ← match_fun w
    let (lant, _) ← dest_imp (concl xth)
    return (null_meta, [(asl, lant)], just1 fun i th => MP (INSTANTIATE_ALL i xth) th)

/-- `TRANS_TAC th t`, for a theorem `|- !x y z. R1 x y /\ R2 y z ==> R3 x z`. -/
def TRANS_TAC (th : HolM Thm) (tm : HolM Term) : Tactic := do
  let th ← th
  let tm ← tm
  let (_, ctm) := strip_forall (concl th)
  let (cl, cr) ← dest_conj (← lhand ctm)
  let tys := [← lhand cl, ← rand cl, ← rand cr].map type_of
  return fun gl => do
    let (lop, r) ← dest_comb gl.2
    let (_, l) ← dest_comb lop
    let ilist ← itlist2M type_match tys ([l, tm, r].map type_of) []
    (← MATCH_MP_TAC (INST_TYPE ilist th) THEN EXISTS_TAC tm) gl

/-! ### Theorem continuations -/

def CONJUNCTS_THEN2 (ttac1 ttac2 : Thm_tactic) : Thm_tactic := fun cth => do
  let cth ← cth
  let (c1, c2) ← dest_conj (concl cth)
  return fun gl => do
    let (ti, gls, jfn) ← (← ttac1 (ASSUME c1) THEN ttac2 (ASSUME c2)) gl
    return (ti, gls, fun i ths => do
      let (th1, th2) ← CONJ_PAIR (INSTANTIATE_ALL i cth)
      PROVE_HYP th1 (PROVE_HYP th2 (jfn i ths)))

def CONJUNCTS_THEN : Thm_tactical := fun ttac => CONJUNCTS_THEN2 ttac ttac

def DISJ_CASES_THEN2 (ttac1 ttac2 : Thm_tactic) : Thm_tactic := fun cth =>
  DISJ_CASES_TAC cth THENL [POP_ASSUM ttac1, POP_ASSUM ttac2]

def DISJ_CASES_THEN : Thm_tactical := fun ttac => DISJ_CASES_THEN2 ttac ttac

def DISCH_THEN (ttac : Thm_tactic) : Tactic := DISCH_TAC THEN POP_ASSUM ttac

def X_CHOOSE_THEN (x : HolM Term) : Thm_tactical := fun ttac th =>
  X_CHOOSE_TAC x th THEN POP_ASSUM ttac

def CHOOSE_THEN : Thm_tactical := fun ttac th => CHOOSE_TAC th THEN POP_ASSUM ttac

/-! ### Various derived tactics and theorem continuations -/

def STRIP_THM_THEN : Thm_tactical := FIRST_TCL [CONJUNCTS_THEN, DISJ_CASES_THEN, CHOOSE_THEN]

def ANTE_RES_THEN : Thm_tactical := fun ttac ante => do
  let ante ← ante
  ASSUM_LIST fun asl => do
    let tacs ← mapfilter (fun imp => ttac (MATCH_MP imp ante)) asl
    if tacs.isEmpty then failwith "IMP_RES_THEN" else EVERY (tacs.map pure)

def IMP_RES_THEN : Thm_tactical := fun ttac imp => do
  let imp ← imp
  ASSUM_LIST fun asl => do
    let tacs ← mapfilter (fun ante => ttac (MATCH_MP imp ante)) asl
    if tacs.isEmpty then failwith "IMP_RES_THEN" else EVERY (tacs.map pure)

def STRIP_ASSUME_TAC : Thm_tactic :=
  REPEAT_TCL STRIP_THM_THEN fun gth => do
    let gth ← gth
    FIRST [CONTR_TAC gth, ACCEPT_TAC gth, DISCARD_TAC gth, ASSUME_TAC gth]
where
  DISCARD_TAC (th : Thm) : Tactic := return fun g => do
    if g.1.any fun a => aconv (concl th) (concl a.2) then (← ALL_TAC) g
    else failwith "DISCARD_TAC: not already present"

def STRUCT_CASES_THEN : Thm_tactical := fun ttac => REPEAT_TCL STRIP_THM_THEN ttac

def STRUCT_CASES_TAC : Thm_tactic := STRUCT_CASES_THEN fun th => do
  let th ← th
  SUBST1_TAC th ORELSE ASSUME_TAC th

def STRIP_GOAL_THEN (ttac : Thm_tactic) : Tactic := FIRST [GEN_TAC, CONJ_TAC, DISCH_THEN ttac]

def STRIP_TAC : Tactic := withFailureTac "STRIP_TAC" (STRIP_GOAL_THEN STRIP_ASSUME_TAC)

def UNDISCH_THEN (tm : HolM Term) (ttac : Thm_tactic) : Tactic := do
  let tm ← tm
  return fun (asl, w) => do
    let ((_, th), asl') ← remove (fun (_, th) => aconv (concl th) tm) asl
    (← ttac th) (asl', w)

def FIRST_X_ASSUM (ttac : Thm_tactic) : Tactic :=
  FIRST_ASSUM fun th => do UNDISCH_THEN (concl (← th)) ttac

/-! ### Subgoaling and freezing variables -/

def SUBGOAL_THEN (wa : HolM Term) (ttac : Thm_tactic) : Tactic := do
  let wa ← wa
  return fun (asl, w) => do
    let (mta, gl, just) ← (← ttac (ASSUME wa)) (asl, w)
    return (mta, (asl, wa) :: gl, fun i l => do PROVE_HYP (hd l) (just i (← tl l)))

def SUBGOAL_TAC (s : String) (tm : HolM Term) : List Tactic → Tactic
  | p :: ps => do
    warn (!ps.isEmpty) "SUBGOAL_TAC: additional subproofs ignored"
    SUBGOAL_THEN tm (LABEL_TAC s) THENL [p, ALL_TAC]
  | [] => failwith "SUBGOAL_TAC: no subproof given"

def FREEZE_THEN : Thm_tactical := fun ttac th => do
  let th ← th
  return fun g => do
    let (mta, gl, just) ← (← ttac (ASSUME (concl th))) g
    return (mta, gl, fun i l => PROVE_HYP th (just i l))

/-! ### Metavariable tactics -/

def X_META_EXISTS_TAC (t : HolM Term) : Tactic := do
  let t ← t
  return fun (asl, w) => withFailure "X_META_EXISTS_TAC" do
    if !is_var t then fail else
    let (v, bod) ← dest_exists w
    return (([t], null_inst), [(asl, ← vsubst [(t, v)] bod)],
      just1 fun i th => EXISTS (instantiate i w, instantiate i t) th)

def META_EXISTS_TAC : Tactic := return fun gl => do
  let (v, _) ← dest_exists gl.2
  let avoids := itlist (fun (_, th) => union (frees (concl th))) gl.1 (frees gl.2)
  (← X_META_EXISTS_TAC (mk_primed_var avoids v)) gl

def META_SPEC_TAC (t : HolM Term) (thm : HolM Thm) : Tactic := do
  let t ← t
  let thm ← thm
  return fun (asl, w) => do
    let sth ← SPEC t thm
    return (([t], null_inst), [(("", sth) :: asl, w)],
      just1 fun i th => PROVE_HYP (SPEC (instantiate i t) thm) th)

/-! ### Others -/

/-- If all else fails!  This adds the goal as an axiom; see `mk_thm`. -/
def CHEAT_TAC : Tactic := return fun g => do (← ACCEPT_TAC (mk_thm ([], g.2))) g

/-- Intended for time-consuming rules; delays evaluation till it sees goal. -/
def RECALL_ACCEPT_TAC {α : Type} (r : α → HolM Thm) (a : α) : Tactic := return fun g => do
  (← ACCEPT_TAC (r a)) g

hol_thm ANTS_TAC.th := do
  let tm1 ← hol!`p /\ (q ==> r)`
  let tm2 ← hol!`p ==> q`
  let (th1, th2) ← CONJ_PAIR (ASSUME tm1)
  DISCH tm1 (DISCH tm2 (MP th2 (MP (ASSUME tm2) th1)))

/-- Split off antecedent of antecedent as a subgoal. -/
def ANTS_TAC : Tactic := MATCH_MP_TAC ANTS_TAC.th THEN CONJ_TAC

/-! ### A printer for goals etc.; the functions return strings -/

def string_of_goal (g : Goal) : HolM String := do
  let st ← get
  let hyps := g.1.reverse.zipIdx.map fun ((s, th), n) =>
    let num := toString n
    Printer.run st (do
      Printer.opn .h 0
      Printer.str ("".pushn ' ' (3 - num.length) ++ num)
      Printer.str " ["
      Printer.opn .hv 0
      qterm (concl th)
      Printer.cls
      Printer.str "]"
      if s != "" then Printer.str s!" ({s})"
      Printer.cls) ++ "\n"
  return "\n" ++ (if hyps.isEmpty then "" else String.join hyps ++ "\n") ++
    Printer.run st (qterm g.2) ++ "\n"
where
  qterm (tm : Term) : Printer.PP Unit := do
    Printer.str "`"
    Printer.print_term 0 tm
    Printer.str "`"

def string_of_goalstack : Goalstack → HolM String
  | [] => return "Empty goalstack"
  | [gs] => goalstate 1 gs
  | gs :: gs0 :: _ => goalstate (gs.2.1.length + 1 - gs0.2.1.length |> max 1) gs
where
  goalstate (k : Nat) (gs : Goalstate) : HolM String := do
    let n := gs.2.1.length
    let s := if n = 0 then "No subgoals"
      else s!"{k} subgoal{if k > 1 then "s" else ""} ({n} total)"
    let gls ← (gs.2.1.take k).reverse.mapM string_of_goal
    return s ++ "\n" ++ String.join gls

/-- Report the goal (upstream prints it). -/
def PRINT_GOAL_TAC : Tactic := return fun g => do
  report (← string_of_goal g)
  (← ALL_TAC) g
def REMARK_TAC (s : String) : Tactic := return fun g => do
  report s
  (← ALL_TAC) g

/-! ### Refinements and tactic proofs -/

/-- Convert a tactic into a refinement on head subgoal in current state.  (`by` is a
keyword of Lean.) -/
def by_ (tac : Tactic) : HolM Refinement := do
  let tac ← tac
  return fun ((mvs, inst), gls, just) => do
    let g :: ogls := gls | failwith "No goal set"
    let ((newmvs, newinst), subgls, subjust) ← tac g
    let n := subgls.length
    let inst' ← compose_insts inst newinst
    let gls' := subgls ++ (← ogls.mapM (inst_goal newinst))
    return ((union newmvs mvs, inst'), gls', fun i ths => do
      let i' ← compose_insts inst' i
      let (cths, oths) ← chop_list n ths
      let sth ← subjust i cths
      just i' (sth :: oths))

/-- Rotate the goalstate either way. -/
def rotate (n : Int) : Refinement :=
  if n > 0 then funpowM n.toNat rotate_p else funpowM (-n).toNat rotate_n
where
  rotate_p : Refinement
    | (mta, sgs, just) => do
      let sgs' := (← tl sgs) ++ [← hd sgs]
      return (mta, sgs', fun i ths => do just i ((← last ths) :: (← butlast ths)))
  rotate_n : Refinement
    | (mta, sgs, just) => do
      let sgs' := (← last sgs) :: (← butlast sgs)
      return (mta, sgs', fun i ths => do just i ((← tl ths) ++ [← hd ths]))

def mk_goalstate (g : Goal) : HolM Goalstate :=
  if type_of g.2 == .bool then
    return (null_meta, [g], just1 fun i th => INSTANTIATE_ALL i th)
  else failwith "mk_goalstate: Non-boolean goal"

def TAC_PROOF : Goal × Tactic → HolM Thm
  | (g, tac) => do
    let gstate ← mk_goalstate g
    let (_, sgs, just) ← (← by_ tac) gstate
    if sgs.isEmpty then just null_inst [] else failwith "TAC_PROOF: Unsolved goals"

/-- Prove a theorem with a tactic. -/
def prove : HolM Term × Tactic → HolM Thm
  | (t, tac) => do
    let t ← t
    let th ← TAC_PROOF (([], t), tac)
    if !(hyp th).isEmpty then failwith "prove: additional assumptions in result"
    else if concl th == t then return th else
    withFailure "prove: justification generated wrong theorem" do EQ_MP (ALPHA (concl th) t) th

/-! ### Interactive "subgoal package" stuff

Goalstacks contain functions and are not part of `HolState`; `current_goalstack` is the
state of a second monad.  For example

  #eval showGoals st do
    discard <| g hol!`p /\ q ==> q /\ p`
    discard <| e STRIP_TAC

prints the resulting goalstack, starting from the state `st : HolState`. -/

namespace Interactive

/-- Computations with a current goalstack. -/
abbrev GoalM := StateT Goalstack HolM

def refine (r : Refinement) : GoalM Goalstack := do
  let h :: l ← get | failwith (α := Goalstate) "No current goal" *> get
  let res := (← r h) :: h :: l
  set res
  return res

def flush_goalstack : GoalM Unit := do set [← hd (← get)]

/-- Apply a tactic, checked with `VALID`, to the first subgoal. -/
def e (tac : Tactic) : GoalM Goalstack := do refine (← by_ (VALID tac))

/-- Rotate the subgoals. -/
def r (n : Int) : GoalM Goalstack := refine (rotate n)

/-- A sequence of `e tac; r n` where `n` is the number of subgoals after `e tac`. -/
def er (tac : Tactic) : GoalM Goalstack := do
  let e_result ← e tac
  let (rot, n_subgoals) ← match e_result with
    | (_, gl, _) :: (_, glprev, _) :: _ =>
      let n := gl.length
      pure (if n = 0 then (0, 0) else ((n : Int) - glprev.length + 1, n))
    | _ => failwith (α := Int × Nat) "current_goalstack must have at least 2 items after 'e'"
  if rot = 0 || n_subgoals = 1 then
    report "(Rotating zero subgoal)"
    return e_result
  else
    report s!"(Rotating {rot} subgoal{if rot = 1 then "" else "s"}...)"
    let new_g ← r rot
    -- pop the latest subgoal so that one `b` can fully roll back the state
    set (new_g.take 1 ++ new_g.drop 2)
    return new_g

def set_goal : List (HolM Term) × HolM Term → GoalM Goalstack
  | (asl, w) => do
    let asl ← asl.mapM fun t => do
      let th ← ASSUME t
      return ("", th)
    let w ← w
    let gs ← mk_goalstate (asl, w)
    set [gs]
    return [gs]

/-- Set up a goal. -/
def g (t : HolM Term) : GoalM Goalstack := do
  let t ← t
  let fvs := sort (fun a b => a < b) ((frees t).filterMap fun | .var x _ => some x | _ => none)
  warn (!fvs.isEmpty) ("Free variables in goal: " ++ ", ".intercalate fvs)
  set_goal ([], t)

/-- Back up. -/
def b : GoalM Goalstack := do
  match ← get with
  | [_] => failwith (α := Goalstack) "Can't back up any more"
  | l => do
    let l ← tl l
    set l
    return l

def p : GoalM Goalstack := get

def top_realgoal : GoalM Goal := do
  match ← get with
  | (_, g :: _, _) :: _ => return g
  | _ => failwith (α := Goal) "top_realgoal"

def top_goal : GoalM (List Term × Term) := do
  let (asl, w) ← top_realgoal
  return (asl.map fun (_, th) => concl th, w)

def top_thm : GoalM Thm := do
  match ← get with
  | (_, [], f) :: _ => f null_inst []
  | _ => failwith (α := Thm) "top_thm"

/-- The goalstack after some steps, as text. -/
def goalText {α : Type} (x : GoalM α) : HolM String := do
  let (_, gs) ← x.run []
  string_of_goalstack gs

/-- Print the goalstack after some steps from a state. -/
def showGoals {α : Type} (st : HolState) (x : GoalM α) : IO Unit :=
  match (goalText x).eval st with
  | .ok s => IO.println s
  | .error e => throw (.userError e)

end Interactive

hol_load loadTacticsMl

/-- Build the theory of `bool.ml`, and everything that the rules and tactics of `equal.ml`,
`bool.ml`, `drule.ml` and `tactics.ml` need. -/
def loadBool : HolM Unit := do
  loadBoolMl
  loadTacticsMl

end HOL
