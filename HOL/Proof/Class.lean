import HOL.Proof.IndDefs
/-
Extensional, classical reasoning with AC starts now!  This is `class.ml` of HOL Light
(John Harrison, University of Cambridge Computer Laboratory; copyright University of
Cambridge 1998, John Harrison 1998-2007; see its LICENSE).
-/
namespace HOL
open Drule (new_definition)
attribute [local instance 10000] Ty.fastEq Term.fastEq

/-! ### Eta-axiom, corresponding conversion, and extensionality. -/

hol_thm ETA_AX := new_axiom
  hol!`!t:A->B. (\x. t x) = t`

hol_thm ETA_CONV.pth := prove (hol!`(\x. (t:A->B) x) = t`, MATCH_ACCEPT_TAC ETA_AX)

def ETA_CONV : TermConv := fun tm => withFailure "ETA_CONV" do
  let (bv, bod) ← dest_abs tm
  let (l, r) ← dest_comb bod
  if r == bv && !vfree_in bv l then
    TRANS (REFL tm)
      (PINST [(type_of bv, aty), (type_of bod, bty)] [(l, hol!`t:A->B`)] ETA_CONV.pth)
  else fail

hol_thm EQ_EXT := prove
 (hol!`!(f:A->B) g. (!x. f x = g x) ==> f = g`,
  REPEAT GEN_TAC THEN DISCH_THEN (MP_TAC ∘ ABS hol!`x:A` ∘ SPEC hol!`x:A`) THEN
  REWRITE_TAC [ETA_AX])

hol_thm FUN_EQ_THM := prove
 (hol!`!(f:A->B) g. f = g <=> (!x. f x = g x)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN SUBST1_TAC THEN GEN_TAC THEN REFL_TAC,
    MATCH_ACCEPT_TAC EQ_EXT])

/-! ### Indefinite descriptor (giving AC). -/

hol_step new_constant ("@", hol!`:(A->bool)->A`)

hol_step parse_as_binder "@"

def is_select := is_binder "@"

def dest_select := dest_binder "@"

def mk_select := mk_binder "@"

hol_thm SELECT_AX := new_axiom
 hol!`!P (x:A). P x ==> P((@) P)`

/-! ### Useful for compatibility. (The old EXISTS_DEF.) -/

hol_thm EXISTS_THM := prove
 (hol!`(?) = \P:A->bool. P ((@) P)`,
  MATCH_MP_TAC EQ_EXT THEN BETA_TAC THEN X_GEN_TAC hol!`P:A->bool` THEN
  GEN_REWRITE_TAC (LAND_CONV ∘ RAND_CONV) [GSYM ETA_AX] THEN
  EQ_TAC THENL
   [DISCH_THEN (CHOOSE_THEN MP_TAC) THEN MATCH_ACCEPT_TAC SELECT_AX,
    DISCH_TAC THEN EXISTS_TAC hol!`((@) P):A` THEN POP_ASSUM ACCEPT_TAC])

/-! ### Rules and so on for the select operator. -/

hol_thm SELECT_RULE.pth := prove
 (hol!`(?) (P:A->bool) ==> P((@) P)`,
  SIMP_TAC [SELECT_AX, ETA_AX])

def SELECT_RULE (th : HolM Thm) : HolM Thm := do
  let th ← th
  withFailure "SELECT_RULE" do
    let abs ← rand (concl th)
    let ty := type_of (← bndvar abs)
    CONV_RULE BETA_CONV (MP (PINST [(ty, aty)] [(abs, hol!`P:A->bool`)] SELECT_RULE.pth) th)

hol_thm SELECT_CONV.pth := prove
 (hol!`(P:A->bool)((@) P) = (?) P`,
  REWRITE_TAC [EXISTS_THM] THEN BETA_TAC THEN REFL_TAC)

def SELECT_CONV : TermConv := fun tm => withFailure "SELECT_CONV" do
  let st ← get
  let is_epsok (t : Term) : Bool := match dest_binder? "@" t with
    | some (bv, bod) => match (vsubst [(t, bv)] bod).eval st with
      | .ok t' => aconv tm t'
      | .error _ => false
    | none => false
  let pickeps ← find_term is_epsok tm
  let abs ← rand pickeps
  let ty := type_of (← bndvar abs)
  CONV_RULE (LAND_CONV BETA_CONV)
    (PINST [(ty, aty)] [(abs, hol!`P:A->bool`)] SELECT_CONV.pth)

/-! ### Some basic theorems. -/

hol_thm SELECT_REFL := prove
 (hol!`!x:A. (@y. y = x) = x`,
  GEN_TAC THEN CONV_TAC SELECT_CONV THEN
  EXISTS_TAC hol!`x:A` THEN REFL_TAC)

hol_thm SELECT_UNIQUE := prove
 (hol!`!P x. (!y:A. P y = (y = x)) ==> ((@) P = x)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV ∘ RAND_CONV) [GSYM ETA_AX] THEN
  ASM_REWRITE_TAC [SELECT_REFL])

hol_step extend_basic_rewrites [SELECT_REFL]

/-! ### Now we can derive type definitions from existence; check benignity. -/

def new_type_definition (tyname : String) (absrep : String × String) (th : HolM Thm) :
    HolM Thm := do
  let th ← th
  let (absname, repname) := absrep
  let benign : HolM Thm := do
    let (th', tth') ← assoc (tyname, absname, repname) (← get).the_type_definitions
    if concl th' != concl th then fail else
    warn true "Benign redefinition of type"
    return tth'
  tryCatch benign fun _ => do
  let th0 ← CONV_RULE (RATOR_CONV (REWR_CONV EXISTS_THM) THENC BETA_CONV) th
  let (th1, th2) ← new_basic_type_definition tyname (absname, repname) th0
  let tth ← CONJ (GEN_ALL th1) (GEN_ALL (CONV_RULE (LAND_CONV (TRY_CONV BETA_CONV)) th2))
  modify fun st => { st with
    the_type_definitions := ((tyname, absname, repname), th, tth) :: st.the_type_definitions }
  return tth

/-! ### Derive excluded middle. The proof is an optimization due to Mark Adams of
the original Diaconescu proof as presented in Beeson's book. -/

hol_thm EXCLUDED_MIDDLE := prove
 (hol!`!t. t \/ ~t`,
  GEN_TAC THEN SUBGOAL_THEN
   hol!`(((@x. (x <=> F) \/ t) <=> F) \/ t) /\ (((@x. (x <=> T) \/ t) <=> T) \/ t)`
  MP_TAC THENL
   [CONJ_TAC THEN CONV_TAC SELECT_CONV THENL
     [EXISTS_TAC hol!`F`, EXISTS_TAC hol!`T`] THEN
    DISJ1_TAC THEN REFL_TAC,
    DISCH_THEN (STRIP_ASSUME_TAC ∘ GSYM) THEN
    TRY (DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC) THEN
    DISJ2_TAC THEN DISCH_TAC THEN MP_TAC (ITAUT hol!`~(T <=> F)`) THEN
    PURE_ONCE_ASM_REWRITE_TAC [] THEN
    ASM_REWRITE_TAC [ITAUT hol!`p \/ T <=> T`]])

hol_thm BOOL_CASES_AX := prove
 (hol!`!t. (t <=> T) \/ (t <=> F)`,
  GEN_TAC THEN DISJ_CASES_TAC (SPEC hol!`t:bool` EXCLUDED_MIDDLE) THEN
  ASM_REWRITE_TAC [])

/-! ### Classically based tactics. (See also COND_CASES_TAC later on.) -/

def BOOL_CASES_TAC (p : HolM Term) : Tactic := STRUCT_CASES_TAC (SPEC p BOOL_CASES_AX)

def ASM_CASES_TAC (t : HolM Term) : Tactic := DISJ_CASES_TAC (SPEC t EXCLUDED_MIDDLE)

/-! ### Set up a reasonable tautology checker for classical logic. -/

/-- Freeze the basic rewrites that `TAUT` uses.  (Upstream `TAUT` is defined at this
place, and once more after the conditional.) -/
def freeze_taut_net : HolM Unit := modify fun st => { st with the_taut_net := st.the_basic_net }

hol_step freeze_taut_net

def RTAUT_TAC [BasicConvs] : Tactic := return fun (asl, w) => do
  let PROP_REWRITE_TAC : Tactic := CONV_TAC do
    TOP_DEPTH_CONV (REWRITES_CONV { ← basic_net with net := (← get).the_taut_net })
  let ok (t : Term) : Bool :=
    type_of t == bool_ty && (find_term? is_var t).isSome && free_in t w
  (← PROP_REWRITE_TAC THEN
     (return fun gl => do
        let t ← hd (sort free_in (find_terms ok gl.2))
        (← REWRITE_TAC [] THEN BOOL_CASES_TAC t) gl)) (asl, w)

def TAUT_TAC [BasicConvs] : Tactic :=
  REPEAT (GEN_TAC ORELSE CONJ_TAC) THEN REPEAT RTAUT_TAC

/-- Prove a propositional tautology of classical logic. -/
def TAUT [BasicConvs] (tm : HolM Term) : HolM Thm := do
  let tm ← tm
  tryCatch (prove (tm, TAUT_TAC)) fun _ => do
    failwith ("TAUT " ++ (← string_of_small_term tm) ++ ": cannot solve")

/-! ### A few useful classical tautologies. -/

hol_thm DE_MORGAN_THM := TAUT
  hol!`!t1 t2. (~(t1 /\ t2) <=> ~t1 \/ ~t2) /\ (~(t1 \/ t2) <=> ~t1 /\ ~t2)`

hol_thm NOT_CLAUSES := TAUT hol!`(!t. ~ ~t <=> t) /\ (~T <=> F) /\ (~F <=> T)`

hol_thm NOT_IMP := TAUT hol!`!t1 t2. ~(t1 ==> t2) <=> t1 /\ ~t2`

hol_thm CONTRAPOS_THM := TAUT hol!`!t1 t2. (~t1 ==> ~t2) <=> (t2 ==> t1)`

hol_step extend_basic_rewrites [CONJUNCT1 NOT_CLAUSES]

/-! ### Some classically based rules. -/

hol_thm CCONTR.pth := TAUT hol!`(~P ==> F) ==> P`

def CCONTR (tm : HolM Term) (th : HolM Thm) : HolM Thm := do
  let tm ← tm
  let th ← th
  withFailure "CCONTR" do
    let tm' ← mk_neg tm
    MP (INST [(tm, hol!`P:bool`)] CCONTR.pth) (DISCH tm' th)

hol_thm CONTRAPOS_CONV.pth := TAUT hol!`(a ==> b) <=> (~b ==> ~a)`

def CONTRAPOS_CONV : TermConv := fun tm => withFailure "CONTRAPOS_CONV" do
  let (P, Q) ← dest_imp tm
  INST [(P, hol!`a:bool`), (Q, hol!`b:bool`)] CONTRAPOS_CONV.pth

/-! ### A classical "refutation" tactic. -/

hol_thm REFUTE_THEN.pth := TAUT hol!`p <=> ~p ==> F`

def REFUTE_THEN (ttac : Thm_tactic) : Tactic := return fun gl => do
  let w := gl.2
  if w == .const "F" .bool then (← ALL_TAC) gl
  else if is_neg w then (← DISCH_THEN ttac) gl
  else (← CONV_TAC (REWR_CONV REFUTE_THEN.pth) THEN DISCH_THEN ttac) gl

/-! ### Infinite de Morgan laws. -/

hol_thm NOT_EXISTS_THM := prove
 (hol!`!P. ~(?x:A. P x) <=> (!x. ~(P x))`,
  GEN_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN UNDISCH_TAC hol!`~(?x:A. P x)` THEN
    REWRITE_TAC [] THEN EXISTS_TAC hol!`x:A` THEN POP_ASSUM ACCEPT_TAC,
    DISCH_THEN (CHOOSE_THEN MP_TAC) THEN ASM_REWRITE_TAC []])

hol_thm EXISTS_NOT_THM := prove
 (hol!`!P. (?x:A. ~(P x)) <=> ~(!x. P x)`,
  ONCE_REWRITE_TAC [TAUT hol!`(a <=> ~b) <=> (~a <=> b)`] THEN
  REWRITE_TAC [NOT_EXISTS_THM])

hol_thm NOT_FORALL_THM := prove
 (hol!`!P. ~(!x. P x) <=> (?x:A. ~(P x))`,
  MATCH_ACCEPT_TAC (GSYM EXISTS_NOT_THM))

hol_thm FORALL_NOT_THM := prove
 (hol!`!P. (!x. ~(P x)) <=> ~(?x:A. P x)`,
  MATCH_ACCEPT_TAC (GSYM NOT_EXISTS_THM))

/-! ### Expand quantification over Booleans. -/

hol_thm FORALL_BOOL_THM := prove
  (hol!`(!b. P b) <=> P T /\ P F`,
   EQ_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC [] THEN
   GEN_TAC THEN BOOL_CASES_TAC hol!`b:bool` THEN ASM_REWRITE_TAC [])

hol_thm EXISTS_BOOL_THM := prove
 (hol!`(?b. P b) <=> P T \/ P F`,
  MATCH_MP_TAC (TAUT hol!`(~p <=> ~q) ==> (p <=> q)`) THEN
  REWRITE_TAC [DE_MORGAN_THM, NOT_EXISTS_THM, FORALL_BOOL_THM])

/-! ### Universal quantifier and disjunction -/

hol_thm LEFT_FORALL_OR_THM := prove
 (hol!`!P Q. (!x:A. P x \/ Q) <=> (!x. P x) \/ Q`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC [TAUT hol!`(a <=> b) <=> (~a <=> ~b)`] THEN
  REWRITE_TAC [NOT_FORALL_THM, DE_MORGAN_THM, LEFT_EXISTS_AND_THM])

hol_thm RIGHT_FORALL_OR_THM := prove
 (hol!`!P Q. (!x:A. P \/ Q x) <=> P \/ (!x. Q x)`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC [TAUT hol!`(a <=> b) <=> (~a <=> ~b)`] THEN
  REWRITE_TAC [NOT_FORALL_THM, DE_MORGAN_THM, RIGHT_EXISTS_AND_THM])

hol_thm LEFT_OR_FORALL_THM := prove
 (hol!`!P Q. (!x:A. P x) \/ Q <=> (!x. P x \/ Q)`,
  MATCH_ACCEPT_TAC (GSYM LEFT_FORALL_OR_THM))

hol_thm RIGHT_OR_FORALL_THM := prove
 (hol!`!P Q. P \/ (!x:A. Q x) <=> (!x. P \/ Q x)`,
  MATCH_ACCEPT_TAC (GSYM RIGHT_FORALL_OR_THM))

/-! ### Implication and quantifiers. -/

hol_thm LEFT_IMP_FORALL_THM := prove
 (hol!`!P Q. ((!x:A. P x) ==> Q) <=> (?x. P x ==> Q)`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC [TAUT hol!`(a <=> b) <=> (~a <=> ~b)`] THEN
  REWRITE_TAC [NOT_EXISTS_THM, NOT_IMP, LEFT_AND_FORALL_THM])

hol_thm LEFT_EXISTS_IMP_THM := prove
 (hol!`!P Q. (?x. P x ==> Q) <=> ((!x:A. P x) ==> Q)`,
  MATCH_ACCEPT_TAC (GSYM LEFT_IMP_FORALL_THM))

hol_thm RIGHT_IMP_EXISTS_THM := prove
 (hol!`!P Q. (P ==> ?x:A. Q x) <=> (?x:A. P ==> Q x)`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC [TAUT hol!`(a <=> b) <=> (~a <=> ~b)`] THEN
  REWRITE_TAC [NOT_EXISTS_THM, NOT_IMP, RIGHT_AND_FORALL_THM])

hol_thm RIGHT_EXISTS_IMP_THM := prove
 (hol!`!P Q. (?x:A. P ==> Q x) <=> (P ==> ?x:A. Q x)`,
  MATCH_ACCEPT_TAC (GSYM RIGHT_IMP_EXISTS_THM))

/-! ### The conditional. -/

hol_thm COND_DEF := new_definition
  hol!`COND = \t t1 t2. @x:A. ((t <=> T) ==> (x = t1)) /\
                          ((t <=> F) ==> (x = t2))`

hol_thm COND_CLAUSES := prove
 (hol!`!(t1:A) t2. ((if T then t1 else t2) = t1) /\
               ((if F then t1 else t2) = t2)`,
  REWRITE_TAC [COND_DEF])

def is_cond : Term → Bool
  | .comb (.comb (.comb (.const "COND" _) _) _) _ => true
  | _ => false

def mk_cond : Term × Term × Term → HolM Term
  | (b, x, y) => withFailure "mk_cond" do
    let c ← mk_const ("COND", [(type_of x, aty)])
    mk_comb (← mk_comb (← mk_comb (c, b), x), y)

def dest_cond : Term → HolM (Term × Term × Term)
  | .comb (.comb (.comb (.const "COND" _) b) x) y => return (b, x, y)
  | _ => failwith "dest_cond"

hol_step extend_basic_rewrites [COND_CLAUSES]

hol_thm COND_EXPAND := prove
 (hol!`!b t1 t2. (if b then t1 else t2) <=> (~b \/ t1) /\ (b \/ t2)`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC hol!`b:bool` THEN
  REWRITE_TAC [])

hol_thm COND_ID := prove
 (hol!`!b (t:A). (if b then t else t) = t`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC hol!`b:bool` THEN REWRITE_TAC [])

hol_thm COND_RAND := prove
 (hol!`!b (f:A->B) x y. f (if b then x else y) = (if b then f x else f y)`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC hol!`b:bool` THEN REWRITE_TAC [])

hol_thm COND_RATOR := prove
 (hol!`!b (f:A->B) g x. (if b then f else g)(x) = (if b then f x else g x)`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC hol!`b:bool` THEN REWRITE_TAC [])

hol_thm COND_ABS := prove
 (hol!`!b (f:A->B) g. (\x. if b then f x else g x) = (if b then f else g)`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC hol!`b:bool` THEN REWRITE_TAC [ETA_AX])

hol_thm COND_SWAP := prove
 (hol!`!p x y:A. (if ~p then x else y) = (if p then y else x)`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC hol!`p:bool` THEN REWRITE_TAC [])

/-! ### Redefine TAUT to freeze in the rewrites including COND. -/

hol_step freeze_taut_net

/-! ### Throw monotonicity in. -/

hol_thm MONO_COND := prove
 (hol!`(A ==> B) /\ (C ==> D) ==> (if b then A else C) ==> (if b then B else D)`,
  STRIP_TAC THEN BOOL_CASES_TAC hol!`b:bool` THEN
  ASM_REWRITE_TAC [])

hol_step add_monotonicity_theorem MONO_COND

/-! ### Tactic for splitting over an arbitrarily chosen conditional. -/

hol_thm COND_ELIM_THM := prove
 (hol!`(P:A->bool) (if c then x else y) <=> (c ==> P x) /\ (~c ==> P y)`,
  BOOL_CASES_TAC hol!`c:bool` THEN REWRITE_TAC [])

def COND_ELIM_CONV : Conv := HIGHER_REWRITE_CONV [COND_ELIM_THM] true

hol_thm COND_CASES_TAC.pth := TAUT hol!`~ ~ p <=> p`

def COND_CASES_TAC : Tactic :=
  CONV_TAC COND_ELIM_CONV THEN CONJ_TAC THENL
   [DISCH_THEN (fun th => do
      let th ← th
      ASSUME_TAC th THEN SUBST1_TAC (EQT_INTRO th)),
    DISCH_THEN (fun th => do
      let th ← th
      tryCatch (do
          let th' ← GEN_REWRITE_RULE I [COND_CASES_TAC.pth] th
          ASSUME_TAC th' THEN SUBST1_TAC (EQT_INTRO th'))
        fun _ => ASSUME_TAC th THEN SUBST1_TAC (EQF_INTRO th))]

/-! ### Skolemization. -/

hol_thm SKOLEM_THM := prove
 (hol!`!P. (!x:A. ?y:B. P x y) <=> (?y. !x. P x (y x))`,
  REPEAT (STRIP_TAC ORELSE EQ_TAC) THENL
   [EXISTS_TAC hol!`\x:A. @y:B. P x y` THEN GEN_TAC THEN
    BETA_TAC THEN CONV_TAC SELECT_CONV,
    EXISTS_TAC hol!`(y:A->B) x`] THEN
  POP_ASSUM MATCH_ACCEPT_TAC)

hol_thm SKOLEM_THM_GEN := prove
 (hol!`!P R. (!x:A. P x ==> ?y:B. R x y) <=> (?f. !x. P x ==> R x (f x))`,
  REWRITE_TAC [RIGHT_IMP_EXISTS_THM, SKOLEM_THM])

/-! ### NB: this one is true intuitionistically and intensionally. -/

hol_thm UNIQUE_SKOLEM_ALT := prove
 (hol!`!P:A->B->bool. (!x. ?!y. P x y) <=> ?f. !x y. P x y <=> (f x = y)`,
  GEN_TAC THEN REWRITE_TAC [EXISTS_UNIQUE_ALT, SKOLEM_THM])

/-! ### and this one intuitionistically and extensionally. -/

hol_thm UNIQUE_SKOLEM_THM := prove
 (hol!`!P. (!x:A. ?!y:B. P x y) <=> (?!f. !x. P x (f x))`,
  GEN_TAC THEN REWRITE_TAC [EXISTS_UNIQUE_THM, SKOLEM_THM, FORALL_AND_THM] THEN
  EQ_TAC THEN DISCH_THEN (CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC [] THENL
   [REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC [FUN_EQ_THM] THEN
    X_GEN_TAC hol!`x:A` THEN FIRST_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC hol!`x:A` THEN ASM_REWRITE_TAC [],
    MAP_EVERY X_GEN_TAC [hol!`x:A`, hol!`y1:B`, hol!`y2:B`] THEN STRIP_TAC THEN
    FIRST_ASSUM (X_CHOOSE_TAC hol!`f:A->B`) THEN
    SUBGOAL_THEN hol!`(\z. if z = x then y1 else (f:A->B) z) =
                  (\z. if z = x then y2 else (f:A->B) z)` MP_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN
      REPEAT STRIP_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC [],
      DISCH_THEN (MP_TAC ∘ C AP_THM hol!`x:A`) THEN REWRITE_TAC []]])

/-! ### Extend default congruences for contextual rewriting. -/

hol_thm basic_congs.COND_CONG := TAUT hol!`(g = g') ==>
        (g' ==> (t = t')) ==>
        (~g' ==> (e = e')) ==>
        ((if g then t else e) = (if g' then t' else e'))`

hol_step extend_basic_congs [basic_congs.COND_CONG]

hol_thm basic_rewrites.COND_EQ_CLAUSE := prove
 (hol!`(if x = x then y else z) = y`,
  REWRITE_TAC [])

hol_step extend_basic_rewrites [basic_rewrites.COND_EQ_CLAUSE]

/-! ### We can now treat "bool" as an enumerated type for some purposes. -/

hol_thm bool_INDUCT := prove
 (hol!`!P. P F /\ P T ==> !x. P x`,
  REPEAT STRIP_TAC THEN DISJ_CASES_TAC (SPEC hol!`x:bool` BOOL_CASES_AX) THEN
  ASM_REWRITE_TAC [])

hol_thm bool_RECURSION := prove
 (hol!`!a b:A. ?f. f F = a /\ f T = b`,
  REPEAT GEN_TAC THEN EXISTS_TAC hol!`\x. if x then b:A else a` THEN
  REWRITE_TAC [])

hol_step do
  let entry := ("bool", 2, ← bool_INDUCT, ← bool_RECURSION)
  modify fun st => { st with inductive_type_store := [entry] }

hol_load loadClassMl

end HOL
