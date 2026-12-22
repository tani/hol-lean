import HOL.Proof.Simp
/-
Additional theorems, mainly about quantifiers, and additional tactics: `theorems.ml` of
HOL Light (John Harrison, University of Cambridge Computer Laboratory; copyright
University of Cambridge 1998, John Harrison 1998-2007, Marco Maggesi 2012; see its
LICENSE).
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq

/-! ### More stuff about equality. -/

hol_thm EQ_REFL := prove
 (hol!`!x:A. x = x`,
  GEN_TAC THEN REFL_TAC)

hol_thm REFL_CLAUSE := prove
 (hol!`!x:A. (x = x) <=> T`,
  GEN_TAC THEN MATCH_ACCEPT_TAC (EQT_INTRO (SPEC_ALL EQ_REFL)))

hol_thm EQ_SYM := prove
 (hol!`!(x:A) y. (x = y) ==> (y = x)`,
  REPEAT GEN_TAC THEN DISCH_THEN (ACCEPT_TAC ∘ SYM))

hol_thm EQ_SYM_EQ := prove
 (hol!`!(x:A) y. (x = y) <=> (y = x)`,
  REPEAT GEN_TAC THEN EQ_TAC THEN MATCH_ACCEPT_TAC EQ_SYM)

hol_thm EQ_TRANS := prove
 (hol!`!(x:A) y z. (x = y) /\ (y = z) ==> (x = z)`,
  REPEAT STRIP_TAC THEN PURE_ASM_REWRITE_TAC [] THEN REFL_TAC)

/-! ### The following is a common special case of ordered rewriting. -/

/-- `AC acsuite` proves equations by rewriting with associativity, commutativity and
idempotence.  Upstream it is not called a conversion, but it is applied to terms. -/
def AC (acsuite : HolM Thm) : Conv := do
  let conv ← PURE_REWRITE_CONV [acsuite, REFL_CLAUSE]
  return fun tm => EQT_ELIM (conv tm)

/-! ### A couple of theorems about beta reduction. -/

hol_thm BETA_THM := prove
 (hol!`!(f:A->B) y. (\x. (f:A->B) x) y = f y`,
  REPEAT GEN_TAC THEN BETA_TAC THEN REFL_TAC)

hol_thm ABS_SIMP := prove
 (hol!`!(t1:A) (t2:B). (\x. t1) t2 = t1`,
  REPEAT GEN_TAC THEN REWRITE_TAC [BETA_THM, REFL_CLAUSE])

/-! ### A few "big name" intuitionistic tautologies. -/

hol_thm CONJ_ASSOC := prove
 (hol!`!t1 t2 t3. t1 /\ t2 /\ t3 <=> (t1 /\ t2) /\ t3`,
  ITAUT_TAC)

hol_thm CONJ_SYM := prove
 (hol!`!t1 t2. t1 /\ t2 <=> t2 /\ t1`,
  ITAUT_TAC)

hol_thm CONJ_ACI := prove
 (hol!`(p /\ q <=> q /\ p) /\
   ((p /\ q) /\ r <=> p /\ (q /\ r)) /\
   (p /\ (q /\ r) <=> q /\ (p /\ r)) /\
   (p /\ p <=> p) /\
   (p /\ (p /\ q) <=> p /\ q)`,
  ITAUT_TAC)

hol_thm DISJ_ASSOC := prove
 (hol!`!t1 t2 t3. t1 \/ t2 \/ t3 <=> (t1 \/ t2) \/ t3`,
  ITAUT_TAC)

hol_thm DISJ_SYM := prove
 (hol!`!t1 t2. t1 \/ t2 <=> t2 \/ t1`,
  ITAUT_TAC)

hol_thm DISJ_ACI := prove
 (hol!`(p \/ q <=> q \/ p) /\
   ((p \/ q) \/ r <=> p \/ (q \/ r)) /\
   (p \/ (q \/ r) <=> q \/ (p \/ r)) /\
   (p \/ p <=> p) /\
   (p \/ (p \/ q) <=> p \/ q)`,
  ITAUT_TAC)

hol_thm IMP_CONJ := prove
 (hol!`p /\ q ==> r <=> p ==> q ==> r`,
  ITAUT_TAC)

hol_thm IMP_IMP := GSYM IMP_CONJ

hol_thm IMP_CONJ_ALT := prove
 (hol!`p /\ q ==> r <=> q ==> p ==> r`,
  ITAUT_TAC)

/-! ### A couple of "distribution" tautologies are useful. -/

hol_thm LEFT_OR_DISTRIB := prove
 (hol!`!p q r. p /\ (q \/ r) <=> p /\ q \/ p /\ r`,
  ITAUT_TAC)

hol_thm RIGHT_OR_DISTRIB := prove
 (hol!`!p q r. (p \/ q) /\ r <=> p /\ r \/ q /\ r`,
  ITAUT_TAC)

/-! ### Degenerate cases of quantifiers. -/

hol_thm FORALL_SIMP := prove
 (hol!`!t. (!x:A. t) = t`,
  ITAUT_TAC)

hol_thm EXISTS_SIMP := prove
 (hol!`!t. (?x:A. t) = t`,
  ITAUT_TAC)

/-! ### I also use this a lot (as a prelude to congruence reasoning). -/

hol_thm EQ_IMP := ITAUT hol!`(a <=> b) ==> a ==> b`

/-! ### Start building up the basic rewrites; we add a few more later. -/

hol_thm EQ_CLAUSES := prove
 (hol!`!t. ((T <=> t) <=> t) /\ ((t <=> T) <=> t) /\
       ((F <=> t) <=> ~t) /\ ((t <=> F) <=> ~t)`,
  ITAUT_TAC)

hol_thm NOT_CLAUSES_WEAK := prove
 (hol!`(~T <=> F) /\ (~F <=> T)`,
  ITAUT_TAC)

hol_thm AND_CLAUSES := prove
 (hol!`!t. (T /\ t <=> t) /\ (t /\ T <=> t) /\ (F /\ t <=> F) /\
       (t /\ F <=> F) /\ (t /\ t <=> t)`,
  ITAUT_TAC)

hol_thm OR_CLAUSES := prove
 (hol!`!t. (T \/ t <=> T) /\ (t \/ T <=> T) /\ (F \/ t <=> t) /\
       (t \/ F <=> t) /\ (t \/ t <=> t)`,
  ITAUT_TAC)

hol_thm IMP_CLAUSES := prove
 (hol!`!t. (T ==> t <=> t) /\ (t ==> T <=> T) /\ (F ==> t <=> T) /\
       (t ==> t <=> T) /\ (t ==> F <=> ~t)`,
  ITAUT_TAC)

hol_thm basic_rewrites.IMP_EQ_CLAUSE := prove
 (hol!`((x = x) ==> p) <=> p`,
  REWRITE_TAC [EQT_INTRO (SPEC_ALL EQ_REFL), IMP_CLAUSES])

hol_step extend_basic_rewrites
  [REFL_CLAUSE,
   EQ_CLAUSES,
   NOT_CLAUSES_WEAK,
   AND_CLAUSES,
   OR_CLAUSES,
   IMP_CLAUSES,
   FORALL_SIMP,
   EXISTS_SIMP,
   BETA_THM,
   basic_rewrites.IMP_EQ_CLAUSE]

hol_step extend_basic_congs
  [ITAUT hol!`(p <=> p') ==> (p' ==> (q <=> q')) ==> (p ==> q <=> p' ==> q')`]

/-! ### Rewrite rule for unique existence. -/

hol_thm EXISTS_UNIQUE_THM := prove
 (hol!`!P. (?!x:A. P x) <=> (?x. P x) /\ (!x x'. P x /\ P x' ==> (x = x'))`,
  GEN_TAC THEN REWRITE_TAC [EXISTS_UNIQUE_DEF])

/-! ### Trivial instances of existence. -/

hol_thm EXISTS_REFL := prove
 (hol!`!a:A. ?x. x = a`,
  GEN_TAC THEN EXISTS_TAC hol!`a:A` THEN REFL_TAC)

hol_thm EXISTS_UNIQUE_REFL := prove
 (hol!`!a:A. ?!x. x = a`,
  GEN_TAC THEN REWRITE_TAC [EXISTS_UNIQUE_THM] THEN
  REPEAT (EQ_TAC ORELSE STRIP_TAC) THENL
   [EXISTS_TAC hol!`a:A`, ASM_REWRITE_TAC []] THEN
  REFL_TAC)

/-! ### Unwinding. -/

hol_thm UNWIND_THM1 := prove
 (hol!`!P (a:A). (?x. a = x /\ P x) <=> P a`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN (CHOOSE_THEN (CONJUNCTS_THEN2 SUBST1_TAC ACCEPT_TAC)),
    DISCH_TAC THEN EXISTS_TAC hol!`a:A` THEN
    CONJ_TAC THEN TRY (FIRST_ASSUM MATCH_ACCEPT_TAC) THEN
    REFL_TAC])

hol_thm UNWIND_THM2 := prove
 (hol!`!P (a:A). (?x. x = a /\ P x) <=> P a`,
  REPEAT GEN_TAC THEN CONV_TAC (LAND_CONV (ONCE_DEPTH_CONV SYM_CONV)) THEN
  MATCH_ACCEPT_TAC UNWIND_THM1)

hol_thm FORALL_UNWIND_THM2 := prove
 (hol!`!P (a:A). (!x. x = a ==> P x) <=> P a`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN (MP_TAC ∘ SPEC hol!`a:A`) THEN REWRITE_TAC [],
    DISCH_TAC THEN GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC []])

hol_thm FORALL_UNWIND_THM1 := prove
 (hol!`!P (a:A). (!x. a = x ==> P x) <=> P a`,
  REPEAT GEN_TAC THEN CONV_TAC (LAND_CONV (ONCE_DEPTH_CONV SYM_CONV)) THEN
  MATCH_ACCEPT_TAC FORALL_UNWIND_THM2)

/-! ### Permuting quantifiers. -/

hol_thm SWAP_FORALL_THM := prove
 (hol!`!P:A->B->bool. (!x y. P x y) <=> (!y x. P x y)`,
  ITAUT_TAC)

hol_thm SWAP_EXISTS_THM := prove
 (hol!`!P:A->B->bool. (?x y. P x y) <=> (?y x. P x y)`,
  ITAUT_TAC)

/-! ### Universal quantifier and conjunction. -/

hol_thm FORALL_AND_THM := prove
 (hol!`!P Q. (!x:A. P x /\ Q x) <=> (!x. P x) /\ (!x. Q x)`,
  ITAUT_TAC)

hol_thm AND_FORALL_THM := prove
 (hol!`!P Q. (!x. P x) /\ (!x. Q x) <=> (!x:A. P x /\ Q x)`,
  ITAUT_TAC)

hol_thm LEFT_AND_FORALL_THM := prove
 (hol!`!P Q. (!x:A. P x) /\ Q <=> (!x:A. P x /\ Q)`,
  ITAUT_TAC)

hol_thm RIGHT_AND_FORALL_THM := prove
 (hol!`!P Q. P /\ (!x:A. Q x) <=> (!x. P /\ Q x)`,
  ITAUT_TAC)

/-! ### Existential quantifier and disjunction. -/

hol_thm EXISTS_OR_THM := prove
 (hol!`!P Q. (?x:A. P x \/ Q x) <=> (?x. P x) \/ (?x. Q x)`,
  ITAUT_TAC)

hol_thm OR_EXISTS_THM := prove
 (hol!`!P Q. (?x. P x) \/ (?x. Q x) <=> (?x:A. P x \/ Q x)`,
  ITAUT_TAC)

hol_thm LEFT_OR_EXISTS_THM := prove
 (hol!`!P Q. (?x. P x) \/ Q <=> (?x:A. P x \/ Q)`,
  ITAUT_TAC)

hol_thm RIGHT_OR_EXISTS_THM := prove
 (hol!`!P Q. P \/ (?x. Q x) <=> (?x:A. P \/ Q x)`,
  ITAUT_TAC)

/-! ### Existential quantifier and conjunction. -/

hol_thm LEFT_EXISTS_AND_THM := prove
 (hol!`!P Q. (?x:A. P x /\ Q) <=> (?x:A. P x) /\ Q`,
  ITAUT_TAC)

hol_thm RIGHT_EXISTS_AND_THM := prove
 (hol!`!P Q. (?x:A. P /\ Q x) <=> P /\ (?x:A. Q x)`,
  ITAUT_TAC)

hol_thm TRIV_EXISTS_AND_THM := prove
 (hol!`!P Q. (?x:A. P /\ Q) <=> (?x:A. P) /\ (?x:A. Q)`,
  ITAUT_TAC)

hol_thm LEFT_AND_EXISTS_THM := prove
 (hol!`!P Q. (?x:A. P x) /\ Q <=> (?x:A. P x /\ Q)`,
  ITAUT_TAC)

hol_thm RIGHT_AND_EXISTS_THM := prove
 (hol!`!P Q. P /\ (?x:A. Q x) <=> (?x:A. P /\ Q x)`,
  ITAUT_TAC)

hol_thm TRIV_AND_EXISTS_THM := prove
 (hol!`!P Q. (?x:A. P) /\ (?x:A. Q) <=> (?x:A. P /\ Q)`,
  ITAUT_TAC)

/-! ### Only trivial instances of universal quantifier and disjunction. -/

hol_thm TRIV_FORALL_OR_THM := prove
 (hol!`!P Q. (!x:A. P \/ Q) <=> (!x:A. P) \/ (!x:A. Q)`,
  ITAUT_TAC)

hol_thm TRIV_OR_FORALL_THM := prove
 (hol!`!P Q. (!x:A. P) \/ (!x:A. Q) <=> (!x:A. P \/ Q)`,
  ITAUT_TAC)

/-! ### Implication and quantifiers. -/

hol_thm RIGHT_IMP_FORALL_THM := prove
 (hol!`!P Q. (P ==> !x:A. Q x) <=> (!x. P ==> Q x)`,
  ITAUT_TAC)

hol_thm RIGHT_FORALL_IMP_THM := prove
 (hol!`!P Q. (!x. P ==> Q x) <=> (P ==> !x:A. Q x)`,
  ITAUT_TAC)

hol_thm LEFT_IMP_EXISTS_THM := prove
 (hol!`!P Q. ((?x:A. P x) ==> Q) <=> (!x. P x ==> Q)`,
  ITAUT_TAC)

hol_thm LEFT_FORALL_IMP_THM := prove
 (hol!`!P Q. (!x. P x ==> Q) <=> ((?x:A. P x) ==> Q)`,
  ITAUT_TAC)

hol_thm TRIV_FORALL_IMP_THM := prove
 (hol!`!P Q. (!x:A. P ==> Q) <=> ((?x:A. P) ==> (!x:A. Q))`,
  ITAUT_TAC)

hol_thm TRIV_EXISTS_IMP_THM := prove
 (hol!`!P Q. (?x:A. P ==> Q) <=> ((!x:A. P) ==> (?x:A. Q))`,
  ITAUT_TAC)

/-! ### Monotonicity theorems for logical operations w.r.t. implication. -/

hol_thm MONO_AND := ITAUT hol!`(A ==> B) /\ (C ==> D) ==> (A /\ C ==> B /\ D)`

hol_thm MONO_OR := ITAUT hol!`(A ==> B) /\ (C ==> D) ==> (A \/ C ==> B \/ D)`

hol_thm MONO_IMP := ITAUT hol!`(B ==> A) /\ (C ==> D) ==> ((A ==> C) ==> (B ==> D))`

hol_thm MONO_NOT := ITAUT hol!`(B ==> A) ==> (~A ==> ~B)`

hol_thm MONO_FORALL := prove
 (hol!`(!x:A. P x ==> Q x) ==> ((!x. P x) ==> (!x. Q x))`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC [])

hol_thm MONO_EXISTS := prove
 (hol!`(!x:A. P x ==> Q x) ==> ((?x. P x) ==> (?x. Q x))`,
  DISCH_TAC THEN DISCH_THEN (X_CHOOSE_TAC hol!`x:A`) THEN
  EXISTS_TAC hol!`x:A` THEN FIRST_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC [])

/-! ### A generic "without loss of generality" lemma for symmetry. -/

hol_thm WLOG_RELATION := prove
 (hol!`!R P. (!x y. P x y ==> P y x) /\
         (!x y. R x y \/ R y x) /\
         (!x y. R x y ==> P x y)
         ==> !x y:A. P x y`,
  REPEAT GEN_TAC THEN DISCH_THEN
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  REPEAT (MATCH_MP_TAC MONO_FORALL THEN GEN_TAC) THEN
  STRIP_TAC THEN ASM_SIMP_TAC [])

/-! ### Alternative versions of unique existence. -/

hol_thm EXISTS_UNIQUE_ALT := prove
 (hol!`!P:A->bool. (?!x. P x) <=> (?x. !y. P y <=> (x = y))`,
  GEN_TAC THEN REWRITE_TAC [EXISTS_UNIQUE_THM] THEN EQ_TAC THENL
   [DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC hol!`x:A`) ASSUME_TAC) THEN
    EXISTS_TAC hol!`x:A` THEN GEN_TAC THEN EQ_TAC THENL
     [DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [],
      DISCH_THEN (SUBST1_TAC ∘ SYM) THEN FIRST_ASSUM MATCH_ACCEPT_TAC],
    DISCH_THEN (X_CHOOSE_TAC hol!`x:A`) THEN
    ASM_REWRITE_TAC [GSYM EXISTS_REFL] THEN REPEAT GEN_TAC THEN
    DISCH_THEN (CONJUNCTS_THEN (SUBST1_TAC ∘ SYM)) THEN REFL_TAC])

hol_thm EXISTS_UNIQUE := prove
 (hol!`!P:A->bool. (?!x. P x) <=> (?x. P x /\ !y. P y ==> (y = x))`,
  GEN_TAC THEN REWRITE_TAC [EXISTS_UNIQUE_ALT] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV ∘ BINDER_CONV)
   [ITAUT hol!`(a <=> b) <=> (a ==> b) /\ (b ==> a)`] THEN
  GEN_REWRITE_TAC (LAND_CONV ∘ ONCE_DEPTH_CONV) [EQ_SYM_EQ] THEN
  REWRITE_TAC [FORALL_AND_THM] THEN SIMP_TAC [] THEN
  REWRITE_TAC [LEFT_FORALL_IMP_THM, EXISTS_REFL] THEN
  REWRITE_TAC [CONJ_ACI])

/-! ### DESTRUCT_TAC, FIX_TAC, INTRO_TAC and HYP_TAC, giving more brief and elegant ways of
naming introduced variables and assumptions (from Marco Maggesi) -/

namespace Intro
open Parse

/-- Like `GEN_TAC` but fails instead of generating a primed variant when the variable
occurs free in the context. -/
def PURE_GEN_TAC : Tactic := return fun gl => withFailure "PURE_GEN_TAC" do
  let (x, _) ← dest_forall gl.2
  if mem x (goal_frees gl) then fail else (← X_GEN_TAC x) gl

/-- Like `X_GEN_TAC` but needs only the name of the variable, not the type. -/
def NAME_GEN_TAC (s : String) : Tactic := return fun gl => do
  let ty := type_of (← dest_forall gl.2).1
  (← X_GEN_TAC (mk_var (s, ty))) gl

def OBTAIN_THEN (v : String) : Thm_tactical := fun ttac th => do
  let th ← th
  let ty := type_of (← dest_exists (concl th)).1
  X_CHOOSE_THEN (mk_var (v, ty)) ttac th

def CONJ_LIST_TAC (l : List Tactic) : Tactic := do
  (← end_itlist (fun t1 t2 => CONJ_TAC THENL [t1, t2]) l)

def NUM_DISJ_TAC (n : Nat) : Tactic :=
  if n = 0 then failwith "NUM_DISJ_TAC" else
  REPLICATE_TAC (n - 1) DISJ2_TAC THEN REPEAT DISJ1_TAC

partial def NAME_PULL_FORALL_CONV (s : String) : Conv := do
  let SWAP_FORALL_CONV ← REWR_CONV SWAP_FORALL_THM
  let AND_FORALL_CONV ← GEN_REWRITE_CONV I [AND_FORALL_THM]
  let RIGHT_IMP_FORALL_CONV ← GEN_REWRITE_CONV I [RIGHT_IMP_FORALL_THM]
  let rec PULL_FORALL (tm : Term) : HolM Thm := do
    if is_forall tm then
      if (← dest_var (← dest_forall tm).1).1 == s then REFL tm else
      (← BINDER_CONV PULL_FORALL THENC SWAP_FORALL_CONV) tm
    else if is_imp tm then (← RAND_CONV PULL_FORALL THENC RIGHT_IMP_FORALL_CONV) tm
    else if is_conj tm then (← BINOP_CONV PULL_FORALL THENC AND_FORALL_CONV) tm
    else fail
  return PULL_FORALL

def pa_label : P String := ident isalnum
def pa_var : P String := ident fun s => s.front?.any CharClass.isalpha
def atleast1 {α : Type} (p : P α) : P (List α) := return (← p) :: (← many p)

def fix_tac : P Tactic := do
  let fix_var (v : String) : Tactic := CONV_TAC (NAME_PULL_FORALL_CONV v) THEN PURE_GEN_TAC
  let pa_rename : P Tactic := do
    res "["
    let u ← pa_var
    let oname ← possibly (do idt "/"; pa_var)
    res "]"
    return match oname with
      | some v => CONV_TAC (NAME_PULL_FORALL_CONV v) THEN NAME_GEN_TAC u
      | none => NAME_GEN_TAC u
  let tac := EVERY (← many (pa_rename <|> fix_var <$> pa_var))
  match ← possibly (idt "*") with
  | none => return tac
  | some _ => return tac THEN REPEAT GEN_TAC

mutual

partial def destruct_tac : P Thm_tactic := do
  let cs ← listof conj (res "|") "Disjunction"
  return fun th => do (← end_itlist DISJ_CASES_THEN2 cs) th

partial def conj : P Thm_tactic := do
  let cs ← atleast1 atom
  return fun th => do (← end_itlist CONJUNCTS_THEN2 cs) th

partial def atom : P Thm_tactic := obtain_ <|> label <|> paren

partial def obtain_ : P Thm_tactic := do
  idt "@"
  let vs ← atleast1 pa_var
  res "."
  return EVERY_TCL (vs.map OBTAIN_THEN) (← destruct_tac)

partial def label : P Thm_tactic := do
  match ← ident fun _ => true with
  | "_" => return fun _ => ALL_TAC
  | "+" => return MP_TAC
  | s => if isalnum s then return LABEL_TAC s else noparse

partial def paren : P Thm_tactic := do
  res "("
  let t ← destruct_tac
  res ")"
  return t

end

def number : P Nat := do
  match num_of_string (← ident fun _ => true) with
  | some n => if 1 ≤ n then return n else noparse
  | none => noparse

mutual

partial def pa_intro : P Tactic := do
  let pa_fix : P Tactic := do idt "!"; fix_tac
  let pa_dest : P Tactic := do return DISCH_THEN (← destruct_tac)
  let pre ← listof (pa_fix <|> pa_dest) (res ";") "Prefix intro pattern" <|> pure []
  let post ← possibly (pa_conj <|> pa_disj)
  return EVERY (pre ++ post.toList)

partial def pa_conj : P Tactic := do
  res "{"
  let l ← listof pa_intro (idt "&") "Intro pattern"
  res "}"
  return CONJ_LIST_TAC l

partial def pa_disj : P Tactic := do
  idt "#"
  let tac := NUM_DISJ_TAC (← number)
  return tac THEN (← pa_intro)

end

def hyp_tac (rule : HolM Thm → HolM Thm) : P Tactic := do
  let lbl ← pa_label
  let action : P (Thm_tactic → Tactic) :=
    (do res ":"; return REMOVE_THEN lbl) <|> (do res "->"; return USE_THEN lbl)
  match ← possibly (do return ((← action), (← destruct_tac))) with
  | some (action, tac) => return action (tac ∘ rule)
  | none => return REMOVE_THEN lbl (LABEL_TAC lbl ∘ rule)

end Intro

def DESTRUCT_TAC (s : String) : Thm_tactic := fun th => do
  let tac ← Parse.runAll (Parse.expected "Destruct pattern expected" Intro.destruct_tac) (← lex s)
    "Garbage after destruct pattern"
  tac th

def FIX_TAC (s : String) : Tactic := do
  (← Parse.runAll Intro.fix_tac (← lex s) "FIX_TAC: invalid pattern")

def INTRO_TAC (s : String) : Tactic := do
  (← Parse.runAll (Parse.expected "Introduction pattern expected" Intro.pa_intro) (← lex s)
    "Garbage after intro pattern")

def HYP_TAC (s : String) (rule : HolM Thm → HolM Thm) : Tactic := do
  (← Parse.runAll (Intro.hyp_tac rule) (← lex s) "HYP_TAC: invalid pattern")

def CLAIM_TAC (s : String) (tm : HolM Term) : Tactic := SUBGOAL_THEN tm (DESTRUCT_TAC s)

hol_load loadTheoremsMl

end HOL
