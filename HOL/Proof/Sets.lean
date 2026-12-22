import HOL.Proof.Int_num
/-
Very basic set theory, using predicates as sets: the first part of `sets.ml` of HOL Light (John Harrison, University of Cambridge
Computer Laboratory; copyright University of Cambridge 1998, John Harrison 1998-2016, Marco Maggesi
2012-2017, Andrea Gabrielli 2012-2017; see its LICENSE),
up to finiteness: the operations on sets, unions and intersections, images, the tactic `SET_TAC` and
the rule `SET_RULE`.

All theorems of upstream's file are in this file and in `Sets_card.lean`, `Sets_prod.lean` and
`Sets_sup.lean`, in upstream's order, with its statements and proofs.  The syntax of sets,
`{x | P x}`, `{1, 2}` and `(:A)`, is part of the parser and the printer.
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq

/-! ### Infix symbols for set operations. -/

hol_step do
  parse_as_infix ("IN", (11, "right"))
  parse_as_infix ("SUBSET", (12, "right"))
  parse_as_infix ("PSUBSET", (12, "right"))
  parse_as_infix ("INTER", (20, "right"))
  parse_as_infix ("UNION", (16, "right"))
  parse_as_infix ("DIFF", (18, "left"))
  parse_as_infix ("INSERT", (21, "right"))
  parse_as_infix ("DELETE", (21, "left"))
  parse_as_infix ("HAS_SIZE", (12, "right"))
  parse_as_infix ("<=_c", (12, "right"))
  parse_as_infix ("<_c", (12, "right"))
  parse_as_infix (">=_c", (12, "right"))
  parse_as_infix (">_c", (12, "right"))
  parse_as_infix ("=_c", (12, "right"))

/-! ### Set membership. -/

hol_thm IN := new_definition
  hol!`!P:A->bool. !x. x IN P <=> P x`

/-! ### Axiom of extensionality in this framework. -/

hol_thm EXTENSION := prove
 (hol!`!s t. (s = t) <=> !x:A. x IN s <=> x IN t`,
  REWRITE_TAC [IN, FUN_EQ_THM])

/-! ### General specification. -/

hol_thm GSPEC := new_definition
  hol!`GSPEC (p:A->bool) = p`

hol_thm SETSPEC := new_definition
  hol!`SETSPEC (v:A) P t <=> P /\ (v = t)`

/-! ### Rewrite rule for eliminating set-comprehension membership assertions. -/

hol_thm IN_ELIM_THM := prove
 (hol!`(!P x:A. x IN GSPEC (\v. P (SETSPEC v)) <=> P (\p t. p /\ (x = t))) /\
   (!p x:A. x IN GSPEC (\v. ?y. SETSPEC v (p y) y) <=> p x) /\
   (!P x:A. GSPEC (\v. P (SETSPEC v)) x <=> P (\p t. p /\ (x = t))) /\
   (!p x:A. GSPEC (\v. ?y. SETSPEC v (p y) y) x <=> p x) /\
   (!p x:A. x IN (\y. p y) <=> p x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC [IN, GSPEC] THEN
  TRY (AP_TERM_TAC THEN REWRITE_TAC [FUN_EQ_THM]) THEN
  REWRITE_TAC [SETSPEC] THEN MESON_TAC [])

/-! ### These two definitions are needed first, for the parsing of enumerations. -/

hol_thm EMPTY := new_definition
  hol!`EMPTY = (\x:A. F)`

hol_thm INSERT_DEF := new_definition
  hol!`x INSERT s = \y:A. y IN s \/ (y = x)`

/-! ### The other basic operations. -/

hol_thm UNIV := new_definition
  hol!`UNIV = (\x:A. T)`

hol_thm UNION := new_definition
  hol!`s UNION t = {x:A | x IN s \/ x IN t}`

hol_thm UNIONS := new_definition
  hol!`UNIONS s = {x:A | ?u. u IN s /\ x IN u}`

hol_thm INTER := new_definition
  hol!`s INTER t = {x:A | x IN s /\ x IN t}`

hol_thm INTERS := new_definition
  hol!`INTERS s = {x:A | !u. u IN s ==> x IN u}`

hol_thm DIFF := new_definition
  hol!`s DIFF t =  {x:A | x IN s /\ ~(x IN t)}`

hol_thm INSERT := prove
 (hol!`x INSERT s = {y:A | y IN s \/ (y = x)}`,
  REWRITE_TAC [EXTENSION, INSERT_DEF, IN_ELIM_THM])

hol_thm DELETE := new_definition
  hol!`s DELETE x = {y:A | y IN s /\ ~(y = x)}`

/-! ### Other basic predicates. -/

hol_thm SUBSET := new_definition
  hol!`s SUBSET t <=> !x:A. x IN s ==> x IN t`

hol_thm PSUBSET := new_definition
  hol!`(s:A->bool) PSUBSET t <=> s SUBSET t /\ ~(s = t)`

hol_thm DISJOINT := new_definition
  hol!`DISJOINT (s:A->bool) t <=> (s INTER t = EMPTY)`

hol_thm SING := new_definition
  hol!`SING s = ?x:A. s = {x}`

/-! ### Finiteness. -/

hol_thm (FINITE_RULES, FINITE_INDUCT, FINITE_CASES) :=
  new_inductive_definition
    hol!`FINITE (EMPTY:A->bool) /\
     !(x:A) s. FINITE s ==> FINITE (x INSERT s)`

hol_thm INFINITE := new_definition
  hol!`INFINITE (s:A->bool) <=> ~(FINITE s)`

/-! ### Stuff concerned with functions. -/

hol_thm IMAGE := new_definition
  hol!`IMAGE (f:A->B) s = { y | ?x. x IN s /\ (y = f x)}`

hol_thm INJ := new_definition
  hol!`INJ (f:A->B) s t <=>
     (!x. x IN s ==> (f x) IN t) /\
     (!x y. x IN s /\ y IN s /\ (f x = f y) ==> (x = y))`

hol_thm SURJ := new_definition
  hol!`SURJ (f:A->B) s t <=>
     (!x. x IN s ==> (f x) IN t) /\
     (!x. (x IN t) ==> ?y. y IN s /\ (f y = x))`

hol_thm BIJ := new_definition
  hol!`BIJ (f:A->B) s t <=> INJ f s t /\ SURJ f s t`

/-! ### Another funny thing. -/

hol_thm CHOICE := new_definition
  hol!`CHOICE s = @x:A. x IN s`

hol_thm REST := new_definition
  hol!`REST (s:A->bool) = s DELETE (CHOICE s)`

/-! ### Basic membership properties. -/

hol_thm NOT_IN_EMPTY := prove
 (hol!`!x:A. ~(x IN EMPTY)`,
  REWRITE_TAC [IN, EMPTY])

hol_thm IN_UNIV := prove
 (hol!`!x:A. x IN UNIV`,
  REWRITE_TAC [UNIV, IN])

hol_thm IN_UNION := prove
 (hol!`!s t (x:A). x IN (s UNION t) <=> x IN s \/ x IN t`,
  REWRITE_TAC [IN_ELIM_THM, UNION])

hol_thm IN_UNIONS := prove
 (hol!`!s (x:A). x IN (UNIONS s) <=> ?t. t IN s /\ x IN t`,
  REWRITE_TAC [IN_ELIM_THM, UNIONS])

hol_thm IN_INTER := prove
 (hol!`!s t (x:A). x IN (s INTER t) <=> x IN s /\ x IN t`,
  REWRITE_TAC [IN_ELIM_THM, INTER])

hol_thm IN_INTERS := prove
 (hol!`!s (x:A). x IN (INTERS s) <=> !t. t IN s ==> x IN t`,
  REWRITE_TAC [IN_ELIM_THM, INTERS])

hol_thm IN_DIFF := prove
 (hol!`!(s:A->bool) t x. x IN (s DIFF t) <=> x IN s /\ ~(x IN t)`,
  REWRITE_TAC [IN_ELIM_THM, DIFF])

hol_thm IN_INSERT := prove
 (hol!`!x:A. !y s. x IN (y INSERT s) <=> (x = y) \/ x IN s`,
  ONCE_REWRITE_TAC [DISJ_SYM] THEN REWRITE_TAC [IN_ELIM_THM, INSERT])

hol_thm IN_DELETE := prove
 (hol!`!s. !x:A. !y. x IN (s DELETE y) <=> x IN s /\ ~(x = y)`,
  REWRITE_TAC [IN_ELIM_THM, DELETE])

/-! ### Sets for the SMT rule: membership of a set given by an abstraction is
simplified away, and the facts above are lemmas for it to instantiate. -/

hol_step extend_smt_rewrites [IN_ELIM_THM]

hol_step extend_smt_lemmas
 [EXTENSION, SUBSET, NOT_IN_EMPTY, IN_UNIV, IN_INSERT, IN_DELETE, IN_UNION,
  IN_INTER, IN_DIFF]

hol_thm IN_SING := prove
 (hol!`!x y. x IN {y:A} <=> (x = y)`,
  REWRITE_TAC [IN_INSERT, NOT_IN_EMPTY])

hol_thm IN_IMAGE := prove
 (hol!`!y:B. !s f. (y IN (IMAGE f s)) <=> ?x:A. (y = f x) /\ x IN s`,
  ONCE_REWRITE_TAC [CONJ_SYM] THEN REWRITE_TAC [IN_ELIM_THM, IMAGE])

hol_thm IN_REST := prove
 (hol!`!x:A. !s. x IN (REST s) <=> x IN s /\ ~(x = CHOICE s)`,
  REWRITE_TAC [REST, IN_DELETE])

hol_thm FORALL_IN_INSERT := prove
 (hol!`!P a s. (!x:A. x IN (a INSERT s) ==> P x) <=> P a /\ (!x. x IN s ==> P x)`,
  REWRITE_TAC [IN_INSERT] THEN MESON_TAC [])

hol_thm EXISTS_IN_INSERT := prove
 (hol!`!P a s. (?x:A. x IN (a INSERT s) /\ P x) <=> P a \/ ?x. x IN s /\ P x`,
  REWRITE_TAC [IN_INSERT] THEN MESON_TAC [])

hol_thm FORALL_IN_UNION := prove
 (hol!`!P s t:A->bool.
        (!x. x IN s UNION t ==> P x) <=>
        (!x. x IN s ==> P x) /\ (!x. x IN t ==> P x)`,
  REWRITE_TAC [IN_UNION] THEN MESON_TAC [])

hol_thm EXISTS_IN_UNION := prove
 (hol!`!P s t:A->bool.
        (?x. x IN s UNION t /\ P x) <=>
        (?x. x IN s /\ P x) \/ (?x. x IN t /\ P x)`,
  REWRITE_TAC [IN_UNION] THEN MESON_TAC [])

hol_thm FORALL_IN_IMAGE := prove
 (hol!`!(f:A->B) s. (!y. y IN IMAGE f s ==> P y) <=> (!x. x IN s ==> P(f x))`,
  REWRITE_TAC [IN_IMAGE] THEN MESON_TAC [])

hol_thm EXISTS_IN_IMAGE := prove
 (hol!`!(f:A->B) s. (?y. y IN IMAGE f s /\ P y) <=> ?x. x IN s /\ P(f x)`,
  REWRITE_TAC [IN_IMAGE] THEN MESON_TAC [])

hol_thm FORALL_IN_GSPEC := prove
 (hol!`(!P Q (f:A->B). (!z. z IN {f x | P x} ==> Q z) <=> (!x. P x ==> Q(f x))) /\
   (!P Q (f:A->B->C).
        (!z. z IN {f x y | P x y} ==> Q z) <=>
        (!x y. P x y ==> Q(f x y))) /\
   (!P Q (f:A->B->C->D).
        (!z. z IN {f w x y | P w x y} ==> Q z) <=>
        (!w x y. P w x y ==> Q(f w x y))) /\
   (!P Q (f:A->B->C->D->E).
        (!z. z IN {f v w x y | P v w x y} ==> Q z) <=>
        (!v w x y. P v w x y ==> Q(f v w x y)))`,
  REWRITE_TAC [GSPEC, IN_ELIM_THM] THEN SMT_TAC [])

hol_thm EXISTS_IN_GSPEC := prove
 (hol!`(!P Q (f:A->B). (?z. z IN {f x | P x} /\ Q z) <=> (?x. P x /\ Q(f x))) /\
   (!P Q (f:A->B->C).
        (?z. z IN {f x y | P x y} /\ Q z) <=>
        (?x y. P x y /\ Q(f x y))) /\
   (!P Q (f:A->B->C->D).
        (?z. z IN {f w x y | P w x y} /\ Q z) <=>
        (?w x y. P w x y /\ Q(f w x y))) /\
   (!P Q (f:A->B->C->D->E).
        (?z. z IN {f v w x y | P v w x y} /\ Q z) <=>
        (?v w x y. P v w x y /\ Q(f v w x y)))`,
  REWRITE_TAC [GSPEC, IN_ELIM_THM] THEN SMT_TAC [])

hol_thm UNIONS_IMAGE := prove
 (hol!`!(f:A->B->bool) s. UNIONS (IMAGE f s) = {y | ?x. x IN s /\ y IN f x}`,
  REPEAT GEN_TAC THEN  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC [IN_UNIONS, IN_IMAGE, IN_ELIM_THM] THEN MESON_TAC [])

hol_thm INTERS_IMAGE := prove
 (hol!`!(f:A->B->bool) s. INTERS (IMAGE f s) = {y | !x. x IN s ==> y IN f x}`,
  REPEAT GEN_TAC THEN  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC [IN_INTERS, IN_IMAGE, IN_ELIM_THM] THEN MESON_TAC [])

hol_thm UNIONS_GSPEC := prove
 (hol!`(!P (f:A->B->bool).
        UNIONS {f x | P x} = {a | ?x. P x /\ a IN (f x)}) /\
   (!P (f:A->B->C->bool).
        UNIONS {f x y | P x y} = {a | ?x y. P x y /\ a IN (f x y)}) /\
   (!P (f:A->B->C->D->bool).
        UNIONS {f x y z | P x y z} =
        {a | ?x y z. P x y z /\ a IN (f x y z)})`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC [IN_UNIONS, IN_ELIM_THM] THEN MESON_TAC [])

hol_thm INTERS_GSPEC := prove
 (hol!`(!P (f:A->B->bool).
        INTERS {f x | P x} = {a | !x. P x ==> a IN (f x)}) /\
   (!P (f:A->B->C->bool).
        INTERS {f x y | P x y} = {a | !x y. P x y ==> a IN (f x y)}) /\
   (!P (f:A->B->C->D->bool).
        INTERS {f x y z | P x y z} =
        {a | !x y z. P x y z ==> a IN (f x y z)})`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC [IN_INTERS, IN_ELIM_THM] THEN MESON_TAC [])

/-! ### Basic property of the choice function. -/

hol_thm CHOICE_DEF := prove
 (hol!`!s:A->bool. ~(s = EMPTY) ==> (CHOICE s) IN s`,
  REWRITE_TAC [CHOICE, EXTENSION, NOT_IN_EMPTY, NOT_FORALL_THM, EXISTS_THM])

/-! ### Tactic to automate some routine set theory by reduction to FOL.
The formula that results is given first to SMT, allowed only 300 instances of quantified
formulas, which settles nearly all such goals at once; the rest are left to MESON.

As upstream, the three rewriting steps are prepared once, with the basic rewrites of this moment. -/

hol_step do
  freeze_rewrite_net "SET_TAC.1" [INTERS_IMAGE, INTERS_GSPEC, UNIONS_IMAGE, UNIONS_GSPEC] (rep := true)
  freeze_rewrite_net "SET_TAC.2" [EXTENSION, SUBSET, PSUBSET, DISJOINT, SING,
                 BIJ, INJ, SURJ] (rep := true)
  freeze_rewrite_net "SET_TAC.3" [NOT_IN_EMPTY, IN_UNIV, IN_UNION, IN_INTER, IN_DIFF, IN_INSERT,
                 IN_DELETE, IN_REST, IN_INTERS, IN_UNIONS, IN_IMAGE,
                 IN_ELIM_THM, IN] (rep := true)

/-- Reduce set theory to first order logic. -/
def SET_TAC.PRESET_CONV [BasicConvs] : Conv :=
  TOP_DEPTH_CONV (FROZEN_CONV "SET_TAC.1") THENC
  TOP_DEPTH_CONV (FROZEN_CONV "SET_TAC.2") THENC
  TOP_DEPTH_CONV (FROZEN_CONV "SET_TAC.3")

def SET_TAC.SMT_QUICK_TAC [BasicConvs] : Tactic := return fun (asl, w) => do
  (← ACCEPT_TAC (GEN_SMT 300 [] w)) (asl, w)

open SET_TAC in
def SET_TAC [BasicConvs] (ths : List (HolM Thm)) : Tactic := do
  let ths ← runAll ths
  let truth ← TRUTH
  let hard ← ths.filterM fun th => return (← CONV_RULE PRESET_CONV th).equals truth
  MAP_EVERY (fun th : Thm => MP_TAC th) ths THEN POP_ASSUM_LIST (K ALL_TAC) THEN
    REPEAT (COND_CASES_TAC THEN POP_ASSUM MP_TAC) THEN
    CONV_TAC PRESET_CONV THEN MAP_EVERY (fun th => MP_TAC th) hard THEN
    REWRITE_TAC [IN] THEN (SMT_QUICK_TAC ORELSE MESON_TAC [])

def SET_RULE [BasicConvs] (tm : HolM Term) : HolM Thm := prove (tm, SET_TAC [])

/-! ### Misc. theorems. -/

hol_thm NOT_EQUAL_SETS := prove
 (hol!`!s:A->bool. !t. ~(s = t) <=> ?x. x IN t <=> ~(x IN s)`,
  SET_TAC [])

hol_thm INSERT_RESTRICT := prove
 (hol!`!P s a:A.
        {x | x IN a INSERT s /\ P x} =
        if P a then a INSERT {x | x IN s /\ P x} else {x | x IN s /\ P x}`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM SET_TAC [])

hol_thm UNIV_1 := prove
 (hol!`(:1) = {one}`,
  SET_TAC [one])

/-! ### The empty set. -/

hol_thm MEMBER_NOT_EMPTY := prove
 (hol!`!s:A->bool. (?x. x IN s) <=> ~(s = EMPTY)`,
  SET_TAC [])

/-! ### The universal set. -/

hol_thm UNIV_NOT_EMPTY := prove
 (hol!`~(UNIV:A->bool = EMPTY)`,
  SET_TAC [])

hol_thm EMPTY_NOT_UNIV := prove
 (hol!`~(EMPTY:A->bool = UNIV)`,
  SET_TAC [])

hol_thm EQ_UNIV := prove
 (hol!`(!x:A. x IN s) <=> (s = UNIV)`,
  SET_TAC [])

/-! ### Set inclusion. -/

hol_thm SUBSET_TRANS := prove
 (hol!`!(s:A->bool) t u. s SUBSET t /\ t SUBSET u ==> s SUBSET u`,
  SET_TAC [])

hol_thm SUBSET_REFL := prove
 (hol!`!s:A->bool. s SUBSET s`,
  SET_TAC [])

hol_thm SUBSET_ANTISYM := prove
 (hol!`!(s:A->bool) t. s SUBSET t /\ t SUBSET s ==> s = t`,
  SET_TAC [])

hol_thm SUBSET_ANTISYM_EQ := prove
 (hol!`!(s:A->bool) t. s SUBSET t /\ t SUBSET s <=> s = t`,
  SET_TAC [])

hol_thm EMPTY_SUBSET := prove
 (hol!`!s:A->bool. EMPTY SUBSET s`,
  SET_TAC [])

hol_thm SUBSET_EMPTY := prove
 (hol!`!s:A->bool. s SUBSET EMPTY <=> (s = EMPTY)`,
  SET_TAC [])

hol_thm SUBSET_UNIV := prove
 (hol!`!s:A->bool. s SUBSET UNIV`,
  SET_TAC [])

hol_thm UNIV_SUBSET := prove
 (hol!`!s:A->bool. UNIV SUBSET s <=> (s = UNIV)`,
  SET_TAC [])

hol_thm SING_SUBSET := prove
 (hol!`!s x:A. {x} SUBSET s <=> x IN s`,
  SET_TAC [])

hol_thm SUBSET_RESTRICT := prove
 (hol!`!s P. {x:A | x IN s /\ P x} SUBSET s`,
  SIMP_TAC [SUBSET, IN_ELIM_THM])

/-! ### Proper subset. -/

hol_thm PSUBSET_TRANS := prove
 (hol!`!(s:A->bool) t u. s PSUBSET t /\ t PSUBSET u ==> s PSUBSET u`,
  SET_TAC [])

hol_thm PSUBSET_SUBSET_TRANS := prove
 (hol!`!(s:A->bool) t u. s PSUBSET t /\ t SUBSET u ==> s PSUBSET u`,
  SET_TAC [])

hol_thm SUBSET_PSUBSET_TRANS := prove
 (hol!`!(s:A->bool) t u. s SUBSET t /\ t PSUBSET u ==> s PSUBSET u`,
  SET_TAC [])

hol_thm PSUBSET_IRREFL := prove
 (hol!`!s:A->bool. ~(s PSUBSET s)`,
  SET_TAC [])

hol_thm NOT_PSUBSET_EMPTY := prove
 (hol!`!s:A->bool. ~(s PSUBSET EMPTY)`,
  SET_TAC [])

hol_thm NOT_UNIV_PSUBSET := prove
 (hol!`!s:A->bool. ~(UNIV PSUBSET s)`,
  SET_TAC [])

hol_thm PSUBSET_UNIV := prove
 (hol!`!s:A->bool. s PSUBSET UNIV <=> ?x. ~(x IN s)`,
  SET_TAC [])

hol_thm PSUBSET_ALT := prove
 (hol!`!s t:A->bool. s PSUBSET t <=> s SUBSET t /\ (?a. a IN t /\ ~(a IN s))`,
  REWRITE_TAC [PSUBSET] THEN SET_TAC [])

/-! ### Union. -/

hol_thm UNION_ASSOC := prove
 (hol!`!(s:A->bool) t u. (s UNION t) UNION u = s UNION (t UNION u)`,
  SET_TAC [])

hol_thm UNION_IDEMPOT := prove
 (hol!`!s:A->bool. s UNION s = s`,
  SET_TAC [])

hol_thm UNION_COMM := prove
 (hol!`!(s:A->bool) t. s UNION t = t UNION s`,
  SET_TAC [])

hol_thm SUBSET_UNION := prove
 (hol!`(!s:A->bool. !t. s SUBSET (s UNION t)) /\
   (!s:A->bool. !t. s SUBSET (t UNION s))`,
  SET_TAC [])

hol_thm SUBSET_UNION_ABSORPTION := prove
 (hol!`!s:A->bool. !t. s SUBSET t <=> (s UNION t = t)`,
  SET_TAC [])

hol_thm UNION_EMPTY := prove
 (hol!`(!s:A->bool. EMPTY UNION s = s) /\
   (!s:A->bool. s UNION EMPTY = s)`,
  SET_TAC [])

hol_thm UNION_UNIV := prove
 (hol!`(!s:A->bool. UNIV UNION s = UNIV) /\
   (!s:A->bool. s UNION UNIV = UNIV)`,
  SET_TAC [])

hol_thm EMPTY_UNION := prove
 (hol!`!s:A->bool. !t. (s UNION t = EMPTY) <=> (s = EMPTY) /\ (t = EMPTY)`,
  SET_TAC [])

hol_thm UNION_SUBSET := prove
 (hol!`!s t u:A->bool. (s UNION t) SUBSET u <=> s SUBSET u /\ t SUBSET u`,
  SET_TAC [])

hol_thm UNION_RESTRICT := prove
 (hol!`!P s t:A->bool.
        {x | x IN (s UNION t) /\ P x} =
        {x | x IN s /\ P x} UNION {x | x IN t /\ P x}`,
  SET_TAC [])

hol_thm FORALL_SUBSET_UNION := prove
 (hol!`!t u:A->bool.
        (!s. s SUBSET t UNION u ==> P s) <=>
        (!t' u'. t' SUBSET t /\ u' SUBSET u ==> P(t' UNION u'))`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC [],
    DISCH_TAC THEN X_GEN_TAC hol!`s:A->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM (MP_TAC ∘ SPECL [hol!`s INTER t:A->bool`, hol!`s INTER u:A->bool`]) THEN
    ANTS_TAC THENL [ALL_TAC, MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC] THEN
    ASM SET_TAC []])

hol_thm EXISTS_SUBSET_UNION := prove
 (hol!`!t u:A->bool.
        (?s. s SUBSET t UNION u /\ P s) <=>
        (?t' u'. t' SUBSET t /\ u' SUBSET u /\ P(t' UNION u'))`,
  REWRITE_TAC [MESON [] hol!`(?x. P x /\ Q x) <=> ~(!x. P x ==> ~Q x)`] THEN
  REWRITE_TAC [FORALL_SUBSET_UNION] THEN MESON_TAC [])

hol_thm FORALL_SUBSET_INSERT := prove
 (hol!`!a:A t. (!s. s SUBSET a INSERT t ==> P s) <=>
           (!s. s SUBSET t ==> P s /\ P (a INSERT s))`,
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC [SET_RULE hol!`a INSERT s = {a} UNION s`] THEN
  REWRITE_TAC [FORALL_SUBSET_UNION, SET_RULE
   hol!`s SUBSET {a} <=> s = {} \/ s = {a}`] THEN
  MESON_TAC [UNION_EMPTY])

hol_thm EXISTS_SUBSET_INSERT := prove
 (hol!`!a:A t. (?s. s SUBSET a INSERT t /\ P s) <=>
           (?s. s SUBSET t /\ (P s \/ P (a INSERT s)))`,
  REWRITE_TAC [MESON [] hol!`(?x. P x /\ Q x) <=> ~(!x. P x ==> ~Q x)`] THEN
  REWRITE_TAC [FORALL_SUBSET_INSERT] THEN MESON_TAC [])

/-! ### Intersection. -/

hol_thm INTER_ASSOC := prove
 (hol!`!(s:A->bool) t u. (s INTER t) INTER u = s INTER (t INTER u)`,
  SET_TAC [])

hol_thm INTER_IDEMPOT := prove
 (hol!`!s:A->bool. s INTER s = s`,
  SET_TAC [])

hol_thm INTER_COMM := prove
 (hol!`!(s:A->bool) t. s INTER t = t INTER s`,
  SET_TAC [])

hol_thm INTER_SUBSET := prove
 (hol!`(!s:A->bool. !t. (s INTER t) SUBSET s) /\
   (!s:A->bool. !t. (t INTER s) SUBSET s)`,
  SET_TAC [])

hol_thm SUBSET_INTER_ABSORPTION := prove
 (hol!`!s:A->bool. !t. s SUBSET t <=> (s INTER t = s)`,
  SET_TAC [])

hol_thm INTER_EMPTY := prove
 (hol!`(!s:A->bool. EMPTY INTER s = EMPTY) /\
   (!s:A->bool. s INTER EMPTY = EMPTY)`,
  SET_TAC [])

hol_thm INTER_UNIV := prove
 (hol!`(!s:A->bool. UNIV INTER s = s) /\
   (!s:A->bool. s INTER UNIV = s)`,
  SET_TAC [])

hol_thm SUBSET_INTER := prove
 (hol!`!s t u:A->bool. s SUBSET (t INTER u) <=> s SUBSET t /\ s SUBSET u`,
  SET_TAC [])

hol_thm INTER_RESTRICT := prove
 (hol!`!P s (t:A->bool).
        {x | x IN (s INTER t) /\ P x} =
        {x | x IN s /\ P x} INTER {x | x IN t /\ P x}`,
  SET_TAC [])

/-! ### Distributivity. -/

hol_thm UNION_OVER_INTER := prove
 (hol!`!s:A->bool. !t u. s INTER (t UNION u) = (s INTER t) UNION (s INTER u)`,
  SET_TAC [])

hol_thm INTER_OVER_UNION := prove
 (hol!`!s:A->bool. !t u. s UNION (t INTER u) = (s UNION t) INTER (s UNION u)`,
  SET_TAC [])

/-! ### Disjoint sets. -/

hol_thm IN_DISJOINT := prove
 (hol!`!s:A->bool. !t. DISJOINT s t <=> ~(?x. x IN s /\ x IN t)`,
  SET_TAC [])

hol_thm DISJOINT_SYM := prove
 (hol!`!s:A->bool. !t. DISJOINT s t <=> DISJOINT t s`,
  SET_TAC [])

hol_thm DISJOINT_EMPTY := prove
 (hol!`!s:A->bool. DISJOINT EMPTY s /\ DISJOINT s EMPTY`,
  SET_TAC [])

hol_thm DISJOINT_EMPTY_REFL := prove
 (hol!`!s:A->bool. (s = EMPTY) <=> (DISJOINT s s)`,
  SET_TAC [])

hol_thm DISJOINT_UNION := prove
 (hol!`!s:A->bool. !t u. DISJOINT (s UNION t) u <=> DISJOINT s u /\ DISJOINT t u`,
  SET_TAC [])

hol_thm DISJOINT_SING := prove
 (hol!`(!s a:A. DISJOINT s {a} <=> ~(a IN s)) /\
   (!s a:A. DISJOINT {a} s <=> ~(a IN s))`,
  SET_TAC [])

/-! ### Set difference. -/

hol_thm DIFF_EMPTY := prove
 (hol!`!s:A->bool. s DIFF EMPTY = s`,
  SET_TAC [])

hol_thm EMPTY_DIFF := prove
 (hol!`!s:A->bool. EMPTY DIFF s = EMPTY`,
  SET_TAC [])

hol_thm DIFF_UNIV := prove
 (hol!`!s:A->bool. s DIFF UNIV = EMPTY`,
  SET_TAC [])

hol_thm DIFF_DIFF := prove
 (hol!`!s:A->bool. !t. (s DIFF t) DIFF t = s DIFF t`,
  SET_TAC [])

hol_thm DIFF_EQ_EMPTY := prove
 (hol!`!s:A->bool. s DIFF s = EMPTY`,
  SET_TAC [])

hol_thm SUBSET_DIFF := prove
 (hol!`!s t:A->bool. (s DIFF t) SUBSET s`,
  SET_TAC [])

hol_thm COMPL_COMPL := prove
 (hol!`!s. (:A) DIFF ((:A) DIFF s) = s`,
  SET_TAC [])

hol_thm DIFF_RESTRICT := prove
 (hol!`!P s (t:A->bool).
        {x | x IN (s DIFF t) /\ P x} =
        {x | x IN s /\ P x} DIFF {x | x IN t /\ P x}`,
  SET_TAC [])

/-! ### Insertion and deletion. -/

hol_thm COMPONENT := prove
 (hol!`!x:A. !s. x IN (x INSERT s)`,
  SET_TAC [])

hol_thm DECOMPOSITION := prove
 (hol!`!s:A->bool. !x. x IN s <=> ?t. (s = x INSERT t) /\ ~(x IN t)`,
  REPEAT GEN_TAC THEN EQ_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC [IN_INSERT] THEN EXISTS_TAC hol!`s DELETE x:A` THEN
  POP_ASSUM MP_TAC THEN SET_TAC [])

hol_thm SET_CASES := prove
 (hol!`!s:A->bool. (s = EMPTY) \/ ?x:A. ?t. (s = x INSERT t) /\ ~(x IN t)`,
  MESON_TAC [MEMBER_NOT_EMPTY, DECOMPOSITION])

hol_thm ABSORPTION := prove
 (hol!`!x:A. !s. x IN s <=> (x INSERT s = s)`,
  SET_TAC [])

hol_thm INSERT_INSERT := prove
 (hol!`!x:A. !s. x INSERT (x INSERT s) = x INSERT s`,
  SET_TAC [])

hol_thm INSERT_COMM := prove
 (hol!`!x:A. !y s. x INSERT (y INSERT s) = y INSERT (x INSERT s)`,
  SET_TAC [])

hol_thm INSERT_UNIV := prove
 (hol!`!x:A. x INSERT UNIV = UNIV`,
  SET_TAC [])

hol_thm NOT_INSERT_EMPTY := prove
 (hol!`!x:A. !s. ~(x INSERT s = EMPTY)`,
  SET_TAC [])

hol_thm NOT_EMPTY_INSERT := prove
 (hol!`!x:A. !s. ~(EMPTY = x INSERT s)`,
  SET_TAC [])

hol_thm INSERT_UNION := prove
 (hol!`!x:A. !s t. (x INSERT s) UNION t =
               if x IN t then s UNION t else x INSERT (s UNION t)`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  POP_ASSUM MP_TAC THEN SET_TAC [])

hol_thm INSERT_UNION_EQ := prove
 (hol!`!x:A. !s t. (x INSERT s) UNION t = x INSERT (s UNION t)`,
  SET_TAC [])

hol_thm INSERT_INTER := prove
 (hol!`!x:A. !s t. (x INSERT s) INTER t =
               if x IN t then x INSERT (s INTER t) else s INTER t`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  POP_ASSUM MP_TAC THEN SET_TAC [])

hol_thm DISJOINT_INSERT := prove
 (hol!`!(x:A) s t. DISJOINT (x INSERT s) t <=> (DISJOINT s t) /\ ~(x IN t)`,
  SET_TAC [])

hol_thm INSERT_SUBSET := prove
 (hol!`!x:A. !s t. (x INSERT s) SUBSET t <=> (x IN t /\ s SUBSET t)`,
  SET_TAC [])

hol_thm SUBSET_INSERT := prove
 (hol!`!x:A. !s. ~(x IN s) ==> !t. s SUBSET (x INSERT t) <=> s SUBSET t`,
  SET_TAC [])

hol_thm INSERT_DIFF := prove
 (hol!`!s t. !x:A. (x INSERT s) DIFF t =
               if x IN t then s DIFF t else x INSERT (s DIFF t)`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  POP_ASSUM MP_TAC THEN SET_TAC [])

hol_thm INSERT_AC := prove
 (hol!`(x:A) INSERT (y INSERT s) = y INSERT (x INSERT s) /\
   x INSERT (x INSERT s) = x INSERT s`,
  REWRITE_TAC [INSERT_COMM, INSERT_INSERT])

hol_thm INTER_ACI := prove
 (hol!`((p:A->bool) INTER q = q INTER p) /\
   ((p INTER q) INTER r = p INTER q INTER r) /\
   (p INTER q INTER r = q INTER p INTER r) /\
   (p INTER p = p) /\
   (p INTER p INTER q = p INTER q)`,
  SET_TAC [])

hol_thm UNION_ACI := prove
 (hol!`((p:A->bool) UNION q = q UNION p) /\
   ((p UNION q) UNION r = p UNION q UNION r) /\
   (p UNION q UNION r = q UNION p UNION r) /\
   (p UNION p = p) /\
   (p UNION p UNION q = p UNION q)`,
  SET_TAC [])

hol_thm DELETE_NON_ELEMENT := prove
 (hol!`!x:A. !s. ~(x IN s) <=> (s DELETE x = s)`,
  SET_TAC [])

hol_thm IN_DELETE_EQ := prove
 (hol!`!s x. !x':A.
     (x IN s <=> x' IN s) <=> (x IN (s DELETE x') <=> x' IN (s DELETE x))`,
  SET_TAC [])

hol_thm EMPTY_DELETE := prove
 (hol!`!x:A. EMPTY DELETE x = EMPTY`,
  SET_TAC [])

hol_thm DELETE_DELETE := prove
 (hol!`!x:A. !s. (s DELETE x) DELETE x = s DELETE x`,
  SET_TAC [])

hol_thm DELETE_COMM := prove
 (hol!`!x:A. !y. !s. (s DELETE x) DELETE y = (s DELETE y) DELETE x`,
  SET_TAC [])

hol_thm DELETE_SUBSET := prove
 (hol!`!x:A. !s. (s DELETE x) SUBSET s`,
  SET_TAC [])

hol_thm SUBSET_DELETE := prove
 (hol!`!x:A. !s t. s SUBSET (t DELETE x) <=> ~(x IN s) /\ (s SUBSET t)`,
  SET_TAC [])

hol_thm SUBSET_INSERT_DELETE := prove
 (hol!`!x:A. !s t. s SUBSET (x INSERT t) <=> ((s DELETE x) SUBSET t)`,
  SET_TAC [])

hol_thm DIFF_INSERT := prove
 (hol!`!s t. !x:A. s DIFF (x INSERT t) = (s DELETE x) DIFF t`,
  SET_TAC [])

hol_thm PSUBSET_INSERT_SUBSET := prove
 (hol!`!s t. s PSUBSET t <=> ?x:A. ~(x IN s) /\ (x INSERT s) SUBSET t`,
  SET_TAC [])

hol_thm DELETE_INSERT := prove
 (hol!`!x:A. !y s.
      (x INSERT s) DELETE y =
        if x = y then s DELETE y else x INSERT (s DELETE y)`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  POP_ASSUM MP_TAC THEN SET_TAC [])

hol_thm INSERT_DELETE := prove
 (hol!`!x:A. !s. x IN s ==> (x INSERT (s DELETE x) = s)`,
  SET_TAC [])

hol_thm DELETE_INTER := prove
 (hol!`!s t. !x:A. (s DELETE x) INTER t = (s INTER t) DELETE x`,
  SET_TAC [])

hol_thm DISJOINT_DELETE_SYM := prove
 (hol!`!s t. !x:A. DISJOINT (s DELETE x) t = DISJOINT (t DELETE x) s`,
  SET_TAC [])

/-! ### Multiple union. -/

hol_thm UNIONS_0 := prove
 (hol!`UNIONS {}:A->bool = {}`,
  SET_TAC [])

hol_thm UNIONS_1 := prove
 (hol!`!s:A->bool. UNIONS {s} = s`,
  SET_TAC [])

hol_thm UNIONS_2 := prove
 (hol!`!s (t:A->bool). UNIONS {s,t} = s UNION t`,
  SET_TAC [])

hol_thm UNIONS_INSERT := prove
 (hol!`!(s:A->bool) u. UNIONS (s INSERT u) = s UNION (UNIONS u)`,
  SET_TAC [])

hol_thm FORALL_IN_UNIONS := prove
 (hol!`!P s. (!x:A. x IN UNIONS s ==> P x) <=> !t x. t IN s /\ x IN t ==> P x`,
  SET_TAC [])

hol_thm EXISTS_IN_UNIONS := prove
 (hol!`!P s. (?x:A. x IN UNIONS s /\ P x) <=> (?t x. t IN s /\ x IN t /\ P x)`,
  SET_TAC [])

hol_thm EMPTY_UNIONS := prove
 (hol!`!s. (UNIONS s = {}) <=> !t:A->bool. t IN s ==> t = {}`,
  SET_TAC [])

hol_thm INTER_UNIONS := prove
 (hol!`(!s (t:A->bool). UNIONS s INTER t = UNIONS {x INTER t | x IN s}) /\
   (!s (t:A->bool). t INTER UNIONS s = UNIONS {t INTER x | x IN s})`,
  ONCE_REWRITE_TAC [EXTENSION] THEN
  REWRITE_TAC [IN_UNIONS, IN_ELIM_THM, IN_INTER] THEN
  MESON_TAC [IN_INTER])

hol_thm UNIONS_SUBSET := prove
 (hol!`!f (t:A->bool). UNIONS f SUBSET t <=> !s. s IN f ==> s SUBSET t`,
  SET_TAC [])

hol_thm SUBSET_UNIONS := prove
 (hol!`!(f:(A->bool)->bool) g. f SUBSET g ==> UNIONS f SUBSET UNIONS g`,
  SET_TAC [])

hol_thm UNIONS_UNION := prove
 (hol!`!s t:(A->bool)->bool. UNIONS(s UNION t) = (UNIONS s) UNION (UNIONS t)`,
  SET_TAC [])

hol_thm INTERS_UNION := prove
 (hol!`!s t:(A->bool)->bool. INTERS (s UNION t) = INTERS s INTER INTERS t`,
  SET_TAC [])

hol_thm UNIONS_MONO := prove
 (hol!`!s t:(A->bool)->bool.
    (!x. x IN s ==> ?y. y IN t /\ x SUBSET y) ==> UNIONS s SUBSET UNIONS t`,
  SET_TAC [])

hol_thm UNIONS_MONO_IMAGE := prove
 (hol!`!(f:A->B->bool) g s.
        (!x. x IN s ==> f x SUBSET g x)
        ==> UNIONS(IMAGE f s) SUBSET UNIONS(IMAGE g s)`,
  SET_TAC [])

hol_thm UNIONS_UNIV := prove
 (hol!`UNIONS (:A->bool) = (:A)`,
  REWRITE_TAC [EXTENSION, IN_UNIONS, IN_UNIV] THEN
  MESON_TAC [IN_SING])

hol_thm UNIONS_INSERT_EMPTY := prove
 (hol!`!s:(A->bool)->bool. UNIONS({} INSERT s) = UNIONS s`,
  ONCE_REWRITE_TAC [EXTENSION] THEN
  REWRITE_TAC [IN_UNIONS, IN_INSERT] THEN MESON_TAC [NOT_IN_EMPTY])

hol_thm UNIONS_DELETE_EMPTY := prove
 (hol!`!s:(A->bool)->bool. UNIONS(s DELETE {}) = UNIONS s`,
  ONCE_REWRITE_TAC [EXTENSION] THEN
  REWRITE_TAC [IN_UNIONS, IN_DELETE] THEN MESON_TAC [NOT_IN_EMPTY])

/-! ### Multiple intersection. -/

hol_thm INTERS_0 := prove
 (hol!`INTERS {} = (:A)`,
  SET_TAC [])

hol_thm INTERS_1 := prove
 (hol!`!s:A->bool. INTERS {s} = s`,
  SET_TAC [])

hol_thm INTERS_2 := prove
 (hol!`!s (t:A->bool). INTERS {s,t} = s INTER t`,
  SET_TAC [])

hol_thm INTERS_INSERT := prove
 (hol!`!(s:A->bool) u. INTERS (s INSERT u) = s INTER (INTERS u)`,
  SET_TAC [])

hol_thm SUBSET_INTERS := prove
 (hol!`!(s:A->bool) f. s SUBSET INTERS f <=> (!t. t IN f ==> s SUBSET t)`,
  SET_TAC [])

hol_thm INTERS_SUBSET := prove
 (hol!`!u s:A->bool.
    ~(u = {}) /\ (!t. t IN u ==> t SUBSET s) ==> INTERS u SUBSET s`,
  SET_TAC [])

hol_thm INTERS_SUBSET_STRONG := prove
 (hol!`!u s:A->bool. (?t. t IN u /\ t SUBSET s) ==> INTERS u SUBSET s`,
  SET_TAC [])

hol_thm INTERS_ANTIMONO := prove
 (hol!`!(f:(A->bool)->bool) g. g SUBSET f ==> INTERS f SUBSET INTERS g`,
  SET_TAC [])

hol_thm INTERS_EQ_UNIV := prove
 (hol!`!f. INTERS f = (:A) <=> !s. s IN f ==> s = (:A)`,
  SET_TAC [])

hol_thm INTERS_ANTIMONO_GEN := prove
 (hol!`!s (t:(A->bool)->bool).
        (!y. y IN t ==> ?x. x IN s /\ x SUBSET y)
        ==> INTERS s SUBSET INTERS t`,
  SET_TAC [])

/-! ### Image. -/

hol_thm IMAGE_CLAUSES := prove
 (hol!`(IMAGE (f:A->B) {} = {}) /\
   (IMAGE f (x INSERT s) = (f x) INSERT (IMAGE f s))`,
  REWRITE_TAC [IMAGE, IN_ELIM_THM, NOT_IN_EMPTY, IN_INSERT, EXTENSION] THEN
  MESON_TAC [])

hol_thm IMAGE_UNION := prove
 (hol!`!(f:A->B) s t. IMAGE f (s UNION t) = (IMAGE f s) UNION (IMAGE f t)`,
  REWRITE_TAC [EXTENSION, IN_IMAGE, IN_UNION] THEN MESON_TAC [])

hol_thm IMAGE_ID := prove
 (hol!`!s:A->bool. IMAGE (\x. x) s = s`,
  REWRITE_TAC [EXTENSION, IN_IMAGE, UNWIND_THM1])

hol_thm IMAGE_I := prove
 (hol!`!s:A->bool. IMAGE I s = s`,
  REWRITE_TAC [I_DEF, IMAGE_ID])

hol_thm IMAGE_o := prove
 (hol!`!(f:B->C) (g:A->B) s. IMAGE (f o g) s = IMAGE f (IMAGE g s)`,
  REWRITE_TAC [EXTENSION, IN_IMAGE, o_THM] THEN MESON_TAC [])

hol_thm IMAGE_SUBSET := prove
 (hol!`!(f:A->B) s t. s SUBSET t ==> (IMAGE f s) SUBSET (IMAGE f t)`,
  REWRITE_TAC [SUBSET, IN_IMAGE] THEN MESON_TAC [])

hol_thm IMAGE_INTER_INJ := prove
 (hol!`!(f:A->B) s t.
        (!x y. f(x) = f(y) ==> x = y)
        ==> (IMAGE f (s INTER t) = (IMAGE f s) INTER (IMAGE f t))`,
  REWRITE_TAC [EXTENSION, IN_IMAGE, IN_INTER] THEN MESON_TAC [])

hol_thm IMAGE_DIFF_INJ := prove
 (hol!`!f:A->B s t.
        (!x y. x IN s /\ y IN t /\ f x = f y ==> x = y)
        ==> IMAGE f (s DIFF t) = IMAGE f s DIFF IMAGE f t`,
  SET_TAC [])

hol_thm IMAGE_DIFF_INJ_ALT := prove
 (hol!`!f:A->B s t.
        (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\ t SUBSET s
        ==> IMAGE f (s DIFF t) = IMAGE f s DIFF IMAGE f t`,
  SET_TAC [])

hol_thm IMAGE_DELETE_INJ := prove
 (hol!`!f:A->B s a.
        (!x. x IN s /\ f x = f a ==> x = a)
        ==> IMAGE f (s DELETE a) = IMAGE f s DELETE f a`,
  SET_TAC [])

hol_thm IMAGE_DELETE_INJ_ALT := prove
 (hol!`!f:A->B s a.
        (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\ a IN s
        ==> IMAGE f (s DELETE a) = IMAGE f s DELETE f a`,
  SET_TAC [])

hol_thm IMAGE_EQ_EMPTY := prove
 (hol!`!(f:A->B) s. (IMAGE f s = {}) <=> (s = {})`,
  REWRITE_TAC [EXTENSION, NOT_IN_EMPTY, IN_IMAGE] THEN MESON_TAC [])

hol_thm FORALL_IN_IMAGE_2 := prove
 (hol!`!(f:A->B) P s. (!x y. x IN IMAGE f s /\ y IN IMAGE f s ==> P x y) <=>
                 (!x y. x IN s /\ y IN s ==> P (f x) (f y))`,
  SET_TAC [])

hol_thm IMAGE_CONST := prove
 (hol!`!(s:A->bool) (c:B). IMAGE (\x. c) s = if s = {} then {} else {c}`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC [IMAGE_CLAUSES] THEN
  REWRITE_TAC [EXTENSION, IN_IMAGE, IN_SING] THEN
  ASM_MESON_TAC [MEMBER_NOT_EMPTY])

hol_thm SIMPLE_IMAGE := prove
 (hol!`!(f:A->B) s. {f x | x IN s} = IMAGE f s`,
  REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_IMAGE] THEN MESON_TAC [])

hol_thm SIMPLE_IMAGE_GEN := prove
 (hol!`!(f:A->B) P. {f x | P x} = IMAGE f {x | P x}`,
  SET_TAC [])

hol_thm IMAGE_UNIONS := prove
 (hol!`!(f:A->B) s. IMAGE f (UNIONS s) = UNIONS (IMAGE (IMAGE f) s)`,
  ONCE_REWRITE_TAC [EXTENSION] THEN REWRITE_TAC [IN_UNIONS, IN_IMAGE] THEN
  REWRITE_TAC [LEFT_AND_EXISTS_THM] THEN
  ONCE_REWRITE_TAC [SWAP_EXISTS_THM] THEN
  REWRITE_TAC [GSYM CONJ_ASSOC, UNWIND_THM2, IN_IMAGE] THEN
  MESON_TAC [])

hol_thm FUN_IN_IMAGE := prove
 (hol!`!(f:A->B) s x. x IN s ==> f(x) IN IMAGE f s`,
  SET_TAC [])

hol_thm SURJECTIVE_IMAGE_EQ := prove
 (hol!`!(f:A->B) s t.
        (!y. y IN t ==> ?x. f x = y) /\ (!x. (f x) IN t <=> x IN s)
        ==> IMAGE f s = t`,
  SET_TAC [])

hol_thm IMAGE_EQ := prove
 (hol!`!(f:A->B) g s. (!x. x IN s ==> f x = g x) ==> IMAGE f s = IMAGE g s`,
  SET_TAC [])

/-! ### Misc lemmas. -/

hol_thm EMPTY_GSPEC := prove
 (hol!`{x:A | F} = {}`,
  SET_TAC [])

hol_thm UNIV_GSPEC := prove
 (hol!`{x | T} = (:A)`,
  SET_TAC [])

hol_thm SING_GSPEC := prove
 (hol!`(!a:A. {x | x = a} = {a}) /\
   (!a:A. {x | a = x} = {a})`,
  SET_TAC [])

hol_thm SING_ALT := prove
 (hol!`!s:A->bool. (?x. s = {x}) <=> ?!x. x IN s`,
  SET_TAC [])

hol_thm IN_GSPEC := prove
 (hol!`!s:A->bool. {x | x IN s} = s`,
  SET_TAC [])

hol_thm IN_ELIM_PAIR_THM := prove
 (hol!`!(P:A->B->bool) a b. (a,b) IN {(x,y) | P x y} <=> P a b`,
  SMT_TAC [])

hol_thm IN_ELIM_TRIPLE_THM := prove
 (hol!`(!(P:A->B->C->bool) a b c. (a,b,c) IN {(x,y,z) | P x y z} <=> P a b c) /\
   (!(P:A->B->C->bool) a b c. ((a,b),c) IN {((x,y),z) | P x y z} <=> P a b c)`,
  SMT_TAC [])

hol_thm IN_ELIM_QUAD_THM := prove
 (hol!`(!(P:A->B->C->D->bool) a b c d.
        (a,b,c,d) IN {w,x,y,z | P w x y z} <=> P a b c d) /\
   (!(P:A->B->C->D->bool) a b c d.
        ((a,b),(c,d)) IN {(w,x),(y,z) | P w x y z} <=> P a b c d) /\
   (!(P:A->B->C->D->bool) a b c d.
        (((a,b),c),d) IN {(((w,x),y),z) | P w x y z} <=> P a b c d)`,
  SMT_TAC [])

hol_thm SET_PAIR_THM := prove
 (hol!`!(P:A#B->bool). {p | P p} = {(a,b) | P(a,b)}`,
  REWRITE_TAC [EXTENSION, FORALL_PAIR_THM, IN_ELIM_THM, IN_ELIM_PAIR_THM])

hol_thm SET_PROVE_CASES := prove
 (hol!`!P:(A->bool)->bool.
       P {} /\ (!a s. ~(a IN s) ==> P(a INSERT s))
       ==> !s. P s`,
  MESON_TAC [SET_CASES])

hol_thm UNIONS_SINGS_GEN := prove
 (hol!`!P:A->bool. UNIONS {{x} | P x} = {x | P x}`,
  REWRITE_TAC [UNIONS_GSPEC] THEN SET_TAC [])

hol_thm UNIONS_SINGS := prove
 (hol!`!s:A->bool. UNIONS {{x} | x IN s} = s`,
  REWRITE_TAC [UNIONS_GSPEC] THEN SET_TAC [])

hol_thm IMAGE_INTERS := prove
 (hol!`!(f:A->B) s.
        ~(s = {}) /\
        (!x y. x IN UNIONS s /\ y IN UNIONS s /\ f x = f y ==> x = y)
        ==> IMAGE f (INTERS s) = INTERS(IMAGE (IMAGE f) s)`,
  REWRITE_TAC [INTERS_IMAGE] THEN SET_TAC [])

hol_thm DIFF_INTERS := prove
 (hol!`!(u:A->bool) s. u DIFF INTERS s = UNIONS {u DIFF t | t IN s}`,
  REWRITE_TAC [UNIONS_GSPEC] THEN SET_TAC [])

hol_thm INTERS_UNIONS := prove
 (hol!`!s. INTERS s = UNIV DIFF (UNIONS {(:A) DIFF t | t IN s})`,
  REWRITE_TAC [GSYM DIFF_INTERS] THEN SET_TAC [])

hol_thm UNIONS_INTERS := prove
 (hol!`!s. UNIONS s = UNIV DIFF (INTERS {(:A) DIFF t | t IN s})`,
  GEN_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC [IN_UNIONS, IN_UNIV, IN_DIFF, INTERS_GSPEC, IN_ELIM_THM] THEN
  MESON_TAC [])

hol_thm UNIONS_DIFF := prove
 (hol!`!s t:A->bool. UNIONS s DIFF t = UNIONS {x DIFF t | x IN s}`,
  REWRITE_TAC [UNIONS_GSPEC] THEN SET_TAC [])

hol_thm DIFF_UNIONS := prove
 (hol!`!(u:A->bool) s. u DIFF UNIONS s = u INTER INTERS {u DIFF t | t IN s}`,
  REWRITE_TAC [INTERS_GSPEC] THEN SET_TAC [])

hol_thm DIFF_UNIONS_NONEMPTY := prove
 (hol!`!(u:A->bool) s. ~(s = {}) ==> u DIFF UNIONS s = INTERS {u DIFF t | t IN s}`,
  REWRITE_TAC [INTERS_GSPEC] THEN SET_TAC [])

hol_thm INTERS_OVER_UNIONS := prove
 (hol!`!f:A->(B->bool)->bool s.
        INTERS { UNIONS(f x) | x IN s} =
        UNIONS { INTERS {g x | x IN s} |g| !x. x IN s ==> g x IN f x}`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC [SIMPLE_IMAGE, INTERS_IMAGE, UNIONS_IMAGE, UNIONS_GSPEC] THEN
  REWRITE_TAC [IN_UNIONS, IN_ELIM_THM] THEN
  X_GEN_TAC hol!`b:B` THEN REWRITE_TAC [RIGHT_IMP_EXISTS_THM, SKOLEM_THM] THEN
  MESON_TAC [])

hol_thm INTER_INTERS := prove
 (hol!`(!f s:A->bool.
        s INTER INTERS f =
        if f = {} then s else INTERS {s INTER t | t IN f}) /\
   (!f s:A->bool.
        INTERS f INTER s =
        if f = {} then s else INTERS {t INTER s | t IN f})`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC [INTERS_0, INTER_UNIV, INTERS_GSPEC] THEN
  ASM SET_TAC [])

hol_thm UNIONS_OVER_INTERS := prove
 (hol!`!f:A->(B->bool)->bool s.
        UNIONS { INTERS(f x) | x IN s} =
        INTERS { UNIONS {g x | x IN s} |g| !x. x IN s ==> g x IN f x}`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC [SIMPLE_IMAGE, INTERS_IMAGE, UNIONS_IMAGE, INTERS_GSPEC] THEN
  REWRITE_TAC [IN_INTERS, IN_ELIM_THM] THEN
  GEN_TAC THEN ONCE_REWRITE_TAC [TAUT hol!`(p <=> q) <=> (~p <=> ~q)`] THEN
  REWRITE_TAC [NOT_FORALL_THM, NOT_IMP, NOT_EXISTS_THM] THEN
  REWRITE_TAC [AND_FORALL_THM, GSYM SKOLEM_THM] THEN MESON_TAC [])

hol_thm UNIONS_EQ_INTERS := prove
 (hol!`!f:(A->bool)->bool. UNIONS f = INTERS f <=> ?s. f = {s}`,
  REWRITE_TAC [SET_RULE
   hol!`(?s. f = {s}) <=> ~(f = {}) /\ !s t. s IN f /\ t IN f ==> s = t`] THEN
  SET_TAC [])

hol_thm EXISTS_UNIQUE_UNIONS_INTERS := prove
 (hol!`!P. (?!s:A->bool. P s) <=> UNIONS {s | P s} = INTERS {s | P s}`,
  REWRITE_TAC [UNIONS_EQ_INTERS] THEN SET_TAC [])

hol_thm IMAGE_INTERS_SUBSET := prove
 (hol!`!(f:A->B) g. IMAGE f (INTERS g) SUBSET INTERS (IMAGE (IMAGE f) g)`,
  REWRITE_TAC [INTERS_IMAGE] THEN SET_TAC [])

hol_thm IMAGE_INTER_SUBSET := prove
 (hol!`!(f:A->B) s t. IMAGE f (s INTER t) SUBSET IMAGE f s INTER IMAGE f t`,
  SET_TAC [])

hol_thm IMAGE_INTER_SATURATED_GEN := prove
 (hol!`!f:A->B s t u.
        {x | x IN u /\ f(x) IN IMAGE f s} SUBSET s /\ t SUBSET u \/
        {x | x IN u /\ f(x) IN IMAGE f t} SUBSET t /\ s SUBSET u
        ==> IMAGE f (s INTER t) = IMAGE f s INTER IMAGE f t`,
  SET_TAC [])

hol_thm IMAGE_INTERS_SATURATED_GEN.lemma := prove
   (hol!`~(g = {}) /\
     (!t. t IN g ==> t SUBSET u /\ {x | x IN u /\ f(x) IN IMAGE f t} SUBSET t)
     ==> IMAGE f (INTERS g) = INTERS (IMAGE (IMAGE f) g)`,
    ONCE_REWRITE_TAC [EXTENSION] THEN
    REWRITE_TAC [INTERS_IMAGE, IN_INTERS, IN_IMAGE] THEN
    REWRITE_TAC [LEFT_IMP_EXISTS_THM, IN_ELIM_THM, NOT_IN_EMPTY] THEN
    ONCE_REWRITE_TAC [SWAP_FORALL_THM] THEN
    REWRITE_TAC [IMP_CONJ, FORALL_UNWIND_THM2] THEN SET_TAC [])

hol_thm IMAGE_INTERS_SATURATED_GEN := prove
 (hol!`!f:A->B g s u.
        ~(g = {}) /\
        (!t. t IN g ==> t SUBSET u) /\
        (!t. t IN g DELETE s ==> {x | x IN u /\ f(x) IN IMAGE f t} SUBSET t)
        ==> IMAGE f (INTERS g) = INTERS (IMAGE (IMAGE f) g)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC hol!`(s:A->bool) IN g` THEN
  ASM_SIMP_TAC [SET_RULE hol!`~(s IN g) ==> g DELETE s = g`] THENL
   [ALL_TAC, MESON_TAC [IMAGE_INTERS_SATURATED_GEN.lemma]] THEN
  REWRITE_TAC [CONJ_ASSOC] THEN
  DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  FIRST_X_ASSUM (SUBST1_TAC ∘ MATCH_MP (SET_RULE
   hol!`x IN s ==> s = x INSERT (s DELETE x)`)) THEN
  REWRITE_TAC [FORALL_IN_INSERT, NOT_INSERT_EMPTY] THEN
  STRIP_TAC THEN ASM_CASES_TAC hol!`g DELETE (s:A->bool) = {}` THEN
  ASM_REWRITE_TAC [IMAGE_CLAUSES, INTERS_0, INTERS_1] THEN
  REWRITE_TAC [IMAGE_CLAUSES, INTERS_INSERT] THEN
  MATCH_MP_TAC (SMT []
   hol!`IMAGE f (s INTER t) = IMAGE f s INTER IMAGE f t /\
    IMAGE f t = u ==> IMAGE f (s INTER t) = IMAGE f s INTER u`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IMAGE_INTER_SATURATED_GEN THEN
    EXISTS_TAC hol!`u:A->bool` THEN ASM SET_TAC [],
    MATCH_MP_TAC IMAGE_INTERS_SATURATED_GEN.lemma THEN ASM SET_TAC []])

hol_thm IMAGE_INTER_SATURATED := prove
 (hol!`!f:A->B s t.
        {x | f(x) IN IMAGE f s} SUBSET s \/ {x | f(x) IN IMAGE f t} SUBSET t
         ==> IMAGE f (s INTER t) = IMAGE f s INTER IMAGE f t`,
  SET_TAC [])

hol_thm IMAGE_INTERS_SATURATED := prove
 (hol!`!f:A->B g s.
        ~(g = {}) /\ (!t. t IN g DELETE s ==> {x | f(x) IN IMAGE f t} SUBSET t)
        ==> IMAGE f (INTERS g) = INTERS (IMAGE (IMAGE f) g)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC IMAGE_INTERS_SATURATED_GEN THEN
  MAP_EVERY EXISTS_TAC [hol!`s:A->bool`, hol!`(:A)`] THEN
  ASM_REWRITE_TAC [IN_UNIV, SUBSET_UNIV])

hol_load loadSetsMl

/-- Load everything up to the first part of `sets.ml`. -/
def loadSetsBasic : HolM Unit := do
  loadInt
  loadSetsMl

end HOL
