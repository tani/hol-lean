import HOL.Proof.Class
/-
Trivial odds and ends: `trivia.ml` of HOL Light
(John Harrison, University of Cambridge Computer Laboratory; copyright University of
Cambridge 1998, John Harrison 1998-2007; see its LICENSE).
-/
namespace HOL
open Drule (new_definition)
attribute [local instance 10000] Ty.fastEq Term.fastEq

/-! ### Combinators. We don't bother with S and K, which seem of little use. -/

hol_step parse_as_infix ("o", (26, "right"))

hol_thm o_DEF := new_definition
 hol!`(o) (f:B->C) g = \x:A. f(g(x))`

hol_thm I_DEF := new_definition
 hol!`I = \x:A. x`

hol_thm o_THM := prove
 (hol!`!f:B->C. !g:A->B. !x:A. (f o g) x = f(g(x))`,
  PURE_REWRITE_TAC [o_DEF] THEN
  CONV_TAC (DEPTH_CONV BETA_CONV) THEN
  REPEAT GEN_TAC THEN REFL_TAC)

hol_thm o_ASSOC := prove
 (hol!`!f:C->D. !g:B->C. !h:A->B. f o (g o h) = (f o g) o h`,
  REPEAT GEN_TAC THEN REWRITE_TAC [o_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  REFL_TAC)

hol_thm I_THM := prove
 (hol!`!x:A. I x = x`,
  REWRITE_TAC [I_DEF])

hol_thm I_O_ID := prove
 (hol!`!f:A->B. (I o f = f) /\ (f o I = f)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC [FUN_EQ_THM, o_DEF, I_THM])

/-! ### The theory "1" (a 1-element type). -/

hol_thm EXISTS_ONE_REP := prove
 (hol!`?b:bool. b`,
  EXISTS_TAC hol!`T` THEN
  BETA_TAC THEN ACCEPT_TAC TRUTH)

hol_thm one_tydef := new_type_definition "1" ("one_ABS", "one_REP") EXISTS_ONE_REP

hol_thm one_DEF := new_definition
 hol!`one = @x:1. T`

hol_thm one := prove
 (hol!`!v:1. v = one`,
  MP_TAC (GEN_ALL (SPEC hol!`one_REP a` (CONJUNCT2 one_tydef))) THEN
  REWRITE_TAC [CONJUNCT1 one_tydef] THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC [GSYM (CONJUNCT1 one_tydef)] THEN
  ASM_REWRITE_TAC [])

hol_thm one_axiom := prove
 (hol!`!f g. f = (g:A->1)`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC [FUN_EQ_THM] THEN
  GEN_TAC THEN ONCE_REWRITE_TAC [one] THEN REFL_TAC)

hol_thm one_INDUCT := prove
 (hol!`!P. P one ==> !x. P x`,
  ONCE_REWRITE_TAC [one] THEN REWRITE_TAC [])

hol_thm one_RECURSION := prove
 (hol!`!e:A. ?fn. fn one = e`,
  GEN_TAC THEN EXISTS_TAC hol!`\x:1. e:A` THEN BETA_TAC THEN REFL_TAC)

hol_thm one_Axiom := prove
 (hol!`!e:A. ?!fn. fn one = e`,
  GEN_TAC THEN REWRITE_TAC [EXISTS_UNIQUE_THM, one_RECURSION] THEN
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC [FUN_EQ_THM] THEN
  ONCE_REWRITE_TAC [one] THEN ASM_REWRITE_TAC [])

hol_thm FORALL_ONE_THM := prove
 (hol!`(!x. P x) <=> P one`,
  EQ_TAC THEN REWRITE_TAC [one_INDUCT] THEN DISCH_THEN MATCH_ACCEPT_TAC)

hol_thm EXISTS_ONE_THM := prove
 (hol!`(?x. P x) <=> P one`,
  GEN_REWRITE_TAC I [TAUT hol!`(p <=> q) <=> (~p <=> ~q)`] THEN
  REWRITE_TAC [NOT_EXISTS_THM, FORALL_ONE_THM])

hol_thm ETA_ONE := prove
 (hol!`!f:1->A. (\x. f one) = f`,
  REWRITE_TAC [FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC [one] THEN REFL_TAC)

/-! ### Add the type "1" to the inductive type store. -/

hol_step do
  let entry := ("1", 1, ← one_INDUCT, ← one_RECURSION)
  modify fun st => { st with inductive_type_store := entry :: st.inductive_type_store }

hol_load loadTriviaMl

/-- Run the phrases of upstream's files up to `trivia.ml`. -/
def loadTrivia : HolM Unit := do
  loadBool
  loadSimp
  loadTheoremsMl
  loadIndDefsMl
  loadClassMl
  loadTriviaMl

end HOL
