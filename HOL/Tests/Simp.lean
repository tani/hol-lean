import HOL.Proof.Trivia
import HOL.Export.Export
import HOL.Export.Builtin
/-
Tests of ITAUT, rewriting, simplification, inductive definitions and the theorems up to
`trivia.ml`.  A comparison with upstream HOL Light, of the statements of all these
theorems and of many more cases, is in test/simp.
-/
namespace HOL.Tests.Simp
open HOL HOL.Interactive

def st : HolState := match loadTrivia.exec with
  | .ok s => s
  | .error e => dbg_trace e; {}

/-! ### The theory -/

/-- What is expected of the theory, by name. -/
def theoryChecks (st : HolState) : List (String × Bool) := [
  -- the axioms are, literally, those of `HOL/Spec/Standard.lean`
  ("axioms", st.theory.decls.reverse.filterMap (fun
      | .newAxiom φ => some φ
      | _ => none) = [Std.etaAx, Std.selectAx]),
  ("@", decide (Std.declSelect ∈ st.theory.decls)),
  ("axioms()", st.the_axioms.map concl = [Std.selectAx, Std.etaAx]),
  ("ETA_AX", st.theorems[("ETA_AX" : String)]?.map concl = some Std.etaAx),
  ("SELECT_AX", st.theorems[("SELECT_AX" : String)]?.map concl = some Std.selectAx),
  ("standard", st.theory.decls.standard),
  ("size", st.theorems.size > 150),
  ("theorems", st.theorems.toList.all fun (_, th) => th.thy.decls.standard),
  -- only the schemes used by derived rules have hypotheses
  ("hypotheses", st.theorems.toList.all fun (n, th) =>
    (hyp th).isEmpty || n.endsWith ".pth" || n.endsWith ".rth"),
  ("rewrites", st.the_rewrites.length = 31),
  ("congs", st.the_congs.length = 2)]

#guard (theoryChecks st).filterMap (fun (n, b) => if b then none else some n) = []

/-- The printed theorem. -/
def pp (x : HolM Thm) : HolM String := x >>= string_of_thm
def ppc (c : Conv) (tm : HolM Term) : HolM String := pp (apply_conv c tm)
def goals {α : Type} (x : GoalM α) : HolM String := goalText x
def pp3 (x : HolM (Thm × Thm × Thm)) : HolM String := do
  let (a, b, c) ← x
  return "\n".intercalate (← [a, b, c].mapM (string_of_thm ·))
def ppb (x : HolM Bool) : HolM String := toString <$> x

def FOO_CONV : Conv := return fun tm => do
  let (_, x) ← dest_comb tm
  TRANS (REFL tm) (ASSUME (← mk_eq (tm, x)))
instance : BasicConvs := BasicConvs.extend inferInstance "FOO_CONV" FOO_CONV
-- `R` is schematic, i.e. an argument of the constant
def RTC : HolM Term := hol!`(!x:A. RTC R x x) /\ (!x y z. R x y /\ RTC R y z ==> RTC R x z)`

/-! ### ITAUT and TAUT -/

def tautCases : List (HolM String × String) := [
  (pp (ITAUT hol!`(!x:A. P x ==> Q x) /\ (?x. P x) ==> ?x. Q x`),
  "|- (forall x. P x ==> Q x) /\\ (exists x. P x) ==> (exists x. Q x)"),
  (pp (TAUT hol!`((p ==> q) ==> p) ==> p`), "|- ((p ==> q) ==> p) ==> p"),
  (pp (TAUT hol!`(if p then q else r) <=> (p ==> q) /\ (~p ==> r)`),
  "|- (if p then q else r) <=> (p ==> q) /\\ (~p ==> r)"),
  (pp (TAUT hol!`p ==> q`), "Failure: TAUT `p ==> q`: cannot solve")]

/-! ### Rewriting -/

def rewriteCases : List (HolM String × String) := [
  (ppc (REWRITE_CONV []) hol!`p /\ T ==> (q \/ F)`,
  "|- p /\\ true ==> q \\/ false <=> p ==> q"),
  (ppc (REWRITE_CONV [NOT_FORALL_THM, NOT_EXISTS_THM]) hol!`~(!x:A. ?y:B. P x y)`,
  "|- ~(forall x. exists y. P x y) <=> (exists x. forall y. ~P x y)"),
  -- the free variable of the rewrite rule is not captured
  (ppc (PURE_REWRITE_CONV [ASSUME hol!`x:A = y`]) hol!`!y:A. P (x:A) y`,
  "x = y\n|- (forall y'. P x y') <=> (forall y'. P y y')"),
  -- ordered rewriting, and conversions out of ordered rewriting
  (ppc (REWRITE_CONV [CONJ_ACI]) hol!`q /\ p /\ (r /\ q)`,
   "|- q /\\ p /\\ r /\\ q <=> p /\\ q /\\ r"),
  (pp (do (← AC CONJ_ACI) (← hol!`p /\ q /\ r <=> (r /\ p) /\ q`)),
  "|- p /\\ q /\\ r <=> (r /\\ p) /\\ q"),
  (ppc (GEN_REWRITE_CONV (LAND_CONV ∘ ONCE_DEPTH_CONV) [CONJ_SYM]) hol!`~(p /\ q) /\ (r /\ s)`,
  "|- ~(p /\\ q) /\\ r /\\ s <=> ~(q /\\ p) /\\ r /\\ s"),
  (pp (prove (hol!`!x y:A. x = y ==> P x ==> P y`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM (SUBST1_TAC ∘ SYM) THEN ASM_REWRITE_TAC [])),
  "|- forall x y. x = y ==> P x ==> P y")]

/-! ### Simplification -/

def simpCases : List (HolM String × String) := [
  -- the antecedent is used in the consequent
  (ppc (SIMP_CONV []) hol!`x = y ==> f x = (f:A->B) y`, "|- x = y ==> f x = f y <=> true"),
  -- a conditional rewrite whose condition is proved by simplification
  (ppc (SIMP_CONV [ASSUME hol!`!x:A. P x /\ (x = x) ==> Q x`, ASSUME hol!`P (a:A):bool`])
    hol!`Q (a:A) : bool`, "forall x. P x /\\ x = x ==> Q x, P a\n|- Q a <=> true"),
  -- the condition contains a bound variable of the term, which is an assumption there
  (ppc (SIMP_CONV [ASSUME hol!`!x:A. P x ==> f x = x:A`]) hol!`!y:A. P y ==> Q (f y : A)`,
  "forall x. P x ==> f x = x\n|- (forall y. P y ==> Q (f y)) <=> (forall y. P y ==> Q y)"),
  (ppc (SIMP_CONV []) hol!`if p then (if p then q else r) else (if p then s else t:A)`,
  "|- (if p then if p then q else r else if p then s else t) =\n   (if p then q else t)"),
  (ppc (SIMPLIFY_CONV (ss_of_congs [TAUT hol!`(p <=> p') ==> (p' ==> (q <=> q')) ==>
      (p /\ q <=> p' /\ q')`] (basic_ss [])) [])
    hol!`p /\ (p ==> q)`, "|- p /\\ (p ==> q) <=> p /\\ q"),
  (ppc (SIMPLIFY_CONV (ss_of_conv hol!`(\x:A. t) y : B` BETA_CONV empty_ss) [])
    hol!`(\x:A. f x x) y = (z:B)`, "|- (\\x. f x x) y = z <=> f y y = z"),
  (goals (do discard <| g hol!`f (a:A) = f a : A`; e (ABBREV_TAC hol!`b:A = f (a:A)`)),
"1 subgoal (1 total)

  0 [`f a = b`]

`b = b`
"),
  -- conversions as basic conversions; the instance gives the name its meaning
  (pp (do
    extend_basic_convs ("FOO_CONV", hol!`foo (x:A) : A`)
    apply_conv (REWRITE_CONV []) hol!`P (foo (a:A) : A) /\ T`),
  "foo a = a\n|- P (foo a) /\\ true <=> P a")]

/-! ### Structured proofs -/

def introCases : List (HolM String × String) := [
  (goals (do
    discard <| g hol!`!(x:A) y. P x /\ (?z:A. Q z y) ==> R (y:A)`
    e (INTRO_TAC "!x y; hp @w. hq")),
"1 subgoal (1 total)

  0 [`P x`] (hp)
  1 [`Q w y`] (hq)

`R y`
"),
  (pp (prove (hol!`!x:A. (P x \/ Q x) /\ (!y. Q y ==> P y) ==> P x`,
  FIX_TAC "[a/x]" THEN INTRO_TAC "(hp | hq) all" THENL
   [ACCEPT_TAC (ASSUME hol!`P (a:A):bool`),
    CLAIM_TAC "goal" hol!`P (a:A) : bool` THEN ASM_SIMP_TAC []])),
  "|- forall x. (P x \\/ Q x) /\\ (forall y. Q y ==> P y) ==> P x"),
  (goals (do
    discard <| g hol!`p /\ q ==> q`
    discard <| e (INTRO_TAC "h")
    e (HYP_TAC "h: hp hq" (GEN_REWRITE_RULE I [CONJ_SYM]))),
"1 subgoal (1 total)

  0 [`q`] (hp)
  1 [`p`] (hq)

`q`
")]

/-! ### Inductive definitions -/

def indCases : List (HolM String × String) := [
  (pp3 (new_inductive_definition RTC),
  "|- forall R.\n       (forall x. RTC R x x) /\\\n" ++
  "       (forall x y z. R x y /\\ RTC R y z ==> RTC R x z)\n" ++
  "|- forall R RTC'.\n       (forall x. RTC' x x) /\\ (forall x y z. R x y /\\ RTC' y z ==> RTC' x z)\n" ++
  "       ==> (forall a0 a1. RTC R a0 a1 ==> RTC' a0 a1)\n" ++
  "|- forall R a0 a1.\n       RTC R a0 a1 <=> a1 = a0 \\/ (exists y. R a0 y /\\ RTC R y a1)"),
  -- the definition again gives the same theorems, and nothing is declared
  (ppb (do
    let (a, _, _) ← new_inductive_definition RTC
    let n := (← get).theory.decls.length
    let (b, _, _) ← new_inductive_definition RTC
    return concl a = concl b ∧ n = (← get).theory.decls.length ∧
      (← get).theory.decls.standard), "true"),
  -- a use of rules, induction and strong induction
  (pp (do
    let (rules, ind, _) ← new_inductive_definition RTC
    let strong ← derive_strong_induction (rules, ind)
    let goal ← hol!`!(R:A->A->bool) x y. RTC R x y ==> !z. RTC R y z ==> RTC R x z`
    prove (goal, GEN_TAC THEN MATCH_MP_TAC strong THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC (CONJUNCT2 (SPEC_ALL rules)) THEN EXISTS_TAC hol!`y:A` THEN
      ASM_SIMP_TAC [])),
  "|- forall R x y. RTC R x y ==> (forall z. RTC R y z ==> RTC R x z)"),
  -- monotonicity that cannot be proved is an assumption of the theorems, as upstream
  (pp (do let (rules, _, _) ← new_inductive_definition hol!`!x:A. ~(BAD x) ==> BAD x`; rules),
  "forall BAD BAD'.\n    (forall a. BAD a ==> BAD' a) ==> (forall a. ~BAD a ==> ~BAD' a)\n" ++
  "|- forall x. ~BAD x ==> BAD x"),
  (pp (do
    let (_, coind, _) ← new_coinductive_definition
      hol!`!x:A. (?y. R x y /\ INFP R y) ==> INFP R x`
    coind),
  "|- forall R INFP'.\n       (forall a. INFP' a ==> (exists y. R a y /\\ INFP' y))\n" ++
  "       ==> (forall a. INFP' a ==> INFP R a)")]

/-! ### Types, choice and conditionals -/

def classCases : List (HolM String × String) := [
  (pp (do
    let th ← prove (hol!`?x:bool. x`, EXISTS_TAC hol!`T` THEN REWRITE_TAC [])
    new_type_definition "unit" ("mk_unit", "dest_unit") th),
  "|- (forall a. mk_unit (dest_unit a) = a) /\\\n   (forall r. r <=> dest_unit (mk_unit r) <=> r)"),
  (pp (SELECT_RULE (ASSUME hol!`?x:A. P x /\ Q x`)),
  "exists x. P x /\\ Q x\n|- P (@x. P x /\\ Q x) /\\ Q (@x. P x /\\ Q x)"),
  (pp (prove (hol!`(if p then x else x) = (x:A)`, COND_CASES_TAC THEN REFL_TAC)),
  "|- (if p then x else x) = x"),
  (pp (thm "SKOLEM_THM"),
  "|- forall P. (forall x. exists y. P x y) <=> (exists y. forall x. P x (y x))")]

/-! ### Run the cases

in one evaluation, since `loadTrivia` takes most of the time. -/

run_meta do
  let mut n : Nat := 0
  for (x, expected) in tautCases ++ rewriteCases ++ simpCases ++ introCases ++ indCases ++
      classCases do
    let actual := match x.eval st with
      | .ok s => s
      | .error e => "Failure: " ++ e
    n := n + 1
    unless actual = expected do
      Lean.logError m!"case {n}: expected\n{expected}\nbut got\n{actual}"

/-! ### Export

A theorem that depends on both axioms, as a theorem of Lean. -/

open Lean Export in
/-- info: ∀ {A : Type} [Nonempty A] {B : Type} [Nonempty B] (P : A → B → Prop),
  (∀ (x : A), ∃ y, P x y) ↔ ∃ y, ∀ (x : A), P x (y x) -/
#guard_msgs in
run_meta do
  let some th := st.theorems[("SKOLEM_THM" : String)]? | throwError "SKOLEM_THM"
  let env ← getEnv
  exportThm th (fun n => st.theorems[n]?) `test
  let t ← Meta.inferType (.const `test [])
  setEnv env
  logInfo m!"{t}"

end HOL.Tests.Simp
