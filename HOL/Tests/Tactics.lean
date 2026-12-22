import HOL.Proof.Tactics
import HOL.Export.Export
import HOL.Export.Builtin
/-
Tests of rules, conversions and tactics.  A comparison with upstream HOL Light on many
more cases is in test/tactics.
-/
namespace HOL.Tests.Tactics
open HOL HOL.Interactive

def st : HolState := match loadBool.exec with
  | .ok s => s
  | .error e => dbg_trace e; {}

/-! ### The theory -/

-- the definitions of `HOL/Spec/Standard.lean`, literally, and those of `?!` and `_FALSITY_`
#guard st.theory.decls.reverse.take 8 =
  [Std.defT, Std.defAnd, Std.defImp, Std.defAll, Std.defEx, Std.defOr, Std.defF, Std.defNot]
#guard (st.theory.decls.reverse.drop 8).map (fun
    | .constDef c _ => c
    | _ => "") = ["?!", "_FALSITY_"]
#guard st.theory.decls.standard
#guard st.the_axioms.isEmpty
#guard st.theorems.toList.all fun (_, th) => th.thy.decls.standard

/-- The printed theorem, or the message of the failure. -/
def pp (x : HolM Thm) : String := match (x >>= string_of_thm).eval st with
  | .ok s => s
  | .error e => "Failure: " ++ e

-- `mk_thm` and `CHEAT_TAC` work, but what they give is recognizable
#guard ((do discard <| prove (hol!`p:bool`, CHEAT_TAC); return (← get).theory.decls.standard :
  HolM Bool).eval st).toOption = some false

/-! ### Rules and conversions -/

#guard pp (thm "AND_DEF") = "|- (/\\) = (\\p q. (\\f. f p q) = (\\f. f true true))"
#guard pp (GEN_ALL (DISCH_ALL (CONJ (CONJUNCT2 (ASSUME hol!`p /\ q`)) (CONJUNCT1 (ASSUME hol!`p /\ q`))))) =
  "|- forall q p. p /\\ q ==> q /\\ p"
#guard pp (MATCH_MP (ASSUME hol!`!x:A. P x ==> Q x`) (ASSUME hol!`P (f (y:B) : A) : bool`)) =
  "forall x. P x ==> Q x, P (f y)\n|- Q (f y)"
#guard pp (apply_conv (TOP_DEPTH_CONV BETA_CONV) hol!`(\f x. f (f x)) (\p. ~p) q`) =
  "|- (\\f x. f (f x)) (\\p. ~p) q <=> ~ ~q"
-- the variable `y` of the hypothesis is not captured
#guard pp (apply_conv (ONCE_DEPTH_CONV (PART_MATCH lhs (ASSUME hol!`x:A = y`))) hol!`\y:A. x:A`) =
  "x = y\n|- (\\y'. x) = (\\y'. y)"
#guard pp (apply_conv (PART_MATCH lhs (GEN hol!`P:A->bool` (REFL hol!`(!x:A. P x) /\ (?x. P x)`)))
    hol!`(!y:B. Q y a) /\ (?z. Q z (a:B))`) =
  "|- (forall y. Q y a) /\\ (exists z. Q z a) <=>\n   (forall y. Q y a) /\\ (exists z. Q z a)"
#guard pp (apply_conv (HIGHER_REWRITE_CONV [ASSUME hol!`!P x:A. P (f x : A) <=> P x /\ q`] true)
    hol!`!b. R (f (a:A) : A) (f b : A) : bool`) =
  "forall P x. P (f x) <=> P x /\\ q\n|- (forall b. R (f a) (f b)) <=> (forall b. R a (f b)) /\\ q"
#guard pp (Drule.new_definition hol!`!x (y:A). FOO x y <=> x /\ (y = y)`) =
  "|- forall x y. FOO x y <=> x /\\ y = y"
#guard pp (SPEC hol!`p:bool` (ASSUME hol!`!x:A. P x`)) = "Failure: SPEC"
-- the argument is computed once, so there is only one new variable
#guard pp (CONJ TRUTH (do let v ← genvar .bool; EQT_INTRO (ASSUME v))) =
  "_1\n|- true /\\ (_1 <=> true)"

/-! ### Tactics -/

#guard pp (prove
  (hol!`!p q. p /\ q <=> q /\ p`,
   REPEAT GEN_TAC THEN EQ_TAC THEN STRIP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC)) =
  "|- forall p q. p /\\ q <=> q /\\ p"

#guard pp (prove
  (hol!`(?x:A. !y:B. P x y) ==> !y. ?x. P x y`,
   DISCH_THEN (X_CHOOSE_TAC hol!`a:A`) THEN X_GEN_TAC hol!`b:B` THEN
   EXISTS_TAC hol!`a:A` THEN POP_ASSUM MATCH_ACCEPT_TAC)) =
  "|- (exists x. forall y. P x y) ==> (forall y. exists x. P x y)"

#guard pp (prove
  (hol!`p \/ q ==> (p ==> r) ==> (q ==> r) ==> r`,
   DISCH_THEN (fun th => REPEAT DISCH_TAC THEN DISJ_CASES_THEN MP_TAC th) THEN
   FIRST_ASSUM ACCEPT_TAC)) =
  "|- p \\/ q ==> (p ==> r) ==> (q ==> r) ==> r"

#guard pp (prove
  (hol!`!x y z:A. x = y /\ y = z ==> z = x`,
   REPEAT STRIP_TAC THENL
    [CONV_TAC SYM_CONV THEN MATCH_ACCEPT_TAC (TRANS (ASSUME hol!`x:A = y`) (ASSUME hol!`y:A = z`))])) =
  "|- forall x y z. x = y /\\ y = z ==> z = x"

#guard pp (prove
  (hol!`(p ==> F) ==> ~p`,
   DISCH_THEN (ACCEPT_TAC ∘ NOT_INTRO))) = "|- (p ==> false) ==> ~p"

-- a metavariable, instantiated by the tactic
#guard pp (prove
  (hol!`?x:A. x = a`,
   X_META_EXISTS_TAC hol!`z:A` THEN do
     let th ← REFL hol!`a:A`
     return fun (_, w) => do
       let i ← term_unify [← hol!`z:A`] w (concl th)
       return (([], i), [], just0 fun j => do INSTANTIATE_ALL (← compose_insts i j) th))) =
  "|- exists x. x = a"

#guard pp (prove (hol!`p ==> q`, DISCH_TAC)) = "Failure: TAC_PROOF: Unsolved goals"
#guard pp (prove (hol!`p ==> q`, STRIP_TAC THEN ACCEPT_TAC (ASSUME hol!`q:bool`))) =
  "Failure: prove: additional assumptions in result"
-- the failure of an argument is not a failure of the tactic
#guard pp (prove (hol!`T`, TRY (ACCEPT_TAC (SPEC hol!`p:bool` TRUTH)) THEN ACCEPT_TAC TRUTH)) =
  "Failure: SPEC"

/-! ### The goalstack -/

def goals {α : Type} (x : GoalM α) : String := match (goalText x).eval st with
  | .ok s => s
  | .error e => "Failure: " ++ e

#guard goals (do discard <| g hol!`p /\ q ==> q /\ p`; discard <| e STRIP_TAC; e CONJ_TAC) =
"2 subgoals (2 total)

  0 [`p`]
  1 [`q`]

`p`

  0 [`p`]
  1 [`q`]

`q`
"
#guard goals (do discard <| g hol!`p ==> q`; e (ACCEPT_TAC (ASSUME hol!`p ==> q`))) =
  "Failure: VALID: Invalid tactic"
#guard ((StateT.run' (do
    discard <| g hol!`p ==> p`
    discard <| e DISCH_TAC
    discard <| e (FAIL_TAC "wrong") <|> b
    discard <| e (DISCH_THEN ACCEPT_TAC)
    string_of_thm (← top_thm)) [] : HolM String).eval st).toOption = some "|- p ==> p"

/-! ### A transcribed theory file -/

section Script

hol_step parse_as_infix ("<==", (4, "right"))
hol_thm CONVERSE_DEF := Drule.new_definition hol!`(p <== q) <=> q ==> p`
hol_thm CONVERSE_REFL := prove
 (hol!`!p. p <== p`,
  GEN_TAC THEN MP_TAC (SPEC_ALL CONVERSE_DEF) THEN CONV_TAC (do PART_MATCH pure (ASSUME hol!`F`)))
hol_load loadBad

hol_thm CONVERSE_REFL' := prove
 (hol!`!p. p <== p`,
  GEN_TAC THEN CONV_TAC (PART_MATCH lhs (GEN_ALL CONVERSE_DEF)) THEN DISCH_THEN ACCEPT_TAC)
hol_thm (CONVERSE_1, CONVERSE_2) := EQ_IMP_RULE (SPEC_ALL CONVERSE_DEF)
hol_load loadGood

end Script

#guard ((loadBad.run st) matches .error _ _)
#guard ((do
    parse_as_infix ("<==", (4, "right"))
    CONVERSE_DEF.load
    loadGood
    return [← string_of_thm (← CONVERSE_REFL'), ← string_of_thm (← CONVERSE_2)] :
    HolM (List String)).eval st).toOption =
  some ["|- forall p. p <== p", "|- (q ==> p) ==> (p <== q)"]

/-! ### Export

A theorem proved with tactics as a theorem of Lean.  The environment is restored, since
other modules translate the same stored theorems. -/

open Lean Export in
/-- info: ∀ {A : Type} [Nonempty A] (P Q : A → Prop), (∃ x, P x ∧ Q x) → (∃ x, Q x) ∧ ∃ x, P x -/
#guard_msgs in
run_meta do
  let tac : Tactic := DISCH_THEN (X_CHOOSE_THEN hol!`a:A` STRIP_ASSUME_TAC) THEN CONJ_TAC THEN
    EXISTS_TAC hol!`a:A` THEN FIRST_ASSUM ACCEPT_TAC
  let goal := hol!`(?x:A. P x /\ Q x) ==> (?x. Q x) /\ (?x. P x)`
  let .ok th := (prove (goal, tac)).eval st | throwError "prove"
  let env ← getEnv
  exportThm th (fun n => st.theorems[n]?) `test
  let t ← Meta.inferType (.const `test [])
  setEnv env
  logInfo m!"{t}"

end HOL.Tests.Tactics
