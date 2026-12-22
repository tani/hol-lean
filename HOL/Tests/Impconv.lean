import HOL.Proof.Arith
/-
Tests of implicational rewriting.  The expected goals are those of upstream HOL Light; the
comparison is in test/impconv.
-/
namespace HOL.Tests.Impconv
open HOL HOL.Interactive

def st : HolState := loadArith.exec.toOption.getD {}

/-- The goal after some steps. -/
def after (t : HolM Term) (steps : List Tactic) : HolM String := do
  let x : GoalM Goalstack := do
    discard <| g t
    steps.forM fun tac => discard <| e tac
    p
  string_of_goalstack (← x.run' [])
def one (s : String) : String := "1 subgoal (1 total)\n\n`" ++ s ++ "`\n"
def none_ : String := "No subgoals\n"

def cases : List (HolM String × String) := [
  (after hol!`!a b c. a < b ==> (b - a) DIV (b - a) * c = c`
    [IMP_REWRITE_TAC [DIV_REFL, MULT_CLAUSES, SUB_EQ_0]],
   one "forall a b. a < b ==> ~(b <= a)"),
  (after hol!`!a b c. a < b ==> (b - a) DIV (b - a) * c = c`
    [SEQ_IMP_REWRITE_TAC [DIV_REFL, MULT_CLAUSES, SUB_EQ_0, NOT_LE]], none_),
  (after hol!`(n MOD m = k) <=> (n DIV m = k)` [IMP_REWRITE_TAC [MOD_LT, DIV_LT]],
   one ("((n < m ==> n = k) ==> 0 = k /\\ n < m) /\\\n" ++
     " ((n < m ==> 0 = k) ==> n = k /\\ k < m)")),
  -- a variable introduced by the rewrite, and hypotheses with bound variables
  (after hol!`(!x:A y:A. R x y ==> f x = y) ==> f a = b` [IMP_REWRITE_TAC []],
   one "(forall x y. R x y ==> f x = y) ==> (exists y. y = b /\\ R a y)"),
  (after hol!`!a b c. a < b ==> (b - a) DIV (b - a) * c = c` [CASE_REWRITE_TAC DIV_REFL],
   one ("forall a b c.\n     a < b\n     ==> (~(b - a = 0) ==> 1 * c = c) /\\\n" ++
     "         (b - a = 0 ==> (b - a) DIV (b - a) * c = c)")),
  (after hol!`!P Q R S. P 1 /\ Q 2 /\ R 3 ==> ?x y. P x /\ R y /\ S x y` [HINT_EXISTS_TAC],
   one "forall P Q R S. P 1 /\\ Q 2 /\\ R 3 ==> S 1 3"),
  (after hol!`!m n. m < n ==> ~(n < m)` [TARGET_REWRITE_TAC [NOT_LT] LT_IMP_LE], none_),
  (after hol!`1 + x = 3 \/ 1 + y = 4` [TARGET_REWRITE_TAC [ADD_SYM] (GSYM ADD1)],
   one "SUC x = 3 \\/ 1 + y = 4")]

/-- Tactics that fail, with their messages. -/
def failures : List (HolM String × String) := [
  (after hol!`p:bool` [IMP_REWRITE_TAC [MOD_LT]], "Unchanged"),
  (after hol!`p:bool` [CASE_REWRITE_TAC DIV_REFL], "Unchanged"),
  (after hol!`p ==> ?x:A. P x` [HINT_EXISTS_TAC], "Unchanged"),
  (after hol!`m = n:num` [TARGET_REWRITE_TAC [] MOD_LT],
   "TARGET_REWRITE_IMPCONV: no path found")]

#eval show IO Unit from do
  for (x, s) in cases do
    let r ← IO.ofExcept (x.eval st)
    unless r == s do throw <| .userError s!"expected:\n{s}\nfound:\n{r}"
  for (x, s) in failures do
    match x.eval st with
    | .ok r => throw <| .userError s!"no failure:\n{r}"
    | .error e => unless e == s do throw <| .userError s!"expected {s}, found {e}"
  -- a complete proof
  let th ← IO.ofExcept ((prove (hol!`!m n. m <= n ==> (n - m) + m = n`,
    IMP_REWRITE_TAC [SUB_ADD])).eval st)
  unless (hyp th).isEmpty do throw <| .userError "hypotheses"

end HOL.Tests.Impconv
