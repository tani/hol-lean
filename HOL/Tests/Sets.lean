import HOL.Library.Export
/-
Tests of `sets.ml`: reading and printing of sets, `SET_RULE`, `HAS_SIZE_CONV`, enumerations and
inductive definitions of sets.  A comparison with upstream HOL Light, of the statements of all
theorems and of the rules, is in test/sets.
-/
namespace HOL.Tests.Sets
open HOL

def pp (x : HolM Thm) : HolM String := x >>= string_of_thm
def conv (c : Conv) (t : HolM Term) : HolM String := pp (apply_conv c t)
def tm (t : HolM Term) : HolM String := do string_of_term (← t)
def tms (l : HolM (List Term)) : HolM String := do
  return "; ".intercalate (← (← l).mapM fun t => string_of_term t)
def pp3 (x : HolM (Thm × Thm × Thm)) : HolM String := do
  let (a, b, c) ← x
  return "\n".intercalate (← [a, b, c].mapM fun th => string_of_thm th)

def cases : List (HolM String × String) := [
  -- reading and printing
  (tm hol!`{1,2,3} UNION {x | x < 3 /\ EVEN x}`, "{1, 2, 3} UNION {x | x < 3 /\\ EVEN x}"),
  (tm hol!`{x + y | x | x < y}`, "{x + y | x | x < y}"),
  (tm hol!`{(x:A),y | x IN s /\ y IN (:B)}`, "{x,y | x IN s /\\ y IN (:B)}"),
  (tm hol!`1 INSERT s DELETE 2`, "1 INSERT (s DELETE 2)"),
  (tm hol!`GSPEC (\v. ?x. SETSPEC v (P x) (x + 1))`, "{x + 1 | P x}"),
  (tm hol!`(s:A->bool) INTER t UNION u DIFF v`, "s INTER t UNION u DIFF v"),
  -- enumerations
  (tms do dest_setenum (← hol!`{1,2,3}`), "1; 2; 3"),
  (tms do dest_setenum (← hol!`1 INSERT s`), "Failure: dest_setenum: not a finite set enumeration"),
  (tm do mk_fset [← hol!`x:num`, ← hol!`1`], "{x, 1}"),
  (tm (mk_fset []), "Failure: hd"),
  -- set theory
  (pp (SET_RULE hol!`s SUBSET (t:A->bool) <=> s DIFF t = {}`), "|- s SUBSET t <=> s DIFF t = {}"),
  (pp (SET_RULE hol!`IMAGE (f:A->B) (s INTER t) SUBSET IMAGE f s INTER IMAGE f t`),
    "|- IMAGE f (s INTER t) SUBSET IMAGE f s INTER IMAGE f t"),
  (pp (SET_RULE hol!`UNIONS {s,t:A->bool} = s UNION t`), "|- UNIONS {s, t} = s UNION t"),
  (pp (SET_RULE hol!`s UNION t = (s:A->bool)`), "Failure: solve_goal: Too deep"),
  (pp (prove (hol!`s SUBSET (t:A->bool) /\ t SUBSET u ==> s SUBSET u`,
    REPEAT STRIP_TAC THEN ASM SET_TAC [])), "|- s SUBSET t /\\ t SUBSET u ==> s SUBSET u"),
  (pp (prove (hol!`CARD {n | n < 10} = 10`, REWRITE_TAC [CARD_NUMSEG_LT])), "|- CARD {n | n < 10} = 10"),
  (conv HAS_SIZE_CONV hol!`(s:A->bool) HAS_SIZE 2`, "|- s HAS_SIZE 2 <=> (exists a a'. ~(a = a') /\\ s = {a, a'})"),
  (conv HAS_SIZE_CONV hol!`(s:A->bool) HAS_SIZE n`, "Failure: dest_numeral"),
  (conv (REWRITE_CONV [IN_ELIM_THM]) hol!`x IN {y + 1 | y < 3}`, "|- x IN {y + 1 | y < 3} <=> (exists y. y < 3 /\\ x = y + 1)"),
  -- inductive sets
  (pp3 (new_inductive_set hol!`0 IN EVENS /\ (!n. n IN EVENS ==> n + 2 IN EVENS)`),
    "|- 0 IN EVENS /\\ (forall n. n IN EVENS ==> n + 2 IN EVENS)\n" ++
    "|- forall EVENS'.\n       EVENS' 0 /\\ (forall n. EVENS' n ==> EVENS' (n + 2))\n" ++
    "       ==> (forall a. a IN EVENS ==> EVENS' a)\n" ++
    "|- forall a. a IN EVENS <=> a = 0 \\/ (exists n. a = n + 2 /\\ n IN EVENS)"),
  (pp3 (new_inductive_set hol!`P 0 /\ (!n. P n ==> P (n + 2))`), "Failure: dest_binary")]

run_meta do
  let st ← Frontend.getHol
  let mut n : Nat := 0
  for (x, expected) in cases do
    let actual := match x.eval st with
      | .ok s => s
      | .error e => "Failure: " ++ e
    n := n + 1
    unless actual = expected do
      Lean.logError m!"case {n}: expected\n{expected}\nbut got\n{actual}"

end HOL.Tests.Sets

/-! Single theorems of `sets.ml` can be exported. -/
hol_export SUBSET_ANTISYM_EQ as HOL.Tests.Sets.subset_antisymm
example (A : Type) [Nonempty A] (s t : A → Prop) :
    HOL.Const.SUBSET s t ∧ HOL.Const.SUBSET t s ↔ s = t := HOL.Tests.Sets.subset_antisymm s t
