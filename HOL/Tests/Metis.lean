import HOL.Proof.Arith
/-
Tests of Metis.  The numbers of clauses and of new variables, which show that the search is the
same, are those of upstream HOL Light; the comparison is in test/metis.
-/
namespace HOL.Tests.Metis
open HOL

def st : HolState := loadArith.exec.toOption.getD {}

/-- Provable goals with the theorems to be used, and the numbers of the clauses and of the
variables that were made up to then. -/
def cases : List (HolM Term × List (HolM Thm) × Nat × Nat) := [
  -- Pelletier's problems 18, 24, 26, 39, 49
  (hol!`?y:A. !x. P y ==> P x`, [], 2, 0),
  (hol!`~(?x:A. U x /\ Q x) /\ (!x. P x ==> Q x \/ R x) /\ ~(?x. P x ==> (?x. Q x)) /\
    (!x. Q x /\ R x ==> U x) ==> (?x. P x /\ R x)`, [], 8, 0),
  (hol!`((?x:A. P x) <=> (?x:B. Q x)) /\ (!x y. P x /\ Q y ==> (R x <=> U y)) ==>
    ((!x. P x ==> R x) <=> (!x. Q x ==> U x))`, [], 162, 20),
  (hol!`~(?x:A. !y. P y x <=> ~P y y)`, [], 166, 20),
  (hol!`(?x y. !z:A. z = x \/ z = y) /\ P (a:A) /\ P b /\ ~(a = b) ==> !x. P x`, [], 351, 23),
  -- groups
  (hol!`(!x y z:A. m x (m y z) = m (m x y) z) /\ (!x. m e x = x) /\ (!x. m (i x) x = e) ==>
    !x. m x (i x) = e`, [], 418, 33),
  (hol!`(!x y z:A. m x (m y z) = m (m x y) z) /\ (!x. m e x = x) /\ (!x. m (i x) x = e) /\
    (!x. m x x = e) ==> !x y. m x y = m y x`, [], 529, 49),
  -- lambda terms, conditionals, choice
  (hol!`(!x:A. (if P x then f x else g x) = (h x:B)) ==> P a ==> f a = h a`, [], 534, 50),
  (hol!`(!x:A. ?y:B. R x y) ==> ?f. !x. R x (f x)`, [], 537, 52),
  -- theorems, also at several types
  (hol!`!m n p. m < n /\ n < p ==> ~(p = m)`, [LT_TRANS, LT_REFL], 549, 57),
  (hol!`!a b c d. (a + b) + (c + d) = (d + a) + (b + c)`, [ADD_ASSOC, ADD_SYM], 578, 62),
  (hol!`I (x:A) = x /\ I (y:B) = y`, [I_THM], 581, 62),
  (hol!`!x:A#B y. FST x = FST y /\ SND x = SND y ==> x = y`, [PAIR, FST, SND], 619, 77)]

/-- Unprovable goals -/
def failures : List (HolM Term × String) := [
  (hol!`P (a:A) ==> P b`, "metis: found satisfiable assignment"),
  (hol!`(!x y:A. R x y ==> R y x) ==> R a a`, "metis: found satisfiable assignment")]

#eval show IO Unit from do
  -- the random numbers of OCaml 4 after `Random.init 0`
  let rec bits : Nat → Metis_prover.Random → List Nat
    | 0, _ => []
    | n + 1, r => let (b, r) := r.next; b :: bits n r
  unless bits 5 .init0 == [218040752, 178628190, 911923154, 33712936, 1041571162] do
    throw <| .userError "random numbers"
  let mut st := st
  for (tm, ths, c, v) in cases do
    match (METIS ths tm).run st with
    | .error e _ => throw <| .userError e
    | .ok th st' =>
      let tm ← IO.ofExcept (tm.eval st)
      unless (hyp th).isEmpty && aconv (concl th) tm do throw <| .userError "another theorem"
      unless st'.metis_clause_id == c && st'.metis_generator == v do
        throw <| .userError s!"{st'.metis_clause_id}, {st'.metis_generator}"
      st := st'
  for (tm, s) in failures do
    match (METIS [] tm).eval st with
    | .ok _ => throw <| .userError "no failure"
    | .error e => unless e == s do throw <| .userError s!"expected {s}, found {e}"
  -- with assumptions
  let th ← IO.ofExcept ((prove (hol!`a < b ==> b < c ==> a < c`,
    REPEAT STRIP_TAC THEN ASM_METIS_TAC [LT_TRANS])).eval st)
  unless (hyp th).isEmpty do throw <| .userError "hypotheses"

end HOL.Tests.Metis
