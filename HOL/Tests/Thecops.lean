import HOL.Proof.Arith
/-
Tests of leanCoP and nanoCoP.  The sizes and hashes of the messages, which show each step of the
search and of the reconstruction, are those of upstream HOL Light; the comparison is in
test/thecops.
-/
namespace HOL.Tests.Thecops
open HOL

def st : HolState := loadArith.exec.toOption.getD {}

/-- Goals with the theorems to be used, and the size and the hash of the messages with
`copverb` for `LEANCOP_TAC` and for `NANOCOP_TAC` -/
def cases : List (HolM Term × List (HolM Thm) × (Nat × Nat) × (Nat × Nat)) := [
  -- Pelletier's problems 19, 26, 35, 40, 42, 46
  (hol!`?x:A. !y z. (P(y) ==> Q(z)) ==> (P(x) ==> Q(x))`, [], (1471, 165213570), (4828, 10003658)),
  (hol!`(?x:A. P x) /\ (!x. U x ==> ~G x /\ R x) /\ (!x. P x ==> G x /\ U x) /\
    ((!x. P x ==> Q x) \/ (?x. Q x /\ P x)) ==> (?x. Q x /\ P x)`, [],
    (3417, 94176045), (14253, 181289286)),
  (hol!`?x:A y:B. P x y ==> !x y. P x y`, [], (416, 204371924), (2325, 39213899)),
  (hol!`(?y:A. !x. P x y <=> P x x) ==> ~(!x. ?y. !z. P z y <=> ~P z x)`, [],
    (4391, 25835459), (21300, 29418844)),
  (hol!`~(?y:A. !x. P x y <=> ~(?z. P x z /\ P z x))`, [], (4678, 42088435), (17139, 116815929)),
  -- with equations
  (hol!`!f:A->A. (!x y. f(x) = y ==> f(x) = f(y)) ==> !x. f(f(x)) = f(x)`, [],
    (2297, 49103443), (10197, 41721924)),
  -- with theorems
  (hol!`!n. EVEN n ==> ~EVEN (SUC n)`, [EVEN, NOT_SUC], (1062, 199779680), (8716, 99224629)),
  (hol!`!m n. m <= n <=> ?d. n = m + d`, [LE_EXISTS, LE_ADD], (8426, 218442900), (19462, 138722564))]

#eval show IO Unit from do
  for (tm, ths, lean, nano) in cases do
    let tm ← IO.ofExcept (tm.eval st)
    for (tac, size, hash) in [(LEANCOP_TAC ths, lean), (NANOCOP_TAC ths, nano)] do
      match (prove (tm, tac)).run { st with copverb := true, messages := [] } with
      | .error e _ => throw <| .userError e
      | .ok th st' =>
        unless (hyp th).isEmpty && concl th == tm do throw <| .userError "another theorem"
        let s := "\n".intercalate st'.messages.reverse
        let h := s.foldl (fun h c => (h * 31 + c.toNat) % 2 ^ 28) 7
        unless s.length == size && h == hash do
          throw <| .userError s!"{st.showTerm tm}: {s.length}, {h}"
  -- with assumptions
  for tac in [LEANCOP_TAC, NANOCOP_TAC] do
    let th ← IO.ofExcept ((prove (hol!`a < b ==> b < c ==> a < c`,
      REPEAT STRIP_TAC THEN tac [LT_TRANS])).eval st)
    unless (hyp th).isEmpty do throw <| .userError "hypotheses"

end HOL.Tests.Thecops
