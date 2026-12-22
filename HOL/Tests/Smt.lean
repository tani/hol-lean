import HOL.Proof.Arith
/-
Tests of quotient types, SAT_RULE, SMT and the reduction of terms by `Compute`.  The numbers
are the statistics of the search (`HolState.sat_stats`), which are those of upstream HOL Light:
the comparison with it, on more problems, is in test/smt.
-/
namespace HOL.Tests.Smt
open HOL

def pp (x : HolM Thm) : HolM String := x >>= string_of_thm

/-- The statistics if the theorem is proved -/
def stats (x : HolM Term → HolM Thm) (tm : HolM Term) : HolM String := do
  let tm ← tm
  let th ← x (return tm)
  if concl th != tm || !(hyp th).isEmpty then failwith "another theorem"
  return toString (← get).sat_stats
def sat := stats SAT_RULE
def smt [BasicConvs] (ths : List (HolM Thm)) := stats (SMT ths)

def cases : List (HolM String × String) := [
  -- SAT_RULE: variables, clauses, decisions, conflicts
  (sat hol!`p /\ q ==> q /\ p`, "[2, 4, 0, 0]"),
  (pp (SAT_RULE hol!`p ==> q`), "Failure: SAT_RULE: not a tautology"),
  (pp (SAT_RULE hol!`x:A`), "Failure: mk_neg"),
  (pp (prove (hol!`p ==> (p ==> q) ==> q \/ r`, REPEAT DISCH_TAC THEN ASM_SAT_TAC)),
  "|- p ==> (p ==> q) ==> q \\/ r"),
  -- SMT: also checks, clauses added and terms
  (smt [LE_CASES] hol!`!P. (!x y z. P x y z ==> P y x z /\ P x z y) /\
      (!x y z. x <= y /\ y <= z ==> P x y z) ==> !x y z. P x y z`, "[146, 364, 62, 5, 9, 143, 249]"),
  (smt [ADD_SUB, ADD_SYM, LE_EXISTS] hol!`!m n. n <= m ==> ((m - n) + n = m)`,
  "[34, 75, 1, 0, 9, 27, 100]"),
  (smt [PAIR] hol!`!P. (!p:A#B. P p) <=> (!p1 p2. P(p1,p2))`, "[41, 84, 15, 2, 9, 43, 110]"),
  (pp (SMT [] hol!`(!x:A. P x) ==> Q a`), "Failure: SMT: no proof found"),
  (pp (GEN_SMT 3 [] hol!`(!n. P n ==> P(SUC n)) /\ P 0 ==> P(SUC(SUC(SUC(SUC 0))))`),
  "Failure: SMT: too many instances"),
  (pp (prove (hol!`P (a:A) ==> (!x. P x ==> Q x) ==> Q a`, REPEAT DISCH_TAC THEN ASM_SMT_TAC [])),
  "|- P a ==> (forall x. P x ==> Q x) ==> Q a"),
  -- quotients
  (do
    let r := hol!`\x y:num. EVEN x <=> EVEN y`
    let (_, b) ← define_quotient_type "bit" ("mk_bit", "dest_bit") r
    let refl := prove (hol!`!x:num. (\x y. EVEN x <=> EVEN y) x x`, REWRITE_TAC [])
    let trans := prove (hol!`!x y z:num. (\x y. EVEN x <=> EVEN y) x y /\
      (\x y. EVEN x <=> EVEN y) y z ==> (\x y. EVEN x <=> EVEN y) x z`, SMT_TAC [])
    let (d, _) ← lift_function (return b) (refl, trans) "bit_suc" (prove (hol!`!x x':num.
      (\x y. EVEN x <=> EVEN y) x x' ==> (\x y. EVEN x <=> EVEN y) (SUC x) (SUC x')`,
      REWRITE_TAC [EVEN] THEN SMT_TAC []))
    return string_of_type (type_of (← hol!`bit_suc`)) ++ " " ++ toString (hyp d).length, "bit->bit 0"),
  -- reduction
  (do
    let cs ← Compute.new_compset [ADD, MULT, FACT, ONE]
    pp (apply_conv (Compute.CBV_CONV cs) hol!`FACT(SUC(SUC(SUC 0)))`),
  "|- FACT (SUC (SUC (SUC 0))) = SUC (SUC (SUC (SUC (SUC (SUC 0)))))"),
  (pp (apply_conv Compute.EVAL_CONV hol!`if T \/ p then (\x. x) (a:A) else b`),
  "|- (if true \\/ p then (\\x. x) a else b) = a"),
  (do
    Compute.add_funs [ADD]
    pp (apply_conv (Compute.RESTR_EVAL_CONV [hol!`(/\)`]) hol!`0 + n = n /\ T`),
  "|- 0 + n = n /\\ true <=> true /\\ true")]

run_meta do
  let st ← Lean.ofExcept loadArith.exec
  let mut n : Nat := 0
  for (x, expected) in cases do
    let actual := match x.eval st with
      | .ok s => s
      | .error e => "Failure: " ++ e
    n := n + 1
    unless actual = expected do
      Lean.logError m!"case {n}: expected\n{expected}\nbut got\n{actual}"

/-! ### Solvers and values are found by their names, in the instance at the place of use -/

/-- `a < b /\ b < c` gives `a < c`. -/
def order (rep : Term → Term) (lits : List Term) : HolM (List Thm) := do
  let lts := lits.filterMap fun
    | l@(.comb (.comb (.const "<" _) a) b) => some (l, a, b)
    | _ => none
  return (← lts.mapM fun (l1, _, b) => mapfilter (fun (l2, c, _) => do
    if rep b != rep c || b != c then fail else
    MATCH_MP LT_TRANS (CONJ (ASSUME l1) (ASSUME l2))) lts).flatten

def goal : HolM Thm := SMT [] hol!`a < b /\ b < c /\ c < d ==> a < d`
def extended : HolM String := do
  extend_smt_theories "order"
  pp goal
instance : BasicConvs := BasicConvs.extendTheory inferInstance "order" order
def extended' : HolM String := do
  extend_smt_theories "order"
  pp (SMT [] hol!`a < b /\ b < c /\ c < d ==> a < d`)
def extended'' : HolM String := do
  extend_smt_theories "order"
  pp goal

run_meta do
  let st ← Lean.ofExcept loadArith.exec
  for (x, expected) in [
      (pp goal, "Failure: SMT: no proof found"),
      (extended, "Failure: no instance of BasicConvs has the theory order"),
      (extended', "|- a < b /\\ b < c /\\ c < d ==> a < d"),
      (extended'', "Failure: no instance of BasicConvs has the theory order")] do
    let actual := match x.eval st with
      | .ok s => s
      | .error e => "Failure: " ++ e
    unless actual = expected do
      Lean.logError m!"expected\n{expected}\nbut got\n{actual}"

end HOL.Tests.Smt
