import HOL.Proof.Grobner
/-
Tests of the theorems and conversions of `wf.ml`, `calc_num.ml`, `normalizer.ml` and
`grobner.ml`.  A comparison with upstream HOL Light, of the statements of all these theorems
and of many more calculations, is in test/calc.
-/
namespace HOL.Tests.Calc
open HOL

def pp (x : HolM Thm) : HolM String := x >>= string_of_thm

def checks (st : HolState) : List (String × Bool) := [
  ("axioms", st.theory.decls.reverse.filterMap (fun
      | .newAxiom φ => some φ
      | _ => none) = [Std.etaAx, Std.selectAx, Std.infinityAx]),
  ("standard", st.theory.decls.standard),
  ("theorems", st.theorems.toList.all fun (_, th) => th.thy.decls.standard),
  ("tables", st.thm_tables.toList.map (fun (n, t) => (n, t.full.size, t.ths.size)) =
    [("NUM", 2407, 2407), ("NUM_NORMALIZE_CONV", 38, 38)]),
  -- a theorem of a table and the one its proof refers to
  ("references", st.thm_tables.toList.all fun (n, t) => (List.range t.full.size).all fun i =>
    match st.stored? s!"{n}#{i}", t.ths[i]? with
    | some a, some b => a.concl == b.concl && a.hyps == b.hyps && a.thy.decls.standard
    | _, _ => false),
  ("stored?", (st.stored? "NUM#2407").isNone && (st.stored? "NUM").isNone &&
    (st.stored? "ADD_SYM").isSome)]

/-- `|- a op b = c` for numbers, with the expected result computed by Lean -/
def binary (c : Conv) (op : String) (a b r : Nat) : HolM String := do
  let tm ← mk_comb (← mk_comb (← mk_const (op, []), ← mk_numeral a), ← mk_numeral b)
  let th ← (← c) tm
  unless (← lhs (concl th)) == tm && (hyp th).isEmpty do failwith "another term"
  unless (← dest_numeral (← rand (concl th))) = r do failwith "another result"
  return "ok"

/-- numbers of 170 and 1000 digits -/
def a := 7 ^ 200 + 12345
def b := 3 ^ 360 * 5 + 77
def c := 7 ^ 1180 + 1234567
def d := 11 ^ 960 * 5 + 77

def cases : List (HolM String × String) := [
  (pp WF, "|- forall (<<).\n       WF (<<) <=>\n       (forall P.\n            (exists x. P x)\n" ++
    "            ==> (exists x. P x /\\ (forall y. y << x ==> ~P y)))"),
  (pp (apply_conv NUM_ADD_CONV hol!`123456789 + 987654321`), "|- 123456789 + 987654321 = 1111111110"),
  (pp (apply_conv NUM_ADD_CONV hol!`NUMERAL (BIT0 _0) + 1`), "Failure: malformed numeral"),
  (pp (apply_conv NUM_ADD_CONV hol!`x + 1`), "Failure: NUM_ADD_CONV"),
  (binary NUM_ADD_CONV "+" a b (a + b), "ok"),
  (binary NUM_MULT_CONV "*" a b (a * b), "ok"),
  (binary NUM_MULT_CONV "*" a a (a * a), "ok"),
  (binary NUM_SUB_CONV "-" a b (a - b), "ok"),
  (binary NUM_DIV_CONV "DIV" c a (c / a), "ok"),
  (binary NUM_MOD_CONV "MOD" c a (c % a), "ok"),
  (binary NUM_ADD_CONV "+" c d (c + d), "ok"),
  (binary NUM_MULT_CONV "*" c d (c * d), "ok"),
  (binary NUM_MULT_CONV "*" (2 ^ 600 - 1) (2 ^ 600 - 1) ((2 ^ 600 - 1) ^ 2), "ok"),
  (binary NUM_EXP_CONV "EXP" 3 500 (3 ^ 500), "ok"),
  (pp (apply_conv NUM_LT_CONV hol!`1000000 < 999999`), "|- 1000000 < 999999 <=> false"),
  (pp (apply_conv NUM_REDUCE_CONV hol!`if EVEN (2 EXP 10 - 1) then PRE 5 else SUC (7 MOD 4) + x`),
    "|- (if EVEN (2 EXP 10 - 1) then PRE 5 else SUC (7 MOD 4) + x) = 4 + x"),
  (pp (apply_conv NUM_COMPUTE_CONV hol!`if 3 < 5 then 2 EXP 10 else 0`),
    "|- (if 3 < 5 then 2 EXP 10 else 0) = 1024"),
  (pp (apply_conv EXPAND_CASES_CONV hol!`!n. n < 3 ==> P n`), "|- (forall n. n < 3 ==> P n) <=> P 0 /\\ P 1 /\\ P 2"),
  (pp (apply_conv EXP_MOD_CONV hol!`(3 EXP 1000000006) MOD 1000000007`),
    "|- 3 EXP 1000000006 MOD 1000000007 = 1"),
  -- numerals are values for SMT
  (pp (SMT [] hol!`x = 7 MOD 2 ==> f x = f (1:num) : A`), "|- x = 7 MOD 2 ==> f x = f 1"),
  (pp (apply_conv NUM_NORMALIZE_CONV hol!`(x + 2 * y) EXP 3`),
    "|- (x + 2 * y) EXP 3 =\n   x EXP 3 + 6 * x EXP 2 * y + 12 * x * y EXP 2 + 8 * y EXP 3"),
  (pp (NUM_RING hol!`x EXP 2 + y EXP 2 = z /\ x = 3 /\ y = 4 ==> z = 25`),
    "|- x EXP 2 + y EXP 2 = z /\\ x = 3 /\\ y = 4 ==> z = 25"),
  (pp (prove (hol!`!x y. x = 2 * y ==> x EXP 2 = 4 * y EXP 2`, CONV_TAC NUM_RING)),
    "|- forall x y. x = 2 * y ==> x EXP 2 = 4 * y EXP 2"),
  (pp (NUM_RING hol!`x * y = 0 <=> x = 0 \/ y = 0`), "|- x * y = 0 <=> x = 0 \\/ y = 0"),
  (pp (NUM_RING hol!`x + 3 = y /\ y = 7 ==> x = 5`), "Failure: find"),
  (pp (prove (hol!`!P. (!m. (!k. k < m ==> P k) ==> P m) ==> !n:num. P n`,
      GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN WF_INDUCT_TAC hol!`n:num` THEN ASM_MESON_TAC [])),
    "|- forall P.\n       (forall m. (forall k. k < m ==> P k) ==> P m) ==> (forall n. P n)")]

run_meta do
  let st ← Lean.ofExcept loadGrobner.exec
  for (n, b) in checks st do
    unless b do Lean.logError m!"{n}"
  let mut n : Nat := 0
  for (x, expected) in cases do
    let actual := match x.eval st with
      | .ok s => s
      | .error e => "Failure: " ++ e
    n := n + 1
    unless actual = expected do
      Lean.logError m!"case {n}: expected\n{expected}\nbut got\n{actual}"

end HOL.Tests.Calc
