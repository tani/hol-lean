import HOL.Library.Export
/-
Tests of `iterate.ml`: segments of the natural numbers, `NUMSEG_CONV`, `EXPAND_NSUM_CONV`,
`EXPAND_SUM_CONV`, and rewriting under sums.  A comparison with upstream HOL Light, of the statements of
all theorems and of the conversions, is in test/iterate.
-/
namespace HOL.Tests.Iterate
open HOL

def pp (x : HolM Thm) : HolM String := x >>= string_of_thm
def conv (c : Conv) (t : HolM Term) : HolM String := pp (apply_conv c t)
def tm (t : HolM Term) : HolM String := do string_of_term (← t)

def cases : List (HolM String × String) := [
  -- reading and printing
  (tm hol!`i IN (1..n) UNION {0}`, "i IN (1..n) UNION {0}"),
  (tm hol!`(m+1)..(n*2)`, "m + 1..n * 2"),
  (tm hol!`nsum(0..5)(\i. i)`, "nsum (0..5) (\\i. i)"),
  -- segments
  (conv NUMSEG_CONV hol!`2..5`, "|- 2..5 = {2, 3, 4, 5}"),
  (conv NUMSEG_CONV hol!`2..1`, "|- 2..1 = {}"),
  (conv NUMSEG_CONV hol!`2..n`, "Failure: dest_numeral"),
  (conv NUMSEG_CONV hol!`1 + 2`, "Failure: NUMSEG_CONV"),
  -- expansion of sums
  (conv EXPAND_NSUM_CONV hol!`nsum (1..3) (\i. i * i)`, "|- nsum (1..3) (\\i. i * i) = 1 * 1 + 2 * 2 + 3 * 3"),
  (conv EXPAND_NSUM_CONV hol!`nsum (3..1) f`, "|- nsum (3..1) f = 0"),
  (conv EXPAND_NSUM_CONV hol!`sum (1..3) f`, "Failure: EXPAND_NSUM_CONV"),
  (conv EXPAND_SUM_CONV hol!`sum (4..6) f`, "|- sum (4..6) f = f 4 + f 5 + f 6"),
  (conv EXPAND_SUM_CONV hol!`sum s f`, "Failure: dest_binop"),
  (conv (ONCE_DEPTH_CONV EXPAND_SUM_CONV THENC REAL_RAT_REDUCE_CONV) hol!`sum (1..10) (\i. inv(&i))`,
    "|- sum (1..10) (\\i. inv (&i)) = &7381 / &2520"),
  -- the congruences for sums
  (conv (SIMP_CONV []) hol!`nsum (1..5) (\i. if i <= 5 then i else 0)`,
    "|- nsum (1..5) (\\i. if i <= 5 then i else 0) = nsum (1..5) (\\i. i)"),
  (conv (SIMP_CONV []) hol!`sum s (\i:A. if i IN s then f i else &0)`,
    "|- sum s (\\i. if i IN s then f i else &0) = sum s f"),
  -- proofs
  (pp (prove (hol!`!n. nsum(1..n) (\i. i) = (n * (n + 1)) DIV 2`,
    INDUCT_TAC THEN ASM_REWRITE_TAC [NSUM_CLAUSES_NUMSEG] THEN ARITH_TAC)),
    "|- forall n. nsum (1..n) (\\i. i) = (n * (n + 1)) DIV 2"),
  (pp (prove (hol!`polynomial_function (\x. x pow 2 + &3 * x)`,
    SIMP_TAC [POLYNOMIAL_FUNCTION_ADD, POLYNOMIAL_FUNCTION_POW, POLYNOMIAL_FUNCTION_LMUL,
      POLYNOMIAL_FUNCTION_ID])), "|- polynomial_function (\\x. x pow 2 + &3 * x)")]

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

end HOL.Tests.Iterate

/-! Single theorems of `iterate.ml` can be exported. -/
hol_export NSUM_ADD as HOL.Tests.Iterate.nsum_add
example (A : Type) [Nonempty A] (f g : A → Nat) (s : A → Prop) (h : HOL.Const.FINITE s) :
    HOL.Const.nsum s (fun x => f x + g x) = HOL.Const.nsum s f + HOL.Const.nsum s g :=
  HOL.Tests.Iterate.nsum_add f g s h
