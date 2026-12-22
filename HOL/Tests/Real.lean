import HOL.Library.Export
/-
Tests of `realax.ml`, `calc_int.ml` and `realarith.ml`: the construction of the reals, calculation
with integers among them, and linear arithmetic.  A comparison with upstream HOL Light, of the
statements of all theorems and of the refutations found, is in test/real.
-/
namespace HOL.Tests.Real
open HOL RealArith

def pp (x : HolM Thm) : HolM String := x >>= string_of_thm
def conv (c : Conv) (t : HolM Term) : HolM String := pp (apply_conv c t)

def cases : List (HolM String × String) := [
  (pp REAL_ADD_ASSOC, "|- forall x y z. x + y + z = (x + y) + z"),
  (pp REAL_LE_TOTAL, "|- forall x y. x <= y \\/ y <= x"),
  (pp REAL_COMPLETE, "|- forall P.\n" ++
    "       (exists x. P x) /\\ (exists M. forall x. P x ==> x <= M)\n" ++
    "       ==> (exists M.\n                (forall x. P x ==> x <= M) /\\\n" ++
    "                (forall M'. (forall x. P x ==> x <= M') ==> M <= M'))"),
  (conv REAL_INT_ADD_CONV hol!`-- &7 + &5`, "|- -- &7 + &5 = -- &2"),
  (conv REAL_INT_ADD_CONV hol!`x + &5`, "Failure: REAL_INT_ADD_CONV"),
  (conv REAL_INT_POW_CONV hol!`-- &2 pow 11`, "|- -- &2 pow 11 = -- &2048"),
  (conv REAL_INT_LT_CONV hol!`-- &2 < &1`, "|- -- &2 < &1 <=> true"),
  (conv REAL_INT_REDUCE_CONV hol!`(&2 + &3) * -- &4 < &0 /\ x = &2 - &2`,
    "|- (&2 + &3) * -- &4 < &0 /\\ x = &2 - &2 <=> x = &0"),
  (conv REAL_INT_COMPUTE_CONV hol!`if &2 < &3 then abs(-- &3) pow 3 else x`,
    "|- (if &2 < &3 then abs (-- &3) pow 3 else x) = &27"),
  (return toString (← rat_of_term (← hol!`-- &3 / &2`)), "-3/2"),
  (do return toString (← rat_of_term (← hol!`&2 / &4`)), "Failure: rat_of_term"),
  (do string_of_term (← term_of_rat (-3 / 6)), "-- &1 / &2"),
  (pp (RealArith.REAL_ARITH hol!`abs(x + y) <= abs x + abs y`), "|- abs (x + y) <= abs x + abs y"),
  (pp (RealArith.REAL_ARITH hol!`min (x:real) y + max x y = x + y`), "|- min x y + max x y = x + y"),
  (pp (RealArith.REAL_ARITH hol!`&(SUC n) > &0`), "|- &(SUC n) > &0"),
  (pp (RealArith.REAL_ARITH hol!`(!x. x + y > x + z) ==> y > z`), "|- (forall x. x + y > x + z) ==> y > z"),
  (pp (RealArith.REAL_ARITH hol!`x <= y ==> x < y`), "Failure: linear_ineqs: no contradiction"),
  -- a refutation with the square of a term, for a prover given by the user
  (pp (RealArith.GEN_REAL_ARITH { intParms with prover := fun tr hyps =>
        return ← tr hyps (.Sum (.Square (← hol!`x + -- &1 * y`)) (.Axiom_lt 0)) }
      hol!`x pow 2 + y pow 2 >= &2 * x * y`), "|- x pow 2 + y pow 2 >= &2 * x * y"),
  -- one that is wrong
  (pp (RealArith.GEN_REAL_ARITH { intParms with prover := fun tr hyps => tr hyps (.Rational_lt 1) }
      hol!`x < &1`), "Failure: MP: theorems do not agree")]

run_meta do
  let st ← Frontend.getHol
  -- as after `realax.ml`
  let st ← Lean.ofExcept ((do prioritize_real; get : HolM HolState).eval st)
  let mut n : Nat := 0
  for (x, expected) in cases do
    let actual := match x.eval st with
      | .ok s => s
      | .error e => "Failure: " ++ e
    n := n + 1
    unless actual = expected do
      Lean.logError m!"case {n}: expected\n{expected}\nbut got\n{actual}"

end HOL.Tests.Real
