import HOL.Library.Export
/-
Tests of `real.ml`, `calc_rat.ml` and `int.ml`: calculation with rational numbers, fields, the
integers, divisibility, and linear arithmetic over all types of numbers.  A comparison with upstream
HOL Light, of the statements of all theorems and of the decision procedures, is in test/int.
-/
namespace HOL.Tests.Int
open HOL

def pp (x : HolM Thm) : HolM String := x >>= string_of_thm
def conv (c : Conv) (t : HolM Term) : HolM String := pp (apply_conv c t)

def cases : List (HolM String × String) := [
  -- the reals
  (conv REAL_RAT_ADD_CONV hol!`&1 / &2 + &1 / &3`, "|- &1 / &2 + &1 / &3 = &5 / &6"),
  (conv REAL_RAT_ADD_CONV hol!`x + &1 / &2`, "Failure: dest_binop"),
  (conv REAL_RAT_REDUCE_CONV hol!`inv(-- &4 / &6) pow 3 < #0.5`, "|- inv (-- &4 / &6) pow 3 < #0.5 <=> true"),
  (conv REAL_POLY_CONV hol!`(x + y / &2) pow 2`, "|- (x + y / &2) pow 2 = x pow 2 + x * y + &1 / &4 * y pow 2"),
  (pp (REAL_FIELD hol!`&0 < x ==> &1 / x - &1 / (x + &1) = &1 / (x * (x + &1))`),
    "|- &0 < x ==> &1 / x - &1 / (x + &1) = &1 / (x * (x + &1))"),
  (pp (REAL_ARITH hol!`x < y ==> x < (x + y) / &2`), "|- x < y ==> x < (x + y) / &2"),
  (pp (REAL_ARITH hol!`x < y ==> y < x`), "Failure: REAL_ARITH `x < y ==> y < x`: linear_ineqs: no contradiction"),
  (pp (SMT [] hol!`x <= y /\ y <= x ==> (f:real->A) x = f y`), "|- x <= y /\\ y <= x ==> f x = f y"),
  -- the integers
  (conv INT_REDUCE_CONV hol!`-- &7 div &2 + -- &7 rem &2`, "|- -- &7 div &2 + -- &7 rem &2 = -- &3"),
  (conv INT_POLY_CONV hol!`(x - y) * (x + y):int`, "|- (x - y) * (x + y) = x pow 2 + -- &1 * y pow 2"),
  (conv INT_POW_REM_CONV hol!`&3 pow 123456789 rem &1000`, "|- &3 pow 123456789 rem &1000 = &483"),
  (pp (INT_RING hol!`x pow 2 = y pow 2 <=> x:int = y \/ x = -- y`), "|- x pow 2 = y pow 2 <=> x = y \\/ x = --y"),
  (pp (INT_ARITH hol!`x < y:int ==> x + &1 <= y`), "|- x < y ==> x + &1 <= y"),
  (pp (INT_ARITH hol!`x = x div &3 * &3 + x rem &3 /\ x rem &3 <= &2`),
    "|- x = x div &3 * &3 + x rem &3 /\\ x rem &3 <= &2"),
  -- not decided upstream either
  (pp (INT_ARITH hol!`~(&2 * x + &1:int = &2 * y)`),
    "Failure: INT_ARITH `~(&2 * x + &1 = &2 * y)`: REAL_ARITH `~(&2 * real_of_int x + &1 = &2 * real_of_int y)`: " ++
    "linear_ineqs: no contradiction"),
  (pp (INT_ARITH hol!`x rem &6 = &0 ==> x rem &2 = &0`),
    "Failure: INT_ARITH `x rem &6 = &0 ==> x rem &2 = &0`: REAL_ARITH `...`: linear_ineqs: no contradiction"),
  (pp (INTEGER_RULE hol!`coprime(a,b) /\ a divides b * c ==> a divides c:int`),
    "|- coprime (a,b) /\\ a divides b * c ==> a divides c"),
  (pp (SMT [] hol!`x < y /\ y < x + &2 ==> (f:int->A) y = f (x + &1)`), "|- x < y /\\ y < x + &2 ==> f y = f (x + &1)"),
  -- the natural numbers
  (pp (ARITH_RULE hol!`m < n ==> m - p < n /\ SUC m <= n`), "|- m < n ==> m - p < n /\\ SUC m <= n"),
  (pp (ARITH_RULE hol!`n = 2 * n DIV 2 \/ n = 2 * n DIV 2 + 1`), "|- n = 2 * n DIV 2 \\/ n = 2 * n DIV 2 + 1"),
  (pp (ARITH_RULE hol!`m <= n ==> m < n`),
    "Failure: ARITH_RULE `m <= n ==> m < n`: REAL_ARITH `~(&0 <= real_of_int _v1 /\\\n" ++
    "  &0 <= real_of_int _v2 /\\\n  real_of_int _v1 <= real_of_int _v2 /\\\n" ++
    "  real_of_int _v2 <= real_of_int _v1)`: linear_ineqs: no contradiction"),
  (pp (prove (hol!`!m n p. m < n ==> P p ==> n < p ==> m + 1 < p`, REPEAT STRIP_TAC THEN ASM_ARITH_TAC)),
    "|- forall m n p. m < n ==> P p ==> n < p ==> m + 1 < p"),
  (pp (NUMBER_RULE hol!`gcd(a,b) divides (a + b)`), "|- gcd (a,b) divides a + b"),
  (pp coprime, "|- coprime (a,b) <=> (forall d. d divides a /\\ d divides b ==> d = 1)")]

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

end HOL.Tests.Int
