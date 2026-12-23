import HOL.Library.Export
import HOL.Proof.Lib
/-
Tests of `cart.ml` and `define.ml`: Cartesian powers, `DIMINDEX_CONV`, and `define`; also of
`HOL/Proof/Lib.lean`.  A comparison with upstream HOL Light, of the statements of all theorems and of many
definitions, is in test/define.
-/
namespace HOL.Tests.Define
open HOL

def pp (x : HolM Thm) : HolM String := x >>= string_of_thm
def tm (t : HolM Term) : HolM String := do string_of_term (← t)

def cases : List (HolM String × String) := [
  -- Cartesian powers
  (tm hol!`(x:real^3)$1`, "x$1"),
  (tm hol!`(lambda i. &i):real^2`, "lambda i. &i"),
  (pp (do DIMINDEX_CONV (← hol!`dimindex(:7)`)), "|- dimindex (:7) = 7"),
  (pp (HAS_SIZE_DIMINDEX_RULE hol!`:12`), "|- (:12) HAS_SIZE 12"),
  -- recursive definitions
  (pp (define hol!`fib n = if n = 0 \/ n = 1 then 1 else fib(n - 1) + fib(n - 2)`),
    "|- fib n = (if n = 0 \\/ n = 1 then 1 else fib (n - 1) + fib (n - 2))"),
  (pp (define hol!`(!m. ack 0 m = m + 1) /\ (!n. ack (SUC n) 0 = ack n 1) /\
      (!n m. ack (SUC n) (SUC m) = ack n (ack (SUC n) m))`),
    "|- (forall m. ack 0 m = m + 1) /\\ (forall n. ack (SUC n) 0 = ack n 1) /\\ (forall n m. ack (SUC n) (SUC m) = ack n (ack (SUC n) m))"),
  (pp (define hol!`collatz n = if n <= 1 then n else if EVEN n then collatz (n DIV 2) else collatz (3 * n + 1)`),
    "|- collatz n = (if n <= 1 then n else if EVEN n then collatz (n DIV 2) else collatz (3 * n + 1))"),
  (do discard <| define hol!`dbl n = n + n`; discard <| define hol!`dbl n = n + n`; return "ok", "ok"),
  (do discard <| define hol!`dbl n = n + n`; pp (define hol!`dbl n = 2 * n`),
    "Failure: define: 'dbl' is already defined"),
  (do check_axioms; return "ok", "ok"),
  (do discard <| new_axiom (← hol!`p:bool`); check_axioms; return "ok", "Failure: check_axioms: [|- p]")]

run_meta do
  let st ← Frontend.getHol
  let mut n : Nat := 0
  for (x, expected) in cases do
    let actual := match x.eval st with
      | .ok s => " ".intercalate ((s.splitToList Char.isWhitespace).filter (· ≠ ""))
      | .error e => "Failure: " ++ e
    n := n + 1
    unless actual = expected do
      Lean.logError m!"case {n}: expected\n{expected}\nbut got\n{actual}"

/-! The functions of `lib.ml`, with the results of upstream -/
section Lib
open HOL.Lib
def run [Repr α] (x : HolM α) : String := match x.eval default with
  | .ok a => (repr a).pretty 1000
  | .error e => e
#guard Lib.mergesort (fun x y => decide (x.1 ≤ y.1)) [(2, 1), (1, 1), (2, 2), (0, 0), (1, 2)] =
  [(0, 0), (1, 1), (1, 2), (2, 1), (2, 2)]
#guard Lib.allpairs (· + ·) [10, 20] [1, 2, 3] = [11, 12, 13, 21, 22, 23]
#guard Lib.range (-1) 3 = [-1, 0, 1, 2, 3] ∧ Lib.range 2 1 = []
#guard Lib.uniq [1, 1, 2, 1, 3, 3] = [1, 2, 1, 3]
#guard Lib.explode "abc" = ["a", "b", "c"] ∧ Lib.implode ["ab", "c"] = "abc"
#guard Lib.string_of_num_hex 48879 = "0xbeef" ∧ Lib.string_of_num_hex 0 = "0x0"
#guard Lib.pow2 (-3) = 1 / 8 ∧ Lib.lcm_num 4 (-6) = 12 ∧ Lib.gcd (-4) 6 = 2
#guard Lib.union' (fun x y => x % 5 = y % 5) [1, 2, 3] [6, 8] = [2, 6, 8]
#guard Lib.forall2 (· < ·) [1, 2] [2, 3] ∧ !Lib.forall2 (· < ·) [1, 2] [2]
def f : Func Nat String := (1 |-> "a") ((3 |-> "c") (2 |=> "b"))
#guard Lib.graph f = [(1, "a"), (2, "b"), (3, "c")] ∧ Lib.dom f = [1, 2, 3]
#guard run (Lib.apply f 2) = "\"b\"" ∧ run (Lib.apply f 4) = "apply" ∧ Lib.tryapplyd f 4 "z" = "z"
#guard Lib.graph (Lib.combine (· ++ ·) (· = "bx") f ((2 |-> "x") (3 |=> "y"))) = [(1, "a"), (3, "cy")]
#guard Lib.is_undefined (Lib.undefine 2 (2 |=> "b"))
#guard run (Lib.choose (Lib.undefined : Func Nat Nat)) = "choose: completely undefined function"
end Lib

end HOL.Tests.Define

/-! Single theorems of `cart.ml` can be exported, with the type of Cartesian powers. -/
hol_export DIMINDEX_GE_1 as HOL.Tests.Define.dimindex_ge_1
example (N : Type) [Nonempty N] : ∀ _ : N → Prop, 1 ≤ max (Nat.card N) 1 :=
  HOL.Tests.Define.dimindex_ge_1 (A := N)
