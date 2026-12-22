import HOL.Proof.Arith
import HOL.Export.Export
import HOL.Export.Num
/-
Tests of canonical forms, MESON, pairs, numerals, definitions by recursion and the theorems
up to `arith.ml`, and the export of `ADD_SYM` as a theorem about `Nat`.  A comparison with
upstream HOL Light, of the statements of all these theorems and of the number of
inferences of MESON, is in test/arith.
-/
namespace HOL.Tests.Arith
open HOL

def loaded : Except String HolState := loadArith.exec
def st : HolState := loaded.toOption.getD {}

/-- What is expected of the theory, by name. -/
def theoryChecks (st : HolState) : List (String × Bool) := [
  -- the axioms are, literally, those of `HOL/Spec/Standard.lean`
  ("axioms", st.theory.decls.reverse.filterMap (fun
      | .newAxiom φ => some φ
      | _ => none) = [Std.etaAx, Std.selectAx, Std.infinityAx]),
  ("INFINITY_AX", st.theorems[("INFINITY_AX" : String)]?.map concl = some Std.infinityAx),
  ("declarations", [Std.declSelect, Std.declInd, Std.defOneOne, Std.defOnto].all fun d =>
    decide (d ∈ st.theory.decls)),
  ("standard", st.theory.decls.standard),
  ("size", st.theorems.size = 634),
  ("theorems", st.theorems.toList.all fun (_, th) => th.thy.decls.standard),
  -- only the schemes used by derived rules have hypotheses
  ("hypotheses", st.theorems.toList.all fun (n, th) =>
    (hyp th).isEmpty || n.endsWith ".pth" || n.endsWith ".rth" || n.startsWith "DISJ_ACI_RULE.pth" ||
    ["SAT_CONJUNCTS.", "SAT_LITFIX.", "SAT_RESOLVE.", "SMT_WITNESS.pth_neg", "sat_defin"].any
      fun s => n.startsWith s)]

def pp (x : HolM Thm) : HolM String := x >>= string_of_thm
def ppt (x : HolM Term) : HolM String := x >>= string_of_term
/-- The theorem proved by MESON and the number of inferences of the search. -/
def mes (ths : List (HolM Thm)) (tm : HolM Term) : HolM String := do
  let tm ← tm
  let th ← MESON ths tm
  if concl th != tm || !(hyp th).isEmpty then failwith "another theorem"
  return toString (← get).inferences

/-! ### Canonical forms and MESON -/

def mesonCases : List (HolM String × String) := [
  (pp (apply_conv NNF_CONV hol!`~(!x:A. P x ==> ?!y:B. Q x y)`),
  "|- ~(forall x. P x ==> (existsunique y. Q x y)) <=>\n   (exists x.\n        P x /\\\n" ++
  "        ((forall y. ~Q x y) \\/ (exists y y'. Q x y /\\ Q x y' /\\ ~(y' = y))))"),
  (pp (apply_conv (NNFC_CONV THENC CNF_CONV) hol!`(p <=> q) ==> r`),
  "|- (p <=> q) ==> r <=> (p \\/ q \\/ r) /\\ (r \\/ ~p \\/ ~q)"),
  (pp (apply_conv (ASSOC_CONV CONJ_ASSOC) hol!`(a /\ b) /\ (c /\ d) /\ e`),
  "|- (a /\\ b) /\\ (c /\\ d) /\\ e <=> a /\\ b /\\ c /\\ d /\\ e"),
  (mes [] hol!`(!x:A. P x ==> Q x) /\ P a ==> ?x. Q x`, "4"),
  (mes [] hol!`~(?x:A. !y. P y x <=> ~P y y)`, "8"),
  (mes [] hol!`(!x:A. ?y:B. P x y) <=> ?f. !x. P x (f x)`, "2"),
  -- a problem of Łoś
  (mes [] hol!`(!x y z. P x y /\ P y z ==> P x z) /\
      (!x y z. Q x y /\ Q y z ==> Q x z) /\
      (!x y. P x y ==> P y x) /\ (!x y:A. P x y \/ Q x y)
      ==> (!x y. P x y) \/ (!x y. Q x y)`, "23107"),
  (mes [EQ_SYM_EQ] hol!`(@x:A. x = a) = a`, "2"),
  (pp (prove (hol!`P (a:A) ==> (!x. P x ==> Q x) ==> Q a`,
    REPEAT DISCH_TAC THEN ASM_MESON_TAC [])), "|- P a ==> (forall x. P x ==> Q x) ==> Q a"),
  (pp (prove (hol!`p /\ ~p:bool`, GEN_MESON_TAC 0 3 1 [])), "Failure: solve_goal: Too deep")]

/-! ### Pairs -/

def pairCases : List (HolM String × String) := [
  (pp (apply_conv GEN_BETA_CONV hol!`(\(x,y,z). f x y z:D) (a:A,b:B,c:C)`),
  "|- (\\(x,y,z). f x y z) (a,b,c) = f a b c"),
  (pp (apply_conv (REWRITE_CONV []) hol!`(\((x,y),z). f x y z:D) ((a:A,b:B),c:C)`),
  "|- (\\((x,y),z). f x y z) ((a,b),c) = f a b c"),
  (pp (apply_conv let_CONV hol!`let (x,y) = (a:A,b:B) and z = c:C in f x y z : D`),
  "|- (let x,y = a,b and z = c in f x y z) = f a b c"),
  (pp (prove (hol!`(let (x,y) = p in x) = FST (p:A#B)`, LET_TAC THEN ASM_MESON_TAC [FST])),
  "|- (let x,y = p in x) = FST p"),
  (pp (new_definition hol!`SWAP ((x:A),(y:B)) z = (y,x,z:C)`), "|- forall y x z. SWAP (x,y) z = y,x,z"),
  -- the definition again gives the same theorem, and nothing is declared
  (do
    let d := new_definition hol!`SWAP ((x:A),(y:B)) z = (y,x,z:C)`
    let th ← d
    let n := (← get).theory.decls.length
    let th' ← d
    return toString (equals_thm th th' && (← get).theory.decls.length = n), "true")]

/-! ### Numerals, definitions and arithmetic -/

def numCases : List (HolM String × String) := [
  (ppt (mk_numeral 12345678901234567890), "12345678901234567890"),
  (ppt hol!`0 + 007 * SUC 1`, "0 + 7 * SUC 1"),
  (do return toString (← dest_numeral (← hol!`4294967296`)), "4294967296"),
  (do return toString ((← mk_numeral 6) == (← hol!`NUMERAL (BIT0 (BIT1 (BIT1 _0)))`)), "true"),
  (do return toString (is_numeral (← hol!`BIT1 _0`)), "false"),
  (pp (new_specification ["EVN"] (prove (hol!`?n. EVEN n /\ 1 < n`,
    EXISTS_TAC hol!`2` THEN REWRITE_TAC [TWO, ONE, EVEN, LT_SUC, LT_0]))),
  "|- EVEN EVN /\\ 1 < EVN"),
  -- the recursion is on the second argument, and there is another one
  (pp (new_recursive_definition num_RECURSION
    hol!`(!m f. ITR f 0 m = m:A) /\ (!f n m. ITR f (SUC n) m = ITR f n (f m))`),
  "|- (forall m f. ITR f 0 m = m) /\\\n   (forall f n m. ITR f (SUC n) m = ITR f n (f m))"),
  (pp (prove (hol!`!n. n < 2 EXP n`, INDUCT_TAC THEN
    REWRITE_TAC [EXP, ONE, LT_0, MULT_2] THEN REWRITE_TAC [ADD1] THEN
    MATCH_MP_TAC LTE_ADD2 THEN ASM_REWRITE_TAC [ONE, LE_SUC_LT] THEN
    ASM_MESON_TAC [LET_TRANS, LE_0])),
  "|- forall n. n < 2 EXP n"),
  (pp (apply_conv NUM_CANCEL_CONV hol!`a + b + c = c + a`), "|- a + b + c = c + a <=> b = 0"),
  (pp (apply_conv MOD_DOWN_CONV hol!`((x MOD n) * (y MOD n) + z) MOD n`),
  "|- (x MOD n * y MOD n + z) MOD n = (x * y + z) MOD n"),
  (pp (apply_conv BITS_ELIM_CONV hol!`f (BIT1 (BIT0 n)) 12 _0 : bool`),
  "|- f (BIT1 (BIT0 n)) 12 _0 <=> f (2 * 2 * n + 1) 12 0"),
  (pp ADD_SYM, "|- forall m n. m + n = n + m"),
  (pp DIVISION, "|- forall m n. ~(n = 0) ==> m = m DIV n * n + m MOD n /\\ m MOD n < n")]

/-! ### Run the cases

in one evaluation, since `loadArith` takes most of the time. -/

run_meta do
  let st ← Lean.ofExcept loaded
  for (n, b) in theoryChecks st do
    unless b do Lean.logError m!"{n}"
  let mut n : Nat := 0
  for (x, expected) in mesonCases ++ pairCases ++ numCases do
    let actual := match x.eval st with
      | .ok s => s
      | .error e => "Failure: " ++ e
    n := n + 1
    unless actual = expected do
      Lean.logError m!"case {n}: expected\n{expected}\nbut got\n{actual}"

/-! ### Export

`!m n. m + n = n + m`, proved by induction in HOL from the axiom of infinity, as a theorem
of Lean about the natural numbers of Lean, and some others. -/

open Lean Export in
run_meta do
  let st ← Lean.ofExcept loaded
  for (n, l) in [(("ADD_SYM" : String), `add_sym), ("EQ_ADD_LCANCEL", `eq_add_lcancel),
      ("LE_LT", `le_lt), ("num_WOP", `num_wop), ("EXP_ADD", `exp_add), ("SUB_ADD", `sub_add)] do
    let some th := st.theorems[n]? | throwError n
    exportThm th (fun n => st.theorems[n]?) (`HOL.Tests.Arith ++ l)

/-- info: HOL.Tests.Arith.add_sym (m n : Nat) : m + n = n + m -/
#guard_msgs in #check add_sym
example : ∀ m n : Nat, m + n = n + m := add_sym
/-- info: 'HOL.Tests.Arith.add_sym' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms add_sym
/-- info: HOL.Tests.Arith.eq_add_lcancel (m n p : Nat) : m + n = m + p ↔ n = p -/
#guard_msgs in #check eq_add_lcancel
/-- info: HOL.Tests.Arith.le_lt (m n : Nat) : m ≤ n ↔ m < n ∨ m = n -/
#guard_msgs in #check le_lt
/-- info: HOL.Tests.Arith.num_wop (P : Nat → Prop) : (∃ n, P n) ↔ ∃ n, P n ∧ ∀ (m : Nat), m < n → ¬P m -/
#guard_msgs in #check num_wop
/-- info: HOL.Tests.Arith.exp_add (m n p : Nat) : m ^ (n + p) = m ^ n * m ^ p -/
#guard_msgs in #check exp_add
/-- info: HOL.Tests.Arith.sub_add (m n : Nat) : n ≤ m → m - n + n = m -/
#guard_msgs in #check sub_add

end HOL.Tests.Arith
