import HOL.Export.Export
import HOL.Tests.ExportRules
/- Tests of the translation of HOL theorems into native Lean theorems. -/
namespace HOL.Tests.Export
open Lean Elab Command Meta
open HOL.Std HOL.Kernel HOL.Term HOL.Export HOL.Tests.Rules

/-- The standard theory. -/
def T₀ : M Theory := mkTheory decls

def noStored : String → Option Thm := fun _ => none

/-- Export the result of a computation of a theorem. -/
def exportM (e : M Thm) (n : Name) (stored : String → Option Thm := noStored) : CommandElabM Unit := do
  match e with
  | .ok th => exportThmCmd th stored ((← getCurrNamespace) ++ n)
  | .error m => throwError m

def x : Term := .var "x" A
def y : Term := .var "y" A
def P : Term := .var "P" (.fn A .bool)

/-! ### Logic -/

def impRefl : M Thm := do DISCH p (← ASSUME (← T₀) p)
run_cmd exportM impRefl `imp_refl
/-- info: HOL.Tests.Export.imp_refl (p : Prop) : p → p -/
#guard_msgs in #check imp_refl

def andComm : M Thm := do
  let h ← ASSUME (← T₀) (and p q)
  GEN "p" .bool (← GEN "q" .bool (← DISCH (and p q) (← CONJ (← CONJUNCT2 h) (← CONJUNCT1 h))))
run_cmd exportM andComm `and_comm
example : ∀ p q : Prop, p ∧ q → q ∧ p := and_comm
/-- info: HOL.Tests.Export.and_comm (p q : Prop) : p ∧ q → q ∧ p -/
#guard_msgs in #check and_comm
/-- info: 'HOL.Tests.Export.and_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms and_comm

-- hypotheses and free variables; `=` on `Prop` becomes `↔`
def hyps : M Thm := do
  EQ_MP (← SYM (← ASSUME (← T₀) (mkEq p q))) (← ASSUME (← T₀) q)
run_cmd exportM hyps `hyps_test
/-- info: HOL.Tests.Export.hyps_test (p q : Prop) (h : q) : (p ↔ q) → p -/
#guard_msgs in #check hyps_test

def existsIntro : M Thm := do
  let h ← ASSUME (← T₀) (.comb P x)
  let e ← EXISTS (lam "x" A (.comb P x)) x h
  GEN "P" (.fn A .bool) (← GEN "x" A (← DISCH (.comb P x) e))
run_cmd exportM existsIntro `exists_intro
example {A : Type} [Nonempty A] : ∀ (P : A → Prop) (x : A), P x → ∃ x, P x := exists_intro

/-! ### Axioms -/

run_cmd do exportM (do axm (← T₀) etaAx) `eta
example {A B : Type} [Nonempty A] [Nonempty B] : ∀ t : A → B, (fun x => t x) = t := eta
run_cmd do exportM (do axm (← T₀) selectAx) `select
example {A : Type} [Nonempty A] : ∀ (P : A → Prop) (x : A), P x → P (Classical.epsilon P) := select
run_cmd do exportM (do axm (← T₀) infinityAx) `infinity
example : ∃ f : Individual → Individual, (∀ x y, f x = f y → x = y) ∧ ¬ ∀ y, ∃ x, f x = y := infinity
/-- info: 'HOL.Tests.Export.infinity' depends on axioms: [propext] -/
#guard_msgs in #print axioms infinity

/-! ### Definitions of all constants of `bool.ml` agree with their counterparts -/

run_cmd do
  for (c, i) in ["T", "/\\", "==>", "!", "?", "\\/", "F", "~", "ONE_ONE", "ONTO"].zipIdx do
    exportM (do defn (← T₀) c) (.mkSimple s!"def_{i}")
example : (∃ x : Nat, x = x) = ∀ q : Prop, (∀ x : Nat, x = x → q) → q := congrFun def_4 _

/-- Further constants: `?!` and `COND`. -/
def T₁ : M Theory := do
  let P : Term := .var "P" (.fn A .bool)
  let uex := lam "P" (.fn A .bool) <| and (.comb (.const "?" (.fn (.fn A .bool) .bool)) P) <|
    all "x" A <| all "y" A <| imp (and (.comb P x) (.comb P y)) (mkEq x y)
  let t := .var "t" .bool
  let t₁ := .var "t1" A
  let t₂ := .var "t2" A
  let cond := lam "t" .bool <| lam "t1" A <| lam "t2" A <|
    .comb (.const "@" selTy) <| lam "x" A <| and (imp (mkEq t tT) (mkEq x t₁)) (imp (mkEq t tF) (mkEq x t₂))
  [.constDef "?!" uex, .constDef "COND" cond].foldlM declare (← T₀)
run_cmd exportM (do defn (← T₁) "?!") `uex_def
run_cmd exportM (do defn (← T₁) "COND") `cond_def
run_cmd exportM (do
    let a := .const "?!" (.fn (.fn A .bool) .bool)
    REFL (← T₁) (.comb a (lam "z" A (.comb P (.var "z" A))))) `uex_refl
/-- info: HOL.Tests.Export.uex_refl {A : Type} [Nonempty A] (P : A → Prop) :
  (∃ z, P z ∧ ∀ (z' : A), P z' → z' = z) ↔ ∃ z, P z ∧ ∀ (z' : A), P z' → z' = z -/
#guard_msgs in #check uex_refl

/-! ### Instantiation: capture and clashes of names -/

-- (\y. x)[y/x]
run_cmd exportM (do INST [(y, "x", A)] (← REFL (← T₀) (lam "y" A x))) `capture
example {A : Type} [Nonempty A] (y : A) : (fun _ : A => y) = fun _ => y := capture y
run_cmd exportM (do INST_TYPE [(.bool, "A")] (← REFL (← T₀) (lam "x" A (.var "x" .bool)))) `clash
example (x : Prop) : (fun _ : Prop => x) = fun _ => x := clash x
-- two variables of the same name, identified by the instantiation; swapping of types
run_cmd exportM (do
    let th ← CONJ (← ASSUME (← T₀) (mkEq x x)) (← ASSUME (← T₀) (mkEq (.var "x" B) (.var "x" B)))
    INST_TYPE [(.bool, "A"), (.bool, "B")] (← INST_TYPE [(B, "A"), (A, "B")] th)) `identified
example (x : Prop) : (x ↔ x) → ((x ↔ x) ∧ (x ↔ x)) := identified x
-- simultaneous substitution
run_cmd exportM (do INST [(q, "p", .bool), (p, "q", .bool)] (← ASSUME (← T₀) (imp p q))) `swapped
example (p q : Prop) : (q → p) → q → p := swapped p q

/-! ### Automatic definitions -/

/-- `KI = \x:A y:B. y`, and a type isomorphic to `bool->A` given by a predicate. -/
def T₂ : M (Theory × Thm × Thm × Thm) := do
  let T ← declare (← T₀) (.constDef "K-I" (lam "x" A (lam "y" B (.var "y" B))))
  let fty := .fn .bool A
  let pred := lam "f" fty (mkEq (.comb (.var "f" fty) tT) (.comb (.var "f" fty) tT))
  let f := .var "g" fty
  let w ← EQ_MP (← SYM (← BETA_CONV T (.comb pred f))) (← REFL T (.comb f tT))
  let (T, h₁, h₂) ← newBasicTypeDefinition T "pr" ("mk_pr", "dest_pr") w
  return (T, w, h₁, h₂)

def T₂' : M Theory := return (← T₂).1
def stored₂ : String → Option Thm := fun n =>
  if n = tyWitnessName "pr" then (do return (← T₂).2.1 : M Thm).toOption else none

run_cmd exportM (do defn (← T₂') "K-I") `KI_def
example {A B : Type} [Nonempty A] [Nonempty B] : @HOL.Const.«K-I» A _ B _ = fun _ y => y := KI_def
run_cmd exportM (do return (← T₂).2.2.1) `abs_rep stored₂
/-- info: HOL.Tests.Export.abs_rep {A : Type} [Nonempty A] (a : Types.pr A) : Const.mk_pr (Const.dest_pr a) = a -/
#guard_msgs in #check abs_rep
run_cmd exportM (do return (← T₂).2.2.2) `rep_abs stored₂
/-- info: HOL.Tests.Export.rep_abs {A : Type} [Nonempty A] (r : Prop → A) : r True = r True ↔ Const.dest_pr (Const.mk_pr r) = r -/
#guard_msgs in #check rep_abs
/-- info: 'HOL.Tests.Export.rep_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rep_abs

-- a constant of the same name defined differently is noticed
/-- error: hol export: the Lean definition made earlier for 'K-I' does not agree with its HOL definition in the present theory -/
#guard_msgs in run_cmd
  exportM (do
    let T ← declare (← T₀) (.constDef "K-I" (lam "x" B (lam "y" A (.var "x" B))))
    defn T "K-I") `KI_wrong
-- and a type, also by a theorem without the two constants
/-- error: hol export: the Lean definition made earlier for the type 'pr' does not agree with its HOL definition in the present theory -/
#guard_msgs in run_cmd
  exportM (do
    let T ← T₀
    let fty := .fn .bool A
    let pred := lam "f" fty (mkEq (.comb (.var "f" fty) tT) (.comb (.var "f" fty) (.const "F" .bool)))
    let f := lam "b" .bool x
    let e ← TRANS (← BETA_CONV T (.comb f tT)) (← SYM (← BETA_CONV T (.comb f (.const "F" .bool))))
    let w ← EQ_MP (← SYM (← BETA_CONV T (.comb pred f))) e
    let (T, _, _) ← newBasicTypeDefinition T "pr" ("mk_pr", "dest_pr") w
    REFL T (.var "x" (.app "pr" [A]))) `pr_wrong

-- constants without definition or counterpart
/-- error: hol export: the constant 'c' has no definition; register a Lean term with `hol_map_const` -/
#guard_msgs in run_cmd exportM (do REFL (← declare (← T₀) (.newConst "c" .bool)) (.const "c" .bool)) `no_c

/-! ### Stored theorems -/

/-- `AND_COMM'` uses `IMP_REFL` twice, by reference. -/
def st : String → Option Thm := fun
  | "IMP_REFL" => impRefl.toOption
  | "TWICE" => (do
      let a := (← impRefl).store "IMP_REFL"
      CONJ a (← INST [(q, "p", .bool)] a) : M Thm).toOption
  | "LOOP" => (do return (← TRUTH (← T₀)).store "LOOP2" : M Thm).toOption
  | "LOOP2" => (do return (← TRUTH (← T₀)).store "LOOP" : M Thm).toOption
  | "MAPPED" => (do return (← andComm).store "MAPPED" : M Thm).toOption
  | "FALSE" => (do return (← impRefl).store "FALSE" : M Thm).toOption
  | _ => none

/-- error: hol export: no theorem is stored as 'MISSING' -/
#guard_msgs in run_cmd exportM (do CONJ ((← andComm).store "MISSING") (← TRUTH (← T₀))) `twice0 st
run_cmd do
  let some th := st "TWICE" | throwError "TWICE"
  exportM (pure (th.store "TWICE")) `twice st
example (p q : Prop) : (p → p) ∧ (q → q) := twice p q
-- each stored theorem has become one theorem in Lean
/-- info: HOL.Theorem.TWICE : ∀ (p q : Prop), HOL.Export.Imp p p ∧ HOL.Export.Imp q q -/
#guard_msgs in set_option pp.fullNames true in #check @HOL.Theorem.TWICE
run_cmd exportM (do return (← impRefl).store "IMP_REFL") `imp_refl' st
#guard_msgs in run_cmd do
  if (← getEnv).contains (`HOL.Theorem ++ `IMP_REFL_1) then throwError "translated twice"

/-- error: hol export: the proof of 'LOOP2' depends on itself -/
#guard_msgs in run_cmd exportM (do return (← TRUTH (← T₀)).store "LOOP2") `loop st

theorem mapped (p q : Prop) (h : p ∧ q) : q ∧ p := ⟨h.2, h.1⟩
hol_map_thm "MAPPED" := mapped
run_cmd exportM (do return (← andComm).store "MAPPED") `use_mapped st
example : ∀ p q : Prop, p ∧ q → q ∧ p := use_mapped
/-- info: 'HOL.Tests.Export.use_mapped' does not depend on any axioms -/
#guard_msgs in #print axioms use_mapped

-- a registered proof of something else is refused
hol_map_thm "FALSE" := trivial
/-- error: hol export: the proof registered for the theorem 'FALSE' proves
  True
instead of
  ∀ (p : Prop), Imp p p
or its native form
  ∀ (p : Prop), p → p -/
#guard_msgs in run_cmd exportM (do return (← impRefl).store "FALSE") `wrong st

/-! ### Large proofs -/

/-- `2 ^ n` steps as a tree, `n` as a graph. -/
def dag : Nat → Thm → M Thm
  | 0, th => pure th
  | n + 1, th => do
    let th' ← TRANS th (← SYM th)
    -- alternate with binders and instantiations, which copy proofs
    let th' ← if n % 3 = 0 then do
        let l ← ABS ("x", A) th'
        TRANS (← SYM (← BETA_CONV th.thy (.comb (← lhand l.concl) x))) (← TRANS (← AP_THM l x) (← BETA_CONV th.thy (.comb (← rand l.concl) x)))
      else if n % 3 = 1 then INST [(x, "y", A)] (← INST [(y, "x", A)] (← TRANS th' th'))
      else TRANS th' th'
    dag n th'

run_cmd exportM (do dag 200 (← BETA_CONV (← T₀) (.comb (lam "x" A x) x))) `big_dag

/-- A deep proof. -/
def deep : Nat → Thm → Thm → M Thm
  | 0, _, th => pure th
  | n + 1, a, th => do deep n a (← TRANS th a)
run_cmd exportM (do
  let a ← ASSUME (← T₀) (mkEq x x)
  deep 20000 a a) `deep_proof
example {A : Type} [Nonempty A] (x : A) : x = x → x = x := deep_proof x

/-! ### Natural numbers

The definitions of `nums.ml`, whose counterparts are operations on `Nat`. -/

abbrev num : Ty := .app "num" []
def i2i : Ty := .fn ind ind
def n2n : Ty := .fn num num
def zeroI : Term := .const "IND_0" ind
def sucI (t : Term) : Term := .comb (.const "IND_SUC" i2i) t
def sucN (t : Term) : Term := .comb (.const "SUC" n2n) t
def zero : Term := .comb (.const "NUMERAL" n2n) (.const "_0" num)

/-- The definitions from `IND_SUC` to `BIT1`, and `num_tydef`. -/
def numTheory : M (Theory × Thm × Thm) := do
  let sel (x : String) (ty : Ty) (t : Term) : Term :=
    .comb (.const "@" (.fn (.fn ty .bool) ty)) (.abs x ty t)
  let f : Term := .var "f" i2i
  let iv (s : String) : Term := .var s ind
  let R : Term := .var "NUM_REP'" (.fn ind .bool)
  let spec (f z : Term) : Term :=
    and (all "x1" ind <| all "x2" ind <|
        mkEq (mkEq (.comb f (iv "x1")) (.comb f (iv "x2"))) (mkEq (iv "x1") (iv "x2")))
      (all "x" ind <| not <| mkEq (.comb f (iv "x")) z)
  let hyp := all "a" ind <| imp
    (or (mkEq (iv "a") zeroI) (ex "i" ind <| and (mkEq (iv "a") (sucI (iv "i"))) (.comb R (iv "i"))))
    (.comb R (iv "a"))
  let n : Term := .var "n" num
  let T ← [
    .constDef "IND_SUC" <| sel "f" i2i <| ex "z" ind <| spec f (iv "z"),
    .constDef "IND_0" <| sel "z" ind <| spec (.const "IND_SUC" i2i) (iv "z"),
    .constDef "NUM_REP" <| lam "a" ind <| all "NUM_REP'" (.fn ind .bool) <| imp hyp (.comb R (iv "a"))
    ].foldlM declare (← T₀)
  -- `⊢ NUM_REP IND_0`
  let h ← SPEC zeroI (← ASSUME T hyp)
  let i := and (mkEq zeroI (sucI (iv "i"))) (.comb R (iv "i"))
  let h ← MP h (← DISJ1 (← REFL T zeroI) (ex "i" ind i))
  let h ← GEN "NUM_REP'" (.fn ind .bool) (← DISCH hyp h)
  let w ← EQ_MP (← SYM (← BETA_RULE (← AP_THM (← defn T "NUM_REP") zeroI))) h
  let (T, h₁, h₂) ← newBasicTypeDefinition T "num" ("mk_num", "dest_num") w
  let fn : Term := .var "fn" n2n
  let T ← [
    .constDef "_0" <| .comb (.const "mk_num" (.fn ind num)) zeroI,
    .constDef "SUC" <| lam "n" num <| .comb (.const "mk_num" (.fn ind num)) <| sucI <|
      .comb (.const "dest_num" (.fn num ind)) n,
    .constDef "NUMERAL" <| lam "n" num n,
    .constDef "BIT0" <| sel "fn" n2n <| and (mkEq (.comb fn zero) zero) <|
      all "n" num <| mkEq (.comb fn (sucN n)) (sucN (sucN (.comb fn n))),
    .constDef "BIT1" <| lam "n" num <| sucN (.comb (.const "BIT0" n2n) n),
    .newConst "+" (.fn num n2n)].foldlM declare T
  return (T, h₁, h₂)

def numT : M Theory := return (← numTheory).1

run_cmd exportM (return (← numTheory).2.1) `num_abs_rep
/-- info: HOL.Tests.Export.num_abs_rep (a : Nat) : Num.mk_num (Num.dest_num a) = a -/
#guard_msgs in #check num_abs_rep
run_cmd exportM (return (← numTheory).2.2) `num_rep_abs
run_cmd do
  for (c, i) in ["IND_SUC", "IND_0", "NUM_REP", "_0", "SUC", "NUMERAL", "BIT0", "BIT1"].zipIdx do
    exportM (do defn (← numT) c) (.mkSimple s!"num_def_{i}")
/-- info: HOL.Tests.Export.num_def_4 : (fun n => n + 1) = fun n => Num.mk_num (Num.IND_SUC (Num.dest_num n)) -/
#guard_msgs in #check num_def_4

/-- `NUMERAL (BIT1 (BIT0 (BIT1 _0)))` -/
def five : Term :=
  let bit (b : String) (t : Term) : Term := .comb (.const b n2n) t
  bit "NUMERAL" (bit "BIT1" (bit "BIT0" (bit "BIT1" (.const "_0" num))))
def plus (a b : Term) : Term := app2 (.const "+" (.fn num n2n)) a b

run_cmd exportM (do REFL (← numT) (plus five (.var "n" num))) `five_plus
/-- info: HOL.Tests.Export.five_plus (n : Nat) : 5 + n = 5 + n -/
#guard_msgs in #check five_plus

/-- error: hol export: the constant 'UNDEF' has no definition; register a Lean term with `hol_map_const` -/
#guard_msgs in run_cmd exportM (do REFL (← declare (← numT) (.newConst "UNDEF" num)) (.const "UNDEF" num)) `undef

/-- The clauses `ADD`, as an assumption. -/
def addClauses : Term :=
  let m : Term := .var "m" num
  let n : Term := .var "n" num
  and (all "n" num <| mkEq (plus zero n) n)
    (all "m" num <| all "n" num <| mkEq (plus (sucN m) n) (sucN (plus m n)))
run_cmd exportM (do ASSUME (← numT) addClauses) `add
example : ((∀ n, 0 + n = n) ∧ ∀ m n : Nat, m + 1 + n = m + n + 1) →
    (∀ n, 0 + n = n) ∧ ∀ m n : Nat, m + 1 + n = m + n + 1 := add

end HOL.Tests.Export
