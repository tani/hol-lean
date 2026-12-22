import HOL.Proof.Calc_int
/-
Framework for universal real decision procedures, and a simple instance: `realarith.ml` of HOL
Light (John Harrison, University of Cambridge Computer Laboratory; copyright University of
Cambridge 1998, John Harrison 1998-2007; see its LICENSE).

`GEN_REAL_ARITH` and `REAL_ARITH` are in the namespace `RealArith`, since `calc_rat.ml` defines
their final versions.
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq
open RealSyntax

/-! ### Some lemmas needed now just to drive the decision procedure. -/

hol_thm REAL_LTE_TOTAL := prove
 (hol!`!x y. x < y \/ y <= x`,
  REWRITE_TAC [real_lt] THEN CONV_TAC TAUT)

hol_thm REAL_LET_TOTAL := prove
 (hol!`!x y. x <= y \/ y < x`,
  REWRITE_TAC [real_lt] THEN CONV_TAC TAUT)

hol_thm REAL_LT_IMP_LE := prove
 (hol!`!x y. x < y ==> x <= y`,
  MESON_TAC [real_lt, REAL_LE_TOTAL])

hol_thm REAL_LTE_TRANS := prove
 (hol!`!x y z. x < y /\ y <= z ==> x < z`,
  MESON_TAC [real_lt, REAL_LE_TRANS])

hol_thm REAL_LET_TRANS := prove
 (hol!`!x y z. x <= y /\ y < z ==> x < z`,
  MESON_TAC [real_lt, REAL_LE_TRANS])

hol_thm REAL_LT_TRANS := prove
 (hol!`!x y z. x < y /\ y < z ==> x < z`,
  MESON_TAC [REAL_LTE_TRANS, REAL_LT_IMP_LE])

hol_thm REAL_LE_ADD := prove
 (hol!`!x y. &0 <= x /\ &0 <= y ==> &0 <= x + y`,
  MESON_TAC [REAL_LE_LADD_IMP, REAL_ADD_RID, REAL_LE_TRANS])

hol_thm REAL_LTE_ANTISYM := prove
 (hol!`!x y. ~(x < y /\ y <= x)`,
  MESON_TAC [real_lt])

hol_thm REAL_SUB_LE := prove
 (hol!`!x y. &0 <= (x - y) <=> y <= x`,
  REWRITE_TAC [real_sub, GSYM REAL_LE_LNEG, REAL_LE_NEG2])

hol_thm REAL_NEG_SUB := prove
 (hol!`!x y. --(x - y) = y - x`,
  REWRITE_TAC [real_sub, REAL_NEG_ADD, REAL_NEG_NEG] THEN
  REWRITE_TAC [REAL_ADD_AC])

hol_thm REAL_LE_LT := prove
 (hol!`!x y. x <= y <=> x < y \/ (x = y)`,
  REWRITE_TAC [real_lt] THEN MESON_TAC [REAL_LE_ANTISYM, REAL_LE_TOTAL])

hol_thm REAL_SUB_LT := prove
 (hol!`!x y. &0 < (x - y) <=> y < x`,
  REWRITE_TAC [real_lt] THEN ONCE_REWRITE_TAC [GSYM REAL_NEG_SUB] THEN
  REWRITE_TAC [REAL_LE_LNEG, REAL_ADD_RID, REAL_SUB_LE])

hol_thm REAL_NOT_LT := prove
 (hol!`!x y. ~(x < y) <=> y <= x`,
  REWRITE_TAC [real_lt])

hol_thm REAL_SUB_0 := prove
 (hol!`!x y. (x - y = &0) <=> (x = y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC [GSYM REAL_LE_ANTISYM] THEN
  GEN_REWRITE_TAC (LAND_CONV ∘ LAND_CONV) [GSYM REAL_NOT_LT] THEN
  REWRITE_TAC [REAL_SUB_LE, REAL_SUB_LT] THEN REWRITE_TAC [REAL_NOT_LT])

hol_thm REAL_LT_LE := prove
 (hol!`!x y. x < y <=> x <= y /\ ~(x = y)`,
  MESON_TAC [real_lt, REAL_LE_TOTAL, REAL_LE_ANTISYM])

hol_thm REAL_LT_REFL := prove
 (hol!`!x. ~(x < x)`,
  REWRITE_TAC [real_lt, REAL_LE_REFL])

hol_thm REAL_LTE_ADD := prove
 (hol!`!x y. &0 < x /\ &0 <= y ==> &0 < x + y`,
  MESON_TAC [REAL_LE_LADD_IMP, REAL_ADD_RID, REAL_LTE_TRANS])

hol_thm REAL_LET_ADD := prove
 (hol!`!x y. &0 <= x /\ &0 < y ==> &0 < x + y`,
  MESON_TAC [REAL_LTE_ADD, REAL_ADD_SYM])

hol_thm REAL_LT_ADD := prove
 (hol!`!x y. &0 < x /\ &0 < y ==> &0 < x + y`,
  MESON_TAC [REAL_LT_IMP_LE, REAL_LTE_ADD])

hol_thm REAL_ENTIRE := prove
 (hol!`!x y. (x * y = &0) <=> (x = &0) \/ (y = &0)`,
  REPEAT GEN_TAC THEN EQ_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC [REAL_MUL_LZERO, REAL_MUL_RZERO] THEN
  ASM_CASES_TAC hol!`x = &0` THEN ASM_REWRITE_TAC [] THEN
  FIRST_ASSUM (MP_TAC ∘ AP_TERM hol!`(*) (inv x)`) THEN
  REWRITE_TAC [REAL_MUL_ASSOC] THEN
  FIRST_ASSUM (fun th => REWRITE_TAC [MATCH_MP REAL_MUL_LINV th]) THEN
  REWRITE_TAC [REAL_MUL_LID, REAL_MUL_RZERO])

hol_thm REAL_LE_NEGTOTAL := prove
 (hol!`!x. &0 <= x \/ &0 <= --x`,
  REWRITE_TAC [REAL_LE_RNEG, REAL_ADD_LID, REAL_LE_TOTAL])

hol_thm REAL_LE_SQUARE := prove
 (hol!`!x. &0 <= x * x`,
  GEN_TAC THEN DISJ_CASES_TAC (SPEC hol!`x:real` REAL_LE_NEGTOTAL) THEN
  POP_ASSUM (fun th => MP_TAC (MATCH_MP REAL_LE_MUL (CONJ th th))) THEN
  REWRITE_TAC [REAL_MUL_LNEG, REAL_MUL_RNEG, REAL_NEG_NEG])

hol_thm REAL_MUL_RID := prove
 (hol!`!x. x * &1 = x`,
  MESON_TAC [REAL_MUL_LID, REAL_MUL_SYM])

hol_thm REAL_POW_2 := prove
 (hol!`!x. x pow 2 = x * x`,
  REWRITE_TAC [apply_conv num_CONV hol!`2`, apply_conv num_CONV hol!`1`] THEN
  REWRITE_TAC [real_pow, REAL_MUL_RID])

hol_thm REAL_POLY_CLAUSES := prove
 (hol!`(!x y z. x + (y + z) = (x + y) + z) /\
   (!x y. x + y = y + x) /\
   (!x. &0 + x = x) /\
   (!x y z. x * (y * z) = (x * y) * z) /\
   (!x y. x * y = y * x) /\
   (!x. &1 * x = x) /\
   (!x. &0 * x = &0) /\
   (!x y z. x * (y + z) = x * y + x * z) /\
   (!x. x pow 0 = &1) /\
   (!x n. x pow (SUC n) = x * x pow n)`,
  REWRITE_TAC [real_pow, REAL_ADD_LDISTRIB, REAL_MUL_LZERO] THEN
  REWRITE_TAC [REAL_MUL_ASSOC, REAL_ADD_LID, REAL_MUL_LID] THEN
  REWRITE_TAC [REAL_ADD_AC] THEN REWRITE_TAC [REAL_MUL_SYM])

hol_thm REAL_POLY_NEG_CLAUSES := prove
 (hol!`(!x. --x = --(&1) * x) /\
   (!x y. x - y = x + --(&1) * y)`,
  REWRITE_TAC [REAL_MUL_LNEG, real_sub, REAL_MUL_LID])

hol_thm REAL_POS := prove
 (hol!`!n. &0 <= &n`,
  REWRITE_TAC [REAL_OF_NUM_LE, LE_0])

hol_thm REAL_LT_NZ := prove
 (hol!`!n. ~(&n = &0) <=> (&0 < &n)`,
  SMT_TAC [REAL_LT_LE, REAL_POS])

hol_thm REAL_POS_LT := prove
 (hol!`!n. &0 < &(SUC n)`,
  SMT_TAC [REAL_LT_NZ, REAL_OF_NUM_EQ])

/-! ### Data structure for Positivstellensatz refutations. -/

inductive Positivstellensatz where
  | Axiom_eq (n : Nat)
  | Axiom_le (n : Nat)
  | Axiom_lt (n : Nat)
  | Rational_eq (x : Rat)
  | Rational_le (x : Rat)
  | Rational_lt (x : Rat)
  | Square (t : Term)
  | Eqmul (t : Term) (p : Positivstellensatz)
  | Sum (p₁ p₂ : Positivstellensatz)
  | Product (p₁ p₂ : Positivstellensatz)
  deriving Inhabited
open Positivstellensatz

namespace RealArith

/-! ### Parametrized reals decision procedure. -/

/-- Theorems with conclusions `p = &0`, `p >= &0` and `p > &0` -/
abbrev Hyps := List Thm × List Thm × List Thm

/-- Makes a theorem from hypotheses and a refutation of them. -/
abbrev Translator := Hyps → Positivstellensatz → HolM Thm

/-- The parameters of `GEN_REAL_ARITH`, in the order of upstream's tuple -/
structure Parms where
  mk_numeric : Rat → HolM Term
  NUMERIC_EQ_CONV : TermConv
  NUMERIC_GE_CONV : TermConv
  NUMERIC_GT_CONV : TermConv
  POLY_CONV : TermConv
  POLY_NEG_CONV : TermConv
  POLY_ADD_CONV : TermConv
  POLY_MUL_CONV : TermConv
  prover : Translator → Hyps → HolM Thm

/-- The parameters of the first version, between `POLY_MUL_CONV` and `prover` upstream -/
structure AbsParms where
  absconv1 : Conv
  absterm : Term → HolM Term
  absconv2 : Term → Conv

hol_step do
  let pth := prove
   (hol!`(x < y <=> y - x > &0) /\
     (x <= y <=> y - x >= &0) /\
     (x > y <=> x - y > &0) /\
     (x >= y <=> x - y >= &0) /\
     ((x = y) <=> (x - y = &0)) /\
     (~(x < y) <=> x - y >= &0) /\
     (~(x <= y) <=> x - y > &0) /\
     (~(x > y) <=> y - x >= &0) /\
     (~(x >= y) <=> y - x > &0) /\
     (~(x = y) <=> x - y > &0 \/ --(x - y) > &0)`,
    REWRITE_TAC [real_gt, real_ge, REAL_SUB_LT, REAL_SUB_LE, REAL_NEG_SUB] THEN
    REWRITE_TAC [REAL_SUB_0, real_lt] THEN MESON_TAC [REAL_LE_ANTISYM])
  let pth_add := prove
   (hol!`((x = &0) /\ (y = &0) ==> (x + y = &0)) /\
     ((x = &0) /\ y >= &0 ==> x + y >= &0) /\
     ((x = &0) /\ y > &0 ==> x + y > &0) /\
     (x >= &0 /\ (y = &0) ==> x + y >= &0) /\
     (x >= &0 /\ y >= &0 ==> x + y >= &0) /\
     (x >= &0 /\ y > &0 ==> x + y > &0) /\
     (x > &0 /\ (y = &0) ==> x + y > &0) /\
     (x > &0 /\ y >= &0 ==> x + y > &0) /\
     (x > &0 /\ y > &0 ==> x + y > &0)`,
    SIMP_TAC [REAL_ADD_LID, REAL_ADD_RID, real_ge, real_gt] THEN
    REWRITE_TAC [REAL_LE_LT] THEN
    MESON_TAC [REAL_ADD_LID, REAL_ADD_RID, REAL_LT_ADD])
  let pth_mul := prove
   (hol!`((x = &0) /\ (y = &0) ==> (x * y = &0)) /\
     ((x = &0) /\ y >= &0 ==> (x * y = &0)) /\
     ((x = &0) /\ y > &0 ==> (x * y = &0)) /\
     (x >= &0 /\ (y = &0) ==> (x * y = &0)) /\
     (x >= &0 /\ y >= &0 ==> x * y >= &0) /\
     (x >= &0 /\ y > &0 ==> x * y >= &0) /\
     (x > &0 /\ (y = &0) ==> (x * y = &0)) /\
     (x > &0 /\ y >= &0 ==> x * y >= &0) /\
     (x > &0 /\ y > &0 ==> x * y > &0)`,
    SIMP_TAC [REAL_MUL_LZERO, REAL_MUL_RZERO, real_ge, real_gt] THEN
    SIMP_TAC [REAL_LT_LE, REAL_LE_MUL] THEN SMT_TAC [REAL_ENTIRE])
  save_table "GEN_REAL_ARITH.pth" (← CONJUNCTS pth).toArray
  save_table "GEN_REAL_ARITH.pth_add" (← CONJUNCTS pth_add).toArray
  save_table "GEN_REAL_ARITH.pth_mul" (← CONJUNCTS pth_mul).toArray

hol_thm GEN_REAL_ARITH.pth_final := TAUT hol!`(~p ==> F) ==> p`
hol_thm GEN_REAL_ARITH.pth_emul := prove
   (hol!`(y = &0) ==> !x. x * y = &0`,
    SIMP_TAC [REAL_MUL_RZERO])
hol_thm GEN_REAL_ARITH.pth_square := prove
   (hol!`!x. x * x >= &0`,
    REWRITE_TAC [real_ge, REAL_POW_2, REAL_LE_SQUARE])

def gt_tm : Term := .const "real_gt" rrb
def ge_tm : Term := .const "real_ge" rrb
def eq_tm : Term := .const "=" rrb
def z_tm : Term := .comb amp_tm (.comb (.const "NUMERAL" (.fn num num)) (.const "_0" num))

def is_ge : Term → Bool := is_binop ge_tm
def is_gt : Term → Bool := is_binop gt_tm
def is_req : Term → Bool := is_binop eq_tm

section
variable (P : Parms)

/-- Rewrite a relation `R l r` with the theorem number `i`, about `x` and `y`, and normalize the
polynomial that results. -/
def REAL_INEQ_CONV (i : Nat) (l r : Term) : HolM Thm := do
  let th ← INST [(l, Term.var "x" real), (r, Term.var "y" real)]
    (← thm_table "GEN_REAL_ARITH.pth")[i]!
  let (op, z) ← dest_comb (← rand (concl th))
  let (op, p) ← dest_comb op
  TRANS th (AP_THM (AP_TERM op (P.POLY_CONV p)) z)

def REAL_NOT_EQ_CONV (l r : Term) : HolM Thm := do
  let th ← INST [(l, Term.var "x" real), (r, Term.var "y" real)]
    (← thm_table "GEN_REAL_ARITH.pth")[9]!
  let th_p ← P.POLY_CONV (← lhand (← lhand (← rand (concl th))))
  let th_n ← CONV_RULE (RAND_CONV P.POLY_NEG_CONV) (AP_TERM neg_tm th_p)
  TRANS th (MK_DISJ (AP_THM (AP_TERM gt_tm th_p) z_tm) (AP_THM (AP_TERM gt_tm th_n) z_tm))

/-- The number of the theorem for a relation between real numbers, with its arguments -/
def rel? : Term → Option (Nat × Term × Term)
  | .comb (.comb op l) r =>
    match op with
    | .const "real_lt" _ => some (0, l, r)
    | .const "real_le" _ => some (1, l, r)
    | .const "real_gt" _ => some (2, l, r)
    | .const "real_ge" _ => some (3, l, r)
    | _ => if op == eq_tm then some (4, l, r) else none
  | _ => none

/-! Upstream uses nets of conversions for the relations and their negations. -/

def REAL_INEQ_NORM_CONV : TermConv := fun tm => withFailure "REWRITES_CONV" do
  match tm with
  | .comb (.const "~" _) t =>
    match rel? t with
    | some (4, l, r) => REAL_NOT_EQ_CONV P l r
    | some (i, l, r) => REAL_INEQ_CONV P (i + 5) l r
    | none => fail
  | _ => match rel? tm with
    | some (i, l, r) => REAL_INEQ_CONV P i l r
    | none => fail

def REAL_INEQ_NORM_DCONV (tm : Term) : HolM (Thm × Thm) := withFailure "REWRITES_CONV" do
  match rel? tm with
  | some (4, l, r) => return (← REAL_INEQ_CONV P 4 l r, ← REAL_NOT_EQ_CONV P l r)
  | some (i, l, r) => return (← REAL_INEQ_CONV P i l r, ← REAL_INEQ_CONV P (i + 5) l r)
  | none => fail

def NNF_NORM_CONV : Conv := GEN_NNF_CONV false (REAL_INEQ_NORM_CONV P, REAL_INEQ_NORM_DCONV P)

/-- 0, 1 or 2 for a theorem with `=`, `>=` or `>` -/
def relIndex (tm : Term) : HolM Nat :=
  if is_req tm then return 0 else if is_ge tm then return 1 else if is_gt tm then return 2
  else failwith "REWRITES_CONV"

/-- Use a table with 9 theorems `R x (&0) /\ R' y (&0) ==> R'' (x op y) (&0)`. -/
def MATCH_MP_RULE (table : String) (th1 th2 : Thm) : HolM Thm := do
  let i ← relIndex (concl th1)
  let j ← relIndex (concl th2)
  let th ← INST [(← lhand (concl th1), Term.var "x" real), (← lhand (concl th2), Term.var "y" real)]
    (← thm_table table)[3 * i + j]!
  withFailure "REWRITES_CONV" do MP th (CONJ th1 th2)

def ADD_RULE (th1 th2 : Thm) : HolM Thm := do
  CONV_RULE (LAND_CONV P.POLY_ADD_CONV) (MATCH_MP_RULE "GEN_REAL_ARITH.pth_add" th1 th2)
def MUL_RULE (th1 th2 : Thm) : HolM Thm := do
  CONV_RULE (LAND_CONV P.POLY_MUL_CONV) (MATCH_MP_RULE "GEN_REAL_ARITH.pth_mul" th1 th2)
def EMUL_RULE (tm : Term) (th : HolM Thm) : HolM Thm :=
  CONV_RULE (LAND_CONV P.POLY_MUL_CONV) (SPEC tm (MATCH_MP GEN_REAL_ARITH.pth_emul th))
def SQUARE_RULE (t : Term) : HolM Thm :=
  CONV_RULE (LAND_CONV P.POLY_MUL_CONV) (SPEC t GEN_REAL_ARITH.pth_square)

def hol_of_positivstellensatz : Translator := fun (eqs, les, lts) prf => do
  let rational (op : Term) (conv : TermConv) (x : Rat) : HolM Thm := do
    EQT_ELIM (conv (← mk_binop op (← P.mk_numeric x) z_tm))
  let rec translate (prf : Positivstellensatz) : HolM Thm := do
    match prf with
    | Axiom_eq n => el n eqs
    | Axiom_le n => el n les
    | Axiom_lt n => el n lts
    | Rational_eq x => rational eq_tm P.NUMERIC_EQ_CONV x
    | Rational_le x => rational ge_tm P.NUMERIC_GE_CONV x
    | Rational_lt x => rational gt_tm P.NUMERIC_GT_CONV x
    | Square t => SQUARE_RULE P t
    | Eqmul t p => EMUL_RULE P t (translate p)
    | .Sum p1 p2 => ADD_RULE P (← translate p1) (← translate p2)
    | Product p1 p2 => MUL_RULE P (← translate p1) (← translate p2)
  CONV_RULE (FIRST_CONV [P.NUMERIC_GE_CONV, P.NUMERIC_GT_CONV, P.NUMERIC_EQ_CONV])
    (translate prf)

/-- The atoms that `REAL_INEQ_NORM_CONV` has normalized (`CACHE_CONV` upstream) -/
abbrev CacheM := StateT (Std.TreeMap Term Thm compare_term) HolM

/-- `GEN_NNF_CONV false (CACHE_CONV REAL_INEQ_NORM_CONV, fun t => failwith "")`; the cache is
used below conjunctions and disjunctions. -/
partial def CACHED_NNF_NORM_CONV (tm : Term) : CacheM Thm := do
  match tm with
  | .comb (.comb op@(.const s _) l) r =>
    if s == "/\\" || s == "\\/" then
      let th1 ← CACHED_NNF_NORM_CONV l
      let th2 ← CACHED_NNF_NORM_CONV r
      return ← (MK_COMB (AP_TERM op th1, th2) : HolM Thm)
  | _ => pure ()
  if let some th := (← get)[tm]? then return th
  let th ← (do (← GEN_NNF_CONV false (REAL_INEQ_NORM_CONV P, fun _ => failwith "")) tm : HolM Thm)
  modify (·.insert tm th)
  return th

def is_quantifier : Term → Bool
  | .const "!" _ | .const "?" _ => true
  | _ => false

def init_conv : Conv :=
  TOP_DEPTH_CONV BETA_CONV THENC
  PRESIMP_CONV THENC
  NNF_CONV THENC DEPTH_BINOP_CONV (pure (.const "\\/" (.fn .bool (.fn .bool .bool)))) CONDS_ELIM_CONV THENC
  NNF_NORM_CONV P THENC
  -- (all the rewrites of these two are for terms with a quantifier)
  (fun tm => do
    if (find_term? is_quantifier tm).isSome then (← SKOLEM_CONV THENC PRENEX_CONV) tm
    else REFL tm : TermConv)

variable (A : AbsParms)

def ABS1_CONV : Conv :=
  TOP_DEPTH_CONV (A.absconv1 THENC BINOP_CONV (LAND_CONV P.POLY_CONV))

def unused (tm : Term) (th : Thm) : Bool := !(hyp th).any (aconv tm)

/-- The cases are split only as they are met, with the atoms so far in
`dun`, or in `adun` if they contain a term that `absterm` finds, and when
the refutation of a case does not use the assumption of that case it
serves for the whole split.  Where no formulas are left, such a term
is eliminated from the atoms that contain it, giving two more cases. -/
partial def overall (abs1 : TermConv) (dun adun : List Thm) : List Thm → CacheM Thm
  | [] =>
    match adun with
    | [] => do
      let (eq, ne) := dun.partition (is_req ∘ concl)
      let (le, nl) := ne.partition (is_ge ∘ concl)
      let lt := nl.filter (is_gt ∘ concl)
      P.prover (hol_of_positivstellensatz P) (eq, le, lt)
    | ath :: _ => do
      let t ← A.absterm (concl ath)
      let (aths, oths) := adun.partition (free_in t ∘ concl)
      let th1 ← (do
        CONV_RULE (A.absconv2 t) (end_itlistM (fun a b => CONJ a b) aths) : HolM Thm)
      let th2 ← CACHED_NNF_NORM_CONV P (concl th1)
      let th3 ← (do CONV_RULE (BINOP_CONV abs1) (EQ_MP th2 th1) : HolM Thm)
      overall abs1 dun oths [th3]
  | th :: oths => do
    let tm := concl th
    if is_conj tm then
      let (th1, th2) ← CONJ_PAIR th
      overall abs1 dun adun (th1 :: th2 :: oths)
    else if is_disj tm then
      let ltm ← (lhand tm : HolM Term)
      let th1 ← overall abs1 dun adun ((← (ASSUME ltm : HolM Thm)) :: oths)
      if unused ltm th1 then return th1 else
      let rtm ← (rand tm : HolM Term)
      let th2 ← overall abs1 dun adun ((← (ASSUME rtm : HolM Thm)) :: oths)
      if unused rtm th2 then return th2 else
      DISJ_CASES th th1 th2
    else if ← can (A.absterm tm) then overall abs1 dun (th :: adun) oths
    else overall abs1 (th :: dun) adun oths

/-- This is a bootstrapping version, and subsequently gets overwritten twice
with more specialized versions, once here and finally in `calc_rat.ml`. -/
def GEN_REAL_ARITH.basic (tm : HolM Term) : HolM Thm := do
  let tm ← tm
  let th0 ← (← init_conv P) (← mk_neg tm)
  let tm0 ← rand (concl th0)
  let th ← if tm0 matches .const "F" _ then EQ_IMP_RULE_fst th0 else do
    let (evs, bod) := strip_exists tm0
    let (avs, ibod) := strip_forall bod
    let abs1 ← ABS1_CONV P A
    -- The atoms were normalized before `SKOLEM_CONV` put a term `f x` for a
    -- variable `y` under a universal quantifier over `x`, which may leave a
    -- polynomial out of order.  So if universal variables are left, the
    -- atoms are normalized again: the translation of a refutation adds
    -- them up on the understanding that they are in normal form.
    let th1 ← itlistM (fun v th => MK_FORALL v th) avs
      (← if avs.isEmpty then abs1 ibod else do (← NNF_NORM_CONV P THENC abs1) ibod)
    let (th2, _) ← (overall P A abs1 [] [] [← SPECL avs (ASSUME (rand (concl th1)))]).run {}
    let th3 ← itlistM (fun v th => SIMPLE_CHOOSE v th) evs
      (← PROVE_HYP (EQ_MP th1 (ASSUME bod)) th2)
    DISCH_ALL (PROVE_HYP (EQ_MP th0 (ASSUME (mk_neg tm))) th3)
  MP (INST [(tm, Term.var "p" .bool)] GEN_REAL_ARITH.pth_final) th

end

/-! ### Hash values

Upstream's finite partial functions are Patricia trees over `Hashtbl.hash`, and the linear prover
eliminates a variable that stands first in such a tree.  To make the same steps, the hash
function of OCaml is computed here for terms. -/

namespace Hash

def rotl (x : UInt32) (n : UInt32) : UInt32 := (x <<< n) ||| (x >>> (32 - n))
def mix (h d : UInt32) : UInt32 :=
  let d := rotl (d * 0xcc9e2d51) 15 * 0x1b873593
  rotl (h ^^^ d) 13 * 5 + 0xe6546b64

def mixString (h : UInt32) (s : String) : UInt32 :=
  go s.toUTF8.toList h ^^^ s.utf8ByteSize.toUInt32
where
  go : List UInt8 → UInt32 → UInt32
    | a :: b :: c :: d :: l, h =>
      go l (mix h (a.toUInt32 ||| b.toUInt32 <<< 8 ||| c.toUInt32 <<< 16 ||| d.toUInt32 <<< 24))
    | [], h => h
    | l, h => mix h (l.foldr (fun b w => w <<< 8 ||| b.toUInt32) 0)

/-- The values that occur in terms -/
inductive Val where
  | term (t : Term)
  | type (t : Ty)
  | tys (l : List Ty)
  | str (s : String)

/-- The tag and the fields of a block -/
def Val.fields : Val → UInt32 × List Val
  | .term (.var x ty) => (0, [.str x, .type ty])
  | .term (.const x ty) => (1, [.str x, .type ty])
  | .term (.comb s t) => (2, [.term s, .term t])
  | .term (.abs x ty t) => (3, [.term (.var x ty), .term t])
  | .type (.var x) => (0, [.str x])
  | .type .bool => (1, [.str "bool", .tys []])
  | .type (.fn s t) => (1, [.str "fun", .tys [s, t]])
  | .type (.app x l) => (1, [.str x, .tys l])
  | .tys (t :: l) => (0, [.type t, .tys l])
  | .tys [] | .str _ => (0, [])

/-- The 10 strings and numbers reached first, breadth first, are used, and at most 100 values
are visited; `n` is the number of those added to the queue. -/
def go : Nat → Nat → Nat → List Val → List Val → UInt32 → UInt32
  | 0, _, _, _, _, h => h
  | _, 0, _, _, _, h => h
  | fuel+1, num+1, n, front, back, h =>
    match (if front.isEmpty then (back.reverse, []) else (front, back)) with
    | ([], _) => h
    | (v :: front, back) =>
      match v with
      | .str s => go fuel num n front back (mixString h s)
      | .tys [] => go fuel num n front back (mix h 1)
      | v =>
        let (tag, l) := v.fields
        let h := mix h ((l.length.toUInt32 <<< 10) ||| tag)
        let l := l.take (100 - n)
        go fuel (num + 1) (n + l.length) front (l.reverse ++ back) h

/-- `Hashtbl.hash` for terms -/
def hash (t : Term) : UInt32 :=
  let h := go 101 10 1 [.term t] [] 0
  let h := (h ^^^ (h >>> 16)) * 0x85ebca6b
  let h := (h ^^^ (h >>> 13)) * 0xc2b2ae35
  (h ^^^ (h >>> 16)) &&& 0x3FFFFFFF

/-- The bits in reverse order.  The first element of a Patricia tree is the one for which this
is the least. -/
def reversed (h : UInt32) : UInt32 :=
  (List.range 30).foldl (fun r i => (r <<< 1) ||| ((h >>> i.toUInt32) &&& 1)) 0

end Hash

/-! ### Linear prover.

This works over the rationals in general, but is designed
to be OK on integers provided the input contains only integers. -/

/-- A linear form: coefficients of terms, with `&1` for the constant -/
abbrev Lin := Std.TreeMap Term Rat compare_term

namespace Linear

def one_tm : Term :=
  .comb amp_tm (.comb (.const "NUMERAL" (.fn num num))
    (.comb (.const "BIT1" (.fn num num)) (.const "_0" num)))

def linear_add (e1 e2 : Lin) : Lin :=
  e2.foldl (init := e1) fun e x c =>
    match e[x]? with
    | none => e.insert x c
    | some d => if d + c = 0 then e.erase x else e.insert x (d + c)
def linear_cmul (c : Rat) (e : Lin) : Lin := e.map fun _ x => c * x
/-- `tryapplyd e x num_0` -/
def coeff (e : Lin) (x : Term) : Rat := e.getD x 0

/-- `choose`: the first element in upstream's tree -/
def choose (e : Lin) : Option (Term × Rat) :=
  (e.foldl (init := none) fun acc x c =>
    let h := Hash.reversed (Hash.hash x)
    match acc with
    | some (h', _) => if h < h' then some (h, x, c) else acc
    | none => some (h, x, c)).map (·.2)

abbrev LinP := Lin × Positivstellensatz

def contradictory (p : Rat → Bool) : LinP → Bool := fun (e, _) =>
  (e.isEmpty && !p 0) || (e.size == 1 && match e[one_tm]? with
    | some c => !p c
    | none => false)

partial def linear_ineqs (vars : List Term) (les lts : List LinP) : HolM LinP := do
  if let some r := lts.find? (contradictory (· > 0)) then return r
  if let some r := les.find? (contradictory (· ≥ 0)) then return r
  if vars.isEmpty then failwith "linear_ineqs: no contradiction" else
  let ineqs := les ++ lts
  let blowup (v : Term) : Nat :=
    (ineqs.filter fun (e, _) => coeff e v > 0).length *
    (ineqs.filter fun (e, _) => coeff e v < 0).length
  let (v, _) ← hd (sort (fun (_, i) (_, j) => i < j) (vars.map fun v => (v, blowup v)))
  let addup : LinP → LinP → List LinP → List LinP := fun (e1, p1) (e2, p2) acc =>
    let c1 := coeff e1 v
    let c2 := coeff e2 v
    if c1 * c2 ≥ 0 then acc else
    (linear_add (linear_cmul c2.abs e1) (linear_cmul c1.abs e2),
     Sum (Product (Rational_lt c2.abs) p1) (Product (Rational_lt c1.abs) p2)) :: acc
  let (les0, les1) := les.partition fun (e, _) => coeff e v = 0
  let (lts0, lts1) := lts.partition fun (e, _) => coeff e v = 0
  let (lesp, lesn) := les1.partition fun (e, _) => coeff e v > 0
  let (ltsp, ltsn) := lts1.partition fun (e, _) => coeff e v > 0
  let les' := itlist (fun ep1 => itlist (addup ep1) lesp) lesn les0
  let lts' := itlist (fun ep1 => itlist (addup ep1) (lesp ++ ltsp)) ltsn
    (itlist (fun ep1 => itlist (addup ep1) (lesn ++ ltsn)) ltsp lts0)
  linear_ineqs (subtract vars [v]) les' lts'

partial def linear_eqs (eqs les lts : List LinP) : HolM LinP := do
  if let some r := eqs.find? (contradictory (· == 0)) then return r
  match eqs with
  | [] =>
    let vars := subtract (itlist (union ∘ (·.1.keys)) (les ++ lts) []) [one_tm]
    linear_ineqs vars les lts
  | (e, p) :: es =>
    if e.isEmpty then linear_eqs es les lts else
    let some (x, c) := choose (e.erase one_tm)
      | failwith "choose: completely undefined function"
    let xform : LinP → HolM LinP := fun (t, q) => do
      let d := coeff t x
      if d = 0 then return (t, q) else
      let k := -d * c.abs / c
      return (linear_add (linear_cmul k e) (linear_cmul c.abs t),
        Sum (Eqmul (← term_of_rat k) p) (Product (Rational_lt c.abs) q))
    linear_eqs (← es.mapM xform) (← les.mapM xform) (← lts.mapM xform)

/-- Hypotheses in upstream's order -/
def axiomKey : Positivstellensatz → Nat × Nat
  | Axiom_eq n => (0, n)
  | Axiom_le n => (1, n)
  | Axiom_lt n => (2, n)
  | _ => (3, 0)

abbrev Coeffs := Std.TreeMap (Nat × Nat) (Positivstellensatz × Rat)
  fun a b => (compare a.1 b.1).then (compare a.2 b.2)

/-- The refutation found is a linear combination of the hypotheses, built
up in steps that multiply and add the intermediate results.  It is
turned into one that multiplies each hypothesis once, by its
coefficient in the whole combination (unless that is 1). -/
def coefficients (c : Rat) (prf : Positivstellensatz) (acc : Coeffs) : HolM Coeffs := do
  match prf with
  | .Sum p1 p2 => coefficients c p1 (← coefficients c p2 acc)
  | Product (Rational_lt d) p => coefficients (c * d) p acc
  | Eqmul t p => coefficients (c * (← rat_of_term t)) p acc
  | _ =>
    let old := match acc[axiomKey prf]? with
      | some (_, d) => d
      | none => 0
    return acc.insert (axiomKey prf) (prf, c + old)

def combination (prf : Positivstellensatz) : HolM Positivstellensatz := do
  let scale : Positivstellensatz × Rat → HolM Positivstellensatz := fun (p, c) => do
    if c = 1 then return p else
    match p with
    | Axiom_eq _ => return Eqmul (← term_of_rat c) p
    | _ => return Product (Rational_lt c) p
  let cs := ((← coefficients 1 prf {}).toList.map Prod.snd).filter (·.2 != 0)
  end_itlist Sum (← cs.mapM scale)

def linear_prover (eq le lt : List Lin) : HolM LinP := do
  let number (ax : Nat → Positivstellensatz) (l : List Lin) := l.zipIdx.map fun (p, n) => (p, ax n)
  let (e, prf) ← linear_eqs (number Axiom_eq eq) (number Axiom_le le) (number Axiom_lt lt)
  return (e, ← combination prf)

/-- `x |=> c` -/
def single (x : Term) (c : Rat) : Lin := (∅ : Lin).insert x c

def lin_of_hol (tm : Term) : Lin :=
  if tm == z_tm then {} else
  match tm with
  | .comb lop r =>
    match rat_of_term? tm with
    | some c => single one_tm c
    | none =>
      match lop with
      | .comb op l =>
        if op == add_tm then linear_add (lin_of_hol l) (lin_of_hol r) else
        match (if op == mul_tm then rat_of_term? l else none) with
        | some c => single r c
        | none => single tm 1
      | _ => single tm 1
  | _ => single tm 1

def is_alien : Term → Bool
  | .comb (.const "real_of_num" _) n => !is_numeral n
  | _ => false

def dest_suc_alien? : Term → Option Term
  | .comb (.const "real_of_num" _) (.comb (.const "SUC" _) n) => some n
  | _ => none

end Linear
end RealArith

hol_thm REAL_LINEAR_PROVER.pth := REWRITE_RULE [GSYM real_ge] (SPEC hol!`n:num` REAL_POS)
hol_thm REAL_LINEAR_PROVER.pth_suc := REWRITE_RULE [GSYM real_gt] (SPEC hol!`n:num` REAL_POS_LT)

open RealArith RealArith.Linear in
def REAL_LINEAR_PROVER (translator : Translator) : Hyps → HolM Thm := fun (eq, le, lt) => do
  let pols (l : List Thm) : HolM (List Lin) := l.mapM fun th => return lin_of_hol (← lhand (concl th))
  let eq_pols ← pols eq
  let le_pols ← pols le
  let lt_pols ← pols lt
  let all_aliens := (itlist (union ∘ (·.keys)) (eq_pols ++ le_pols ++ lt_pols) []).filter is_alien
  let (suc_aliens, aliens) := all_aliens.partition fun a => (dest_suc_alien? a).isSome
  let le_pols' := le_pols ++ aliens.map fun v => single v 1
  let lt_pols' := lt_pols ++ suc_aliens.map fun v => single v 1
  let (_, proof) ← linear_prover eq_pols le_pols' lt_pols'
  let n_tm : Term := .var "n" num
  let le' ← aliens.mapM fun a => do INST [(← rand a, n_tm)] REAL_LINEAR_PROVER.pth
  let lt' ← (suc_aliens.filterMap dest_suc_alien?).mapM fun n =>
    INST [(n, n_tm)] REAL_LINEAR_PROVER.pth_suc
  translator (eq, le ++ le', lt ++ lt') proof

namespace RealArith

/-! ### Bootstrapping REAL_ARITH: trivial abs-elim and only integer constants. -/

hol_step do
  save_table "REAL_INT_POLY_CONV" (← Normalizer.thms REAL_POLY_CLAUSES REAL_POLY_NEG_CLAUSES)

/-- One of the normalizers for polynomials with integer coefficients -/
def INT_POLY (c : {T : Theory} → Normalizer.Env T → WTerm T → HolM Thm) : TermConv := fun tm => do
  Normalizer.lift (← thm_table "REAL_INT_POLY_CONV")
    { is_semiring_constant := is_realintconst
      SEMIRING_ADD_CONV := REAL_INT_ADD_CONV
      SEMIRING_MUL_CONV := REAL_INT_MUL_CONV
      SEMIRING_POW_CONV := REAL_INT_POW_CONV
      variable_order := fun s t => compare_term s t == .lt } c tm

/-- The parameters for integer coefficients -/
def intParms : Parms where
  mk_numeric := mk_realintconst
  NUMERIC_EQ_CONV := REAL_INT_EQ_CONV
  NUMERIC_GE_CONV := REAL_INT_GE_CONV
  NUMERIC_GT_CONV := REAL_INT_GT_CONV
  POLY_CONV := INT_POLY Normalizer.POLYNOMIAL_CONV
  POLY_NEG_CONV := INT_POLY Normalizer.POLYNOMIAL_NEG_CONV
  POLY_ADD_CONV := INT_POLY Normalizer.POLYNOMIAL_ADD_CONV
  POLY_MUL_CONV := INT_POLY Normalizer.POLYNOMIAL_MUL_CONV
  prover := REAL_LINEAR_PROVER

def REAL_ARITH.basic (tm : HolM Term) : HolM Thm := do
  let th1 ← (← REWRITE_CONV [real_abs, real_max, real_min]) (← tm)
  EQ_MP (SYM th1) (GEN_REAL_ARITH.basic intParms
    { absconv1 := NO_CONV, absterm := fun _ => failwith "", absconv2 := fun _ => NO_CONV }
    (rand (concl th1)))

/-! ### Slightly less parametrized GEN_REAL_ARITH with more intelligent
elimination of abs, max and min hardwired in. -/

hol_step freeze_net "ABSMAXMIN_ELIM_CONV1" [REAL_ARITH.basic
  hol!`(--(&1) * abs(x) >= r <=>
       --(&1) * x >= r /\ &1 * x >= r) /\
      (--(&1) * abs(x) + a >= r <=>
       a + --(&1) * x >= r /\ a + &1 * x >= r) /\
      (a + --(&1) * abs(x) >= r <=>
       a + --(&1) * x >= r /\ a + &1 * x >= r) /\
      (a + --(&1) * abs(x) + b >= r <=>
       a + --(&1) * x + b >= r /\ a + &1 * x + b >= r) /\
      (a + b + --(&1) * abs(x) >= r <=>
       a + b + --(&1) * x >= r /\ a + b + &1 * x >= r) /\
      (a + b + --(&1) * abs(x) + c >= r <=>
       a + b + --(&1) * x + c >= r /\ a + b + &1 * x + c >= r) /\
      (--(&1) * max x y >= r <=>
       --(&1) * x >= r /\ --(&1) * y >= r) /\
      (--(&1) * max x y + a >= r <=>
       a + --(&1) * x >= r /\ a + --(&1) * y >= r) /\
      (a + --(&1) * max x y >= r <=>
       a + --(&1) * x >= r /\ a + --(&1) * y >= r) /\
      (a + --(&1) * max x y + b >= r <=>
       a + --(&1) * x + b >= r /\ a + --(&1) * y  + b >= r) /\
      (a + b + --(&1) * max x y >= r <=>
       a + b + --(&1) * x >= r /\ a + b + --(&1) * y >= r) /\
      (a + b + --(&1) * max x y + c >= r <=>
       a + b + --(&1) * x + c >= r /\ a + b + --(&1) * y  + c >= r) /\
      (&1 * min x y >= r <=>
       &1 * x >= r /\ &1 * y >= r) /\
      (&1 * min x y + a >= r <=>
       a + &1 * x >= r /\ a + &1 * y >= r) /\
      (a + &1 * min x y >= r <=>
       a + &1 * x >= r /\ a + &1 * y >= r) /\
      (a + &1 * min x y + b >= r <=>
       a + &1 * x + b >= r /\ a + &1 * y  + b >= r) /\
      (a + b + &1 * min x y >= r <=>
       a + b + &1 * x >= r /\ a + b + &1 * y >= r) /\
      (a + b + &1 * min x y + c >= r <=>
       a + b + &1 * x + c >= r /\ a + b + &1 * y  + c >= r) /\
      (min x y >= r <=>
        x >= r /\  y >= r) /\
      (min x y + a >= r <=>
       a + x >= r /\ a + y >= r) /\
      (a + min x y >= r <=>
       a + x >= r /\ a + y >= r) /\
      (a + min x y + b >= r <=>
       a + x + b >= r /\ a + y  + b >= r) /\
      (a + b + min x y >= r <=>
       a + b + x >= r /\ a + b + y >= r) /\
      (a + b + min x y + c >= r <=>
       a + b + x + c >= r /\ a + b + y + c >= r) /\
      (--(&1) * abs(x) > r <=>
       --(&1) * x > r /\ &1 * x > r) /\
      (--(&1) * abs(x) + a > r <=>
       a + --(&1) * x > r /\ a + &1 * x > r) /\
      (a + --(&1) * abs(x) > r <=>
       a + --(&1) * x > r /\ a + &1 * x > r) /\
      (a + --(&1) * abs(x) + b > r <=>
       a + --(&1) * x + b > r /\ a + &1 * x + b > r) /\
      (a + b + --(&1) * abs(x) > r <=>
       a + b + --(&1) * x > r /\ a + b + &1 * x > r) /\
      (a + b + --(&1) * abs(x) + c > r <=>
       a + b + --(&1) * x + c > r /\ a + b + &1 * x + c > r) /\
      (--(&1) * max x y > r <=>
       --(&1) * x > r /\ --(&1) * y > r) /\
      (--(&1) * max x y + a > r <=>
       a + --(&1) * x > r /\ a + --(&1) * y > r) /\
      (a + --(&1) * max x y > r <=>
       a + --(&1) * x > r /\ a + --(&1) * y > r) /\
      (a + --(&1) * max x y + b > r <=>
       a + --(&1) * x + b > r /\ a + --(&1) * y  + b > r) /\
      (a + b + --(&1) * max x y > r <=>
       a + b + --(&1) * x > r /\ a + b + --(&1) * y > r) /\
      (a + b + --(&1) * max x y + c > r <=>
       a + b + --(&1) * x + c > r /\ a + b + --(&1) * y  + c > r) /\
      (min x y > r <=>
        x > r /\  y > r) /\
      (min x y + a > r <=>
       a + x > r /\ a + y > r) /\
      (a + min x y > r <=>
       a + x > r /\ a + y > r) /\
      (a + min x y + b > r <=>
       a + x + b > r /\ a + y  + b > r) /\
      (a + b + min x y > r <=>
       a + b + x > r /\ a + b + y > r) /\
      (a + b + min x y + c > r <=>
       a + b + x + c > r /\ a + b + y + c > r)`]

hol_thm ABSMAXMIN_ELIM_CONV2.pth_abs := prove
     (hol!`P(abs x) <=> (x >= &0 /\ P x) \/ (&0 > x /\ P (--x))`,
      REWRITE_TAC [real_abs, real_gt, real_ge] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC [real_lt])
hol_thm ABSMAXMIN_ELIM_CONV2.pth_max := prove
     (hol!`P(max x y) <=> (y >= x /\ P y) \/ (x > y /\ P x)`,
      REWRITE_TAC [real_max, real_gt, real_ge] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC [real_lt])
hol_thm ABSMAXMIN_ELIM_CONV2.pth_min := prove
    (hol!`P(min x y) <=> (y >= x /\ P x) \/ (x > y /\ P y)`,
      REWRITE_TAC [real_min, real_gt, real_ge] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC [real_lt])

/-- `f x` or `f x y` for one of the functions to eliminate -/
def is_absmaxmin : Term → Bool
  | .comb (.const s _) _ => s == "real_abs"
  | .comb (.comb (.const s _) _) _ => s == "real_max" || s == "real_min"
  | _ => false

/-- A term to eliminate: an abs, max or min that is free in `tm`. -/
def ABSMAXMIN_TERM (tm : Term) : HolM Term :=
  find_term (fun t => is_absmaxmin t && free_in t tm) tm

/-- `v` does not occur in `tm`, free or bound, so abstracting over it
captures nothing and the beta-reduction gives back `tm` itself. -/
def ABSMAXMIN_ELIM_CONV2 (t : Term) : TermConv := fun tm => do
  let v := mk_genvar (genvar_index [tm], type_of t)
  let th0 ← SYM (BETA_CONV (← mk_comb (← mk_abs (v, ← subst [(v, t)] tm), t)))
  let (p, ax) ← dest_comb (← rand (concl th0))
  let P_tm : HolM Term := return .var "P" (.fn real .bool)
  let x_tm : HolM Term := return .var "x" real
  let y_tm : HolM Term := return .var "y" real
  let th1 ← match ax with
    | .comb (.const _ _) x => INST [(p, P_tm), (x, x_tm)] ABSMAXMIN_ELIM_CONV2.pth_abs
    | .comb (.comb (.const s _) x) y =>
      INST [(p, P_tm), (x, x_tm), (y, y_tm)]
        (if s == "real_max" then ABSMAXMIN_ELIM_CONV2.pth_max else ABSMAXMIN_ELIM_CONV2.pth_min)
    | _ => fail
  CONV_RULE (RAND_CONV (BINOP_CONV (RAND_CONV BETA_CONV))) (TRANS th0 th1)

/-- The version of `realarith.ml`, with nine parameters -/
def GEN_REAL_ARITH (parms : Parms) (tm : HolM Term) : HolM Thm :=
  GEN_REAL_ARITH.basic parms
    { absconv1 := FROZEN_REWRITE_CONV "ABSMAXMIN_ELIM_CONV1" I
      absterm := ABSMAXMIN_TERM
      absconv2 := fun t => ABSMAXMIN_ELIM_CONV2 t } tm

/-! ### Incorporate that.  This gets overwritten again in `calc_rat.ml`. -/

def REAL_ARITH (tm : HolM Term) : HolM Thm := GEN_REAL_ARITH intParms tm

end RealArith

hol_load loadRealarithMl

/-- Load everything up to `realarith.ml`. -/
def loadRealarith : HolM Unit := do
  loadRealax
  loadCalcInt
  loadRealarithMl

end HOL
