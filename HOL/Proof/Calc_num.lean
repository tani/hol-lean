import HOL.Proof.Wf
import HOL.Proof.WTerm
/-
Calculation with natural numbers: `calc_num.ml` of HOL Light (John Harrison, University of
Cambridge Computer Laboratory; copyright University of Cambridge 1998, John Harrison
1998-2007, Mario Carneiro 2020; see its LICENSE).

The conversions make the same steps as upstream's.  Its lemmas are theorems here, with
names like `NUM_SHIFT_CONV.pth_0`.  The lemmas that are used at every step of a calculation
are in the table "NUM" of the state (`ThmTable`), after `STANDARDIZE`, which makes them
share their constants.  Terms are `WTerm`s, so that parts of a numeral need no check.
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq

/-! ### Simple rule to get rid of NUMERAL constant. -/

hol_step freeze_net "DENUMERAL" [NUMERAL]
def DENUMERAL (th : HolM Thm) : HolM Thm :=
  CONV_RULE (FROZEN_REWRITE_CONV "DENUMERAL" DEPTH_CONV) th

/-! ### Big collection of rewrites to do trivial arithmetic.
Note that we have none for DIV and MOD, and that PRE and SUB are a bit inefficient;
log(n)^2 instead of log(n). -/

hol_thm ARITH_ZERO := prove
 (hol!`(NUMERAL 0 = 0) /\
   (BIT0 _0 = _0)`,
  REWRITE_TAC [NUMERAL, BIT0, DENUMERAL ADD_CLAUSES])

hol_thm BIT0_0 := prove
  (hol!`BIT0 0 = 0`,
   REWRITE_TAC [NUMERAL, ARITH_ZERO])

hol_thm BIT1_0 := prove
 (hol!`BIT1 0 = 1`,
  REWRITE_TAC [NUMERAL])

hol_thm ARITH_SUC := prove
 (hol!`(!n. SUC(NUMERAL n) = NUMERAL(SUC n)) /\
   (SUC _0 = BIT1 _0) /\
   (!n. SUC (BIT0 n) = BIT1 n) /\
   (!n. SUC (BIT1 n) = BIT0 (SUC n))`,
  REWRITE_TAC [NUMERAL, BIT0, BIT1, DENUMERAL ADD_CLAUSES])

hol_thm ARITH_PRE := prove
 (hol!`(!n. PRE(NUMERAL n) = NUMERAL(PRE n)) /\
   (PRE _0 = _0) /\
   (!n. PRE(BIT0 n) = if n = _0 then _0 else BIT1 (PRE n)) /\
   (!n. PRE(BIT1 n) = BIT0 n)`,
  REWRITE_TAC [NUMERAL, BIT1, BIT0, DENUMERAL PRE] THEN INDUCT_TAC THEN
  REWRITE_TAC [NUMERAL, DENUMERAL PRE, DENUMERAL ADD_CLAUSES, DENUMERAL NOT_SUC,
              ARITH_ZERO])

hol_thm ARITH_ADD := prove
 (hol!`(!m n. NUMERAL(m) + NUMERAL(n) = NUMERAL(m + n)) /\
   (_0 + _0 = _0) /\
   (!n. _0 + BIT0 n = BIT0 n) /\
   (!n.        _0 + BIT1 n = BIT1 n) /\
   (!n.   BIT0 n + _0 = BIT0 n) /\
   (!n.   BIT1 n + _0 = BIT1 n) /\
   (!m n. BIT0 m + BIT0 n = BIT0 (m + n)) /\
   (!m n. BIT0 m + BIT1 n = BIT1 (m + n)) /\
   (!m n. BIT1 m + BIT0 n = BIT1 (m + n)) /\
   (!m n. BIT1 m + BIT1 n = BIT0 (SUC(m + n)))`,
  PURE_REWRITE_TAC [NUMERAL, BIT0, BIT1, DENUMERAL ADD_CLAUSES, SUC_INJ] THEN
  REWRITE_TAC [ADD_AC])

hol_thm ARITH_MULT := prove
 (hol!`(!m n. NUMERAL(m) * NUMERAL(n) = NUMERAL(m * n)) /\
   (_0 * _0 = _0) /\
   (!n. _0 * BIT0 n = _0) /\
   (!n. _0 * BIT1 n = _0) /\
   (!n. BIT0 n * _0 = _0) /\
   (!n. BIT1 n * _0 = _0) /\
   (!m n. BIT0 m * BIT0 n = BIT0 (BIT0 (m * n))) /\
   (!m n. BIT0 m * BIT1 n = BIT0 m + BIT0 (BIT0 (m * n))) /\
   (!m n. BIT1 m * BIT0 n = BIT0 n + BIT0 (BIT0 (m * n))) /\
   (!m n. BIT1 m * BIT1 n = BIT1 m + BIT0 n + BIT0 (BIT0 (m * n)))`,
  PURE_REWRITE_TAC [NUMERAL, BIT0, BIT1, DENUMERAL MULT_CLAUSES,
                   DENUMERAL ADD_CLAUSES, SUC_INJ] THEN
  REWRITE_TAC [LEFT_ADD_DISTRIB, RIGHT_ADD_DISTRIB, ADD_AC])

hol_thm ARITH_EXP := prove
 (hol!`(!m n. (NUMERAL m) EXP (NUMERAL n) = NUMERAL(m EXP n)) /\
   (_0 EXP _0 = BIT1 _0) /\
   (!m. (BIT0 m) EXP _0 = BIT1 _0) /\
   (!m. (BIT1 m) EXP _0 = BIT1 _0) /\
   (!n. _0 EXP (BIT0 n) = (_0 EXP n) * (_0 EXP n)) /\
   (!m n. (BIT0 m) EXP (BIT0 n) = ((BIT0 m) EXP n) * ((BIT0 m) EXP n)) /\
   (!m n. (BIT1 m) EXP (BIT0 n) = ((BIT1 m) EXP n) * ((BIT1 m) EXP n)) /\
   (!n. _0 EXP (BIT1 n) = _0) /\
   (!m n. (BIT0 m) EXP (BIT1 n) =
        BIT0 m * ((BIT0 m) EXP n) * ((BIT0 m) EXP n)) /\
   (!m n. (BIT1 m) EXP (BIT1 n) =
        BIT1 m * ((BIT1 m) EXP n) * ((BIT1 m) EXP n))`,
  REWRITE_TAC [NUMERAL] THEN REPEAT STRIP_TAC THEN
  TRY (GEN_REWRITE_TAC (LAND_CONV ∘ RAND_CONV) [BIT0, BIT1]) THEN
  REWRITE_TAC [DENUMERAL EXP, DENUMERAL MULT_CLAUSES, EXP_ADD])

hol_thm ARITH_EVEN := prove
 (hol!`(!n. EVEN(NUMERAL n) <=> EVEN n) /\
   (EVEN _0 <=> T) /\
   (!n. EVEN(BIT0 n) <=> T) /\
   (!n. EVEN(BIT1 n) <=> F)`,
  REWRITE_TAC [NUMERAL, BIT1, BIT0, DENUMERAL EVEN, EVEN_ADD])

hol_thm ARITH_ODD := prove
 (hol!`(!n. ODD(NUMERAL n) <=> ODD n) /\
   (ODD _0 <=> F) /\
   (!n. ODD(BIT0 n) <=> F) /\
   (!n. ODD(BIT1 n) <=> T)`,
  REWRITE_TAC [NUMERAL, BIT1, BIT0, DENUMERAL ODD, ODD_ADD])

hol_thm ARITH_LE := prove
 (hol!`(!m n. NUMERAL m <= NUMERAL n <=> m <= n) /\
   ((_0 <= _0) <=> T) /\
   (!n. (BIT0 n <= _0) <=> n <= _0) /\
   (!n. (BIT1 n <= _0) <=> F) /\
   (!n. (_0 <= BIT0 n) <=> T) /\
   (!n. (_0 <= BIT1 n) <=> T) /\
   (!m n. (BIT0 m <= BIT0 n) <=> m <= n) /\
   (!m n. (BIT0 m <= BIT1 n) <=> m <= n) /\
   (!m n. (BIT1 m <= BIT0 n) <=> m < n) /\
   (!m n. (BIT1 m <= BIT1 n) <=> m <= n)`,
  REWRITE_TAC [NUMERAL, BIT1, BIT0, DENUMERAL NOT_SUC,
      DENUMERAL (GSYM NOT_SUC), SUC_INJ] THEN
  REWRITE_TAC [DENUMERAL LE_0] THEN REWRITE_TAC [DENUMERAL LE, GSYM MULT_2] THEN
  REWRITE_TAC [LE_MULT_LCANCEL, SUC_INJ,
              DENUMERAL MULT_EQ_0, DENUMERAL NOT_SUC] THEN
  REWRITE_TAC [DENUMERAL NOT_SUC] THEN REWRITE_TAC [LE_SUC_LT] THEN
  REWRITE_TAC [LT_MULT_LCANCEL] THEN
  SUBGOAL_THEN hol!`2 = SUC 1` (fun th => REWRITE_TAC [th]) THENL
   [REWRITE_TAC [NUMERAL, BIT0, BIT1, DENUMERAL ADD_CLAUSES],
    REWRITE_TAC [DENUMERAL NOT_SUC, NOT_SUC, EQ_MULT_LCANCEL] THEN
    REWRITE_TAC [ONCE_REWRITE_RULE [DISJ_SYM] LE_LT] THEN
    MAP_EVERY X_GEN_TAC [hol!`m:num`, hol!`n:num`] THEN
    SUBGOAL_THEN hol!`~(SUC 1 * m = SUC (SUC 1 * n))`
      (fun th => REWRITE_TAC [th]) THEN
    DISCH_THEN (MP_TAC ∘ AP_TERM hol!`EVEN`) THEN
    REWRITE_TAC [EVEN_MULT, EVEN_ADD, NUMERAL, BIT1, EVEN]])

hol_thm ARITH_LT := prove
 (hol!`(!m n. NUMERAL m < NUMERAL n <=> m < n) /\
   ((_0 < _0) <=> F) /\
   (!n. (BIT0 n < _0) <=> F) /\
   (!n. (BIT1 n < _0) <=> F) /\
   (!n. (_0 < BIT0 n) <=> _0 < n) /\
   (!n. (_0 < BIT1 n) <=> T) /\
   (!m n. (BIT0 m < BIT0 n) <=> m < n) /\
   (!m n. (BIT0 m < BIT1 n) <=> m <= n) /\
   (!m n. (BIT1 m < BIT0 n) <=> m < n) /\
   (!m n. (BIT1 m < BIT1 n) <=> m < n)`,
  REWRITE_TAC [NUMERAL, GSYM NOT_LE, ARITH_LE] THEN
  REWRITE_TAC [DENUMERAL LE])

hol_thm ARITH_GE := REWRITE_RULE [GSYM GE, GSYM GT] ARITH_LE

hol_thm ARITH_GT := REWRITE_RULE [GSYM GE, GSYM GT] ARITH_LT

hol_thm ARITH_EQ := prove
 (hol!`(!m n. (NUMERAL m = NUMERAL n) <=> (m = n)) /\
   ((_0 = _0) <=> T) /\
   (!n. (BIT0 n = _0) <=> (n = _0)) /\
   (!n. (BIT1 n = _0) <=> F) /\
   (!n. (_0 = BIT0 n) <=> (_0 = n)) /\
   (!n. (_0 = BIT1 n) <=> F) /\
   (!m n. (BIT0 m = BIT0 n) <=> (m = n)) /\
   (!m n. (BIT0 m = BIT1 n) <=> F) /\
   (!m n. (BIT1 m = BIT0 n) <=> F) /\
   (!m n. (BIT1 m = BIT1 n) <=> (m = n))`,
  REWRITE_TAC [NUMERAL, GSYM LE_ANTISYM, ARITH_LE] THEN
  REWRITE_TAC [LET_ANTISYM, LTE_ANTISYM, DENUMERAL LE_0])

hol_thm ARITH_SUB := prove
 (hol!`(!m n. NUMERAL m - NUMERAL n = NUMERAL(m - n)) /\
   (_0 - _0 = _0) /\
   (!n. _0 - BIT0 n = _0) /\
   (!n. _0 - BIT1 n = _0) /\
   (!n. BIT0 n - _0 = BIT0 n) /\
   (!n. BIT1 n - _0 = BIT1 n) /\
   (!m n. BIT0 m - BIT0 n = BIT0 (m - n)) /\
   (!m n. BIT0 m - BIT1 n = PRE(BIT0 (m - n))) /\
   (!m n. BIT1 m - BIT0 n = if n <= m then BIT1 (m - n) else _0) /\
   (!m n. BIT1 m - BIT1 n = BIT0 (m - n))`,
  REWRITE_TAC [NUMERAL, DENUMERAL SUB_0] THEN PURE_REWRITE_TAC [BIT0, BIT1] THEN
  REWRITE_TAC [GSYM MULT_2, SUB_SUC, LEFT_SUB_DISTRIB] THEN
  REWRITE_TAC [SUB] THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC [DENUMERAL SUB_EQ_0] THEN
  RULE_ASSUM_TAC (REWRITE_RULE [NOT_LE]) THEN
  ASM_REWRITE_TAC [LE_SUC_LT, LT_MULT_LCANCEL, ARITH_EQ] THEN
  POP_ASSUM (CHOOSE_THEN SUBST1_TAC ∘ REWRITE_RULE [LE_EXISTS]) THEN
  REWRITE_TAC [ADD1, LEFT_ADD_DISTRIB] THEN
  REWRITE_TAC [ADD_SUB2, GSYM ADD_ASSOC])

hol_thm ARITH := do end_itlistM (fun a b => CONJ a b) (← runAll
  [ARITH_ZERO, ARITH_SUC, ARITH_PRE,
   ARITH_ADD, ARITH_MULT, ARITH_EXP,
   ARITH_EVEN, ARITH_ODD,
   ARITH_EQ, ARITH_LE, ARITH_LT, ARITH_GE, ARITH_GT,
   ARITH_SUB])

hol_thm EXP_2_NE_0 := prove
 (hol!`!n. ~(2 EXP n = 0)`,
  REWRITE_TAC [EXP_EQ_0, ARITH_EQ])

/-! ### Now more delicate conversions for situations where efficiency matters. -/

hol_step do
  let (tth, rths) ← CONJ_PAIR ARITH_EVEN
  freeze_net "NUM_EVEN_CONV.tth" [tth]
  freeze_net "NUM_EVEN_CONV.rths" [rths]
  let (tth, rths) ← CONJ_PAIR ARITH_ODD
  freeze_net "NUM_ODD_CONV.tth" [tth]
  freeze_net "NUM_ODD_CONV.rths" [rths]

def NUM_EVEN_CONV : TermConv := fun tm => do
  (← FROZEN_REWRITE_CONV "NUM_EVEN_CONV.tth" I THENC FROZEN_REWRITE_CONV "NUM_EVEN_CONV.rths" I) tm
def NUM_ODD_CONV : TermConv := fun tm => do
  (← FROZEN_REWRITE_CONV "NUM_ODD_CONV.tth" I THENC FROZEN_REWRITE_CONV "NUM_ODD_CONV.rths" I) tm

/-! ### The lemmas for these conversions.
Here they are as upstream's before `STANDARDIZE`, `UNDISCH` and `CONJUNCTS`. -/

hol_thm NUM_SHIFT_CONV.pth_0 := prove
 (hol!`(n = a + p * b <=> BIT0 n = BIT0 a + BIT0 p * b)`,
  REWRITE_TAC [BIT0, BIT1] THEN
  REWRITE_TAC [GSYM MULT_2, GSYM MULT_ASSOC, GSYM LEFT_ADD_DISTRIB] THEN
  REWRITE_TAC [EQ_MULT_LCANCEL, ARITH_EQ])

hol_thm NUM_SHIFT_CONV.pth_z := prove
 (hol!`n = _0 + p * b <=> BIT0 n = _0 + BIT0 p * b`,
  SUBST1_TAC (SYM (SPEC hol!`_0` NUMERAL)) THEN
  REWRITE_TAC [BIT1, BIT0] THEN
  REWRITE_TAC [ADD_CLAUSES, GSYM MULT_2] THEN
  REWRITE_TAC [GSYM MULT_ASSOC, EQ_MULT_LCANCEL, ARITH_EQ])

hol_thm NUM_SHIFT_CONV.pth_1 := prove
 (hol!`(n = a + p * b <=> BIT1 n = BIT1 a + BIT0 p * b)`,
  REWRITE_TAC [BIT0, BIT1] THEN
  REWRITE_TAC [GSYM MULT_2, GSYM MULT_ASSOC, GSYM LEFT_ADD_DISTRIB,
              ADD_CLAUSES, SUC_INJ] THEN
  REWRITE_TAC [EQ_MULT_LCANCEL, ARITH_EQ])

hol_thm NUM_SHIFT_CONV.pth_base := prove
 (hol!`n = _0 + BIT1 _0 * n`,
  SMT_TAC [ADD_CLAUSES, MULT_CLAUSES, NUMERAL])

hol_thm NUM_SHIFT_CONV.pth_triv := prove
 (hol!`_0 = a + p * b <=> _0 = a + BIT0 p * b`,
  CONV_TAC (BINOP_CONV SYM_CONV) THEN
  SUBST1_TAC (SYM (SPEC hol!`_0` NUMERAL)) THEN
  REWRITE_TAC [ADD_EQ_0, MULT_EQ_0, BIT0])

hol_thm NUM_SHIFT_CONV.pths_1 := prove
 (hol!`(n = a + p * b <=>
    BIT0(BIT0(BIT0(BIT0 n))) =
    BIT0(BIT0(BIT0(BIT0 a))) + BIT0(BIT0(BIT0(BIT0 p))) * b) /\
   (n = a + p * b <=>
    BIT1(BIT0(BIT0(BIT0 n))) =
    BIT1(BIT0(BIT0(BIT0 a))) + BIT0(BIT0(BIT0(BIT0 p))) * b) /\
   (n = a + p * b <=>
    BIT0(BIT1(BIT0(BIT0 n))) =
    BIT0(BIT1(BIT0(BIT0 a))) + BIT0(BIT0(BIT0(BIT0 p))) * b) /\
   (n = a + p * b <=>
    BIT1(BIT1(BIT0(BIT0 n))) =
    BIT1(BIT1(BIT0(BIT0 a))) + BIT0(BIT0(BIT0(BIT0 p))) * b) /\
   (n = a + p * b <=>
    BIT0(BIT0(BIT1(BIT0 n))) =
    BIT0(BIT0(BIT1(BIT0 a))) + BIT0(BIT0(BIT0(BIT0 p))) * b) /\
   (n = a + p * b <=>
    BIT1(BIT0(BIT1(BIT0 n))) =
    BIT1(BIT0(BIT1(BIT0 a))) + BIT0(BIT0(BIT0(BIT0 p))) * b) /\
   (n = a + p * b <=>
    BIT0(BIT1(BIT1(BIT0 n))) =
    BIT0(BIT1(BIT1(BIT0 a))) + BIT0(BIT0(BIT0(BIT0 p))) * b) /\
   (n = a + p * b <=>
    BIT1(BIT1(BIT1(BIT0 n))) =
    BIT1(BIT1(BIT1(BIT0 a))) + BIT0(BIT0(BIT0(BIT0 p))) * b) /\
   (n = a + p * b <=>
    BIT0(BIT0(BIT0(BIT1 n))) =
    BIT0(BIT0(BIT0(BIT1 a))) + BIT0(BIT0(BIT0(BIT0 p))) * b) /\
   (n = a + p * b <=>
    BIT1(BIT0(BIT0(BIT1 n))) =
    BIT1(BIT0(BIT0(BIT1 a))) + BIT0(BIT0(BIT0(BIT0 p))) * b) /\
   (n = a + p * b <=>
    BIT0(BIT1(BIT0(BIT1 n))) =
    BIT0(BIT1(BIT0(BIT1 a))) + BIT0(BIT0(BIT0(BIT0 p))) * b) /\
   (n = a + p * b <=>
    BIT1(BIT1(BIT0(BIT1 n))) =
    BIT1(BIT1(BIT0(BIT1 a))) + BIT0(BIT0(BIT0(BIT0 p))) * b) /\
   (n = a + p * b <=>
    BIT0(BIT0(BIT1(BIT1 n))) =
    BIT0(BIT0(BIT1(BIT1 a))) + BIT0(BIT0(BIT0(BIT0 p))) * b) /\
   (n = a + p * b <=>
    BIT1(BIT0(BIT1(BIT1 n))) =
    BIT1(BIT0(BIT1(BIT1 a))) + BIT0(BIT0(BIT0(BIT0 p))) * b) /\
   (n = a + p * b <=>
    BIT0(BIT1(BIT1(BIT1 n))) =
    BIT0(BIT1(BIT1(BIT1 a))) + BIT0(BIT0(BIT0(BIT0 p))) * b) /\
   (n = a + p * b <=>
    BIT1(BIT1(BIT1(BIT1 n))) =
    BIT1(BIT1(BIT1(BIT1 a))) + BIT0(BIT0(BIT0(BIT0 p))) * b)`,
  MP_TAC (REWRITE_RULE [GSYM MULT_2] BIT0) THEN
  MP_TAC (REWRITE_RULE [GSYM MULT_2] BIT1) THEN
  ABBREV_TAC hol!`two = 2` THEN
  DISCH_THEN (fun th => REWRITE_TAC [th]) THEN
  DISCH_THEN (fun th => REWRITE_TAC [th]) THEN
  FIRST_X_ASSUM (SUBST1_TAC ∘ SYM) THEN
  REWRITE_TAC [ADD_CLAUSES, SUC_INJ, EQ_MULT_LCANCEL, ARITH_EQ,
              GSYM LEFT_ADD_DISTRIB, GSYM MULT_ASSOC])

hol_thm NUM_SHIFT_CONV.pths_0 := prove
 (hol!`(n = _0 + p * b <=>
    BIT0(BIT0(BIT0(BIT0 n))) =
    _0 + BIT0(BIT0(BIT0(BIT0 p))) * b) /\
   (n = _0 + p * b <=>
    BIT1(BIT0(BIT0(BIT0 n))) =
    BIT1 _0 + BIT0(BIT0(BIT0(BIT0 p))) * b) /\
   (n = _0 + p * b <=>
    BIT0(BIT1(BIT0(BIT0 n))) =
    BIT0(BIT1 _0) + BIT0(BIT0(BIT0(BIT0 p))) * b) /\
   (n = _0 + p * b <=>
    BIT1(BIT1(BIT0(BIT0 n))) =
    BIT1(BIT1 _0) + BIT0(BIT0(BIT0(BIT0 p))) * b) /\
   (n = _0 + p * b <=>
    BIT0(BIT0(BIT1(BIT0 n))) =
    BIT0(BIT0(BIT1 _0)) + BIT0(BIT0(BIT0(BIT0 p))) * b) /\
   (n = _0 + p * b <=>
    BIT1(BIT0(BIT1(BIT0 n))) =
    BIT1(BIT0(BIT1 _0)) + BIT0(BIT0(BIT0(BIT0 p))) * b) /\
   (n = _0 + p * b <=>
    BIT0(BIT1(BIT1(BIT0 n))) =
    BIT0(BIT1(BIT1 _0)) + BIT0(BIT0(BIT0(BIT0 p))) * b) /\
   (n = _0 + p * b <=>
    BIT1(BIT1(BIT1(BIT0 n))) =
    BIT1(BIT1(BIT1 _0)) + BIT0(BIT0(BIT0(BIT0 p))) * b) /\
   (n = _0 + p * b <=>
    BIT0(BIT0(BIT0(BIT1 n))) =
    BIT0(BIT0(BIT0(BIT1 _0))) + BIT0(BIT0(BIT0(BIT0 p))) * b) /\
   (n = _0 + p * b <=>
    BIT1(BIT0(BIT0(BIT1 n))) =
    BIT1(BIT0(BIT0(BIT1 _0))) + BIT0(BIT0(BIT0(BIT0 p))) * b) /\
   (n = _0 + p * b <=>
    BIT0(BIT1(BIT0(BIT1 n))) =
    BIT0(BIT1(BIT0(BIT1 _0))) + BIT0(BIT0(BIT0(BIT0 p))) * b) /\
   (n = _0 + p * b <=>
    BIT1(BIT1(BIT0(BIT1 n))) =
    BIT1(BIT1(BIT0(BIT1 _0))) + BIT0(BIT0(BIT0(BIT0 p))) * b) /\
   (n = _0 + p * b <=>
    BIT0(BIT0(BIT1(BIT1 n))) =
    BIT0(BIT0(BIT1(BIT1 _0))) + BIT0(BIT0(BIT0(BIT0 p))) * b) /\
   (n = _0 + p * b <=>
    BIT1(BIT0(BIT1(BIT1 n))) =
    BIT1(BIT0(BIT1(BIT1 _0))) + BIT0(BIT0(BIT0(BIT0 p))) * b) /\
   (n = _0 + p * b <=>
    BIT0(BIT1(BIT1(BIT1 n))) =
    BIT0(BIT1(BIT1(BIT1 _0))) + BIT0(BIT0(BIT0(BIT0 p))) * b) /\
   (n = _0 + p * b <=>
    BIT1(BIT1(BIT1(BIT1 n))) =
    BIT1(BIT1(BIT1(BIT1 _0))) + BIT0(BIT0(BIT0(BIT0 p))) * b)`,
  SUBST1_TAC (MESON [NUMERAL] hol!`_0 = 0`) THEN
  MP_TAC (REWRITE_RULE [GSYM MULT_2] BIT0) THEN
  MP_TAC (REWRITE_RULE [GSYM MULT_2] BIT1) THEN
  ABBREV_TAC hol!`two = 2` THEN
  DISCH_THEN (fun th => REWRITE_TAC [th]) THEN
  DISCH_THEN (fun th => REWRITE_TAC [th]) THEN
  FIRST_X_ASSUM (SUBST1_TAC ∘ SYM) THEN
  REWRITE_TAC [ADD_CLAUSES, SUC_INJ, EQ_MULT_LCANCEL, ARITH_EQ,
              GSYM LEFT_ADD_DISTRIB, GSYM MULT_ASSOC])

hol_thm NUM_UNSHIFT_CONV.pth_triv := prove
 (hol!`a + p * _0 = a`,
  SUBST1_TAC (SYM (SPEC hol!`_0` NUMERAL)) THEN
  REWRITE_TAC [MULT_CLAUSES, ADD_CLAUSES])

hol_thm NUM_UNSHIFT_CONV.pth_base := prove
 (hol!`a + BIT1 _0 * b = a + b`,
  SUBST1_TAC (SYM (SPEC hol!`BIT1 _0` NUMERAL)) THEN
  REWRITE_TAC [MULT_CLAUSES, ADD_CLAUSES])

hol_thm NUM_UNSHIFT_CONV.pth_0 := prove
 (hol!`BIT0 a + BIT0 p * b = BIT0(a + p * b)`,
  REWRITE_TAC [BIT0] THEN REWRITE_TAC [GSYM MULT_2] THEN
  REWRITE_TAC [GSYM MULT_ASSOC, GSYM LEFT_ADD_DISTRIB])

hol_thm NUM_UNSHIFT_CONV.pth_1 := prove
 (hol!`BIT1 a + BIT0 p * b = BIT1(a + p * b)`,
  REWRITE_TAC [BIT0, BIT1] THEN REWRITE_TAC [GSYM MULT_2] THEN
  REWRITE_TAC [ADD_CLAUSES, SUC_INJ] THEN
  REWRITE_TAC [GSYM MULT_ASSOC, GSYM LEFT_ADD_DISTRIB] THEN
  REWRITE_TAC [EQ_MULT_LCANCEL, ARITH_EQ])

hol_thm NUM_UNSHIFT_CONV.pth_z := prove
 (hol!`_0 + BIT0 p * b = BIT0(_0 + p * b)`,
  SUBST1_TAC (SYM (SPEC hol!`_0` NUMERAL)) THEN
  REWRITE_TAC [BIT1, BIT0] THEN REWRITE_TAC [ADD_CLAUSES] THEN
  REWRITE_TAC [RIGHT_ADD_DISTRIB])

hol_thm NUM_UNSHIFT_CONV.puths_1 := prove
 (hol!`(a + p * b = n <=>
      BIT0(BIT0(BIT0(BIT0 a))) + BIT0(BIT0(BIT0(BIT0 p))) * b =
      BIT0(BIT0(BIT0(BIT0 n)))) /\
     (a + p * b = n <=>
      BIT1(BIT0(BIT0(BIT0 a))) + BIT0(BIT0(BIT0(BIT0 p))) * b =
      BIT1(BIT0(BIT0(BIT0 n)))) /\
     (a + p * b = n <=>
      BIT0(BIT1(BIT0(BIT0 a))) + BIT0(BIT0(BIT0(BIT0 p))) * b =
      BIT0(BIT1(BIT0(BIT0 n)))) /\
     (a + p * b = n <=>
      BIT1(BIT1(BIT0(BIT0 a))) + BIT0(BIT0(BIT0(BIT0 p))) * b =
      BIT1(BIT1(BIT0(BIT0 n)))) /\
     (a + p * b = n <=>
      BIT0(BIT0(BIT1(BIT0 a))) + BIT0(BIT0(BIT0(BIT0 p))) * b =
      BIT0(BIT0(BIT1(BIT0 n)))) /\
     (a + p * b = n <=>
      BIT1(BIT0(BIT1(BIT0 a))) + BIT0(BIT0(BIT0(BIT0 p))) * b =
      BIT1(BIT0(BIT1(BIT0 n)))) /\
     (a + p * b = n <=>
      BIT0(BIT1(BIT1(BIT0 a))) + BIT0(BIT0(BIT0(BIT0 p))) * b =
      BIT0(BIT1(BIT1(BIT0 n)))) /\
     (a + p * b = n <=>
      BIT1(BIT1(BIT1(BIT0 a))) + BIT0(BIT0(BIT0(BIT0 p))) * b =
      BIT1(BIT1(BIT1(BIT0 n)))) /\
     (a + p * b = n <=>
      BIT0(BIT0(BIT0(BIT1 a))) + BIT0(BIT0(BIT0(BIT0 p))) * b =
      BIT0(BIT0(BIT0(BIT1 n)))) /\
     (a + p * b = n <=>
      BIT1(BIT0(BIT0(BIT1 a))) + BIT0(BIT0(BIT0(BIT0 p))) * b =
      BIT1(BIT0(BIT0(BIT1 n)))) /\
     (a + p * b = n <=>
      BIT0(BIT1(BIT0(BIT1 a))) + BIT0(BIT0(BIT0(BIT0 p))) * b =
      BIT0(BIT1(BIT0(BIT1 n)))) /\
     (a + p * b = n <=>
      BIT1(BIT1(BIT0(BIT1 a))) + BIT0(BIT0(BIT0(BIT0 p))) * b =
      BIT1(BIT1(BIT0(BIT1 n)))) /\
     (a + p * b = n <=>
      BIT0(BIT0(BIT1(BIT1 a))) + BIT0(BIT0(BIT0(BIT0 p))) * b =
      BIT0(BIT0(BIT1(BIT1 n)))) /\
     (a + p * b = n <=>
      BIT1(BIT0(BIT1(BIT1 a))) + BIT0(BIT0(BIT0(BIT0 p))) * b =
      BIT1(BIT0(BIT1(BIT1 n)))) /\
     (a + p * b = n <=>
      BIT0(BIT1(BIT1(BIT1 a))) + BIT0(BIT0(BIT0(BIT0 p))) * b =
      BIT0(BIT1(BIT1(BIT1 n)))) /\
     (a + p * b = n <=>
      BIT1(BIT1(BIT1(BIT1 a))) + BIT0(BIT0(BIT0(BIT0 p))) * b =
      BIT1(BIT1(BIT1(BIT1 n))))`,
  SUBST1_TAC (MESON [NUMERAL] hol!`_0 = 0`) THEN
  MP_TAC (REWRITE_RULE [GSYM MULT_2] BIT0) THEN
  MP_TAC (REWRITE_RULE [GSYM MULT_2] BIT1) THEN
  ABBREV_TAC hol!`two = 2` THEN
  DISCH_THEN (fun th => REWRITE_TAC [th]) THEN
  DISCH_THEN (fun th => REWRITE_TAC [th]) THEN
  FIRST_X_ASSUM (SUBST1_TAC ∘ SYM) THEN
  REWRITE_TAC [ADD_CLAUSES, SUC_INJ, EQ_MULT_LCANCEL, ARITH_EQ,
              GSYM LEFT_ADD_DISTRIB, GSYM MULT_ASSOC])

hol_thm NUM_SQUARE_RULE.pth_0 := prove
 (hol!`_0 EXP 2 = _0`,
  MESON_TAC [NUMERAL, apply_conv (REWRITE_CONV [ARITH]) hol!`0 EXP 2`])

hol_thm NUM_SQUARE_RULE.pth_1 := prove
 (hol!`(BIT1 _0) EXP 2 = BIT1 _0`,
  MESON_TAC [NUMERAL, apply_conv (REWRITE_CONV [ARITH]) hol!`1 EXP 2`])

hol_thm NUM_SQUARE_RULE.pth_even := prove
 (hol!`m EXP 2 = n <=> (BIT0 m) EXP 2 = BIT0(BIT0 n)`,
  ABBREV_TAC hol!`two = 2` THEN
  REWRITE_TAC [BIT0] THEN EXPAND_TAC "two" THEN
  REWRITE_TAC [GSYM MULT_2] THEN REWRITE_TAC [EXP_2] THEN
  REWRITE_TAC [apply_conv (AC MULT_AC) hol!`(2 * m) * (2 * n) = 2 * 2 * m * n`] THEN
  REWRITE_TAC [EQ_MULT_LCANCEL, ARITH_EQ])

hol_thm NUM_SQUARE_RULE.pth_odd := prove
 (hol!`m EXP 2 = n <=> (BIT1 m) EXP 2 = BIT1(BIT0(m + n))`,
  ABBREV_TAC hol!`two = 2` THEN
  REWRITE_TAC [NUMERAL, BIT0, BIT1] THEN
  EXPAND_TAC "two" THEN REWRITE_TAC [GSYM MULT_2] THEN
  REWRITE_TAC [EXP_2, MULT_CLAUSES, ADD_CLAUSES] THEN
  REWRITE_TAC [SUC_INJ, GSYM MULT_ASSOC, GSYM LEFT_ADD_DISTRIB] THEN
  REWRITE_TAC [apply_conv (AC ADD_AC) hol!`(m + m * 2 * m) + m = m * 2 * m + m + m`] THEN
  REWRITE_TAC [GSYM MULT_2, apply_conv (AC MULT_AC) hol!`m * 2 * m = 2 * m * m`] THEN
  REWRITE_TAC [GSYM MULT_ASSOC, GSYM LEFT_ADD_DISTRIB] THEN
  REWRITE_TAC [EQ_MULT_LCANCEL, ARITH_EQ] THEN
  GEN_REWRITE_TAC (RAND_CONV ∘ RAND_CONV) [ADD_SYM] THEN
  REWRITE_TAC [EQ_ADD_RCANCEL])

hol_thm NUM_SQUARE_RULE.pth_qstep := prove
 (hol!`n + BIT1 _0 = m /\
   m EXP 2 = p /\
   m + a = BIT0(BIT0 p)
   ==> (BIT1(BIT1(BIT1 n))) EXP 2 = BIT1(BIT0(BIT0(BIT0 a)))`,
  ABBREV_TAC hol!`two = 2` THEN
  SUBST1_TAC (MESON [NUMERAL] hol!`_0 = 0`) THEN
  REWRITE_TAC [BIT1, BIT0] THEN EXPAND_TAC "two" THEN
  REWRITE_TAC [GSYM MULT_2] THEN
  REWRITE_TAC [ADD1, LEFT_ADD_DISTRIB, GSYM ADD_ASSOC] THEN
  REWRITE_TAC [MULT_ASSOC] THEN REWRITE_TAC [ARITH] THEN
  REWRITE_TAC [IMP_CONJ] THEN
  DISCH_THEN (SUBST1_TAC ∘ SYM) THEN
  DISCH_THEN (SUBST1_TAC ∘ SYM) THEN DISCH_TAC THEN
  MATCH_MP_TAC (MESON [EQ_ADD_LCANCEL]
   hol!`!m:num. m + n = m + p ==> n = p`) THEN
  EXISTS_TAC hol!`16 * (n + 1)` THEN
  ASM_REWRITE_TAC [ADD_ASSOC, GSYM LEFT_ADD_DISTRIB] THEN
  EXPAND_TAC "two" THEN REWRITE_TAC [EXP_2] THEN
  REWRITE_TAC [LEFT_ADD_DISTRIB, RIGHT_ADD_DISTRIB] THEN
  REWRITE_TAC [MULT_CLAUSES, MULT_ASSOC] THEN
  REWRITE_TAC [apply_conv (AC MULT_AC) hol!`(8 * n) * NUMERAL p = (8 * NUMERAL p) * n`] THEN
  REWRITE_TAC [ARITH] THEN
  REWRITE_TAC [apply_conv (AC ADD_AC)
     hol!`(n + 16) + p + q + 49 = (n + p + q) + (16 + 49)`] THEN
  REWRITE_TAC [GSYM ADD_ASSOC] THEN REWRITE_TAC [ARITH] THEN
  REWRITE_TAC [ADD_ASSOC, EQ_ADD_RCANCEL] THEN
  REWRITE_TAC [GSYM ADD_ASSOC, GSYM MULT_2, MULT_ASSOC] THEN
  ONCE_REWRITE_TAC [apply_conv (AC ADD_AC) hol!`a + b + c:num = b + a + c`] THEN
  REWRITE_TAC [GSYM RIGHT_ADD_DISTRIB] THEN
  REWRITE_TAC [ARITH])

hol_thm NUM_SQUARE_RULE.pth_rec := prove
 (hol!`n = l + p * h /\
   h + l = m /\
   h EXP 2 = a /\
   l EXP 2 = c /\
   m EXP 2 = d /\
   a + c = e /\
   e + b = d
   ==> n EXP 2 = c + p * (b + p * a)`,
  REWRITE_TAC [IMP_CONJ] THEN
  DISCH_THEN SUBST1_TAC THEN
  REPLICATE_TAC 5 (DISCH_THEN (SUBST1_TAC ∘ SYM)) THEN
  REWRITE_TAC [EXP_2, LEFT_ADD_DISTRIB, RIGHT_ADD_DISTRIB] THEN
  REWRITE_TAC [MULT_AC] THEN CONV_TAC (BINOP_CONV NUM_CANCEL_CONV) THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [RIGHT_ADD_DISTRIB] THEN
  REWRITE_TAC [MULT_AC] THEN REWRITE_TAC [ADD_AC])

hol_thm NUM_SQUARE_RULE.pth_toom3 := prove
 (hol!`h EXP 2 = e /\
   l EXP 2 = a /\
   (l + BIT1 _0 * (m + BIT1 _0 * h)) EXP 2 =
   a +  BIT1 _0 * (b +  BIT1 _0 * (c +  BIT1 _0 * (d +  BIT1 _0 * e))) /\
   (l + BIT0(BIT1 _0) * (m + BIT0(BIT1 _0) * h)) EXP 2 =
   a + BIT0(BIT1 _0) * (b + BIT0(BIT1 _0) *
   (c + BIT0(BIT1 _0) * (d + BIT0(BIT1 _0) * e))) /\
   (h + BIT0(BIT1 _0) * (m + BIT0(BIT1 _0) * l)) EXP 2 =
   e + BIT0(BIT1 _0) * (d + BIT0(BIT1 _0) *
   (c + BIT0(BIT1 _0) * (b + BIT0(BIT1 _0) * a)))
   ==> (l + p * (m + p * h)) EXP 2 =
       a + p * (b + p * (c + p * (d + p * e)))`,
  ABBREV_TAC hol!`two = 2` THEN
  SUBST1_TAC (MESON [NUMERAL] hol!`_0 = 0`) THEN
  REWRITE_TAC [BIT1, BIT0] THEN
  EXPAND_TAC "two" THEN REWRITE_TAC [GSYM MULT_2] THEN
  REWRITE_TAC [ARITH] THEN
  SUBGOAL_THEN
   hol!`!p x y z. (x + p * (y + p * z)) EXP 2 =
              x * x + p * (2 * x * y + p * ((2 * x * z + y * y) +
                        p * (2 * y * z + p * z * z)))`
   (fun th => REWRITE_TAC [th])
  THENL
   [REWRITE_TAC [EXP_2, MULT_2, LEFT_ADD_DISTRIB, RIGHT_ADD_DISTRIB] THEN
    REWRITE_TAC [MULT_AC] THEN REWRITE_TAC [ADD_AC],
    REWRITE_TAC [EXP_2]] THEN
  MAP_EVERY ABBREV_TAC
   [hol!`a':num = l * l`,  hol!`b' = 2 * l * m`, hol!`c' = 2 * l * h + m * m`,
    hol!`d' = 2 * m * h`, hol!`e':num = h * h`] THEN
  SUBST1_TAC (apply_conv (AC MULT_AC) hol!`2 * m * l = 2 * l * m`) THEN
  SUBST1_TAC (apply_conv (AC MULT_AC) hol!`2 * h * l = 2 * l * h`) THEN
  SUBST1_TAC (apply_conv (AC MULT_AC) hol!`2 * h * m = 2 * m * h`) THEN
  ASM_REWRITE_TAC [] THEN EXPAND_TAC "two" THEN
  POP_ASSUM_LIST (fun _ => ALL_TAC) THEN
  ASM_CASES_TAC hol!`a':num = a` THEN ASM_REWRITE_TAC [] THEN
  ASM_CASES_TAC hol!`e':num = e` THEN ASM_REWRITE_TAC [] THEN
  POP_ASSUM_LIST (fun _ => ALL_TAC) THEN
  REWRITE_TAC [EQ_ADD_LCANCEL, EQ_MULT_LCANCEL] THEN
  REWRITE_TAC [LEFT_ADD_DISTRIB, MULT_ASSOC] THEN
  REWRITE_TAC [ARITH] THEN
  REWRITE_TAC [MULT_CLAUSES, EQ_ADD_LCANCEL] THEN
  REWRITE_TAC [ADD_ASSOC, EQ_ADD_RCANCEL] THEN
  REWRITE_TAC [GSYM ADD_ASSOC] THEN DISCH_TAC THEN
  FIRST_ASSUM (MP_TAC ∘ MATCH_MP (MESON []
   hol!`b = b' /\ c = c' /\ d = d'
    ==> 5 * b + c' + d' = 5 * b' + c + d`)) THEN
  REWRITE_TAC [LEFT_ADD_DISTRIB, MULT_ASSOC] THEN
  REWRITE_TAC ((List.range 5).map fun k => do SYM (apply_conv (REWRITE_CONV [ARITH_SUC])
        (mk_comb (← hol!`SUC`, ← mk_small_numeral k)))) THEN
  REWRITE_TAC [MULT_CLAUSES, ADD_CLAUSES] THEN
  CONV_TAC (LAND_CONV NUM_CANCEL_CONV) THEN DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_ASSUM (MP_TAC ∘ MATCH_MP (MESON []
   hol!`b = b' /\ c = c' /\ d = d'
    ==> b + d':num = b' + d /\ 4 * b + d' = 4 * b' + d`)) THEN
  REWRITE_TAC [LEFT_ADD_DISTRIB, MULT_ASSOC] THEN
  REWRITE_TAC ((List.range 4).map fun k => do SYM (apply_conv (REWRITE_CONV [ARITH_SUC])
        (mk_comb (← hol!`SUC`, ← mk_small_numeral k)))) THEN
  REWRITE_TAC [MULT_CLAUSES, ADD_CLAUSES] THEN
  CONV_TAC (LAND_CONV (BINOP_CONV NUM_CANCEL_CONV)) THEN
  REWRITE_TAC [GSYM MULT_2] THEN ONCE_REWRITE_TAC [ADD_SYM] THEN
  REWRITE_TAC [GSYM (do el 4 (← CONJUNCTS MULT_CLAUSES))] THEN
  SIMP_TAC [EQ_MULT_LCANCEL, NOT_SUC])

hol_thm NUM_SQUARE_RULE.pth_even3 := prove
 (hol!`m EXP 2 = n <=>
   (BIT0(BIT0(BIT0 m))) EXP 2 = BIT0(BIT0(BIT0(BIT0(BIT0(BIT0 n)))))`,
  ABBREV_TAC hol!`two = 2` THEN
  REWRITE_TAC [BIT0] THEN REWRITE_TAC [GSYM MULT_2] THEN
  EXPAND_TAC "two" THEN REWRITE_TAC [EXP_2] THEN
  REWRITE_TAC [apply_conv (AC MULT_AC)
   hol!`(2 * 2 * 2 * m) * 2 * 2 * 2 * m = 2 * 2 * 2 * 2 * 2 * 2 * m * m`] THEN
  REWRITE_TAC [EQ_MULT_LCANCEL, ARITH_EQ])

hol_thm (NUM_MUL_RULE.pth_0l, NUM_MUL_RULE.pth_0r) := CONJ_PAIR (prove
 (hol!`_0 * n = _0 /\ m * _0 = _0`,
  MESON_TAC [NUMERAL, MULT_CLAUSES]))

hol_thm (NUM_MUL_RULE.pth_1l, NUM_MUL_RULE.pth_1r) := CONJ_PAIR (prove
 (hol!`(BIT1 _0) * n = n /\ m * (BIT1 _0) = m`,
  MESON_TAC [NUMERAL, MULT_CLAUSES]))

hol_thm (NUM_MUL_RULE.pth_evenl, NUM_MUL_RULE.pth_evenr) := CONJ_PAIR (prove
 (hol!`(m * n = p <=> (BIT0 m) * n = BIT0 p) /\
   (m * n = p <=> m * BIT0 n = BIT0 p)`,
  REWRITE_TAC [BIT0] THEN REWRITE_TAC [GSYM MULT_2] THEN
  REWRITE_TAC [apply_conv (AC MULT_AC) hol!`m * 2 * n = 2 * m * n`] THEN
  REWRITE_TAC [GSYM MULT_ASSOC, EQ_MULT_LCANCEL, ARITH_EQ]))

hol_thm (NUM_MUL_RULE.pth_oddl, NUM_MUL_RULE.pth_oddr) := CONJ_PAIR (prove
 (hol!`(m * n = p <=> BIT1 m * n = BIT0 p + n) /\
   (m * n = p <=> m * BIT1 n = BIT0 p + m)`,
  REWRITE_TAC [BIT0, BIT1] THEN REWRITE_TAC [GSYM MULT_2] THEN
  REWRITE_TAC [MULT_CLAUSES] THEN
  REWRITE_TAC [MESON [MULT_AC, ADD_SYM] hol!`m + m * 2 * n = 2 * m * n + m`] THEN
  REWRITE_TAC [GSYM MULT_ASSOC, EQ_MULT_LCANCEL, EQ_ADD_RCANCEL] THEN
  REWRITE_TAC [ARITH_EQ]))

hol_thm NUM_MUL_RULE.pth_oo1 := prove
 (hol!`n + p = m /\ SUC(m + n) = a /\ p EXP 2 = b /\ a EXP 2 = c /\ b + d = c
    ==> ((BIT1 m) * (BIT1 n) = d)`,
  ABBREV_TAC hol!`two = 2` THEN REWRITE_TAC [BIT1, IMP_CONJ] THEN
  FIRST_X_ASSUM (SUBST1_TAC ∘ SYM) THEN
  REWRITE_TAC [EXP_2, GSYM MULT_2] THEN
  REPLICATE_TAC 4 (DISCH_THEN (SUBST1_TAC ∘ SYM)) THEN
  REWRITE_TAC [ADD1, apply_conv (AC ADD_AC) hol!`((n + p) + n) + 1 = (p + (n + n)) + 1`] THEN
  REWRITE_TAC [GSYM MULT_2] THEN
  REWRITE_TAC [LEFT_ADD_DISTRIB, RIGHT_ADD_DISTRIB] THEN
  REWRITE_TAC [GSYM ADD_ASSOC, MULT_CLAUSES, EQ_ADD_LCANCEL] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC [MULT_2, LEFT_ADD_DISTRIB, RIGHT_ADD_DISTRIB] THEN
  REWRITE_TAC [MULT_AC] THEN REWRITE_TAC [ADD_AC])

hol_thm NUM_MUL_RULE.pth_recodel := prove
 (hol!`SUC(_0 + m) = p ==> (p * n = a + n <=> m * n = a)`,
  SUBST1_TAC (MESON [NUMERAL] hol!`_0 = 0`) THEN
  DISCH_THEN (SUBST1_TAC ∘ SYM) THEN
  REWRITE_TAC [ADD_CLAUSES, MULT_CLAUSES, EQ_ADD_RCANCEL])

hol_thm NUM_MUL_RULE.pth_recoder := prove
 (hol!`SUC(_0 + n) = p ==> (m * p = a + m <=> m * n = a)`,
  ONCE_REWRITE_TAC [MULT_SYM] THEN
  SUBST1_TAC (MESON [NUMERAL] hol!`_0 = 0`) THEN
  DISCH_THEN (SUBST1_TAC ∘ SYM) THEN
  REWRITE_TAC [ADD_CLAUSES, MULT_CLAUSES, EQ_ADD_RCANCEL])

hol_thm NUM_MULT_CONV'.pth_refl := MESON [EXP_2] hol!`m EXP 2 = p <=> m * m = p`

hol_thm NUM_SUC_CONV.pth := prove
 (hol!`SUC(_0 + m) = n <=> SUC(NUMERAL m) = NUMERAL n`,
  BINOP_TAC THEN MESON_TAC [NUMERAL, ADD_CLAUSES])

hol_thm NUM_ADD_CONV.topthm_add := MESON [NUMERAL] hol!`m + n = p <=> NUMERAL m + NUMERAL n = NUMERAL p`

hol_thm NUM_MULT_CONV.topthm_mul := MESON [NUMERAL] hol!`m * n = p <=> NUMERAL m * NUMERAL n = NUMERAL p`

hol_thm NUM_MULT_CONV.pth_refl := MESON [NUMERAL, EXP_2] hol!`m EXP 2 = p <=> NUMERAL m * NUMERAL m = NUMERAL p`

hol_thm NUM_EXP_CONV.pth0 := prove
 (hol!`(m EXP n = p) ==> (p * p = a) ==> (m EXP (BIT0 n) = a)`,
   REPEAT (DISCH_THEN (SUBST1_TAC ∘ SYM)) THEN
   REWRITE_TAC [BIT0, EXP_ADD])

hol_thm NUM_EXP_CONV.pth1 := prove
 (hol!`(m EXP n = p) ==> (p * p = b) ==> (m * b = a) ==> (m EXP (BIT1 n) = a)`,
  REPEAT (DISCH_THEN (SUBST1_TAC ∘ SYM)) THEN
  REWRITE_TAC [BIT1, EXP_ADD, EXP])

hol_thm NUM_EXP_CONV.pth := prove
 (hol!`m EXP _0 = BIT1 _0`,
  MP_TAC (CONJUNCT1 EXP) THEN REWRITE_TAC [NUMERAL, BIT1] THEN
  DISCH_THEN MATCH_ACCEPT_TAC)

hol_thm NUM_EXP_CONV.tth := prove
 (hol!`(NUMERAL m) EXP (NUMERAL n) = m EXP n`,
  REWRITE_TAC [NUMERAL])

hol_thm NUM_EXP_CONV.fth := prove
 (hol!`m = NUMERAL m`,
  REWRITE_TAC [NUMERAL])

hol_thm NUM_LT_CONV.pth := prove
 (hol!`SUC(m + n) = p ==> ((NUMERAL n < NUMERAL p) <=> T)`,
  REWRITE_TAC [NUMERAL, LT_EXISTS, ADD_CLAUSES] THEN
  MESON_TAC [ADD_SYM])

hol_thm NUM_LT_CONV.qth := prove
 (hol!`m + p = n ==> (NUMERAL n < NUMERAL p <=> F)`,
  DISCH_THEN (SUBST1_TAC ∘ SYM) THEN
  REWRITE_TAC [NOT_LT, NUMERAL] THEN
  MESON_TAC [LE_ADD, ADD_SYM])

hol_thm NUM_LT_CONV.rth := prove
 (hol!`NUMERAL n < NUMERAL n <=> F`,
  MESON_TAC [LT_REFL])

hol_thm NUM_LE_CONV.pth := prove
 (hol!`m + n = p ==> ((NUMERAL n <= NUMERAL p) <=> T)`,
  DISCH_THEN (SUBST1_TAC ∘ SYM) THEN
  REWRITE_TAC [NUMERAL] THEN
  MESON_TAC [LE_ADD, ADD_SYM])

hol_thm NUM_LE_CONV.qth := prove
 (hol!`SUC(m + p) = n ==> (NUMERAL n <= NUMERAL p <=> F)`,
  DISCH_THEN (SUBST1_TAC ∘ SYM) THEN
  REWRITE_TAC [NUMERAL, NOT_LE, ADD_CLAUSES, LT_EXISTS] THEN
  MESON_TAC [ADD_SYM])

hol_thm NUM_LE_CONV.rth := prove
 (hol!`NUMERAL n <= NUMERAL n <=> T`,
  REWRITE_TAC [LE_REFL])

hol_thm NUM_EQ_CONV.pth := prove
 (hol!`SUC(m + n) = p ==> ((NUMERAL n = NUMERAL p) <=> F)`,
  DISCH_THEN (SUBST1_TAC ∘ SYM) THEN
  REWRITE_TAC [NUMERAL, GSYM LE_ANTISYM, DE_MORGAN_THM] THEN
  REWRITE_TAC [NOT_LE, LT_EXISTS, ADD_CLAUSES] THEN
  MESON_TAC [ADD_SYM])

hol_thm NUM_EQ_CONV.qth := prove
 (hol!`SUC(m + p) = n ==> ((NUMERAL n = NUMERAL p) <=> F)`,
  DISCH_THEN (SUBST1_TAC ∘ SYM) THEN
  REWRITE_TAC [NUMERAL, GSYM LE_ANTISYM, DE_MORGAN_THM] THEN
  REWRITE_TAC [NOT_LE, LT_EXISTS, ADD_CLAUSES] THEN
  MESON_TAC [ADD_SYM])

hol_thm NUM_EQ_CONV.rth := prove
 (hol!`(NUMERAL n = NUMERAL n) <=> T`,
  REWRITE_TAC [])
/-! ### The table of lemmas. -/

namespace NUM

/-- The type `:num` -/
def num : Ty := .app "num" []

/-- Names of the single lemmas in the table "NUM". -/
inductive Pth where
  | bit0 | bit1 | zero | add | mul | suc
  | shift_0 | shift_z | shift_1 | shift_base | shift_triv
  | unshift_triv | unshift_base | unshift_0 | unshift_1 | unshift_z
  | square_0 | square_1 | square_even | square_odd | square_qstep | square_rec | square_toom3
  | square_even3
  | mul_0l | mul_0r | mul_1l | mul_1r | mul_evenl | mul_evenr | mul_oddl | mul_oddr
  | mul_oo1 | mul_oo2 | mul_recodel | mul_recoder
  | mult'_refl | suc_pth | topthm_add | topthm_mul | mult_refl
  | exp_0 | exp_1 | exp_pth | exp_tth | exp_fth
  | lt_pth | lt_qth | lt_rth | le_pth | le_qth | le_rth | eq_pth | eq_qth | eq_rth
  deriving Repr

/-- These lemmas in the order of the names, with the remaining preparation. -/
def pths : List (Pth × HolM Thm) :=
  let UNDISCH_ALL := fun th => HOL.UNDISCH_ALL th
  let var (s : String) : HolM Term := return .var s num
  let oo1 := UNDISCH_ALL NUM_MUL_RULE.pth_oo1
  [(.bit0, REFL hol!`BIT0`), (.bit1, REFL hol!`BIT1`), (.zero, REFL hol!`_0`),
   (.add, REFL hol!`(+)`), (.mul, REFL hol!`(*)`), (.suc, REFL hol!`SUC`),
   (.shift_0, NUM_SHIFT_CONV.pth_0), (.shift_z, NUM_SHIFT_CONV.pth_z),
   (.shift_1, NUM_SHIFT_CONV.pth_1), (.shift_base, NUM_SHIFT_CONV.pth_base),
   (.shift_triv, NUM_SHIFT_CONV.pth_triv),
   (.unshift_triv, NUM_UNSHIFT_CONV.pth_triv), (.unshift_base, NUM_UNSHIFT_CONV.pth_base),
   (.unshift_0, NUM_UNSHIFT_CONV.pth_0), (.unshift_1, NUM_UNSHIFT_CONV.pth_1),
   (.unshift_z, NUM_UNSHIFT_CONV.pth_z),
   (.square_0, NUM_SQUARE_RULE.pth_0), (.square_1, NUM_SQUARE_RULE.pth_1),
   (.square_even, NUM_SQUARE_RULE.pth_even), (.square_odd, NUM_SQUARE_RULE.pth_odd),
   (.square_qstep, UNDISCH NUM_SQUARE_RULE.pth_qstep),
   (.square_rec, UNDISCH NUM_SQUARE_RULE.pth_rec),
   (.square_toom3, NUM_SQUARE_RULE.pth_toom3), (.square_even3, NUM_SQUARE_RULE.pth_even3),
   (.mul_0l, NUM_MUL_RULE.pth_0l), (.mul_0r, NUM_MUL_RULE.pth_0r),
   (.mul_1l, NUM_MUL_RULE.pth_1l), (.mul_1r, NUM_MUL_RULE.pth_1r),
   (.mul_evenl, NUM_MUL_RULE.pth_evenl), (.mul_evenr, NUM_MUL_RULE.pth_evenr),
   (.mul_oddl, NUM_MUL_RULE.pth_oddl), (.mul_oddr, NUM_MUL_RULE.pth_oddr),
   (.mul_oo1, oo1),
   (.mul_oo2, PURE_ONCE_REWRITE_RULE [MULT_SYM]
     (INST [(var "n", var "m"), (var "m", var "n")] oo1)),
   (.mul_recodel, UNDISCH_ALL NUM_MUL_RULE.pth_recodel),
   (.mul_recoder, UNDISCH_ALL NUM_MUL_RULE.pth_recoder),
   (.mult'_refl, NUM_MULT_CONV'.pth_refl), (.suc_pth, NUM_SUC_CONV.pth),
   (.topthm_add, NUM_ADD_CONV.topthm_add), (.topthm_mul, NUM_MULT_CONV.topthm_mul),
   (.mult_refl, NUM_MULT_CONV.pth_refl),
   (.exp_0, NUM_EXP_CONV.pth0), (.exp_1, NUM_EXP_CONV.pth1), (.exp_pth, NUM_EXP_CONV.pth),
   (.exp_tth, NUM_EXP_CONV.tth), (.exp_fth, NUM_EXP_CONV.fth),
   (.lt_pth, UNDISCH NUM_LT_CONV.pth), (.lt_qth, UNDISCH NUM_LT_CONV.qth),
   (.lt_rth, NUM_LT_CONV.rth),
   (.le_pth, UNDISCH NUM_LE_CONV.pth), (.le_qth, UNDISCH NUM_LE_CONV.qth),
   (.le_rth, NUM_LE_CONV.rth),
   (.eq_pth, UNDISCH NUM_EQ_CONV.pth), (.eq_qth, UNDISCH NUM_EQ_CONV.qth),
   (.eq_rth, NUM_EQ_CONV.rth)]

/-- `STANDARDIZE`: the theorem with the given constants and variables, which are pointers to
the same objects for all lemmas. -/
def STANDARDIZE (ilist : List Term) (th : HolM Thm) : HolM Thm := do
  let th ← th
  let rec replace (tm : Term) : HolM Term :=
    match tm with
    | .comb s t => return .comb (← replace s) (← replace t)
    | .abs .. => failwith "replace"
    | _ => return (ilist.find? (· == tm)).getD tm
  EQ_MP (REFL (replace (concl th))) th

/-- `k`, written in binary, before the bits `base` -/
def mk_compnumeral (bit0 bit1 : Term) (k : Nat) (base : Term) : Term :=
  if h : k = 0 then base else
  .comb (if k % 2 = 1 then bit1 else bit0) (mk_compnumeral bit0 bit1 (k / 2) base)
termination_by k
decreasing_by omega

/-- The clauses `add_clauses` and `adc_clauses` for the sum of two numerals, 1024 each. For the
summands there are 32 cases: the numbers from 0 to 15, and `16 * m + k` for `k < 16`. -/
def add_clauses : HolM (List Thm × List Thm) := do
  let bit0 ← hol!`BIT0`
  let bit1 ← hol!`BIT1`
  let zero_tm ← hol!`_0`
  let add_tm ← hol!`(+)`
  let suc_tm ← hol!`SUC`
  let m_tm : Term := .var "m" num
  let n_tm : Term := .var "n" num
  let p_tm : Term := .var "p" num
  let bases (v : Term) : HolM (List Term) := do
    let part2 := (List.range 8).map fun k => mk_compnumeral bit0 bit1 (k + 8) v
    let part1 ← part2.mapM (subst [(.comb bit0 v, .comb bit1 v)])
    let part0 := (List.range 16).map fun k => mk_compnumeral bit0 bit1 k zero_tm
    return part0 ++ part1 ++ part2
  let ms ← bases m_tm
  let ns ← bases n_tm
  let starts := ms.flatMap fun mtm => ns.map fun ntm => Term.comb (.comb add_tm mtm) ntm
  let BITS_INJ ← prove (hol!`(BIT0 m = BIT0 n <=> m = n) /\
       (BIT1 m = BIT1 n <=> m = n)`,
      REWRITE_TAC [BIT0, BIT1] THEN
      REWRITE_TAC [GSYM MULT_2] THEN
      REWRITE_TAC [SUC_INJ, EQ_MULT_LCANCEL, ARITH_EQ])
  let ARITH_0 ← MESON [NUMERAL, ADD_CLAUSES] hol!`m + _0 = m /\ _0 + n = n`
  let patadj := subst [(← hol!`SUC(m + _0)`, ← hol!`SUC m`), (← hol!`SUC(_0 + n)`, ← hol!`SUC n`)]
  let conv1 ← PURE_REWRITE_CONV [ARITH_ADD, ARITH_SUC, ARITH_0]
  let conv2 ← REWRITE_CONV [ARITH_ADD, ARITH_SUC, ARITH_0, BITS_INJ]
  let mkclauses (sucflag : Bool) (t : Term) : HolM Thm := do
    let tm := if sucflag then .comb suc_tm t else t
    let th1 ← conv1 tm
    let tm1 ← patadj (← rand (concl th1))
    if !free_in add_tm tm1 then return th1 else
    let ptm ← funpowM 4 rand tm1
    let tmc ← mk_eq (← mk_eq (ptm, p_tm), ← mk_eq (tm, ← subst [(p_tm, ptm)] tm1))
    EQT_ELIM (conv2 tmc)
  return (← starts.mapM (mkclauses false), ← starts.mapM (mkclauses true))

/-! Positions in the table. -/

def adc_pos : Nat := 1024
def puths_2_pos : Nat := 2048
def pths_1_pos : Nat := 2304
def pths_0_pos : Nat := 2320
def puths_1_pos : Nat := 2336
def pth_pos : Nat := 2352

def mk_table : HolM Unit := do
  let ilist ← runAll ([hol!`BIT0`, hol!`BIT1`, hol!`_0`, hol!`SUC`, hol!`(+)`, hol!`(*)`,
    hol!`(EXP)`, hol!`(=):num->num->bool`, hol!`NUMERAL`] ++
    ["a", "b", "c", "d", "e", "h", "l", "m", "n", "p"].map fun s => pure (.var s num))
  let (add, adc) ← add_clauses
  let pths_1 ← CONJUNCTS NUM_SHIFT_CONV.pths_1
  let pths_0 ← CONJUNCTS NUM_SHIFT_CONV.pths_0
  let puths_1 ← CONJUNCTS NUM_UNSHIFT_CONV.puths_1
  let puths_2 ← (List.range 256).mapM fun i => do
    let th1 ← el (i % 16) puths_1
    let th2 ← el (i / 16) puths_1
    GEN_REWRITE_RULE RAND_CONV [th1] th2
  unless (pths.map (·.1.ctorIdx)) == List.range pths.length do failwith "NUM.pths"
  let ths := add ++ adc ++ puths_2 ++ pths_1 ++ pths_0 ++ puths_1 ++ (← runAll (pths.map (·.2)))
  save_table "NUM" (← ths.mapM fun th => STANDARDIZE ilist th).toArray

end NUM

hol_step NUM.mk_table

/-! ### The rules for numerals without NUMERAL. -/

namespace NUM

/-- The table and the constants, for a calculation in the theory `T`. -/
structure Env (T : Theory) where
  tab : Array Thm
  bit0 : WTerm T
  bit1 : WTerm T
  zero : WTerm T
  add : WTerm T
  mul : WTerm T

def withEnv {α : Type} (k : {T : Theory} → Env T → HolM α) : HolM α := do
  let T := (← get).theory
  let tab ← thm_table "NUM"
  let const (p : Pth) : HolM (WTerm T) := do (← WTerm.concl T tab[pth_pos + p.ctorIdx]!).rand
  k { tab, bit0 := ← const .bit0, bit1 := ← const .bit1, zero := ← const .zero
      add := ← const .add, mul := ← const .mul }

section Rules
variable {T : Theory} (N : Env T)

@[inline] def Env.pth (p : Pth) : Thm := N.tab[pth_pos + p.ctorIdx]!

/-! Variables of the lemmas -/
def a_tm := ("a", num)
def b_tm := ("b", num)
def c_tm := ("c", num)
def d_tm := ("d", num)
def e_tm := ("e", num)
def h_tm := ("h", num)
def l_tm := ("l", num)
def m_tm := ("m", num)
def n_tm := ("n", num)
def p_tm := ("p", num)

/-- `rand (concl th)` -/
@[inline] def randc (th : Thm) : HolM (WTerm T) :=
  match th.thy.isSuffix T, th.concl, th.concl_wt.1 with
  | isTrue h, .comb _ r, w => pure ⟨r, (w.mono h).of_comb.2.1⟩
  | _, _, _ => failwith "rand: Not a combination"

def isZero : WTerm T → Bool
  | ⟨.const "_0" _, _⟩ => true
  | _ => false

def AP_BIT0 (th : Thm) : HolM Thm := N.bit0.AP_TERM th
def AP_BIT1 (th : Thm) : HolM Thm := N.bit1.AP_TERM th
def QUICK_PROVE_HYP (ath bth : Thm) : HolM Thm := EQ_MP (DEDUCT_ANTISYM_RULE ath bth) ath

/-- `BINOP op s t` -/
def binop (op s t : WTerm T) : HolM (WTerm T) := do (← op.comb s).comb t

def malformed {α : Type} : HolM α := failwith "malformed numeral"

def dest_raw_numeral (tm : Term) : HolM Nat :=
  let rec go (tm : Term) (k n : Nat) : HolM Nat :=
    match tm with
    | .comb (.const "BIT1" _) t => go t (k + 1) (n + 1 <<< k)
    | .comb (.const "BIT0" _) t => go t (k + 1) n
    | .const "_0" _ => return n
    | _ => malformed
  go tm 0 0

/-- The numeral for a number, without NUMERAL -/
partial def raw_numeral (n : Nat) : HolM (WTerm T) := do
  if n = 0 then return N.zero else
  let t ← raw_numeral (n / 2)
  (if n % 2 = 1 then N.bit1 else N.bit0).comb t

/-- The numbers of ones and zeros -/
def bitcounts (tm : Term) : HolM (Nat × Nat) :=
  let rec bctr (w z : Nat) : Term → HolM (Nat × Nat)
    | .const "_0" _ => return (w, z)
    | .comb (.const "BIT0" _) t => bctr w (z + 1) t
    | .comb (.const "BIT1" _) t => bctr (w + 1) z t
    | _ => malformed
  bctr 0 0 tm

def wellformed : Term → Bool
  | .const "_0" _ => true
  | .comb (.const "BIT0" _) t | .comb (.const "BIT1" _) t => wellformed t
  | _ => false

/-- Compare two numerals, from the lowest bit on; the last different bit decides. -/
def orderrelation (mtm ntm : Term) : HolM Ordering := go .eq mtm ntm
where
  go (r : Ordering) (mtm ntm : Term) : HolM Ordering :=
    match mtm, ntm with
    | .const "_0" _, .const "_0" _ => return r
    | .const "_0" _, _ => if wellformed ntm then return .lt else failwith "orderrelation"
    | _, .const "_0" _ => if wellformed mtm then return .gt else failwith "orderrelation"
    | .comb (.const "BIT0" _) mt, .comb (.const "BIT0" _) nt
    | .comb (.const "BIT1" _) mt, .comb (.const "BIT1" _) nt => go r mt nt
    | .comb (.const "BIT0" _) mt, .comb (.const "BIT1" _) nt => go .lt mt nt
    | .comb (.const "BIT1" _) mt, .comb (.const "BIT0" _) nt => go .gt mt nt
    | _, _ => failwith "orderrelation"

def doublebn (tm : WTerm T) : HolM (WTerm T) := if isZero tm then return tm else N.bit0.comb tm

/-- The difference of two numerals, and with `c` the difference less one -/
partial def subbn (c : Bool) (mtm ntm : WTerm T) : HolM (WTerm T) := do
  let fail {α : Type} : HolM α := failwith "malformed numeral or wrong relation"
  let bit (t : WTerm T) : HolM (Bool × WTerm T) :=
    match t with
    | ⟨.comb (.const "BIT0" _) u, h⟩ => return (false, ⟨u, h.of_comb.2.1⟩)
    | ⟨.comb (.const "BIT1" _) u, h⟩ => return (true, ⟨u, h.of_comb.2.1⟩)
    | _ => fail
  if isZero ntm then
    if !c then return mtm else
    let (m, mt) ← bit mtm
    if m then doublebn N mt else N.bit1.comb (← subbn true mt ntm)
  else
    let (m, mt) ← bit mtm
    let (n, nt) ← bit ntm
    -- subtract `n` and the carry from the lowest bit
    let k := n.toNat + c.toNat
    let r ← subbn (m.toNat < k) mt nt
    if (m.toNat + k) % 2 = 0 then doublebn N r else N.bit1.comb r

/-- The number formed by the lowest four bits, and the rest of the numeral.  Numerals below 8
are not divided. -/
def topsplit (tm : WTerm T) : HolM (Nat × WTerm T) :=
  match tm with
  | ⟨.const "_0" _, _⟩ => return (0, N.zero)
  | ⟨.comb b0 t1, h0⟩ => do
    let b0 ← bit b0
    match t1, h0.of_comb.2.1 with
    | .const "_0" _, _ => if b0 = 1 then return (1, N.zero) else malformed
    | .comb b1 t2, h1 => do
      let b1 ← bit b1
      match t2, h1.of_comb.2.1 with
      | .const "_0" _, _ => if b1 = 1 then return (b0 + 2, N.zero) else malformed
      | .comb b2 t3, h2 => do
        let b2 ← bit b2
        match t3, h2.of_comb.2.1 with
        | .const "_0" _, _ => if b2 = 1 then return (b0 + 2 * b1 + 4, N.zero) else malformed
        | .comb b3 t4, h3 => do
          let b3 ← bit b3
          return (b0 + 2 * b1 + 4 * b2 + 8 * b3, ⟨t4, h3.of_comb.2.1⟩)
        | _, _ => malformed
      | _, _ => malformed
    | _, _ => malformed
  | _ => malformed
where
  bit : Term → HolM Nat
    | .const "BIT0" _ => return 0
    | .const "BIT1" _ => return 1
    | _ => malformed

/-- `NUM_ADD_RULE m n` proves `|- m + n = p`, and `NUM_ADC_RULE`, with a carry `c`,
`|- SUC(m + n) = p`. -/
partial def ADD_RULE (c : Bool) (mtm ntm : WTerm T) : HolM Thm := do
  let (m_lo, m_hi) ← topsplit N mtm
  let (n_lo, n_hi) ← topsplit N ntm
  let m_ind := if isZero m_hi then m_lo else m_lo + 16
  let n_ind := if isZero n_hi then n_lo else n_lo + 16
  let th1 := N.tab[(if c then adc_pos else 0) + 32 * m_ind + n_ind]!
  let next (c : Bool) : HolM Thm := do
    let th2 ← ADD_RULE c m_hi n_hi
    let ptm ← randc (T := T) th2
    EQ_MP (WTerm.INST [(m_hi, m_tm), (n_hi, n_tm), (ptm, p_tm)] th1) th2
  -- The clause is `sum = p <=> ...`, for the sum of the other bits with or without a carry,
  -- or an equation in one variable at most.
  match th1.concl with
  | .comb (.comb (.const _ (.fn .bool _)) (.comb (.comb _ (.comb (.const "SUC" _) _)) _)) _ => next true
  | .comb (.comb (.const _ (.fn .bool _)) _) _ => next false
  | _ => WTerm.INST [(m_hi, m_tm), (n_hi, n_tm)] th1

def NUM_ADD_RULE (mtm ntm : WTerm T) : HolM Thm := ADD_RULE N false mtm ntm
def NUM_ADC_RULE (mtm ntm : WTerm T) : HolM Thm := ADD_RULE N true mtm ntm

/-- From `|- l = a + p * b` the terms `a`, `p` and `b` -/
def destShift (th : Thm) : HolM (WTerm T × WTerm T × WTerm T) := do
  let (a, pb) ← (← randc (T := T) th).args2
  let (p, b) ← pb.args2
  return (a, p, b)

/-- Four bits less, if there are so many -/
def drop4 : WTerm T → Option (WTerm T)
  | ⟨.comb _ (.comb _ (.comb _ (.comb _ t))), h⟩ =>
    some ⟨t, h.of_comb.2.1.of_comb.2.1.of_comb.2.1.of_comb.2.1⟩
  | _ => none

/-- `|- tm = a + p * b`, where `p` is the `k`-th power of two and `a < p` -/
partial def NUM_SHIFT_CONV (k : Nat) (tm : WTerm T) : HolM Thm := do
  if k = 0 then WTerm.INST [(tm, n_tm)] (N.pth .shift_base) else
  if k ≥ 4 && (drop4 tm).isSome then
    let (i, ntm) ← topsplit N tm
    let th1 ← NUM_SHIFT_CONV (k - 4) ntm
    let (atm, ptm, btm) ← destShift (T := T) th1
    let th3 : Thm ← if isZero atm then
        WTerm.INST [(ntm, n_tm), (btm, b_tm), (ptm, p_tm)] N.tab[pths_0_pos + i]!
      else WTerm.INST [(ntm, n_tm), (atm, a_tm), (btm, b_tm), (ptm, p_tm)] N.tab[pths_1_pos + i]!
    EQ_MP th3 th1
  else
    match tm with
    | ⟨.comb (.const "BIT0" _) ntm, h⟩ =>
      let ntm : WTerm T := ⟨ntm, h.of_comb.2.1⟩
      let th1 ← NUM_SHIFT_CONV (k - 1) ntm
      let (atm, ptm, btm) ← destShift (T := T) th1
      if isZero atm then
        EQ_MP (WTerm.INST [(ntm, n_tm), (btm, b_tm), (ptm, p_tm)] (N.pth .shift_z)) th1
      else EQ_MP (WTerm.INST [(ntm, n_tm), (atm, a_tm), (btm, b_tm), (ptm, p_tm)] (N.pth .shift_0)) th1
    | ⟨.comb (.const "BIT1" _) ntm, h⟩ =>
      let ntm : WTerm T := ⟨ntm, h.of_comb.2.1⟩
      let th1 ← NUM_SHIFT_CONV (k - 1) ntm
      let (atm, ptm, btm) ← destShift (T := T) th1
      EQ_MP (WTerm.INST [(ntm, n_tm), (atm, a_tm), (btm, b_tm), (ptm, p_tm)] (N.pth .shift_1)) th1
    | ⟨.const "_0" _, _⟩ =>
      let th1 ← NUM_SHIFT_CONV (k - 1) tm
      let (atm, ptm, btm) ← destShift (T := T) th1
      EQ_MP (WTerm.INST [(atm, a_tm), (btm, b_tm), (ptm, p_tm)] (N.pth .shift_triv)) th1
    | _ => malformed

/-- The reverse of `NUM_SHIFT_CONV`; the sum `a + p * b` need not be without carry if `p` is 1. -/
partial def NUM_UNSHIFT_CONV (tm : WTerm T) : HolM Thm := do
  let .comb (.comb (.const "+" _) _) (.comb (.comb (.const "*" _) _) _) := tm.tm | malformed
  let (atm, pb) ← tm.args2
  let (ptm, btm) ← pb.args2
  if isZero btm then WTerm.INST [(atm, a_tm), (ptm, p_tm)] (N.pth .unshift_triv) else
  if let .comb (.const "BIT1" _) (.const "_0" _) := ptm.tm then
    let th1 ← WTerm.INST [(atm, a_tm), (btm, b_tm)] (N.pth .unshift_base)
    TRANS th1 (NUM_ADD_RULE N atm btm)
  else
  let sum (a p : WTerm T) : HolM (WTerm T) := do binop N.add a (← binop N.mul p btm)
  -- four bits at a time, as long as something of `p` remains
  if let (some atm', some ptm') := (drop4 atm, drop4 ptm) then
    if ptm'.tm matches .comb .. then
      let (i, _) ← topsplit N atm
      if let (some atm'', some ptm'') := (drop4 atm', drop4 ptm') then
        if ptm''.tm matches .comb .. then
          let (j, _) ← topsplit N atm'
          let th1 ← NUM_UNSHIFT_CONV (← sum atm'' ptm'')
          return ← EQ_MP (WTerm.INST [(atm'', a_tm), (ptm'', p_tm), (btm, b_tm), (← randc th1, n_tm)]
            N.tab[puths_2_pos + 16 * j + i]!) th1
      let th1 ← NUM_UNSHIFT_CONV (← sum atm' ptm')
      return ← EQ_MP (WTerm.INST [(atm', a_tm), (ptm', p_tm), (btm, b_tm), (← randc th1, n_tm)]
        N.tab[puths_1_pos + i]!) th1
  let .comb (.const "BIT0" _) _ := ptm.tm | malformed
  let qtm ← ptm.rand
  let step (pth : Pth) (θ : List (WTerm T × (String × Ty))) (b : WTerm T) : HolM Thm := do
    let th1 ← WTerm.INST θ (N.pth pth)
    let tm1 ← (← randc (T := T) th1).rand
    TRANS th1 (← b.AP_TERM (← NUM_UNSHIFT_CONV tm1))
  match atm with
  | ⟨.const "_0" _, _⟩ => step .unshift_z [(btm, b_tm), (qtm, p_tm)] N.bit0
  | ⟨.comb (.const "BIT0" _) ctm, h⟩ =>
    step .unshift_0 [(⟨ctm, h.of_comb.2.1⟩, a_tm), (btm, b_tm), (qtm, p_tm)] N.bit0
  | ⟨.comb (.const "BIT1" _) ctm, h⟩ =>
    step .unshift_1 [(⟨ctm, h.of_comb.2.1⟩, a_tm), (btm, b_tm), (qtm, p_tm)] N.bit1
  | _ => malformed

/-! Conversions for certified terms -/

/-- Conversions for terms of the theory `T` -/
abbrev WConv (T : Theory) := WTerm T → HolM Thm

def wthen (c1 c2 : WConv T) : WConv T := fun tm => do
  let th1 ← c1 tm
  TRANS th1 (c2 (← randc th1))
def wrand (c : WConv T) : WConv T := fun tm => do
  let (s, t) ← tm.destComb
  s.AP_TERM (← c t)
def wland (c : WConv T) : WConv T := fun tm => do
  let (s, t) ← tm.destComb
  WTerm.AP_THM (← wrand c s) t
/-- `COMB2_CONV (RAND_CONV c1) c2` -/
def wbinop2 (c1 c2 : WConv T) : WConv T := fun tm => do
  let (s, t) ← tm.destComb
  MK_COMB (wrand c1 s, c2 t)

def NUM_UNSHIFT2_CONV : WConv T := wthen (wrand (wrand (NUM_UNSHIFT_CONV N))) (NUM_UNSHIFT_CONV N)
def NUM_UNSHIFT3_CONV : WConv T := wthen (wrand (wrand (NUM_UNSHIFT2_CONV N))) (NUM_UNSHIFT_CONV N)
def NUM_UNSHIFT4_CONV : WConv T := wthen (wrand (wrand (NUM_UNSHIFT3_CONV N))) (NUM_UNSHIFT_CONV N)
def TOOM3_CONV : WConv T := wbinop2 (wland (NUM_UNSHIFT2_CONV N)) (NUM_UNSHIFT4_CONV N)

def conjs (ths : List Thm) : HolM Thm := end_itlistM (fun a b => CONJ a b) ths

mutual
/-- `GEN_NUM_SQUARE_RULE w z tm` proves `|- tm EXP 2 = n`, for a numeral with `w` ones and
`z` zeros. -/
partial def GEN_NUM_SQUARE_RULE (w z : Int) (tm : WTerm T) : HolM Thm := do
  match tm with
  | ⟨.const "_0" _, _⟩ => return N.pth .square_0
  | ⟨.comb (.const "BIT0" _) mtm, h⟩ =>
    let mtm : WTerm T := ⟨mtm, h.of_comb.2.1⟩
    match mtm with
    | ⟨.comb (.const "BIT0" _) (.comb (.const "BIT0" _) ptm), h⟩ =>
      let ptm : WTerm T := ⟨ptm, h.of_comb.2.1.of_comb.2.1⟩
      let th1 ← GEN_NUM_SQUARE_RULE w (z - 3) ptm
      EQ_MP (WTerm.INST [(ptm, m_tm), (← randc th1, n_tm)] (N.pth .square_even3)) th1
    | _ =>
      let th1 ← GEN_NUM_SQUARE_RULE w (z - 1) mtm
      EQ_MP (WTerm.INST [(mtm, m_tm), (← randc th1, n_tm)] (N.pth .square_even)) th1
  | ⟨.comb (.const "BIT1" _) mtm, h⟩ =>
    let mtm : WTerm T := ⟨mtm, h.of_comb.2.1⟩
    if isZero mtm then return N.pth .square_1 else
    if (w < 100 || z < 20) && w + z < 150 then
      match mtm with
      | ⟨.comb (.const "BIT1" _) (.comb (.const "BIT1" _) ntm), h⟩ =>
        let ntm : WTerm T := ⟨ntm, h.of_comb.2.1.of_comb.2.1⟩
        let th1 ← NUM_ADD_RULE N ntm (← N.bit1.comb N.zero)
        let mtm ← randc th1
        let th2 ← NUM_SQUARE_RULE mtm
        let ptm ← randc th2
        let atm ← subbn N false (← N.bit0.comb (← N.bit0.comb ptm)) mtm
        let th3 ← NUM_ADD_RULE N mtm atm
        let th4 ← WTerm.INST [(atm, a_tm), (mtm, m_tm), (ntm, n_tm), (ptm, p_tm)] (N.pth .square_qstep)
        QUICK_PROVE_HYP (← conjs [th1, th2, th3]) th4
      | _ =>
        let th1 ← GEN_NUM_SQUARE_RULE (w - 1) z mtm
        let th2 ← EQ_MP (WTerm.INST [(mtm, m_tm), (← randc th1, n_tm)] (N.pth .square_odd)) th1
        let (ptm, qtm) ← (← (← (← randc (T := T) th2).rand).rand).args2
        let th3 ← NUM_ADD_RULE N ptm qtm
        TRANS th2 (AP_BIT1 N (← AP_BIT0 N th3))
    else if w + z < 800 then
      let k2 := ((w + z) / 2).toNat
      let th1 ← NUM_SHIFT_CONV N k2 tm
      let (ltm, ptm, htm) ← destShift th1
      let th2 ← NUM_ADD_RULE N htm ltm
      let mtm ← randc th2
      let th3 ← NUM_SQUARE_RULE htm
      let th4 ← NUM_SQUARE_RULE ltm
      let th5 ← NUM_SQUARE_RULE mtm
      let atm ← randc th3
      let ctm ← randc th4
      let dtm ← randc th5
      let th6 ← NUM_ADD_RULE N atm ctm
      let etm ← randc th6
      let btm ← subbn N false dtm etm
      let th7 ← NUM_ADD_RULE N etm btm
      let dtm ← randc th7
      let th8 ← WTerm.INST [(atm, a_tm), (btm, b_tm), (ctm, c_tm), (dtm, d_tm), (etm, e_tm),
        (htm, h_tm), (ltm, l_tm), (mtm, m_tm), (tm, n_tm), (ptm, p_tm)] (N.pth .square_rec)
      let th9 ← QUICK_PROVE_HYP (← conjs [th1, th2, th3, th4, th5, th6, th7]) th8
      TRANS th9 (NUM_UNSHIFT2_CONV N (← randc th9))
    else
      let k3 := ((w + z) / 3).toNat
      let th0 ← wthen (NUM_SHIFT_CONV N k3) (wrand (wrand (NUM_SHIFT_CONV N k3))) tm
      let (ltm, ptm, r) ← destShift th0
      let (mtm, r) ← r.args2
      let htm ← r.rand
      let th1 ← NUM_SQUARE_RULE htm
      let th2 ← NUM_SQUARE_RULE ltm
      let atm ← randc th2
      let etm ← randc th1
      let lnum ← dest_raw_numeral ltm.tm
      let mnum ← dest_raw_numeral mtm.tm
      let hnum ← dest_raw_numeral htm.tm
      let btm ← raw_numeral N (2 * lnum * mnum)
      let ctm ← raw_numeral N (mnum * mnum + 2 * lnum * hnum)
      let dtm ← raw_numeral N (2 * hnum * mnum)
      let th ← WTerm.INST [(atm, a_tm), (btm, b_tm), (ctm, c_tm), (dtm, d_tm), (etm, e_tm),
        (htm, h_tm), (mtm, m_tm), (ltm, l_tm), (ptm, p_tm)] (N.pth .square_toom3)
      let T3 := TOOM3_CONV N
      let conv := wbinop2 (wrand (wrand (wbinop2 T3 (wbinop2 T3 T3)))) T3
      let th' ← EQ_MP (conv (← WTerm.concl T th)) th
      let [_, _, tm3, tm4, tm5] := conjuncts (← lhand (concl th')) | failwith "NUM_SQUARE_RULE"
      let square (t : Term) : HolM Thm := do
        NUM_SQUARE_RULE (← WTerm.check T (← lhand (← lhand t)))
      let th3 ← square tm3
      let th4 ← square tm4
      let th5 ← square tm5
      MP th' (conjs [th1, th2, th3, th4, th5])
  | _ => malformed

partial def NUM_SQUARE_RULE (tm : WTerm T) : HolM Thm := do
  let (w, z) ← bitcounts tm.tm
  GEN_NUM_SQUARE_RULE w z tm
end

/-- `NUM_MUL_RULE k l m n` proves `|- m * n = p`, for numerals with `k` and `l` bits. -/
partial def NUM_MUL_RULE (k l : Int) (tm tm' : WTerm T) : HolM Thm := do
  match tm, tm' with
  | ⟨.const "_0" _, _⟩, _ => WTerm.INST [(tm', n_tm)] (N.pth .mul_0l)
  | _, ⟨.const "_0" _, _⟩ => WTerm.INST [(tm, m_tm)] (N.pth .mul_0r)
  | ⟨.comb (.const "BIT1" _) (.const "_0" _), _⟩, _ => WTerm.INST [(tm', n_tm)] (N.pth .mul_1l)
  | _, ⟨.comb (.const "BIT1" _) (.const "_0" _), _⟩ => WTerm.INST [(tm, m_tm)] (N.pth .mul_1r)
  | ⟨.comb (.const "BIT0" _) mtm, h⟩, _ =>
    let mtm : WTerm T := ⟨mtm, h.of_comb.2.1⟩
    let th0 ← NUM_MUL_RULE (k - 1) l mtm tm'
    EQ_MP (WTerm.INST [(mtm, m_tm), (tm', n_tm), (← randc th0, p_tm)] (N.pth .mul_evenl)) th0
  | _, ⟨.comb (.const "BIT0" _) ntm, h⟩ =>
    let ntm : WTerm T := ⟨ntm, h.of_comb.2.1⟩
    let th0 ← NUM_MUL_RULE k (l - 1) tm ntm
    EQ_MP (WTerm.INST [(tm, m_tm), (ntm, n_tm), (← randc th0, p_tm)] (N.pth .mul_evenr)) th0
  | ⟨.comb (.const "BIT1" _) mtm, h⟩, ⟨.comb (.const "BIT1" _) ntm, h'⟩ =>
    let mtm : WTerm T := ⟨mtm, h.of_comb.2.1⟩
    let ntm : WTerm T := ⟨ntm, h'.of_comb.2.1⟩
    if k ≤ 50 || l ≤ 50 || k * k ≤ l || l * l ≤ k then
      -- a factor that ends with three ones is replaced by the next number
      if let .comb (.const "BIT1" _) (.comb (.const "BIT1" _) _) := mtm.tm then
        let th1 ← NUM_ADC_RULE N N.zero tm
        let ptm ← randc th1
        let th2 ← NUM_MUL_RULE k l ptm tm'
        let atm ← subbn N false (← randc th2) tm'
        let th3 ← WTerm.INST [(tm, m_tm), (tm', n_tm), (ptm, p_tm), (atm, a_tm)] (N.pth .mul_recodel)
        EQ_MP (PROVE_HYP th1 th3) (TRANS th2 (SYM (NUM_ADD_RULE N atm tm')))
      else if let .comb (.const "BIT1" _) (.comb (.const "BIT1" _) _) := ntm.tm then
        let th1 ← NUM_ADC_RULE N N.zero tm'
        let ptm ← randc th1
        let th2 ← NUM_MUL_RULE k l tm ptm
        let atm ← subbn N false (← randc th2) tm
        let th3 ← WTerm.INST [(tm, m_tm), (tm', n_tm), (ptm, p_tm), (atm, a_tm)] (N.pth .mul_recoder)
        EQ_MP (PROVE_HYP th1 th3) (TRANS th2 (SYM (NUM_ADD_RULE N atm tm)))
      else if k ≤ l then
        let th0 ← NUM_MUL_RULE (k - 1) l mtm tm'
        let th1 ← EQ_MP (WTerm.INST [(mtm, m_tm), (tm', n_tm), (← randc th0, p_tm)] (N.pth .mul_oddl)) th0
        TRANS th1 (NUM_ADD_RULE N (← (← randc (T := T) th1).lhand) tm')
      else
        let th0 ← NUM_MUL_RULE k (l - 1) tm ntm
        let th1 ← EQ_MP (WTerm.INST [(tm, m_tm), (ntm, n_tm), (← randc th0, p_tm)] (N.pth .mul_oddr)) th0
        TRANS th1 (NUM_ADD_RULE N (← (← randc (T := T) th1).lhand) tm)
    else
      -- the difference of two squares
      let mval ← dest_raw_numeral mtm.tm
      let nval ← dest_raw_numeral ntm.tm
      let (pth, big, small) := if nval ≤ mval then (Pth.mul_oo1, mtm, ntm) else (.mul_oo2, ntm, mtm)
      let ptm ← raw_numeral N (if nval ≤ mval then mval - nval else nval - mval)
      let th2 ← NUM_ADD_RULE N small ptm
      let th3 ← NUM_ADC_RULE N big small
      let atm ← randc th3
      let th4 ← NUM_SQUARE_RULE N ptm
      let btm ← randc th4
      let th5 ← NUM_SQUARE_RULE N atm
      let ctm ← randc th5
      let dtm ← subbn N false ctm btm
      let th6 ← NUM_ADD_RULE N btm dtm
      let th1 ← WTerm.INST [(atm, a_tm), (btm, b_tm), (ctm, c_tm), (dtm, d_tm), (mtm, m_tm),
        (ntm, n_tm), (ptm, p_tm)] (N.pth pth)
      QUICK_PROVE_HYP (← conjs [th2, th3, th4, th5, th6]) th1
  | _, _ => failwith "NUM_MUL_RULE"

/-- `NUM_MULT_CONV'`: `|- m * n = p` -/
def MULT_CONV' (mtm ntm : WTerm T) : HolM Thm := do
  if mtm.tm == ntm.tm then
    let th1 ← NUM_SQUARE_RULE N mtm
    EQ_MP (WTerm.INST [(mtm, m_tm), (← randc th1, p_tm)] (N.pth .mult'_refl)) th1
  else
    let (w1, z1) ← bitcounts mtm.tm
    let (w2, z2) ← bitcounts ntm.tm
    NUM_MUL_RULE N (w1 + z1 : Nat) (w2 + z2 : Nat) mtm ntm

/-- `|- l EXP r = n` -/
partial def EXP_CONV (l r : WTerm T) : HolM Thm := do
  if isZero r then WTerm.INST [(l, m_tm)] (N.pth .exp_pth) else
  let (b, r') ← r.destComb
  let th1 ← EXP_CONV l r'
  let tm1 ← randc th1
  let th2 ← MULT_CONV' N tm1 tm1
  let tm2 ← randc th2
  if b.tm == N.bit0.tm then
    MP (MP (WTerm.INST [(l, m_tm), (r', n_tm), (tm1, p_tm), (tm2, a_tm)] (N.pth .exp_0)) th1) th2
  else
    let th3 ← MULT_CONV' N l tm2
    let tm3 ← randc th3
    MP (MP (MP (WTerm.INST [(l, m_tm), (r', n_tm), (tm1, p_tm), (tm2, b_tm), (tm3, a_tm)]
      (N.pth .exp_1)) th1) th2) th3

/-- `|- m R n <=> b` for a relation `R`, from lemmas for the cases that `m` is less than,
equal to and greater than `n`; the flags say whether the lemma is about `SUC (d + m)` or
`d + m` for the difference `d`. -/
def REL_CONV (lt eq gt : Pth) (clt cgt : Bool) (mtm ntm : Term) : HolM Thm := do
  let rel ← orderrelation mtm ntm
  let mtm ← WTerm.check T mtm
  let ntm ← WTerm.check T ntm
  let step (c : Bool) (pth : Pth) (big small : WTerm T) : HolM Thm := do
    let dtm ← subbn N c big small
    let th ← ADD_RULE N c dtm small
    QUICK_PROVE_HYP th (← WTerm.INST [(dtm, m_tm), (mtm, n_tm), (ntm, p_tm)] (N.pth pth))
  match rel with
  | .eq => WTerm.INST [(ntm, n_tm)] (N.pth eq)
  | .lt => step clt lt ntm mtm
  | .gt => step cgt gt mtm ntm

end Rules
end NUM

/-! ### The conversions. -/

section
open NUM

def NUM_SUC_CONV : TermConv := fun tm =>
  match tm with
  | .comb (.const "SUC" _) (.comb (.const "NUMERAL" _) mtm) => do
    unless wellformed mtm do failwith "NUM_SUC_CONV"
    withEnv fun {T} N => do
      let mtm ← WTerm.check T mtm
      let th1 ← NUM_ADC_RULE N N.zero mtm
      EQ_MP (WTerm.INST [(mtm, m_tm), (← randc th1, n_tm)] (N.pth .suc_pth)) th1
  | _ => failwith "NUM_SUC_CONV"

def NUM_ADD_CONV : TermConv := fun tm =>
  match tm with
  | .comb (.comb (.const "+" _) (.comb (.const "NUMERAL" _) mtm))
      (.comb (.const "NUMERAL" _) ntm) => do
    unless wellformed mtm && wellformed ntm do failwith "NUM_ADD_CONV"
    withEnv fun {T} N => do
      let mtm ← WTerm.check T mtm
      let ntm ← WTerm.check T ntm
      let th1 ← NUM_ADD_RULE N mtm ntm
      EQ_MP (WTerm.INST [(mtm, m_tm), (ntm, n_tm), (← randc th1, p_tm)] (N.pth .topthm_add)) th1
  | _ => failwith "NUM_ADD_CONV"

def NUM_MULT_CONV : TermConv := fun tm =>
  match tm with
  | .comb (.comb (.const "*" _) (.comb (.const "NUMERAL" _) mtm))
      (.comb (.const "NUMERAL" _) ntm) =>
    withEnv fun {T} N => do
      let mtm ← WTerm.check T mtm
      let ntm ← WTerm.check T ntm
      if mtm.tm == ntm.tm then
        let th1 ← NUM_SQUARE_RULE N mtm
        EQ_MP (WTerm.INST [(mtm, m_tm), (← randc th1, p_tm)] (N.pth .mult_refl)) th1
      else
        let (w1, z1) ← bitcounts mtm.tm
        let (w2, z2) ← bitcounts ntm.tm
        let th1 ← NUM_MUL_RULE N (w1 + z1 : Nat) (w2 + z2 : Nat) mtm ntm
        EQ_MP (WTerm.INST [(mtm, m_tm), (ntm, n_tm), (← randc th1, p_tm)] (N.pth .topthm_mul)) th1
  | _ => failwith "NUM_MULT_CONV"

def NUM_EXP_CONV : TermConv := fun tm => withFailure "NUM_EXP_CONV" do
  match tm with
  | .comb (.comb (.const "EXP" _) (.comb (.const "NUMERAL" _) l)) (.comb (.const "NUMERAL" _) r) =>
    unless wellformed l && wellformed r do fail
    withEnv fun {T} N => do
      let l ← WTerm.check T l
      let r ← WTerm.check T r
      let th ← WTerm.INST [(l, m_tm), (r, n_tm)] (N.pth .exp_tth)
      let th' ← EXP_CONV N l r
      TRANS (TRANS th th') (WTerm.INST [(← randc (T := T) th', m_tm)] (N.pth .exp_fth))
  | _ => fail

def NUM_LT_CONV : TermConv := fun tm =>
  match tm with
  | .comb (.comb (.const "<" _) (.comb (.const "NUMERAL" _) mtm))
      (.comb (.const "NUMERAL" _) ntm) =>
    withEnv fun N => REL_CONV N .lt_pth .lt_rth .lt_qth true false mtm ntm
  | _ => failwith "NUM_LT_CONV"

def NUM_LE_CONV : TermConv := fun tm =>
  match tm with
  | .comb (.comb (.const "<=" _) (.comb (.const "NUMERAL" _) mtm))
      (.comb (.const "NUMERAL" _) ntm) =>
    withEnv fun N => REL_CONV N .le_pth .le_rth .le_qth false true mtm ntm
  | _ => failwith "NUM_LE_CONV"

def NUM_EQ_CONV : TermConv := fun tm =>
  match tm with
  | .comb (.comb (.const "=" _) (.comb (.const "NUMERAL" _) mtm))
      (.comb (.const "NUMERAL" _) ntm) =>
    withEnv fun N => REL_CONV N .eq_pth .eq_rth .eq_qth true true mtm ntm
  | _ => failwith "NUM_EQ_CONV"

end

hol_step freeze_net "NUM_GT_CONV" [GT]
hol_step freeze_net "NUM_GE_CONV" [GE]

def NUM_GT_CONV : TermConv := fun tm => do
  (← FROZEN_REWRITE_CONV "NUM_GT_CONV" I THENC NUM_LT_CONV) tm

def NUM_GE_CONV : TermConv := fun tm => do
  (← FROZEN_REWRITE_CONV "NUM_GE_CONV" I THENC NUM_LE_CONV) tm

/-- The variables of the lemmas that follow -/
private def nvar (s : String) : HolM Term := return .var s NUM.num

hol_thm NUM_PRE_CONV.tth := prove
   (hol!`PRE 0 = 0`,
    REWRITE_TAC [PRE])
hol_thm NUM_PRE_CONV.pth := prove
   (hol!`(SUC m = n) ==> (PRE n = m)`,
    DISCH_THEN (SUBST1_TAC ∘ SYM) THEN REWRITE_TAC [PRE])

def NUM_PRE_CONV : TermConv := fun tm => withFailure "NUM_PRE_CONV" do
  match tm with
  | .comb (.const "PRE" _) r =>
    let x ← dest_numeral r
    if x = 0 then NUM_PRE_CONV.tth else
    let tm' ← mk_numeral (x - 1)
    let th1 ← NUM_SUC_CONV (← mk_comb (← mk_const ("SUC", []), tm'))
    MP (INST [(tm', nvar "m"), (r, nvar "n")] NUM_PRE_CONV.pth) th1
  | _ => fail

hol_thm NUM_SUB_CONV.pth0 := prove
   (hol!`p <= n ==> (p - n = 0)`,
    REWRITE_TAC [SUB_EQ_0])
hol_thm NUM_SUB_CONV.pth1 := prove
   (hol!`(m + n = p) ==> (p - n = m)`,
    DISCH_THEN (SUBST1_TAC ∘ SYM) THEN
    REWRITE_TAC [ADD_SUB])

def NUM_SUB_CONV : TermConv := fun tm => withFailure "NUM_SUB_CONV" do
  match tm with
  | .comb (.comb (.const "-" _) l) r =>
    let ln ← dest_numeral l
    let rn ← dest_numeral r
    if ln ≤ rn then
      let pth ← INST [(l, nvar "p"), (r, nvar "n")] NUM_SUB_CONV.pth0
      MP pth (EQT_ELIM (NUM_LE_CONV (← lhand (concl pth))))
    else
      let k ← mk_numeral (ln - rn)
      let pth ← INST [(k, nvar "m"), (l, nvar "p"), (r, nvar "n")] NUM_SUB_CONV.pth1
      MP pth (NUM_ADD_CONV (← lhand (← lhand (concl pth))))
  | _ => fail

hol_thm NUM_DIVMOD_CONV.pth := prove
   (hol!`q * n + r = m ==> r < n ==> m DIV n = q /\ m MOD n = r`,
    MESON_TAC [DIVMOD_UNIQ])
hol_thm NUM_DIVMOD_CONV.pth0 := prove
   (hol!`!m. m DIV 0 = 0 /\ m MOD 0 = m`,
    REWRITE_TAC [DIV_ZERO, MOD_ZERO])

/-- `|- x DIV y = q /\ x MOD y = r` -/
def NUM_DIVMOD_CONV (x y : Nat) : HolM Thm := do
  if y = 0 then SPEC (mk_numeral x) NUM_DIVMOD_CONV.pth0 else
  let th0 ← INST [(mk_numeral x, nvar "m"), (mk_numeral y, nvar "n"),
    (mk_numeral (x / y), nvar "q"), (mk_numeral (x % y), nvar "r")] NUM_DIVMOD_CONV.pth
  let tm0 ← lhand (← lhand (concl th0))
  let th1 ← (← LAND_CONV NUM_MULT_CONV THENC NUM_ADD_CONV) tm0
  let th2 ← MP th0 th1
  let tm2 ← lhand (concl th2)
  MP th2 (EQT_ELIM (NUM_LT_CONV tm2))

def NUM_DIV_CONV : TermConv := fun tm => withFailure "NUM_DIV_CONV" do
  match tm with
  | .comb (.comb (.const "DIV" _) xt) yt =>
    CONJUNCT1 (NUM_DIVMOD_CONV (← dest_numeral xt) (← dest_numeral yt))
  | _ => fail

def NUM_MOD_CONV : TermConv := fun tm => withFailure "NUM_MOD_CONV" do
  match tm with
  | .comb (.comb (.const "MOD" _) xt) yt =>
    CONJUNCT2 (NUM_DIVMOD_CONV (← dest_numeral xt) (← dest_numeral yt))
  | _ => fail

hol_thm NUM_FACT_CONV.pth_0 := prove
   (hol!`FACT 0 = 1`,
    REWRITE_TAC [FACT])
hol_thm NUM_FACT_CONV.pth_suc := prove
   (hol!`(SUC x = y) ==> (FACT x = w) ==> (y * w = z) ==> (FACT y = z)`,
    REPEAT (DISCH_THEN (SUBST1_TAC ∘ SYM)) THEN
    REWRITE_TAC [FACT])

/-- `|- FACT n = m` -/
def NUM_FACT_CONV.fact (suc mul : Term) : Nat → HolM Thm
  | 0 => NUM_FACT_CONV.pth_0
  | n+1 => do
    let th0 ← NUM_SUC_CONV (← mk_comb (suc, ← mk_numeral n))
    let tmx ← rand (← lhand (concl th0))
    let tm0 ← rand (concl th0)
    let th1 ← fact suc mul n
    let tm1 ← rand (concl th1)
    let th2 ← NUM_MULT_CONV (← mk_binop mul tm0 tm1)
    let tm2 ← rand (concl th2)
    let pth ← INST [(tmx, nvar "x"), (tm0, nvar "y"), (tm1, nvar "w"), (tm2, nvar "z")]
      NUM_FACT_CONV.pth_suc
    MP (MP (MP pth th0) th1) th2

def NUM_FACT_CONV : TermConv := fun tm => withFailure "NUM_FACT_CONV" do
  match tm with
  | .comb (.const "FACT" _) r =>
    NUM_FACT_CONV.fact (← hol!`SUC`) (← hol!`(*):num->num->num`) (← dest_numeral r)
  | _ => fail

hol_step freeze_net "NUM_MAX_CONV" [COND_CLAUSES]

def NUM_MAX_CONV : TermConv := fun tm => do
  (← REWR_CONV MAX THENC
  RATOR_CONV (RATOR_CONV (RAND_CONV NUM_LE_CONV)) THENC
  FROZEN_REWRITE_CONV "NUM_MAX_CONV" I) tm

def NUM_MIN_CONV : TermConv := fun tm => do
  (← REWR_CONV MIN THENC
  RATOR_CONV (RATOR_CONV (RAND_CONV NUM_LE_CONV)) THENC
  FROZEN_REWRITE_CONV "NUM_MAX_CONV" I) tm

/-! ### Final hack-together. -/

/-- The conversions of `num_red_conv_list`, by name -/
def num_red_conv? : String → Option Conv
  | "NUM_SUC_CONV" => some NUM_SUC_CONV
  | "NUM_PRE_CONV" => some NUM_PRE_CONV
  | "NUM_FACT_CONV" => some NUM_FACT_CONV
  | "NUM_LT_CONV" => some NUM_LT_CONV
  | "NUM_LE_CONV" => some NUM_LE_CONV
  | "NUM_GT_CONV" => some NUM_GT_CONV
  | "NUM_GE_CONV" => some NUM_GE_CONV
  | "NUM_EQ_CONV" => some NUM_EQ_CONV
  | "NUM_EVEN_CONV" => some NUM_EVEN_CONV
  | "NUM_ODD_CONV" => some NUM_ODD_CONV
  | "NUM_ADD_CONV" => some NUM_ADD_CONV
  | "NUM_SUB_CONV" => some NUM_SUB_CONV
  | "NUM_MULT_CONV" => some NUM_MULT_CONV
  | "NUM_EXP_CONV" => some NUM_EXP_CONV
  | "NUM_DIV_CONV" => some NUM_DIV_CONV
  | "NUM_MOD_CONV" => some NUM_MOD_CONV
  | "NUM_MAX_CONV" => some NUM_MAX_CONV
  | "NUM_MIN_CONV" => some NUM_MIN_CONV
  | _ => none

/-- With the conversions for numerals; for `SMT`, numerals are values. -/
instance calcNumConvs : BasicConvs :=
  let old : BasicConvs := inferInstance
  { old with
    find? := fun s => (num_red_conv? s).orElse fun _ => old.find? s
    value? := fun s => if s == "is_numeral" then some is_numeral else old.value? s }

/-- `num_red_conv_list`, with names in place of the conversions -/
def num_red_conv_list : List (String × HolM Term) :=
  [("NUM_SUC_CONV", hol!`SUC(NUMERAL n)`),
   ("NUM_PRE_CONV", hol!`PRE(NUMERAL n)`),
   ("NUM_FACT_CONV", hol!`FACT(NUMERAL n)`),
   ("NUM_LT_CONV", hol!`NUMERAL m < NUMERAL n`),
   ("NUM_LE_CONV", hol!`NUMERAL m <= NUMERAL n`),
   ("NUM_GT_CONV", hol!`NUMERAL m > NUMERAL n`),
   ("NUM_GE_CONV", hol!`NUMERAL m >= NUMERAL n`),
   ("NUM_EQ_CONV", hol!`NUMERAL m = NUMERAL n`),
   ("NUM_EVEN_CONV", hol!`EVEN(NUMERAL n)`),
   ("NUM_ODD_CONV", hol!`ODD(NUMERAL n)`),
   ("NUM_ADD_CONV", hol!`NUMERAL m + NUMERAL n`),
   ("NUM_SUB_CONV", hol!`NUMERAL m - NUMERAL n`),
   ("NUM_MULT_CONV", hol!`NUMERAL m * NUMERAL n`),
   ("NUM_EXP_CONV", hol!`(NUMERAL m) EXP (NUMERAL n)`),
   ("NUM_DIV_CONV", hol!`(NUMERAL m) DIV (NUMERAL n)`),
   ("NUM_MOD_CONV", hol!`(NUMERAL m) MOD (NUMERAL n)`),
   ("NUM_MAX_CONV", hol!`MAX (NUMERAL m) (NUMERAL n)`),
   ("NUM_MIN_CONV", hol!`MIN (NUMERAL m) (NUMERAL n)`)]

hol_step freeze_convs "NUM_REL_CONV"
  [("NUM_LT_CONV", hol!`NUMERAL m < NUMERAL n`),
   ("NUM_LE_CONV", hol!`NUMERAL m <= NUMERAL n`),
   ("NUM_GT_CONV", hol!`NUMERAL m > NUMERAL n`),
   ("NUM_GE_CONV", hol!`NUMERAL m >= NUMERAL n`),
   ("NUM_EQ_CONV", hol!`NUMERAL m = NUMERAL n`)]

def NUM_REL_CONV : TermConv := fun tm => do (← FROZEN_CONV "NUM_REL_CONV") tm

hol_step freeze_convs "NUM_RED_CONV" num_red_conv_list

def NUM_RED_CONV : TermConv := fun tm => do (← FROZEN_CONV "NUM_RED_CONV") tm

def NUM_REDUCE_CONV : TermConv := fun tm => do (← DEPTH_CONV (FROZEN_CONV "NUM_RED_CONV")) tm

/-- Add the conversions to a set of rewrites for `Compute`; the result is the new set. -/
def num_compute_add_convs (compset : Compute.Compset) : HolM Compute.Compset :=
  itlistM (fun (name, pat) cs => do
    let (c, args) := strip_comb (← pat)
    Compute.add_conv (c, args.length, name) cs) num_red_conv_list compset

hol_step do
  let cs ← Compute.bool_compset
  let cs ← Compute.set_skip cs hol!`COND: bool -> A -> A -> A` (some 1)
  Compute.save_compset "NUM_COMPUTE_CONV" (num_compute_add_convs cs)

def NUM_COMPUTE_CONV : TermConv := fun tm => do
  Compute.WEAK_CBV_CONV (← Compute.saved_compset "NUM_COMPUTE_CONV") tm

def NUM_REDUCE_TAC : Tactic := CONV_TAC NUM_REDUCE_CONV

/-! ### I do like this after all... -/

def num_CONV : TermConv := fun tm => do
  let n ← dest_numeral tm
  if n = 0 then failwith "num_CONV" else
  SYM (NUM_SUC_CONV (← mk_comb (← mk_const ("SUC", []), ← mk_numeral (n - 1))))

/-! ### Expands "!n. n < numeral-constant ==> P(n)" into all the cases. -/

hol_step freeze_net "EXPAND_CASES_CONV.base_CONV" [prove
   (hol!`(!n. n < 0 ==> P n) <=> T`,
    REWRITE_TAC [LT])]
hol_step freeze_net "EXPAND_CASES_CONV.step_CONV" [prove
   (hol!`(!n. n < SUC k ==> P n) <=> (!n. n < k ==> P n) /\ P k`,
    REWRITE_TAC [LT] THEN MESON_TAC [])]

def EXPAND_CASES_CONV : TermConv := fun tm => do
  let base_CONV ← FROZEN_REWRITE_CONV "EXPAND_CASES_CONV.base_CONV" I
  let step_CONV ←
    BINDER_CONV (LAND_CONV (RAND_CONV num_CONV)) THENC
    FROZEN_REWRITE_CONV "EXPAND_CASES_CONV.step_CONV" I
  let rec conv (fuel : Nat) (tm : Term) : HolM Thm := do
    match fuel with
    | 0 => failwith "EXPAND_CASES_CONV"
    | n+1 => (← base_CONV ORELSEC (step_CONV THENC LAND_CONV (conv n))) tm
  -- the number of steps is the bound itself
  let bound : HolM Nat := do
    let (_, bod) ← dest_forall tm
    dest_numeral (← rand (← lhand bod))
  let n ← tryCatch bound fun _ => return 0
  (← (conv (n + 1)) THENC (REWRITE_CONV [GSYM CONJ_ASSOC])) tm

/-! ### Computation of (a EXP k) MOD n keeping intermediates reduced -/

hol_step do
  let ths ← (CONJUNCTS ∘ prove)
   (hol!`(a EXP 0) MOD n = 1 MOD n /\
     (a EXP (NUMERAL(BIT0 k))) MOD n =
     ((a EXP (NUMERAL k) MOD n) EXP 2) MOD n /\
     (a EXP (NUMERAL(BIT1 k))) MOD n =
     (a * ((a EXP (NUMERAL k) MOD n) EXP 2) MOD n) MOD n`,
    REWRITE_TAC [EXP, EXP_2] THEN REWRITE_TAC [BIT0, BIT1, NUMERAL] THEN
    REWRITE_TAC [EXP, EXP_ADD] THEN CONV_TAC MOD_DOWN_CONV THEN
    REWRITE_TAC [])
  let [pth_0, pth_even, pth_odd] := ths | failwith "EXP_MOD_CONV"
  freeze_net "EXP_MOD_CONV.conv_zero" [MOD_ZERO]
  freeze_net "EXP_MOD_CONV.conv_0" [pth_0]
  freeze_net "EXP_MOD_CONV.conv_even" [pth_even]
  freeze_net "EXP_MOD_CONV.conv_odd" [pth_odd]

partial def EXP_MOD_CONV : TermConv := fun tm => do
  let conv_zero ← FROZEN_REWRITE_CONV "EXP_MOD_CONV.conv_zero" I
  let conv_0 ← FROZEN_REWRITE_CONV "EXP_MOD_CONV.conv_0" I
  let conv_even ← FROZEN_REWRITE_CONV "EXP_MOD_CONV.conv_even" I
  let conv_odd ← FROZEN_REWRITE_CONV "EXP_MOD_CONV.conv_odd" I
  let rec conv (tm : Term) : HolM Thm := do
    (← (conv_0 THENC NUM_MOD_CONV) ORELSEC
     (conv_even THENC
      LAND_CONV (LAND_CONV conv THENC NUM_EXP_CONV) THENC
      NUM_MOD_CONV) ORELSEC
     (conv_odd THENC
      LAND_CONV (RAND_CONV (LAND_CONV (LAND_CONV conv THENC NUM_EXP_CONV) THENC
                          NUM_MOD_CONV) THENC
                NUM_MULT_CONV) THENC
      NUM_MOD_CONV)) tm
  let fullconv := (conv_zero THENC NUM_EXP_CONV) ORELSEC conv
  match tm with
  | .comb (.comb (.const "MOD" _) (.comb (.comb (.const "EXP" _) m) k)) n =>
    if is_numeral m && is_numeral k && is_numeral n then (← fullconv) tm
    else failwith "EXP_MOD_CONV"
  | _ => failwith "EXP_MOD_CONV"

/-! ### Numerals are values for the SMT rule, which evaluates these operations on them. -/

hol_step extend_smt_values "is_numeral" num_red_conv_list

hol_load loadCalcNum

end HOL
