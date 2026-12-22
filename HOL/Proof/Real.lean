import HOL.Proof.Realarith
/-
More basic properties of the reals: `real.ml` of HOL Light (John Harrison, University of Cambridge
Computer Laboratory; copyright University of Cambridge 1998, John Harrison 1998-2007, Valentina
Bruno 2010; see its LICENSE).
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq
open RealArith (REAL_ARITH)

/-- `end_itlist CONJ` -/
def LIST_CONJ (ths : List (HolM Thm)) : HolM Thm := do
  end_itlistM (fun a b => CONJ a b) (← ths.mapM id)

/-! ### Additional commutativity properties of the inclusion map. -/

hol_thm REAL_OF_NUM_LT := prove
 (hol!`!m n. &m < &n <=> m < n`,
  REWRITE_TAC [real_lt, GSYM NOT_LE, REAL_OF_NUM_LE])

hol_thm REAL_OF_NUM_GE := prove
 (hol!`!m n. &m >= &n <=> m >= n`,
  REWRITE_TAC [GE, real_ge, REAL_OF_NUM_LE])

hol_thm REAL_OF_NUM_GT := prove
 (hol!`!m n. &m > &n <=> m > n`,
  REWRITE_TAC [GT, real_gt, REAL_OF_NUM_LT])

hol_thm REAL_OF_NUM_MAX := prove
 (hol!`!m n. max (&m) (&n) = &(MAX m n)`,
  REWRITE_TAC [REAL_OF_NUM_LE, MAX, real_max, GSYM COND_RAND])

hol_thm REAL_OF_NUM_MIN := prove
 (hol!`!m n. min (&m) (&n) = &(MIN m n)`,
  REWRITE_TAC [REAL_OF_NUM_LE, MIN, real_min, GSYM COND_RAND])

hol_thm REAL_OF_NUM_SUC := prove
 (hol!`!n. &n + &1 = &(SUC n)`,
  REWRITE_TAC [ADD1, REAL_OF_NUM_ADD])

hol_thm REAL_OF_NUM_SUB := prove
 (hol!`!m n. m <= n ==> (&n - &m = &(n - m))`,
  REPEAT GEN_TAC THEN REWRITE_TAC [LE_EXISTS] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC [ADD_SUB2] THEN
  REWRITE_TAC [GSYM REAL_OF_NUM_ADD] THEN
  ONCE_REWRITE_TAC [REAL_ADD_SYM] THEN
  REWRITE_TAC [real_sub, GSYM REAL_ADD_ASSOC] THEN
  MESON_TAC [REAL_ADD_LINV, REAL_ADD_SYM, REAL_ADD_LID])

hol_thm REAL_OF_NUM_SUB_CASES := prove
 (hol!`!m n. &m - &n = if n <= m then &(m - n) else -- &(n - m)`,
  SMT_TAC [LE_CASES, REAL_NEG_SUB, REAL_OF_NUM_SUB])

hol_thm REAL_OF_NUM_CLAUSES := prove
 (hol!`(!m n. &m:real = &n <=> m = n) /\
   (!m n. &m:real >= &n <=> m >= n) /\
   (!m n. &m:real > &n <=> m > n) /\
   (!m n. &m:real <= &n <=> m <= n) /\
   (!m n. &m:real < &n <=> m < n) /\
   (!m n. max (&m) (&n):real = &(MAX m n)) /\
   (!m n. min (&m) (&n):real = &(MIN m n)) /\
   (!m n. &m + &n:real = &(m + n)) /\
   (!m n. &m * &n:real = &(m * n)) /\
   (!x n. (&x:real) pow n = &(x EXP n))`,
  REWRITE_TAC [REAL_OF_NUM_EQ, REAL_OF_NUM_GE, REAL_OF_NUM_GT,
              REAL_OF_NUM_LE, REAL_OF_NUM_LT, REAL_OF_NUM_MAX,
              REAL_OF_NUM_MIN, REAL_OF_NUM_ADD, REAL_OF_NUM_MUL,
              REAL_OF_NUM_POW])

/-! ### A few theorems we need to prove explicitly for later. -/

hol_thm REAL_MUL_AC := prove
 (hol!`(m * n = n * m) /\
   ((m * n) * p = m * (n * p)) /\
   (m * (n * p) = n * (m * p))`,
  REWRITE_TAC [REAL_MUL_ASSOC, EQT_INTRO (SPEC_ALL REAL_MUL_SYM)] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_ACCEPT_TAC REAL_MUL_SYM)

hol_thm REAL_ADD_RDISTRIB := prove
 (hol!`!x y z. (x + y) * z = x * z + y * z`,
  MESON_TAC [REAL_MUL_SYM, REAL_ADD_LDISTRIB])

hol_thm REAL_LT_LADD_IMP := prove
 (hol!`!x y z. y < z ==> x + y < x + z`,
  REPEAT GEN_TAC THEN CONV_TAC CONTRAPOS_CONV THEN
  REWRITE_TAC [real_lt] THEN
  DISCH_THEN (MP_TAC ∘ MATCH_MP REAL_LE_LADD_IMP) THEN
  DISCH_THEN (MP_TAC ∘ SPEC hol!`--x`) THEN
  REWRITE_TAC [REAL_ADD_ASSOC, REAL_ADD_LINV, REAL_ADD_LID])

hol_thm REAL_LT_MUL := prove
 (hol!`!x y. &0 < x /\ &0 < y ==> &0 < x * y`,
  SMT_TAC [REAL_ENTIRE, REAL_LE_MUL, REAL_LT_LE])

/-! ### Tactic version of REAL_ARITH. -/

local notation "REAL_ARITH_TAC" => CONV_TAC REAL_ARITH

/-! ### Prove all the linear theorems we can blow away automatically. -/

hol_thm REAL_EQ_ADD_LCANCEL_0 := prove
 (hol!`!x y. (x + y = x) <=> (y = &0)`,
  REAL_ARITH_TAC)

hol_thm REAL_EQ_ADD_RCANCEL_0 := prove
 (hol!`!x y. (x + y = y) <=> (x = &0)`,
  REAL_ARITH_TAC)

hol_thm REAL_LNEG_UNIQ := prove
 (hol!`!x y. (x + y = &0) <=> (x = --y)`,
  REAL_ARITH_TAC)

hol_thm REAL_RNEG_UNIQ := prove
 (hol!`!x y. (x + y = &0) <=> (y = --x)`,
  REAL_ARITH_TAC)

hol_thm REAL_NEG_LMUL := prove
 (hol!`!x y. --(x * y) = (--x) * y`,
  REAL_ARITH_TAC)

hol_thm REAL_NEG_RMUL := prove
 (hol!`!x y. --(x * y) = x * (--y)`,
  REAL_ARITH_TAC)

hol_thm REAL_NEG_MUL2 := prove
 (hol!`!x y. (--x) * (--y) = x * y`,
  REAL_ARITH_TAC)

hol_thm REAL_LT_LADD := prove
 (hol!`!x y z. (x + y) < (x + z) <=> y < z`,
  REAL_ARITH_TAC)

hol_thm REAL_LT_RADD := prove
 (hol!`!x y z. (x + z) < (y + z) <=> x < y`,
  REAL_ARITH_TAC)

hol_thm REAL_LT_ANTISYM := prove
 (hol!`!x y. ~(x < y /\ y < x)`,
  REAL_ARITH_TAC)

hol_thm REAL_LT_GT := prove
 (hol!`!x y. x < y ==> ~(y < x)`,
  REAL_ARITH_TAC)

hol_thm REAL_NOT_EQ := prove
 (hol!`!x y. ~(x = y) <=> x < y \/ y < x`,
  REAL_ARITH_TAC)

hol_thm REAL_NOT_LE := prove
 (hol!`!x y. ~(x <= y) <=> y < x`,
  REAL_ARITH_TAC)

hol_thm REAL_LET_ANTISYM := prove
 (hol!`!x y. ~(x <= y /\ y < x)`,
  REAL_ARITH_TAC)

hol_thm REAL_NEG_LT0 := prove
 (hol!`!x. (--x) < &0 <=> &0 < x`,
  REAL_ARITH_TAC)

hol_thm REAL_NEG_GT0 := prove
 (hol!`!x. &0 < (--x) <=> x < &0`,
  REAL_ARITH_TAC)

hol_thm REAL_NEG_LE0 := prove
 (hol!`!x. (--x) <= &0 <=> &0 <= x`,
  REAL_ARITH_TAC)

hol_thm REAL_NEG_GE0 := prove
 (hol!`!x. &0 <= (--x) <=> x <= &0`,
  REAL_ARITH_TAC)

hol_thm REAL_LT_TOTAL := prove
 (hol!`!x y. (x = y) \/ x < y \/ y < x`,
  REAL_ARITH_TAC)

hol_thm REAL_LT_NEGTOTAL := prove
 (hol!`!x. (x = &0) \/ (&0 < x) \/ (&0 < --x)`,
  REAL_ARITH_TAC)

hol_thm REAL_LE_01 := prove
 (hol!`&0 <= &1`,
  REAL_ARITH_TAC)

hol_thm REAL_LT_01 := prove
 (hol!`&0 < &1`,
  REAL_ARITH_TAC)

hol_thm REAL_LE_LADD := prove
 (hol!`!x y z. (x + y) <= (x + z) <=> y <= z`,
  REAL_ARITH_TAC)

hol_thm REAL_LE_RADD := prove
 (hol!`!x y z. (x + z) <= (y + z) <=> x <= y`,
  REAL_ARITH_TAC)

hol_thm REAL_LT_ADD2 := prove
 (hol!`!w x y z. w < x /\ y < z ==> (w + y) < (x + z)`,
  REAL_ARITH_TAC)

hol_thm REAL_LE_ADD2 := prove
 (hol!`!w x y z. w <= x /\ y <= z ==> (w + y) <= (x + z)`,
  REAL_ARITH_TAC)

hol_thm REAL_LT_LNEG := prove
 (hol!`!x y. --x < y <=> &0 < x + y`,
  REWRITE_TAC [real_lt, REAL_LE_RNEG, REAL_ADD_AC])

hol_thm REAL_LT_RNEG := prove
 (hol!`!x y. x < --y <=> x + y < &0`,
  REWRITE_TAC [real_lt, REAL_LE_LNEG, REAL_ADD_AC])

hol_thm REAL_LT_ADDNEG := prove
 (hol!`!x y z. y < (x + (--z)) <=> (y + z) < x`,
  REAL_ARITH_TAC)

hol_thm REAL_LT_ADDNEG2 := prove
 (hol!`!x y z. (x + (--y)) < z <=> x < (z + y)`,
  REAL_ARITH_TAC)

hol_thm REAL_LT_ADD1 := prove
 (hol!`!x y. x <= y ==> x < (y + &1)`,
  REAL_ARITH_TAC)

hol_thm REAL_SUB_ADD := prove
 (hol!`!x y. (x - y) + y = x`,
  REAL_ARITH_TAC)

hol_thm REAL_SUB_ADD2 := prove
 (hol!`!x y. y + (x - y) = x`,
  REAL_ARITH_TAC)

hol_thm REAL_SUB_REFL := prove
 (hol!`!x. x - x = &0`,
  REAL_ARITH_TAC)

hol_thm REAL_LE_DOUBLE := prove
 (hol!`!x. &0 <= x + x <=> &0 <= x`,
  REAL_ARITH_TAC)

hol_thm REAL_LE_NEGL := prove
 (hol!`!x. (--x <= x) <=> (&0 <= x)`,
  REAL_ARITH_TAC)

hol_thm REAL_LE_NEGR := prove
 (hol!`!x. (x <= --x) <=> (x <= &0)`,
  REAL_ARITH_TAC)

hol_thm REAL_NEG_EQ_0 := prove
 (hol!`!x. (--x = &0) <=> (x = &0)`,
  REAL_ARITH_TAC)

hol_thm REAL_ADD_SUB := prove
 (hol!`!x y. (x + y) - x = y`,
  REAL_ARITH_TAC)

hol_thm REAL_NEG_EQ := prove
 (hol!`!x y. (--x = y) <=> (x = --y)`,
  REAL_ARITH_TAC)

hol_thm REAL_NEG_MINUS1 := prove
 (hol!`!x. --x = (--(&1)) * x`,
  REAL_ARITH_TAC)

hol_thm REAL_LT_IMP_NE := prove
 (hol!`!x y. x < y ==> ~(x = y)`,
  REAL_ARITH_TAC)

hol_thm REAL_LE_ADDR := prove
 (hol!`!x y. x <= x + y <=> &0 <= y`,
  REAL_ARITH_TAC)

hol_thm REAL_LE_ADDL := prove
 (hol!`!x y. y <= x + y <=> &0 <= x`,
  REAL_ARITH_TAC)

hol_thm REAL_LT_ADDR := prove
 (hol!`!x y. x < x + y <=> &0 < y`,
  REAL_ARITH_TAC)

hol_thm REAL_LT_ADDL := prove
 (hol!`!x y. y < x + y <=> &0 < x`,
  REAL_ARITH_TAC)

hol_thm REAL_SUB_SUB := prove
 (hol!`!x y. (x - y) - x = --y`,
  REAL_ARITH_TAC)

hol_thm REAL_LT_ADD_SUB := prove
 (hol!`!x y z. (x + y) < z <=> x < (z - y)`,
  REAL_ARITH_TAC)

hol_thm REAL_LT_SUB_RADD := prove
 (hol!`!x y z. (x - y) < z <=> x < z + y`,
  REAL_ARITH_TAC)

hol_thm REAL_LT_SUB_LADD := prove
 (hol!`!x y z. x < (y - z) <=> (x + z) < y`,
  REAL_ARITH_TAC)

hol_thm REAL_LE_SUB_LADD := prove
 (hol!`!x y z. x <= (y - z) <=> (x + z) <= y`,
  REAL_ARITH_TAC)

hol_thm REAL_LE_SUB_RADD := prove
 (hol!`!x y z. (x - y) <= z <=> x <= z + y`,
  REAL_ARITH_TAC)

hol_thm REAL_ADD2_SUB2 := prove
 (hol!`!a b c d. (a + b) - (c + d) = (a - c) + (b - d)`,
  REAL_ARITH_TAC)

hol_thm REAL_SUB_LZERO := prove
 (hol!`!x. &0 - x = --x`,
  REAL_ARITH_TAC)

hol_thm REAL_SUB_RZERO := prove
 (hol!`!x. x - &0 = x`,
  REAL_ARITH_TAC)

hol_thm REAL_LET_ADD2 := prove
 (hol!`!w x y z. w <= x /\ y < z ==> (w + y) < (x + z)`,
  REAL_ARITH_TAC)

hol_thm REAL_LTE_ADD2 := prove
 (hol!`!w x y z. w < x /\ y <= z ==> w + y < x + z`,
  REAL_ARITH_TAC)

hol_thm REAL_SUB_LNEG := prove
 (hol!`!x y. (--x) - y = --(x + y)`,
  REAL_ARITH_TAC)

hol_thm REAL_SUB_RNEG := prove
 (hol!`!x y. x - (--y) = x + y`,
  REAL_ARITH_TAC)

hol_thm REAL_SUB_NEG2 := prove
 (hol!`!x y. (--x) - (--y) = y - x`,
  REAL_ARITH_TAC)

hol_thm REAL_SUB_TRIANGLE := prove
 (hol!`!a b c. (a - b) + (b - c) = a - c`,
  REAL_ARITH_TAC)

hol_thm REAL_EQ_SUB_LADD := prove
 (hol!`!x y z. (x = y - z) <=> (x + z = y)`,
  REAL_ARITH_TAC)

hol_thm REAL_EQ_SUB_RADD := prove
 (hol!`!x y z. (x - y = z) <=> (x = z + y)`,
  REAL_ARITH_TAC)

hol_thm REAL_SUB_SUB2 := prove
 (hol!`!x y. x - (x - y) = y`,
  REAL_ARITH_TAC)

hol_thm REAL_ADD_SUB2 := prove
 (hol!`!x y. x - (x + y) = --y`,
  REAL_ARITH_TAC)

hol_thm REAL_EQ_IMP_LE := prove
 (hol!`!x y. (x = y) ==> x <= y`,
  REAL_ARITH_TAC)

hol_thm REAL_LT_IMP_NZ := prove
 (hol!`!x. &0 < x ==> ~(x = &0)`,
  REAL_ARITH_TAC)

hol_thm REAL_DIFFSQ := prove
 (hol!`!x y. (x + y) * (x - y) = (x * x) - (y * y)`,
  REAL_ARITH_TAC)

hol_thm REAL_EQ_NEG2 := prove
 (hol!`!x y. (--x = --y) <=> (x = y)`,
  REAL_ARITH_TAC)

hol_thm REAL_LT_NEG2 := prove
 (hol!`!x y. --x < --y <=> y < x`,
  REAL_ARITH_TAC)

hol_thm REAL_SUB_LDISTRIB := prove
 (hol!`!x y z. x * (y - z) = x * y - x * z`,
  REAL_ARITH_TAC)

hol_thm REAL_SUB_RDISTRIB := prove
 (hol!`!x y z. (x - y) * z = x * z - y * z`,
  REAL_ARITH_TAC)

/-! ### Theorems about "abs". -/

hol_thm REAL_ABS_ZERO := prove
 (hol!`!x. (abs(x) = &0) <=> (x = &0)`,
  REAL_ARITH_TAC)

hol_thm REAL_ABS_0 := prove
 (hol!`abs(&0) = &0`,
  REAL_ARITH_TAC)

hol_thm REAL_ABS_1 := prove
 (hol!`abs(&1) = &1`,
  REAL_ARITH_TAC)

hol_thm REAL_ABS_TRIANGLE := prove
 (hol!`!x y. abs(x + y) <= abs(x) + abs(y)`,
  REAL_ARITH_TAC)

hol_thm REAL_ABS_TRIANGLE_LE := prove
 (hol!`!x y z.abs(x) + abs(y - x) <= z ==> abs(y) <= z`,
  REAL_ARITH_TAC)

hol_thm REAL_ABS_TRIANGLE_LT := prove
 (hol!`!x y z.abs(x) + abs(y - x) < z ==> abs(y) < z`,
  REAL_ARITH_TAC)

hol_thm REAL_ABS_POS := prove
 (hol!`!x. &0 <= abs(x)`,
  REAL_ARITH_TAC)

hol_thm REAL_ABS_SUB := prove
 (hol!`!x y. abs(x - y) = abs(y - x)`,
  REAL_ARITH_TAC)

hol_thm REAL_ABS_NZ := prove
 (hol!`!x. ~(x = &0) <=> &0 < abs(x)`,
  REAL_ARITH_TAC)

hol_thm REAL_ABS_ABS := prove
 (hol!`!x. abs(abs(x)) = abs(x)`,
  REAL_ARITH_TAC)

hol_thm REAL_ABS_LE := prove
 (hol!`!x. x <= abs(x)`,
  REAL_ARITH_TAC)

hol_thm REAL_ABS_REFL := prove
 (hol!`!x. (abs(x) = x) <=> &0 <= x`,
  REAL_ARITH_TAC)

hol_thm REAL_ABS_BETWEEN := prove
 (hol!`!x y d. &0 < d /\ ((x - d) < y) /\ (y < (x + d)) <=> abs(y - x) < d`,
  REAL_ARITH_TAC)

hol_thm REAL_ABS_BOUND := prove
 (hol!`!x y d. abs(x - y) < d ==> y < (x + d)`,
  REAL_ARITH_TAC)

hol_thm REAL_ABS_STILLNZ := prove
 (hol!`!x y. abs(x - y) < abs(y) ==> ~(x = &0)`,
  REAL_ARITH_TAC)

hol_thm REAL_ABS_CASES := prove
 (hol!`!x. (x = &0) \/ &0 < abs(x)`,
  REAL_ARITH_TAC)

hol_thm REAL_ABS_BETWEEN1 := prove
 (hol!`!x y z. x < z /\ (abs(y - x)) < (z - x) ==> y < z`,
  REAL_ARITH_TAC)

hol_thm REAL_ABS_SIGN := prove
 (hol!`!x y. abs(x - y) < y ==> &0 < x`,
  REAL_ARITH_TAC)

hol_thm REAL_ABS_SIGN2 := prove
 (hol!`!x y. abs(x - y) < --y ==> x < &0`,
  REAL_ARITH_TAC)

hol_thm REAL_ABS_CIRCLE := prove
 (hol!`!x y h. abs(h) < (abs(y) - abs(x)) ==> abs(x + h) < abs(y)`,
  REAL_ARITH_TAC)

hol_thm REAL_SUB_ABS := prove
 (hol!`!x y. (abs(x) - abs(y)) <= abs(x - y)`,
  REAL_ARITH_TAC)

hol_thm REAL_ABS_SUB_ABS := prove
 (hol!`!x y. abs(abs(x) - abs(y)) <= abs(x - y)`,
  REAL_ARITH_TAC)

hol_thm REAL_ABS_BETWEEN2 := prove
 (hol!`!x0 x y0 y. x0 < y0 /\ &2 * abs(x - x0) < (y0 - x0) /\
                          &2 * abs(y - y0) < (y0 - x0)
        ==> x < y`,
  REAL_ARITH_TAC)

hol_thm REAL_ABS_BOUNDS := prove
 (hol!`!x k. abs(x) <= k <=> --k <= x /\ x <= k`,
  REAL_ARITH_TAC)

hol_thm REAL_BOUNDS_LE := prove
 (hol!`!x k. --k <= x /\ x <= k <=> abs(x) <= k`,
  REAL_ARITH_TAC)

hol_thm REAL_BOUNDS_LT := prove
 (hol!`!x k. --k < x /\ x < k <=> abs(x) < k`,
  REAL_ARITH_TAC)

/-! ### Theorems about max and min. -/

hol_thm REAL_MIN_MAX := prove
 (hol!`!x y. min x y = --(max (--x) (--y))`,
  REAL_ARITH_TAC)

hol_thm REAL_MAX_MIN := prove
 (hol!`!x y. max x y = --(min (--x) (--y))`,
  REAL_ARITH_TAC)

hol_thm REAL_MAX_MAX := prove
 (hol!`!x y. x <= max x y /\ y <= max x y`,
  REAL_ARITH_TAC)

hol_thm REAL_MIN_MIN := prove
 (hol!`!x y. min x y <= x /\ min x y <= y`,
  REAL_ARITH_TAC)

hol_thm REAL_MAX_SYM := prove
 (hol!`!x y. max x y = max y x`,
  REAL_ARITH_TAC)

hol_thm REAL_MIN_SYM := prove
 (hol!`!x y. min x y = min y x`,
  REAL_ARITH_TAC)

hol_thm REAL_LE_MAX := prove
 (hol!`!x y z. z <= max x y <=> z <= x \/ z <= y`,
  REAL_ARITH_TAC)

hol_thm REAL_LE_MIN := prove
 (hol!`!x y z. z <= min x y <=> z <= x /\ z <= y`,
  REAL_ARITH_TAC)

hol_thm REAL_LT_MAX := prove
 (hol!`!x y z. z < max x y <=> z < x \/ z < y`,
  REAL_ARITH_TAC)

hol_thm REAL_LT_MIN := prove
 (hol!`!x y z. z < min x y <=> z < x /\ z < y`,
  REAL_ARITH_TAC)

hol_thm REAL_MAX_LE := prove
 (hol!`!x y z. max x y <= z <=> x <= z /\ y <= z`,
  REAL_ARITH_TAC)

hol_thm REAL_MIN_LE := prove
 (hol!`!x y z. min x y <= z <=> x <= z \/ y <= z`,
  REAL_ARITH_TAC)

hol_thm REAL_MAX_LT := prove
 (hol!`!x y z. max x y < z <=> x < z /\ y < z`,
  REAL_ARITH_TAC)

hol_thm REAL_MIN_LT := prove
 (hol!`!x y z. min x y < z <=> x < z \/ y < z`,
  REAL_ARITH_TAC)

hol_thm REAL_MAX_ASSOC := prove
 (hol!`!x y z. max x (max y z) = max (max x y) z`,
  REAL_ARITH_TAC)

hol_thm REAL_MIN_ASSOC := prove
 (hol!`!x y z. min x (min y z) = min (min x y) z`,
  REAL_ARITH_TAC)

hol_thm REAL_MAX_ACI := prove
 (hol!`(max x y = max y x) /\
   (max (max x y) z = max x (max y z)) /\
   (max x (max y z) = max y (max x z)) /\
   (max x x = x) /\
   (max x (max x y) = max x y)`,
  REAL_ARITH_TAC)

hol_thm REAL_MIN_ACI := prove
 (hol!`(min x y = min y x) /\
   (min (min x y) z = min x (min y z)) /\
   (min x (min y z) = min y (min x z)) /\
   (min x x = x) /\
   (min x (min x y) = min x y)`,
  REAL_ARITH_TAC)

/-! ### To simplify backchaining, just as in the natural number case. -/

hol_thm REAL_LE_IMP.pth := PURE_ONCE_REWRITE_RULE [IMP_CONJ] REAL_LE_TRANS
def REAL_LE_IMP (th : HolM Thm) : HolM Thm := GEN_ALL (MATCH_MP REAL_LE_IMP.pth (SPEC_ALL th))

hol_thm REAL_LET_IMP.pth := PURE_ONCE_REWRITE_RULE [IMP_CONJ] REAL_LET_TRANS
def REAL_LET_IMP (th : HolM Thm) : HolM Thm := GEN_ALL (MATCH_MP REAL_LET_IMP.pth (SPEC_ALL th))

/-! ### Now a bit of nonlinear stuff. -/

hol_thm REAL_ABS_MUL := prove
 (hol!`!x y. abs(x * y) = abs(x) * abs(y)`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_TAC (SPEC hol!`x:real` REAL_LE_NEGTOTAL) THENL
   [ALL_TAC,
    GEN_REWRITE_TAC (RAND_CONV ∘ LAND_CONV) [GSYM REAL_ABS_NEG]] THEN
  (DISJ_CASES_TAC (SPEC hol!`y:real` REAL_LE_NEGTOTAL) THENL
    [ALL_TAC,
     GEN_REWRITE_TAC (RAND_CONV ∘ RAND_CONV) [GSYM REAL_ABS_NEG]]) THEN
  ASSUM_LIST (MP_TAC ∘ MATCH_MP REAL_LE_MUL ∘ LIST_CONJ ∘ List.reverse) THEN
  REWRITE_TAC [REAL_MUL_LNEG, REAL_MUL_RNEG, REAL_NEG_NEG] THEN DISCH_TAC THENL
   [ALL_TAC,
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_ABS_NEG],
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_ABS_NEG],
    ALL_TAC] THEN
  ASM_REWRITE_TAC [real_abs, REAL_MUL_LNEG, REAL_MUL_RNEG, REAL_NEG_NEG])

hol_thm REAL_POW_LE := prove
 (hol!`!x n. &0 <= x ==> &0 <= x pow n`,
  REPEAT STRIP_TAC THEN SPEC_TAC (hol!`n:num`,hol!`n:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC [real_pow, REAL_POS] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC [])

hol_thm REAL_POW_LT := prove
 (hol!`!x n. &0 < x ==> &0 < x pow n`,
  REPEAT STRIP_TAC THEN SPEC_TAC (hol!`n:num`,hol!`n:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC [real_pow, REAL_LT_01] THEN
  MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC [])

hol_thm REAL_ABS_POW := prove
 (hol!`!x n. abs(x pow n) = abs(x) pow n`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC [real_pow, REAL_ABS_NUM, REAL_ABS_MUL])

hol_thm REAL_LE_LMUL := prove
 (hol!`!x y z. &0 <= x /\ y <= z ==> x * y <= x * z`,
  ONCE_REWRITE_TAC [REAL_ARITH hol!`x <= y <=> &0 <= y - x`] THEN
  REWRITE_TAC [GSYM REAL_SUB_LDISTRIB, REAL_SUB_RZERO, REAL_LE_MUL])

hol_thm REAL_LE_RMUL := prove
 (hol!`!x y z. x <= y /\ &0 <= z ==> x * z <= y * z`,
  MESON_TAC [REAL_MUL_SYM, REAL_LE_LMUL])

hol_thm REAL_LT_LMUL := prove
 (hol!`!x y z. &0 < x /\ y < z ==> x * y < x * z`,
  ONCE_REWRITE_TAC [REAL_ARITH hol!`x < y <=> &0 < y - x`] THEN
  REWRITE_TAC [GSYM REAL_SUB_LDISTRIB, REAL_SUB_RZERO, REAL_LT_MUL])

hol_thm REAL_LT_RMUL := prove
 (hol!`!x y z. x < y /\ &0 < z ==> x * z < y * z`,
  MESON_TAC [REAL_MUL_SYM, REAL_LT_LMUL])

hol_thm REAL_EQ_MUL_LCANCEL := prove
 (hol!`!x y z. (x * y = x * z) <=> (x = &0) \/ (y = z)`,
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC [REAL_ARITH hol!`(x = y) <=> (x - y = &0)`] THEN
  REWRITE_TAC [GSYM REAL_SUB_LDISTRIB, REAL_ENTIRE, REAL_SUB_RZERO])

hol_thm REAL_EQ_MUL_RCANCEL := prove
 (hol!`!x y z. (x * z = y * z) <=> (x = y) \/ (z = &0)`,
  SMT_TAC [REAL_EQ_MUL_LCANCEL, REAL_MUL_SYM])

hol_thm REAL_MUL_LINV_UNIQ := prove
 (hol!`!x y. (x * y = &1) ==> (inv(y) = x)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC hol!`y = &0` THEN
  ASM_REWRITE_TAC [REAL_MUL_RZERO, REAL_OF_NUM_EQ, ARITH_EQ] THEN
  FIRST_ASSUM (SUBST1_TAC ∘ SYM ∘ MATCH_MP REAL_MUL_LINV) THEN
  ASM_REWRITE_TAC [REAL_EQ_MUL_RCANCEL] THEN
  DISCH_THEN (ACCEPT_TAC ∘ SYM))

hol_thm REAL_MUL_RINV_UNIQ := prove
 (hol!`!x y. (x * y = &1) ==> (inv(x) = y)`,
  ONCE_REWRITE_TAC [REAL_MUL_SYM] THEN
  MATCH_ACCEPT_TAC REAL_MUL_LINV_UNIQ)

hol_thm REAL_INV_INV := prove
 (hol!`!x. inv(inv x) = x`,
  SMT_TAC [REAL_INV_0, REAL_MUL_LINV, REAL_MUL_RINV_UNIQ])

hol_thm REAL_EQ_INV2 := prove
 (hol!`!x y. inv(x) = inv(y) <=> x = y`,
  MESON_TAC [REAL_INV_INV])

hol_thm REAL_INV_EQ_0 := prove
 (hol!`!x. inv(x) = &0 <=> x = &0`,
  GEN_TAC THEN EQ_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC [REAL_INV_0] THEN
  ONCE_REWRITE_TAC [GSYM REAL_INV_INV] THEN ASM_REWRITE_TAC [REAL_INV_0])

hol_thm REAL_LT_INV := prove
 (hol!`!x. &0 < x ==> &0 < inv(x)`,
  GEN_TAC THEN
  REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC (SPEC hol!`inv(x)` REAL_LT_NEGTOTAL) THEN
  ASM_REWRITE_TAC [] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE [REAL_INV_EQ_0]) THEN ASM_REWRITE_TAC [],
    DISCH_TAC THEN SUBGOAL_THEN hol!`&0 < --(inv x) * x` MP_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC [],
      REWRITE_TAC [REAL_MUL_LNEG]]] THEN
  SUBGOAL_THEN hol!`inv(x) * x = &1` SUBST1_TAC THENL
   [MATCH_MP_TAC REAL_MUL_LINV THEN
    UNDISCH_TAC hol!`&0 < x` THEN REAL_ARITH_TAC,
    REWRITE_TAC [REAL_LT_RNEG, REAL_ADD_LID, REAL_OF_NUM_LT, ARITH]])

hol_thm REAL_LT_INV_EQ := prove
 (hol!`!x. &0 < inv x <=> &0 < x`,
  SMT_TAC [REAL_INV_INV, REAL_LT_INV])

hol_thm REAL_INV_NEG := prove
 (hol!`!x. inv(--x) = --(inv x)`,
  GEN_TAC THEN ASM_CASES_TAC hol!`x = &0` THEN
  ASM_REWRITE_TAC [REAL_NEG_0, REAL_INV_0] THEN
  MATCH_MP_TAC REAL_MUL_LINV_UNIQ THEN
  REWRITE_TAC [REAL_MUL_LNEG, REAL_MUL_RNEG, REAL_NEG_NEG] THEN
  MATCH_MP_TAC REAL_MUL_LINV THEN ASM_REWRITE_TAC [])

hol_thm REAL_LE_INV_EQ := prove
 (hol!`!x. &0 <= inv x <=> &0 <= x`,
  REWRITE_TAC [REAL_LE_LT, REAL_LT_INV_EQ, REAL_INV_EQ_0] THEN
  MESON_TAC [REAL_INV_EQ_0])

hol_thm REAL_LE_INV := prove
 (hol!`!x. &0 <= x ==> &0 <= inv(x)`,
  REWRITE_TAC [REAL_LE_INV_EQ])

hol_thm REAL_MUL_RINV := prove
 (hol!`!x. ~(x = &0) ==> (x * inv(x) = &1)`,
  ONCE_REWRITE_TAC [REAL_MUL_SYM] THEN
  REWRITE_TAC [REAL_MUL_LINV])

hol_thm REAL_INV_1 := prove
 (hol!`inv(&1) = &1`,
  MATCH_MP_TAC REAL_MUL_RINV_UNIQ THEN
  REWRITE_TAC [REAL_MUL_LID])

hol_thm REAL_INV_EQ_1 := prove
 (hol!`!x. inv(x) = &1 <=> x = &1`,
  MESON_TAC [REAL_INV_INV, REAL_INV_1])

hol_thm REAL_DIV_1 := prove
 (hol!`!x. x / &1 = x`,
  REWRITE_TAC [real_div, REAL_INV_1, REAL_MUL_RID])

hol_thm REAL_DIV_REFL := prove
 (hol!`!x. ~(x = &0) ==> (x / x = &1)`,
  GEN_TAC THEN REWRITE_TAC [real_div, REAL_MUL_RINV])

hol_thm REAL_DIV_RMUL := prove
 (hol!`!x y. ~(y = &0) ==> ((x / y) * y = x)`,
  SIMP_TAC [real_div, GSYM REAL_MUL_ASSOC, REAL_MUL_LINV, REAL_MUL_RID])

hol_thm REAL_DIV_LMUL := prove
 (hol!`!x y. ~(y = &0) ==> (y * (x / y) = x)`,
  ONCE_REWRITE_TAC [REAL_MUL_SYM] THEN REWRITE_TAC [REAL_DIV_RMUL])

hol_thm REAL_DIV_EQ_1 := prove
 (hol!`!x y:real. x / y = &1 <=> x = y /\ ~(x = &0) /\ ~(y = &0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC [real_div] THEN
  ASM_CASES_TAC hol!`x = &0` THEN ASM_REWRITE_TAC [REAL_MUL_LZERO] THEN
  ASM_CASES_TAC hol!`y = &0` THEN ASM_REWRITE_TAC [REAL_INV_0, REAL_MUL_RZERO] THEN
  REWRITE_TAC [REAL_OF_NUM_EQ, ARITH] THEN
  EQ_TAC THEN ASM_SIMP_TAC [GSYM real_div, REAL_DIV_REFL] THEN
  DISCH_THEN (MP_TAC ∘ AP_TERM hol!`( * ) (y:real)`) THEN
  ASM_SIMP_TAC [REAL_DIV_LMUL, REAL_MUL_RID])

hol_thm REAL_ABS_INV := prove
 (hol!`!x. abs(inv x) = inv(abs x)`,
  GEN_TAC THEN CONV_TAC SYM_CONV THEN
  ASM_CASES_TAC hol!`x = &0` THEN ASM_REWRITE_TAC [REAL_INV_0, REAL_ABS_0] THEN
  MATCH_MP_TAC REAL_MUL_RINV_UNIQ THEN
  REWRITE_TAC [GSYM REAL_ABS_MUL] THEN
  POP_ASSUM (SUBST1_TAC ∘ MATCH_MP REAL_MUL_RINV) THEN
  REWRITE_TAC [REAL_ABS_1])

hol_thm REAL_ABS_DIV := prove
 (hol!`!x y. abs(x / y) = abs(x) / abs(y)`,
  REWRITE_TAC [real_div, REAL_ABS_INV, REAL_ABS_MUL])

hol_thm REAL_INV_MUL := prove
 (hol!`!x y. inv(x * y) = inv(x) * inv(y)`,
  REPEAT GEN_TAC THEN
  MAP_EVERY ASM_CASES_TAC [hol!`x = &0`, hol!`y = &0`] THEN
  ASM_REWRITE_TAC [REAL_INV_0, REAL_MUL_LZERO, REAL_MUL_RZERO] THEN
  MATCH_MP_TAC REAL_MUL_LINV_UNIQ THEN
  ONCE_REWRITE_TAC [apply_conv (AC REAL_MUL_AC) hol!`(a * b) * (c * d) = (a * c) * (b * d)`] THEN
  EVERY_ASSUM (SUBST1_TAC ∘ MATCH_MP REAL_MUL_LINV) THEN
  REWRITE_TAC [REAL_MUL_LID])

hol_thm REAL_INV_DIV := prove
 (hol!`!x y. inv(x / y) = y / x`,
  REWRITE_TAC [real_div, REAL_INV_INV, REAL_INV_MUL] THEN
  MATCH_ACCEPT_TAC REAL_MUL_SYM)

hol_thm REAL_POW_MUL := prove
 (hol!`!x y n. (x * y) pow n = (x pow n) * (y pow n)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC [real_pow, REAL_MUL_LID, REAL_MUL_AC])

hol_thm REAL_POW_INV := prove
 (hol!`!x n. (inv x) pow n = inv(x pow n)`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC [real_pow, REAL_INV_1, REAL_INV_MUL])

hol_thm REAL_INV_POW := prove
 (hol!`!x n. inv(x pow n) = (inv x) pow n`,
  REWRITE_TAC [REAL_POW_INV])

hol_thm REAL_POW_DIV := prove
 (hol!`!x y n. (x / y) pow n = (x pow n) / (y pow n)`,
  REWRITE_TAC [real_div, REAL_POW_MUL, REAL_POW_INV])

hol_thm REAL_DIV_EQ_0 := prove
 (hol!`!x y. x / y = &0 <=> x = &0 \/ y = &0`,
  REWRITE_TAC [real_div, REAL_INV_EQ_0, REAL_ENTIRE])

hol_thm REAL_POW_ADD := prove
 (hol!`!x m n. x pow (m + n) = x pow m * x pow n`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC [ADD_CLAUSES, real_pow, REAL_MUL_LID, REAL_MUL_ASSOC])

hol_thm REAL_POW_NZ := prove
 (hol!`!x n. ~(x = &0) ==> ~(x pow n = &0)`,
  GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC [real_pow, REAL_OF_NUM_EQ, ARITH] THEN
  ASM_MESON_TAC [REAL_ENTIRE])

hol_thm REAL_POW_SUB := prove
 (hol!`!x m n. ~(x = &0) /\ m <= n ==> (x pow (n - m) = x pow n / x pow m)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC [LE_EXISTS] THEN
  DISCH_THEN (CHOOSE_THEN SUBST1_TAC) THEN
  REWRITE_TAC [ADD_SUB2] THEN REWRITE_TAC [REAL_POW_ADD] THEN
  REWRITE_TAC [real_div] THEN ONCE_REWRITE_TAC [REAL_MUL_SYM] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
  REWRITE_TAC [REAL_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_MUL_LINV THEN
  MATCH_MP_TAC REAL_POW_NZ THEN ASM_REWRITE_TAC [])

hol_thm REAL_LT_LCANCEL_IMP := prove
 (hol!`!x y z. &0 < x /\ x * y < x * z ==> y < z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (fun th => ASSUME_TAC (CONJUNCT1 th) THEN MP_TAC th) THEN DISCH_THEN
   (fun th => MP_TAC (do
      let (th1, th2) ← CONJ_PAIR (← th)
      CONJ (MATCH_MP REAL_LT_INV th1) th2)) THEN
  DISCH_THEN (MP_TAC ∘ MATCH_MP REAL_LT_LMUL) THEN
  POP_ASSUM (ASSUME_TAC ∘ MATCH_MP REAL_MUL_LINV ∘ MATCH_MP REAL_LT_IMP_NZ) THEN
  ASM_REWRITE_TAC [REAL_MUL_ASSOC, REAL_MUL_LID])

hol_thm REAL_LT_RCANCEL_IMP := prove
 (hol!`!x y z. &0 < z /\ x * z < y * z ==> x < y`,
  ONCE_REWRITE_TAC [REAL_MUL_SYM] THEN REWRITE_TAC [REAL_LT_LCANCEL_IMP])

hol_thm REAL_LE_LCANCEL_IMP := prove
 (hol!`!x y z. &0 < x /\ x * y <= x * z ==> y <= z`,
  REPEAT GEN_TAC THEN REWRITE_TAC [REAL_LE_LT, REAL_EQ_MUL_LCANCEL] THEN
  ASM_CASES_TAC hol!`x = &0` THEN ASM_REWRITE_TAC [REAL_LT_REFL] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC [] THEN DISJ1_TAC THEN
  MATCH_MP_TAC REAL_LT_LCANCEL_IMP THEN
  EXISTS_TAC hol!`x:real` THEN ASM_REWRITE_TAC [])

hol_thm REAL_LE_RCANCEL_IMP := prove
 (hol!`!x y z. &0 < z /\ x * z <= y * z ==> x <= y`,
  ONCE_REWRITE_TAC [REAL_MUL_SYM] THEN REWRITE_TAC [REAL_LE_LCANCEL_IMP])

hol_thm REAL_LE_RMUL_EQ := prove
 (hol!`!x y z. &0 < z ==> (x * z <= y * z <=> x <= y)`,
  MESON_TAC [REAL_LE_RMUL, REAL_LE_RCANCEL_IMP, REAL_LT_IMP_LE])

hol_thm REAL_LE_LMUL_EQ := prove
 (hol!`!x y z. &0 < z ==> (z * x <= z * y <=> x <= y)`,
  MESON_TAC [REAL_LE_RMUL_EQ, REAL_MUL_SYM])

hol_thm REAL_LT_RMUL_EQ := prove
 (hol!`!x y z. &0 < z ==> (x * z < y * z <=> x < y)`,
  SIMP_TAC [GSYM REAL_NOT_LE, REAL_LE_RMUL_EQ])

hol_thm REAL_LT_LMUL_EQ := prove
 (hol!`!x y z. &0 < z ==> (z * x < z * y <=> x < y)`,
  SIMP_TAC [GSYM REAL_NOT_LE, REAL_LE_LMUL_EQ])

hol_thm REAL_LE_MUL_EQ := prove
 (hol!`(!x y. &0 < x ==> (&0 <= x * y <=> &0 <= y)) /\
   (!x y. &0 < y ==> (&0 <= x * y <=> &0 <= x))`,
  MESON_TAC [REAL_LE_LMUL_EQ, REAL_LE_RMUL_EQ, REAL_MUL_LZERO, REAL_MUL_RZERO])

hol_thm REAL_LT_MUL_EQ := prove
 (hol!`(!x y. &0 < x ==> (&0 < x * y <=> &0 < y)) /\
   (!x y. &0 < y ==> (&0 < x * y <=> &0 < x))`,
  MESON_TAC [REAL_LT_LMUL_EQ, REAL_LT_RMUL_EQ, REAL_MUL_LZERO, REAL_MUL_RZERO])

hol_thm REAL_MUL_POS_LT := prove
 (hol!`!x y. &0 < x * y <=> &0 < x /\ &0 < y \/ x < &0 /\ y < &0`,
  REPEAT STRIP_TAC THEN
  STRIP_ASSUME_TAC (SPEC hol!`x:real` REAL_LT_NEGTOTAL) THEN
  STRIP_ASSUME_TAC (SPEC hol!`y:real` REAL_LT_NEGTOTAL) THEN
  ASM_REWRITE_TAC [REAL_MUL_LZERO, REAL_MUL_RZERO, REAL_LT_REFL] THEN
  ASSUM_LIST (MP_TAC ∘ MATCH_MP REAL_LT_MUL ∘ LIST_CONJ) THEN
  REPEAT (POP_ASSUM MP_TAC) THEN REAL_ARITH_TAC)

hol_thm REAL_MUL_POS_LE := prove
 (hol!`!x y. &0 <= x * y <=>
         x = &0 \/ y = &0 \/ &0 < x /\ &0 < y \/ x < &0 /\ y < &0`,
  REWRITE_TAC [REAL_ARITH hol!`&0 <= x <=> x = &0 \/ &0 < x`] THEN
  REWRITE_TAC [REAL_MUL_POS_LT, REAL_ENTIRE] THEN REAL_ARITH_TAC)

hol_thm REAL_LE_RDIV_EQ := prove
 (hol!`!x y z. &0 < z ==> (x <= y / z <=> x * z <= y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM (fun th =>
    GEN_REWRITE_TAC LAND_CONV [GSYM (MATCH_MP REAL_LE_RMUL_EQ th)]) THEN
  ASM_SIMP_TAC [real_div, GSYM REAL_MUL_ASSOC, REAL_MUL_LINV,
               REAL_MUL_RID, REAL_LT_IMP_NZ])

hol_thm REAL_LE_LDIV_EQ := prove
 (hol!`!x y z. &0 < z ==> (x / z <= y <=> x <= y * z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM (fun th =>
    GEN_REWRITE_TAC LAND_CONV [GSYM (MATCH_MP REAL_LE_RMUL_EQ th)]) THEN
  ASM_SIMP_TAC [real_div, GSYM REAL_MUL_ASSOC, REAL_MUL_LINV,
               REAL_MUL_RID, REAL_LT_IMP_NZ])

hol_thm REAL_LT_RDIV_EQ := prove
 (hol!`!x y z. &0 < z ==> (x < y / z <=> x * z < y)`,
  SIMP_TAC [GSYM REAL_NOT_LE, REAL_LE_LDIV_EQ])

hol_thm REAL_LT_LDIV_EQ := prove
 (hol!`!x y z. &0 < z ==> (x / z < y <=> x < y * z)`,
  SIMP_TAC [GSYM REAL_NOT_LE, REAL_LE_RDIV_EQ])

hol_thm REAL_EQ_RDIV_EQ := prove
 (hol!`!x y z. &0 < z ==> ((x = y / z) <=> (x * z = y))`,
  REWRITE_TAC [GSYM REAL_LE_ANTISYM] THEN
  SIMP_TAC [REAL_LE_RDIV_EQ, REAL_LE_LDIV_EQ])

hol_thm REAL_EQ_LDIV_EQ := prove
 (hol!`!x y z. &0 < z ==> ((x / z = y) <=> (x = y * z))`,
  REWRITE_TAC [GSYM REAL_LE_ANTISYM] THEN
  SIMP_TAC [REAL_LE_RDIV_EQ, REAL_LE_LDIV_EQ])

hol_thm REAL_LT_DIV2_EQ := prove
 (hol!`!x y z. &0 < z ==> (x / z < y / z <=> x < y)`,
  SIMP_TAC [real_div, REAL_LT_RMUL_EQ, REAL_LT_INV_EQ])

hol_thm REAL_LE_DIV2_EQ := prove
 (hol!`!x y z. &0 < z ==> (x / z <= y / z <=> x <= y)`,
  SIMP_TAC [real_div, REAL_LE_RMUL_EQ, REAL_LT_INV_EQ])

hol_thm REAL_MUL_2 := prove
 (hol!`!x. &2 * x = x + x`,
  REAL_ARITH_TAC)

hol_thm REAL_POW_EQ_0 := prove
 (hol!`!x n. (x pow n = &0) <=> (x = &0) /\ ~(n = 0)`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC [NOT_SUC, real_pow, REAL_ENTIRE] THENL
   [REAL_ARITH_TAC,
    CONV_TAC TAUT])

hol_thm REAL_LE_MUL2 := prove
 (hol!`!w x y z. &0 <= w /\ w <= x /\ &0 <= y /\ y <= z
             ==> w * y <= x * z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC hol!`w * z` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL, MATCH_MP_TAC REAL_LE_RMUL] THEN
  ASM_REWRITE_TAC [] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC hol!`y:real` THEN
  ASM_REWRITE_TAC [])

hol_thm REAL_LT_MUL2 := prove
 (hol!`!w x y z. &0 <= w /\ w < x /\ &0 <= y /\ y < z
             ==> w * y < x * z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC hol!`w * z` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL, MATCH_MP_TAC REAL_LT_RMUL] THEN
  ASM_REWRITE_TAC [] THENL
   [MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_REWRITE_TAC [],
    MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC hol!`y:real` THEN
    ASM_REWRITE_TAC []])

hol_thm REAL_LT_SQUARE := prove
 (hol!`!x. (&0 < x * x) <=> ~(x = &0)`,
  SMT_TAC [REAL_ENTIRE, REAL_LE_SQUARE, REAL_LT_LE])

hol_thm REAL_POW_1 := prove
 (hol!`!x. x pow 1 = x`,
  REWRITE_TAC [apply_conv num_CONV hol!`1`] THEN
  REWRITE_TAC [real_pow, REAL_MUL_RID])

hol_thm REAL_POW_ONE := prove
 (hol!`!n. &1 pow n = &1`,
  INDUCT_TAC THEN ASM_REWRITE_TAC [real_pow, REAL_MUL_LID])

hol_thm REAL_LT_INV2 := prove
 (hol!`!x y. &0 < x /\ x < y ==> inv(y) < inv(x)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LT_RCANCEL_IMP THEN
  EXISTS_TAC hol!`x * y` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN
    POP_ASSUM_LIST (MP_TAC ∘ LIST_CONJ) THEN REAL_ARITH_TAC,
    SUBGOAL_THEN hol!`(inv x * x = &1) /\ (inv y * y = &1)` ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_MUL_LINV THEN
      POP_ASSUM_LIST (MP_TAC ∘ LIST_CONJ) THEN REAL_ARITH_TAC,
      ASM_REWRITE_TAC [REAL_MUL_ASSOC, REAL_MUL_LID] THEN
      GEN_REWRITE_TAC (LAND_CONV ∘ LAND_CONV) [REAL_MUL_SYM] THEN
      ASM_REWRITE_TAC [GSYM REAL_MUL_ASSOC, REAL_MUL_RID]]])

hol_thm REAL_LE_INV2 := prove
 (hol!`!x y. &0 < x /\ x <= y ==> inv(y) <= inv(x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC [REAL_LE_LT] THEN
  ASM_CASES_TAC hol!`x:real = y` THEN ASM_REWRITE_TAC [] THEN
  STRIP_TAC THEN DISJ1_TAC THEN MATCH_MP_TAC REAL_LT_INV2 THEN
  ASM_REWRITE_TAC [])

hol_thm REAL_LT_LINV := prove
 (hol!`!x y. &0 < y /\ inv y < x ==> inv x < y`,
  SMT_TAC [REAL_INV_INV, REAL_LT_INV, REAL_LT_INV2])

hol_thm REAL_LT_RINV := prove
 (hol!`!x y. &0 < x /\ x < inv y ==> y < inv x`,
  SMT_TAC [REAL_INV_INV, REAL_LT_INV2])

hol_thm REAL_LE_LINV := prove
 (hol!`!x y. &0 < y /\ inv y <= x ==> inv x <= y`,
  SMT_TAC [REAL_INV_INV, REAL_LE_INV2, REAL_LT_INV])

hol_thm REAL_LE_RINV := prove
 (hol!`!x y. &0 < x /\ x <= inv y ==> y <= inv x`,
  SMT_TAC [REAL_INV_INV, REAL_LE_INV2])

hol_thm REAL_INV_LE_1 := prove
 (hol!`!x. &1 <= x ==> inv(x) <= &1`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC [GSYM REAL_INV_1] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC [REAL_LT_01])

hol_thm REAL_INV_1_LE := prove
 (hol!`!x. &0 < x /\ x <= &1 ==> &1 <= inv(x)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC [GSYM REAL_INV_1] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC [REAL_LT_01])

hol_thm REAL_INV_LT_1 := prove
 (hol!`!x. &1 < x ==> inv(x) < &1`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC [GSYM REAL_INV_1] THEN
  MATCH_MP_TAC REAL_LT_INV2 THEN ASM_REWRITE_TAC [REAL_LT_01])

hol_thm REAL_INV_1_LT := prove
 (hol!`!x. &0 < x /\ x < &1 ==> &1 < inv(x)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC [GSYM REAL_INV_1] THEN
  MATCH_MP_TAC REAL_LT_INV2 THEN ASM_REWRITE_TAC [REAL_LT_01])

hol_thm REAL_SUB_INV := prove
 (hol!`!x y. ~(x = &0) /\ ~(y = &0) ==> (inv(x) - inv(y) = (y - x) / (x * y))`,
  REWRITE_TAC [real_div, REAL_SUB_RDISTRIB, REAL_INV_MUL] THEN
  SIMP_TAC [REAL_MUL_ASSOC, REAL_MUL_RINV, REAL_MUL_LID] THEN
  REWRITE_TAC [GSYM REAL_MUL_ASSOC] THEN REWRITE_TAC [GSYM real_div] THEN
  SIMP_TAC [REAL_DIV_LMUL])

hol_thm REAL_DOWN := prove
 (hol!`!d. &0 < d ==> ?e. &0 < e /\ e < d`,
  GEN_TAC THEN DISCH_TAC THEN EXISTS_TAC hol!`d / &2` THEN
  ASSUME_TAC (REAL_ARITH hol!`&0 < &2`) THEN
  ASSUME_TAC (MATCH_MP REAL_MUL_LINV (REAL_ARITH hol!`~(&2 = &0)`)) THEN
  CONJ_TAC THEN MATCH_MP_TAC REAL_LT_RCANCEL_IMP THEN EXISTS_TAC hol!`&2` THEN
  ASM_REWRITE_TAC [real_div, GSYM REAL_MUL_ASSOC, REAL_MUL_RID] THEN
  UNDISCH_TAC hol!`&0 < d` THEN REAL_ARITH_TAC)

hol_thm REAL_DOWN2 := prove
 (hol!`!d1 d2. &0 < d1 /\ &0 < d2 ==> ?e. &0 < e /\ e < d1 /\ e < d2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISJ_CASES_TAC (SPECL [hol!`d1:real`, hol!`d2:real`] REAL_LE_TOTAL) THENL
   [MP_TAC (SPEC hol!`d1:real` REAL_DOWN),
    MP_TAC (SPEC hol!`d2:real` REAL_DOWN)] THEN
  ASM_REWRITE_TAC [] THEN
  DISCH_THEN (X_CHOOSE_THEN hol!`e:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC hol!`e:real` THEN
  POP_ASSUM_LIST (MP_TAC ∘ LIST_CONJ) THEN
  REAL_ARITH_TAC)

hol_thm REAL_POW_LE2 := prove
 (hol!`!n x y. &0 <= x /\ x <= y ==> x pow n <= y pow n`,
  INDUCT_TAC THEN REWRITE_TAC [real_pow, REAL_LE_REFL] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_REWRITE_TAC [] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN ASM_REWRITE_TAC [],
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []])

hol_thm REAL_POW_LE_1 := prove
 (hol!`!n x. &1 <= x ==> &1 <= x pow n`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [hol!`n:num`, hol!`&1`, hol!`x:real`] REAL_POW_LE2) THEN
  ASM_REWRITE_TAC [REAL_POW_ONE, REAL_POS])

hol_thm REAL_POW_1_LE := prove
 (hol!`!n x. &0 <= x /\ x <= &1 ==> x pow n <= &1`,
  SMT_TAC [REAL_POW_LE2, REAL_POW_ONE])

hol_thm REAL_POW_MONO := prove
 (hol!`!m n x. &1 <= x /\ m <= n ==> x pow m <= x pow n`,
  REPEAT GEN_TAC THEN REWRITE_TAC [LE_EXISTS] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN (X_CHOOSE_THEN hol!`d:num` SUBST1_TAC) THEN
  REWRITE_TAC [REAL_POW_ADD] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC hol!`&1` THEN
    REWRITE_TAC [REAL_OF_NUM_LE, ARITH] THEN
    MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC [],
    MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC []])

hol_thm REAL_POW_LT2 := prove
 (hol!`!n x y. ~(n = 0) /\ &0 <= x /\ x < y ==> x pow n < y pow n`,
  INDUCT_TAC THEN REWRITE_TAC [NOT_SUC, real_pow] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC hol!`n = 0` THEN ASM_REWRITE_TAC [real_pow, REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LT_MUL2 THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN ASM_REWRITE_TAC [],
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []])

hol_thm REAL_POW_LT_1 := prove
 (hol!`!n x. ~(n = 0) /\ &1 < x ==> &1 < x pow n`,
  SMT_TAC [REAL_POS, REAL_POW_LT2, REAL_POW_ONE])

hol_thm REAL_POW_1_LT := prove
 (hol!`!n x. ~(n = 0) /\ &0 <= x /\ x < &1 ==> x pow n < &1`,
  SMT_TAC [REAL_POW_LT2, REAL_POW_ONE])

hol_thm REAL_POW_MONO_LT := prove
 (hol!`!m n x. &1 < x /\ m < n ==> x pow m < x pow n`,
  REPEAT GEN_TAC THEN REWRITE_TAC [LT_EXISTS] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN (CHOOSE_THEN SUBST_ALL_TAC) THEN
  REWRITE_TAC [REAL_POW_ADD] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LT_LMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN
    MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC hol!`&1` THEN
    ASM_REWRITE_TAC [REAL_OF_NUM_LT, ARITH],
    SPEC_TAC (hol!`d:num`,hol!`d:num`) THEN
    INDUCT_TAC THEN ONCE_REWRITE_TAC [real_pow] THENL
     [ASM_REWRITE_TAC [real_pow, REAL_MUL_RID], ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LT_MUL2 THEN
    ASM_REWRITE_TAC [REAL_OF_NUM_LE, ARITH]])

hol_thm REAL_POW_POW := prove
 (hol!`!x m n. (x pow m) pow n = x pow (m * n)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC [real_pow, MULT_CLAUSES, REAL_POW_ADD])

hol_thm REAL_EQ_RCANCEL_IMP := prove
 (hol!`!x y z. ~(z = &0) /\ (x * z = y * z) ==> (x = y)`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC [GSYM REAL_SUB_0] THEN
  REWRITE_TAC [REAL_SUB_RZERO, GSYM REAL_SUB_RDISTRIB, REAL_ENTIRE] THEN
  CONV_TAC TAUT)

hol_thm REAL_EQ_LCANCEL_IMP := prove
 (hol!`!x y z. ~(z = &0) /\ (z * x = z * y) ==> (x = y)`,
  ONCE_REWRITE_TAC [REAL_MUL_SYM] THEN MATCH_ACCEPT_TAC REAL_EQ_RCANCEL_IMP)

hol_thm REAL_LT_DIV := prove
 (hol!`!x y. &0 < x /\ &0 < y ==> &0 < x / y`,
  SIMP_TAC [REAL_LT_MUL, REAL_LT_INV_EQ, real_div])

hol_thm REAL_LE_DIV := prove
 (hol!`!x y. &0 <= x /\ &0 <= y ==> &0 <= x / y`,
  SIMP_TAC [REAL_LE_MUL, REAL_LE_INV_EQ, real_div])

hol_thm REAL_DIV_POW2 := prove
 (hol!`!x m n. ~(x = &0)
           ==> (x pow m / x pow n = if n <= m then x pow (m - n)
                                    else inv(x pow (n - m)))`,
  SMT_TAC [LT_IMP_LE, NOT_LE, REAL_INV_DIV, REAL_POW_SUB])

hol_thm REAL_DIV_POW2_ALT := prove
 (hol!`!x m n. ~(x = &0)
           ==> (x pow m / x pow n = if n < m then x pow (m - n)
                                    else inv(x pow (n - m)))`,
  SMT_TAC [NOT_LE, REAL_DIV_POW2, REAL_INV_DIV, REAL_INV_INV])

hol_thm REAL_LT_POW2 := prove
 (hol!`!n. &0 < &2 pow n`,
  SIMP_TAC [REAL_POW_LT, REAL_OF_NUM_LT, ARITH])

hol_thm REAL_LE_POW2 := prove
 (hol!`!n. &1 <= &2 pow n`,
  GEN_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC hol!`&2 pow 0` THEN
  SIMP_TAC [REAL_POW_MONO, LE_0, REAL_OF_NUM_LE, ARITH] THEN
  REWRITE_TAC [real_pow, REAL_LE_REFL])

hol_thm REAL_POW2_ABS := prove
 (hol!`!x. abs(x) pow 2 = x pow 2`,
  GEN_TAC THEN REWRITE_TAC [real_abs] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC [REAL_POW_NEG, ARITH_EVEN])

hol_thm REAL_LE_SQUARE_ABS := prove
 (hol!`!x y. abs(x) <= abs(y) <=> x pow 2 <= y pow 2`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC [GSYM REAL_POW2_ABS] THEN
  MESON_TAC [REAL_POW_LE2, REAL_ABS_POS, apply_conv NUM_EQ_CONV hol!`2 = 0`,
            REAL_POW_LT2, REAL_NOT_LE])

hol_thm REAL_LT_SQUARE_ABS := prove
 (hol!`!x y. abs(x) < abs(y) <=> x pow 2 < y pow 2`,
  REWRITE_TAC [GSYM REAL_NOT_LE, REAL_LE_SQUARE_ABS])

hol_thm REAL_EQ_SQUARE_ABS := prove
 (hol!`!x y. abs x = abs y <=> x pow 2 = y pow 2`,
  REWRITE_TAC [GSYM REAL_LE_ANTISYM, REAL_LE_SQUARE_ABS])

hol_thm REAL_LE_POW_2 := prove
 (hol!`!x. &0 <= x pow 2`,
  REWRITE_TAC [REAL_POW_2, REAL_LE_SQUARE])

hol_thm REAL_LT_POW_2 := prove
 (hol!`!x. &0 < x pow 2 <=> ~(x = &0)`,
  REWRITE_TAC [REAL_LE_POW_2, REAL_ARITH hol!`&0 < x <=> &0 <= x /\ ~(x = &0)`] THEN
  REWRITE_TAC [REAL_POW_EQ_0, ARITH])

hol_thm REAL_SOS_EQ_0 := prove
 (hol!`!x y. x pow 2 + y pow 2 = &0 <=> x = &0 /\ y = &0`,
  REPEAT GEN_TAC THEN EQ_TAC THEN
  SIMP_TAC [REAL_POW_2, REAL_MUL_LZERO, REAL_ADD_LID] THEN
  DISCH_THEN (MP_TAC ∘ MATCH_MP (REAL_ARITH
   hol!`x + y = &0 ==> &0 <= x /\ &0 <= y ==> x = &0 /\ y = &0`)) THEN
  REWRITE_TAC [REAL_LE_SQUARE, REAL_ENTIRE])

hol_thm REAL_POW_ZERO := prove
 (hol!`!n. &0 pow n = if n = 0 then &1 else &0`,
  INDUCT_TAC THEN REWRITE_TAC [real_pow, NOT_SUC, REAL_MUL_LZERO])

hol_thm REAL_POW_MONO_INV := prove
 (hol!`!m n x. &0 <= x /\ x <= &1 /\ n <= m ==> x pow m <= x pow n`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC hol!`x = &0` THENL
   [ASM_REWRITE_TAC [REAL_POW_ZERO] THEN
    REPEAT (COND_CASES_TAC THEN REWRITE_TAC [REAL_POS, REAL_LE_REFL]) THEN
    UNDISCH_TAC hol!`n:num <= m` THEN ASM_REWRITE_TAC [LE],
    GEN_REWRITE_TAC BINOP_CONV [GSYM REAL_INV_INV] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN REWRITE_TAC [GSYM REAL_POW_INV] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN REWRITE_TAC [REAL_LT_INV_EQ],
      MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC [] THEN
      MATCH_MP_TAC REAL_INV_1_LE] THEN
    ASM_REWRITE_TAC [REAL_LT_LE]])

hol_thm REAL_POW_LE2_REV := prove
 (hol!`!n x y. ~(n = 0) /\ &0 <= y /\ x pow n <= y pow n ==> x <= y`,
  MESON_TAC [REAL_POW_LT2, REAL_NOT_LE])

hol_thm REAL_POW_LT2_REV := prove
 (hol!`!n x y. &0 <= y /\ x pow n < y pow n ==> x < y`,
  MESON_TAC [REAL_POW_LE2, REAL_NOT_LE])

hol_thm REAL_POW_EQ := prove
 (hol!`!n x y. ~(n = 0) /\ &0 <= x /\ &0 <= y /\ x pow n = y pow n ==> x = y`,
  REWRITE_TAC [GSYM REAL_LE_ANTISYM] THEN MESON_TAC [REAL_POW_LE2_REV])

hol_thm REAL_POW_EQ_ABS := prove
 (hol!`!n x y. ~(n = 0) /\ x pow n = y pow n ==> abs x = abs y`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_POW_EQ THEN EXISTS_TAC hol!`n:num` THEN
  ASM_REWRITE_TAC [REAL_ABS_POS, GSYM REAL_ABS_POW])

hol_thm REAL_POW_EQ_1_IMP := prove
 (hol!`!x n. ~(n = 0) /\ x pow n = &1 ==> abs(x) = &1`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_ABS_NUM] THEN
  MATCH_MP_TAC REAL_POW_EQ_ABS THEN EXISTS_TAC hol!`n:num` THEN
  ASM_REWRITE_TAC [REAL_POW_ONE])

hol_thm REAL_POW_EQ_1 := prove
 (hol!`!x n. x pow n = &1 <=> abs(x) = &1 /\ (x < &0 ==> EVEN(n)) \/ n = 0`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC hol!`n = 0` THEN ASM_REWRITE_TAC [real_pow] THEN
  ASM_CASES_TAC hol!`abs(x) = &1` THENL
   [ALL_TAC, ASM_MESON_TAC [REAL_POW_EQ_1_IMP]] THEN
  ASM_REWRITE_TAC [] THEN
  FIRST_X_ASSUM (DISJ_CASES_THEN SUBST1_TAC ∘ MATCH_MP (REAL_ARITH
   hol!`abs x = a ==> x = a \/ x = --a`)) THEN
  ASM_REWRITE_TAC [REAL_POW_NEG, REAL_POW_ONE] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC)

hol_thm REAL_POW_LT2_ODD := prove
 (hol!`!n x y. x < y /\ ODD n ==> x pow n < y pow n`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC hol!`n = 0` THEN
  ASM_REWRITE_TAC [ARITH] THEN STRIP_TAC THEN
  DISJ_CASES_TAC (SPEC hol!`y:real` REAL_LE_NEGTOTAL) THENL
   [DISJ_CASES_TAC (REAL_ARITH hol!`&0 <= x \/ &0 < --x`) THEN
    ASM_SIMP_TAC [REAL_POW_LT2] THEN
    SUBGOAL_THEN hol!`&0 < --x pow n /\ &0 <= y pow n` MP_TAC THENL
     [ASM_SIMP_TAC [REAL_POW_LE, REAL_POW_LT],
      ASM_REWRITE_TAC [REAL_POW_NEG, GSYM NOT_ODD] THEN REAL_ARITH_TAC],
    SUBGOAL_THEN hol!`--y pow n < --x pow n` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT2 THEN ASM_REWRITE_TAC [],
      ASM_REWRITE_TAC [REAL_POW_NEG, GSYM NOT_ODD]] THEN
    REPEAT (POP_ASSUM MP_TAC) THEN REAL_ARITH_TAC])

hol_thm REAL_POW_LE2_ODD := prove
 (hol!`!n x y. x <= y /\ ODD n ==> x pow n <= y pow n`,
  REWRITE_TAC [REAL_LE_LT] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC [REAL_POW_LT2_ODD])

hol_thm REAL_POW_LT2_ODD_EQ := prove
 (hol!`!n x y. ODD n ==> (x pow n < y pow n <=> x < y)`,
  MESON_TAC [REAL_POW_LT2_ODD, REAL_POW_LE2_ODD, REAL_NOT_LE])

hol_thm REAL_POW_LE2_ODD_EQ := prove
 (hol!`!n x y. ODD n ==> (x pow n <= y pow n <=> x <= y)`,
  MESON_TAC [REAL_POW_LT2_ODD, REAL_POW_LE2_ODD, REAL_NOT_LE])

hol_thm REAL_POW_EQ_ODD_EQ := prove
 (hol!`!n x y. ODD n ==> (x pow n = y pow n <=> x = y)`,
  SIMP_TAC [GSYM REAL_LE_ANTISYM, REAL_POW_LE2_ODD_EQ])

hol_thm REAL_POW_EQ_ODD := prove
 (hol!`!n x y. ODD n /\ x pow n = y pow n ==> x = y`,
  MESON_TAC [REAL_POW_EQ_ODD_EQ])

hol_thm REAL_POW_EQ_EQ := prove
 (hol!`!n x y. x pow n = y pow n <=>
           if EVEN n then n = 0 \/ abs x = abs y else x = y`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC hol!`n = 0` THEN
  ASM_REWRITE_TAC [real_pow, ARITH] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC [REAL_POW_EQ_ODD_EQ, GSYM NOT_EVEN] THEN
  EQ_TAC THENL [ASM_MESON_TAC [REAL_POW_EQ_ABS], ALL_TAC] THEN
  REWRITE_TAC [REAL_EQ_SQUARE_ABS] THEN DISCH_TAC THEN
  FIRST_X_ASSUM (X_CHOOSE_THEN hol!`m:num` SUBST1_TAC ∘
    REWRITE_RULE [EVEN_EXISTS]) THEN ASM_REWRITE_TAC [GSYM REAL_POW_POW])

hol_thm REAL_EVENPOW_ABS := prove
 (hol!`!x n. EVEN n ==> abs x pow n = x pow n`,
  SIMP_TAC [REAL_POW_EQ_EQ, REAL_ABS_ABS])

hol_thm REAL_OF_NUM_MOD := prove
 (hol!`!m n. &(m MOD n):real = &m - &(m DIV n) * &n`,
  REPEAT GEN_TAC THEN REWRITE_TAC [REAL_EQ_SUB_LADD] THEN
  REWRITE_TAC [REAL_OF_NUM_CLAUSES] THEN
  MESON_TAC [DIVISION_SIMP, ADD_SYM])

hol_thm REAL_OF_NUM_DIV := prove
 (hol!`!m n. &(m DIV n):real = &m / &n - &(m MOD n) / &n`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC hol!`n = 0` THENL
   [ASM_REWRITE_TAC [DIV_ZERO, real_div, REAL_INV_0, REAL_MUL_RZERO,
                    REAL_SUB_REFL],
    MATCH_MP_TAC REAL_EQ_LCANCEL_IMP THEN EXISTS_TAC hol!`&n:real` THEN
    ASM_SIMP_TAC [REAL_SUB_LDISTRIB, REAL_DIV_LMUL, REAL_OF_NUM_EQ] THEN
    REWRITE_TAC [REAL_OF_NUM_MOD] THEN REAL_ARITH_TAC])

/-! ### Bounds on convex combinations. -/

hol_thm REAL_CONVEX_BOUND2_LT := prove
 (hol!`!x y a u v. x < a /\ y < b /\ &0 <= u /\ &0 <= v /\ u + v = &1
               ==> u * x + v * y < u * a + v * b`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC hol!`u = &0` THENL
   [ASM_REWRITE_TAC [REAL_MUL_LZERO, REAL_ADD_LID] THEN REPEAT STRIP_TAC,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LTE_ADD2 THEN
    ASM_SIMP_TAC [REAL_LE_LMUL, REAL_LT_IMP_LE]] THEN
  MATCH_MP_TAC REAL_LT_LMUL THEN
  REPEAT (POP_ASSUM MP_TAC) THEN REAL_ARITH_TAC)

hol_thm REAL_CONVEX_BOUND2_LE := prove
 (hol!`!x y a u v. x <= a /\ y <= b /\ &0 <= u /\ &0 <= v /\ u + v = &1
               ==> u * x + v * y <= u * a + v * b`,
  SMT_TAC [REAL_LE_ADD2, REAL_LE_LMUL])

hol_thm REAL_CONVEX_BOUND_LT := prove
 (hol!`!x y a u v. x < a /\ y < a /\ &0 <= u /\ &0 <= v /\ (u + v = &1)
               ==> u * x + v * y < a`,
  MESON_TAC [REAL_CONVEX_BOUND2_LT, MESON [REAL_MUL_LID, REAL_ADD_RDISTRIB]
   hol!`u + v = &1 ==> u * a + v * a = a`])

hol_thm REAL_CONVEX_BOUND_LE := prove
 (hol!`!x y a u v. x <= a /\ y <= a /\ &0 <= u /\ &0 <= v /\ (u + v = &1)
               ==> u * x + v * y <= a`,
  MESON_TAC [REAL_CONVEX_BOUND2_LE, MESON [REAL_MUL_LID, REAL_ADD_RDISTRIB]
   hol!`u + v = &1 ==> u * a + v * a = a`])

hol_thm REAL_CONVEX_BOUND_GT := prove
 (hol!`!x y a u v.
        a < x /\ a < y /\ &0 <= u /\ &0 <= v /\ u + v = &1
        ==> a < u * x + v * y`,
  MESON_TAC [REAL_CONVEX_BOUND2_LT, MESON [REAL_MUL_LID, REAL_ADD_RDISTRIB]
   hol!`u + v = &1 ==> u * a + v * a = a`])

hol_thm REAL_CONVEX_BOUND_GE := prove
 (hol!`!x y a u v.
        a <= x /\ a <= y /\ &0 <= u /\ &0 <= v /\ u + v = &1
        ==> a <= u * x + v * y`,
  MESON_TAC [REAL_CONVEX_BOUND2_LE, MESON [REAL_MUL_LID, REAL_ADD_RDISTRIB]
   hol!`u + v = &1 ==> u * a + v * a = a`])

hol_thm REAL_CONVEX_BOUNDS_LE := prove
 (hol!`!x y a b u v.
        a <= x /\ x <= b /\ a <= y /\ y <= b /\
        &0 <= u /\ &0 <= v /\ u + v = &1
        ==> a <= u * x + v * y /\ u * x + v * y <= b`,
  MESON_TAC [REAL_CONVEX_BOUND2_LE, MESON [REAL_MUL_LID, REAL_ADD_RDISTRIB]
   hol!`u + v = &1 ==> u * a + v * a = a`])

hol_thm REAL_CONVEX_BOUNDS_LT := prove
 (hol!`!x y a b u v.
        a < x /\ x < b /\ a < y /\ y < b /\
        &0 <= u /\ &0 <= v /\ u + v = &1
        ==> a < u * x + v * y /\ u * x + v * y < b`,
  MESON_TAC [REAL_CONVEX_BOUND2_LT, MESON [REAL_MUL_LID, REAL_ADD_RDISTRIB]
   hol!`u + v = &1 ==> u * a + v * a = a`])

/-! ### Some basic forms of the Archimedian property. -/

hol_thm REAL_ARCH_SIMPLE.lemma := prove (hol!`(!x. (?n. x = &n) ==> P x) <=> !n. P(&n)`,MESON_TAC [])

hol_thm REAL_ARCH_SIMPLE := prove
 (hol!`!x. ?n. x <= &n`,
  MP_TAC (SPEC hol!`\y. ?n. y = &n` REAL_COMPLETE) THEN REWRITE_TAC [REAL_ARCH_SIMPLE.lemma] THEN
  MESON_TAC [REAL_LE_SUB_LADD, REAL_OF_NUM_ADD, REAL_LE_TOTAL,
            REAL_ARITH hol!`~(M <= M - &1)`])

hol_thm REAL_ARCH_LT := prove
 (hol!`!x. ?n. x < &n`,
  MESON_TAC [REAL_ARCH_SIMPLE, REAL_OF_NUM_ADD,
            REAL_ARITH hol!`x <= n ==> x < n + &1`])

hol_thm REAL_ARCH := prove
 (hol!`!x. &0 < x ==> !y. ?n. y < &n * x`,
  MESON_TAC [REAL_ARCH_LT, REAL_LT_LDIV_EQ])

hol_thm REAL_ARCH_INV := prove
 (hol!`!e. &0 < e <=> ?n. ~(n = 0) /\ &0 < inv(&n) /\ inv(&n) < e`,
  GEN_TAC THEN EQ_TAC THENL [ALL_TAC, MESON_TAC [REAL_LT_TRANS]] THEN
  DISCH_TAC THEN MP_TAC (SPEC hol!`inv(e)` REAL_ARCH_LT) THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  ASM_MESON_TAC [REAL_LT_INV2, REAL_INV_INV, REAL_LT_INV_EQ, REAL_LT_TRANS,
                REAL_LT_ANTISYM])

hol_thm REAL_POW_LBOUND := prove
 (hol!`!x n. &0 <= x ==> &1 + &n * x <= (&1 + x) pow n`,
  GEN_TAC THEN REWRITE_TAC [RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  INDUCT_TAC THEN
  REWRITE_TAC [real_pow, REAL_MUL_LZERO, REAL_ADD_RID, REAL_LE_REFL] THEN
  REWRITE_TAC [GSYM REAL_OF_NUM_SUC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC hol!`(&1 + x) * (&1 + &n * x)` THEN
  ASM_SIMP_TAC [REAL_LE_LMUL, REAL_ARITH hol!`&0 <= x ==> &0 <= &1 + x`] THEN
  ASM_SIMP_TAC [REAL_LE_MUL, REAL_POS, REAL_ARITH
   hol!`&1 + (n + &1) * x <= (&1 + x) * (&1 + n * x) <=> &0 <= n * x * x`])

hol_thm REAL_ARCH_POW := prove
 (hol!`!x y. &1 < x ==> ?n. y < x pow n`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPEC hol!`x - &1` REAL_ARCH) THEN ASM_REWRITE_TAC [REAL_SUB_LT] THEN
  DISCH_THEN (MP_TAC ∘ SPEC hol!`y:real`) THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC hol!`n:num` THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LTE_TRANS THEN
  EXISTS_TAC hol!`&1 + &n * (x - &1)` THEN
  ASM_SIMP_TAC [REAL_ARITH hol!`x < y ==> x < &1 + y`] THEN
  ASM_MESON_TAC [REAL_POW_LBOUND, REAL_SUB_ADD2, REAL_ARITH
    hol!`&1 < x ==> &0 <= x - &1`])

hol_thm REAL_ARCH_POW2 := prove
 (hol!`!x. ?n. x < &2 pow n`,
  SIMP_TAC [REAL_ARCH_POW, REAL_OF_NUM_LT, ARITH])

hol_thm REAL_ARCH_POW_INV := prove
 (hol!`!x y. &0 < y /\ x < &1 ==> ?n. x pow n < y`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC hol!`&0 < x` THENL
   [ALL_TAC, ASM_MESON_TAC [REAL_POW_1, REAL_LET_TRANS, REAL_NOT_LT]] THEN
  SUBGOAL_THEN hol!`inv(&1) < inv(x)` MP_TAC THENL
   [ASM_SIMP_TAC [REAL_LT_INV2], REWRITE_TAC [REAL_INV_1]] THEN
  DISCH_THEN (MP_TAC ∘ SPEC hol!`inv(y)` ∘ MATCH_MP REAL_ARCH_POW) THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN DISCH_TAC THEN
  GEN_REWRITE_TAC BINOP_CONV [GSYM REAL_INV_INV] THEN
  ASM_SIMP_TAC [GSYM REAL_POW_INV, REAL_LT_INV, REAL_LT_INV2])

/-! ### The sign of a real number, as a real number. -/

hol_thm real_sgn := new_definition
 hol!`(real_sgn:real->real) x =
        if &0 < x then &1 else if x < &0 then -- &1 else &0`

hol_thm REAL_SGN_0 := prove
 (hol!`real_sgn(&0) = &0`,
  REWRITE_TAC [real_sgn] THEN REAL_ARITH_TAC)

hol_thm REAL_SGN_NEG := prove
 (hol!`!x. real_sgn(--x) = --(real_sgn x)`,
  REWRITE_TAC [real_sgn] THEN REAL_ARITH_TAC)

hol_thm REAL_SGN_ABS := prove
 (hol!`!x. real_sgn(x) * abs(x) = x`,
  REWRITE_TAC [real_sgn] THEN REAL_ARITH_TAC)

hol_thm REAL_SGN_ABS_ALT := prove
 (hol!`!x. real_sgn x * x = abs x`,
  GEN_TAC THEN REWRITE_TAC [real_sgn] THEN REAL_ARITH_TAC)

hol_thm REAL_EQ_SGN_ABS := prove
 (hol!`!x y:real. x = y <=> real_sgn x = real_sgn y /\ abs x = abs y`,
  MESON_TAC [REAL_SGN_ABS])

hol_thm REAL_ABS_SGN := prove
 (hol!`!x. abs(real_sgn x) = real_sgn(abs x)`,
  REWRITE_TAC [real_sgn] THEN REAL_ARITH_TAC)

hol_thm REAL_SGN := prove
 (hol!`!x. real_sgn x = x / abs x`,
  GEN_TAC THEN ASM_CASES_TAC hol!`x = &0` THENL
   [ASM_REWRITE_TAC [real_div, REAL_MUL_LZERO, REAL_SGN_0],
    GEN_REWRITE_TAC (RAND_CONV ∘ LAND_CONV) [GSYM REAL_SGN_ABS] THEN
    ASM_SIMP_TAC [real_div, GSYM REAL_MUL_ASSOC, REAL_ABS_ZERO,
                 REAL_MUL_RINV, REAL_MUL_RID]])

hol_thm REAL_SGN_MUL := prove
 (hol!`!x y. real_sgn(x * y) = real_sgn(x) * real_sgn(y)`,
  REWRITE_TAC [REAL_SGN, REAL_ABS_MUL, real_div, REAL_INV_MUL] THEN
  REAL_ARITH_TAC)

hol_thm REAL_SGN_INV := prove
 (hol!`!x. real_sgn(inv x) = real_sgn x`,
  REWRITE_TAC [real_sgn, REAL_LT_INV_EQ, GSYM REAL_INV_NEG,
              REAL_ARITH hol!`x < &0 <=> &0 < --x`])

hol_thm REAL_SGN_DIV := prove
 (hol!`!x y. real_sgn(x / y) = real_sgn(x) / real_sgn(y)`,
  REWRITE_TAC [REAL_SGN, REAL_ABS_DIV] THEN
  REWRITE_TAC [real_div, REAL_INV_MUL, REAL_INV_INV] THEN
  REAL_ARITH_TAC)

hol_thm REAL_SGN_EQ := prove
 (hol!`(!x. real_sgn x = &0 <=> x = &0) /\
   (!x. real_sgn x = &1 <=> x > &0) /\
   (!x. real_sgn x = -- &1 <=> x < &0)`,
  REWRITE_TAC [real_sgn] THEN REAL_ARITH_TAC)

hol_thm REAL_SGN_CASES := prove
 (hol!`!x. real_sgn x = &0 \/ real_sgn x = &1 \/ real_sgn x = -- &1`,
  REWRITE_TAC [real_sgn] THEN MESON_TAC [])

hol_thm REAL_SGN_INEQS := prove
 (hol!`(!x. &0 <= real_sgn x <=> &0 <= x) /\
   (!x. &0 < real_sgn x <=> &0 < x) /\
   (!x. &0 >= real_sgn x <=> &0 >= x) /\
   (!x. &0 > real_sgn x <=> &0 > x) /\
   (!x. &0 = real_sgn x <=> &0 = x) /\
   (!x. real_sgn x <= &0 <=> x <= &0) /\
   (!x. real_sgn x < &0 <=> x < &0) /\
   (!x. real_sgn x >= &0 <=> x >= &0) /\
   (!x. real_sgn x > &0 <=> x > &0) /\
   (!x. real_sgn x = &0 <=> x = &0)`,
  REWRITE_TAC [real_sgn] THEN REAL_ARITH_TAC)

hol_thm REAL_SGN_POW := prove
 (hol!`!x n. real_sgn(x pow n) = real_sgn(x) pow n`,
  GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC [REAL_SGN_MUL, real_pow] THEN
  REWRITE_TAC [real_sgn, REAL_LT_01])

hol_thm REAL_SGN_POW_2 := prove
 (hol!`!x. real_sgn(x pow 2) = real_sgn(abs x)`,
  REWRITE_TAC [real_sgn] THEN
  SIMP_TAC [GSYM REAL_NOT_LE, REAL_ABS_POS, REAL_LE_POW_2,
           REAL_ARITH hol!`&0 <= x ==> (x <= &0 <=> x = &0)`] THEN
  REWRITE_TAC [REAL_POW_EQ_0, REAL_ABS_ZERO, ARITH])

hol_thm REAL_SGN_REAL_SGN := prove
 (hol!`!x. real_sgn(real_sgn x) = real_sgn x`,
  REWRITE_TAC [real_sgn] THEN REAL_ARITH_TAC)

hol_thm REAL_INV_SGN := prove
 (hol!`!x. real_inv(real_sgn x) = real_sgn x`,
  GEN_TAC THEN REWRITE_TAC [real_sgn] THEN
  REPEAT COND_CASES_TAC THEN
  REWRITE_TAC [REAL_INV_0, REAL_INV_1, REAL_INV_NEG])

hol_thm REAL_SGN_EQ_INEQ := prove
 (hol!`!x y. real_sgn x = real_sgn y <=>
         x = y \/ abs(x - y) < max (abs x) (abs y)`,
  REWRITE_TAC [real_sgn] THEN REAL_ARITH_TAC)

hol_thm REAL_SGNS_EQ := prove
 (hol!`!x y. real_sgn x = real_sgn y <=>
         (x = &0 <=> y = &0) /\
         (x > &0 <=> y > &0) /\
         (x < &0 <=> y < &0)`,
  REWRITE_TAC [real_sgn] THEN REAL_ARITH_TAC)

hol_thm REAL_SGNS_EQ_ALT := prove
 (hol!`!x y. real_sgn x = real_sgn y <=>
         (x = &0 ==> y = &0) /\
         (x > &0 ==> y > &0) /\
         (x < &0 ==> y < &0)`,
  REWRITE_TAC [real_sgn] THEN REAL_ARITH_TAC)

/-! ### Useful "without loss of generality" lemmas. -/

hol_thm REAL_WLOG_LE := prove
 (hol!`(!x y. P x y <=> P y x) /\ (!x y. x <= y ==> P x y) ==> !x y. P x y`,
  MESON_TAC [REAL_LE_TOTAL])

hol_thm REAL_WLOG_LT := prove
 (hol!`(!x. P x x) /\ (!x y. P x y <=> P y x) /\ (!x y. x < y ==> P x y)
   ==> !x y. P x y`,
  MESON_TAC [REAL_LT_TOTAL])

hol_thm REAL_WLOG_LE_3 := prove
 (hol!`!P. (!x y z. P x y z ==> P y x z /\ P x z y) /\
       (!x y z:real. x <= y /\ y <= z ==> P x y z)
       ==> !x y z. P x y z`,
  SMT_TAC [REAL_LE_TOTAL])

/-! ### Square roots. The existence derivation is laborious but independent of
any analytic or topological machinery, just using completeness directly.
We totalize by making sqrt(-x) = -sqrt(x), which looks rather unnatural
but allows many convenient properties to be used without sideconditions. -/

hol_thm sqrt := new_definition
 hol!`sqrt(x) = @y. real_sgn y = real_sgn x /\ y pow 2 = abs x`

hol_thm SQRT_UNIQUE := prove
 (hol!`!x y. &0 <= y /\ y pow 2 = x ==> sqrt(x) = y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC [sqrt] THEN MATCH_MP_TAC SELECT_UNIQUE THEN
  FIRST_X_ASSUM (SUBST1_TAC ∘ SYM) THEN
  REWRITE_TAC [REAL_SGN_POW_2, REAL_ABS_POW] THEN
  X_GEN_TAC hol!`z:real` THEN ASM_REWRITE_TAC [real_abs] THEN
  REWRITE_TAC [REAL_ENTIRE, REAL_SUB_0, REAL_ARITH
    hol!`x pow 2 = y pow 2 <=> (x - y) * (x - --y) = &0`] THEN
  REWRITE_TAC [real_sgn] THEN REPEAT (POP_ASSUM MP_TAC) THEN
  REAL_ARITH_TAC)

hol_thm POW_2_SQRT := prove
 (hol!`!x. &0 <= x ==> sqrt(x pow 2) = x`,
  MESON_TAC [SQRT_UNIQUE])

hol_thm SQRT_0 := prove
 (hol!`sqrt(&0) = &0`,
  MESON_TAC [SQRT_UNIQUE, REAL_POW_2, REAL_MUL_LZERO, REAL_POS])

hol_thm SQRT_1 := prove
 (hol!`sqrt(&1) = &1`,
   MESON_TAC [SQRT_UNIQUE, REAL_POW_2, REAL_MUL_LID, REAL_POS])

hol_thm POW_2_SQRT_ABS := prove
 (hol!`!x. sqrt(x pow 2) = abs(x)`,
  GEN_TAC THEN MATCH_MP_TAC SQRT_UNIQUE THEN
  REWRITE_TAC [REAL_ABS_POS, REAL_POW_2, GSYM REAL_ABS_MUL] THEN
  REWRITE_TAC [real_abs, REAL_LE_SQUARE])

hol_thm SQRT_WORKS_GEN.lemma := prove
 (hol!`!x y. x pow 2 < y ==> ?x'. x < x' /\ x' pow 2 < y`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC hol!`abs x + min (&1) ((y - x pow 2) / (&2 * abs x + &2))` THEN
  ASSUME_TAC (REAL_ARITH hol!`&0 < &2 * abs x + &1 /\ &0 < &2 * abs x + &2`) THEN
  ASM_SIMP_TAC [REAL_LT_DIV, REAL_SUB_LT, REAL_ARITH
    hol!`&0 < y ==> x < abs x + min (&1) y`] THEN
  REWRITE_TAC [REAL_ARITH hol!`(x + e) pow 2 = e * (&2 * x + e) + x pow 2`] THEN
  REWRITE_TAC [REAL_POW2_ABS, GSYM REAL_LT_SUB_LADD] THEN
  TRANS_TAC REAL_LET_TRANS
    hol!`(y - x pow 2) / (&2 * abs x + &2) * (&2 * abs x + &1)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC [REAL_LE_MIN, REAL_POS, REAL_MIN_LE, REAL_LE_REFL] THEN
    ASM_SIMP_TAC [REAL_LE_ADD, REAL_POS, REAL_LE_MUL, REAL_ABS_POS,
                 REAL_LT_IMP_LE, REAL_LT_DIV, REAL_SUB_LT, REAL_LE_MIN] THEN
    REWRITE_TAC [REAL_LE_LADD, REAL_MIN_LE, REAL_LE_REFL],
    SIMP_TAC [real_div, REAL_ARITH hol!`(a * inv b) * c = (a * c) * inv b`] THEN
    REWRITE_TAC [GSYM real_div] THEN
    ASM_SIMP_TAC [REAL_LT_LDIV_EQ, REAL_LT_LMUL_EQ, REAL_SUB_LT] THEN
    REAL_ARITH_TAC])

hol_thm SQRT_WORKS_GEN.lemma' := prove
 (hol!`!x y. &0 < x /\ &0 < y /\ y < x pow 2
         ==> ?x'. x' < x /\ &0 < x' /\ y < x' pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC (ISPECL [hol!`inv(abs x):real`, hol!`inv y:real`] SQRT_WORKS_GEN.lemma) THEN
  ASM_SIMP_TAC [REAL_POW_INV, REAL_POW2_ABS, REAL_LT_INV2] THEN
  REWRITE_TAC [GSYM REAL_ABS_INV] THEN
  DISCH_THEN (X_CHOOSE_THEN hol!`x':real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC hol!`inv x':real` THEN REWRITE_TAC [REAL_POW_INV] THEN
  REWRITE_TAC [REAL_LT_INV_EQ] THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_INV],
    CONJ_TAC THENL [REPEAT (POP_ASSUM MP_TAC) THEN REAL_ARITH_TAC,
    ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_INV_INV]] THEN
  MATCH_MP_TAC REAL_LT_INV2 THEN
  (CONJ_TAC THENL
    [ALL_TAC, REPEAT (POP_ASSUM MP_TAC) THEN REAL_ARITH_TAC]) THEN
  ASM_REWRITE_TAC [REAL_LT_INV_EQ, REAL_LT_POW_2] THEN
  REPEAT (POP_ASSUM MP_TAC) THEN REAL_ARITH_TAC)

hol_thm SQRT_WORKS_GEN.main_lemma := prove
 (hol!`!y. &0 < y ==> ?x. x pow 2 = y`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC ∘ MATCH_MP REAL_LT_IMP_NZ) THEN
  MP_TAC (ISPEC hol!`\x. &0 <= x /\ x pow 2 <= y` REAL_COMPLETE) THEN
  REWRITE_TAC [] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [EXISTS_TAC hol!`&0` THEN REPEAT (POP_ASSUM MP_TAC) THEN REAL_ARITH_TAC,
      ALL_TAC] THEN
    EXISTS_TAC hol!`y + &1` THEN X_GEN_TAC hol!`x:real` THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC [REAL_NOT_LE] THEN DISCH_TAC THEN
    TRANS_TAC REAL_LET_TRANS hol!`(y + &1) pow 2` THEN
    ASM_SIMP_TAC [GSYM REAL_LT_SQUARE_ABS, REAL_POW_LT, REAL_ARITH
     hol!`&0 < y /\ &0 < y pow 2 ==> y <= (y + &1) pow 2`] THEN
    REPEAT (POP_ASSUM MP_TAC) THEN REAL_ARITH_TAC,
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC hol!`s:real` THEN STRIP_TAC] THEN
  REWRITE_TAC [GSYM REAL_LE_ANTISYM, GSYM REAL_NOT_LT] THEN
  REPEAT STRIP_TAC THENL
   [MP_TAC (ISPECL [hol!`s:real`, hol!`y:real`] SQRT_WORKS_GEN.lemma') THEN
    ASM_REWRITE_TAC [NOT_IMP] THEN CONJ_TAC THENL
     [UNDISCH_TAC hol!`y:real < s pow 2` THEN
      ASM_CASES_TAC hol!`s = &0` THEN ASM_REWRITE_TAC [REAL_LT_LE] THEN
      REWRITE_TAC [REAL_POW_ZERO] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_REWRITE_TAC [REAL_NOT_LE] THEN
      STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC hol!`&0 < y` THEN REAL_ARITH_TAC,
      DISCH_THEN (X_CHOOSE_THEN hol!`z:real`
       (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)) THEN
      REWRITE_TAC [REAL_NOT_LT] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      X_GEN_TAC hol!`x:real` THEN
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM] THEN
      REWRITE_TAC [REAL_NOT_LE] THEN DISCH_TAC THEN
      TRANS_TAC REAL_LTE_TRANS hol!`(z:real) pow 2` THEN
      ASM_REWRITE_TAC [GSYM REAL_LE_SQUARE_ABS] THEN
      REPEAT (POP_ASSUM MP_TAC) THEN REAL_ARITH_TAC],
    MP_TAC (ISPECL [hol!`s:real`, hol!`y:real`] SQRT_WORKS_GEN.lemma) THEN ASM_REWRITE_TAC [] THEN
    DISCH_THEN (X_CHOOSE_THEN hol!`z:real`
     (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
    MATCH_MP_TAC (REAL_ARITH hol!`abs z <= s ==> s < z ==> F`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC [REAL_ABS_POS, REAL_POW2_ABS, REAL_LT_IMP_LE]])

hol_thm SQRT_WORKS_GEN := prove
 (hol!`!x. real_sgn(sqrt x) = real_sgn x /\ sqrt(x) pow 2 = abs x`,
  GEN_TAC THEN REWRITE_TAC [sqrt] THEN CONV_TAC SELECT_CONV THEN
  SUBGOAL_THEN hol!`!x. &0 < x ==> ?y. &0 < y /\ y pow 2 = x` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MP_TAC (SPEC hol!`x:real` SQRT_WORKS_GEN.main_lemma) THEN
    ASM_REWRITE_TAC [LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC hol!`y:real` THEN
    STRIP_TAC THEN EXISTS_TAC hol!`abs y:real` THEN
    ASM_REWRITE_TAC [REAL_POW2_ABS, GSYM REAL_ABS_NZ] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    REPEAT (POP_ASSUM MP_TAC) THEN REAL_ARITH_TAC,
    ASM_CASES_TAC hol!`x = &0` THEN
    ASM_REWRITE_TAC [REAL_SGN_0, REAL_SGN_EQ, UNWIND_THM2] THEN
    REWRITE_TAC [REAL_ABS_NUM, REAL_POW_ZERO, ARITH] THEN
    FIRST_X_ASSUM (MP_TAC ∘ SPEC hol!`abs x`) THEN
    ASM_REWRITE_TAC [GSYM REAL_ABS_NZ] THEN
    DISCH_THEN (X_CHOOSE_THEN hol!`y:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC hol!`real_sgn x * y` THEN
    ASM_REWRITE_TAC [REAL_POW_MUL, GSYM REAL_SGN_POW, REAL_SGN_POW_2] THEN
    REWRITE_TAC [REAL_SGN_MUL, REAL_SGN_REAL_SGN] THEN
    ASM_SIMP_TAC [real_sgn, REAL_ARITH hol!`&0 < abs x <=> ~(x = &0)`] THEN
    REWRITE_TAC [REAL_MUL_LID, REAL_MUL_RID]])

hol_thm SQRT_UNIQUE_GEN := prove
 (hol!`!x y. real_sgn y = real_sgn x /\ y pow 2 = abs x ==> sqrt x = y`,
  REPEAT GEN_TAC THEN
  MP_TAC (GSYM (SPEC hol!`x:real` SQRT_WORKS_GEN)) THEN
  SIMP_TAC [REAL_ENTIRE, REAL_SUB_0, REAL_ARITH
    hol!`x pow 2 = y pow 2 <=> (x:real - y) * (x - --y) = &0`] THEN
  DISCH_THEN (K ALL_TAC) THEN REWRITE_TAC [IMP_CONJ_ALT] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC [REAL_SGN_NEG] THEN
  SIMP_TAC [REAL_ARITH hol!`--x = x <=> x = &0`, REAL_SGN_EQ, REAL_NEG_0, SQRT_0])

hol_thm SQRT_NEG := prove
 (hol!`!x. sqrt(--x) = --sqrt(x)`,
  GEN_TAC THEN MATCH_MP_TAC SQRT_UNIQUE_GEN THEN
  REWRITE_TAC [REAL_SGN_NEG, REAL_POW_NEG, REAL_ABS_NEG, ARITH] THEN
  REWRITE_TAC [SQRT_WORKS_GEN])

hol_thm REAL_SGN_SQRT := prove
 (hol!`!x. real_sgn(sqrt x) = real_sgn x`,
  REWRITE_TAC [SQRT_WORKS_GEN])

hol_thm SQRT_WORKS := prove
 (hol!`!x. &0 <= x ==> &0 <= sqrt(x) /\ sqrt(x) pow 2 = x`,
  REPEAT STRIP_TAC THEN MP_TAC (SPEC hol!`x:real` SQRT_WORKS_GEN) THEN
  REWRITE_TAC [real_sgn] THEN REPEAT (POP_ASSUM MP_TAC) THEN REAL_ARITH_TAC)

hol_thm REAL_POS_EQ_SQUARE := prove
 (hol!`!x. &0 <= x <=> ?y. y pow 2 = x`,
  MESON_TAC [REAL_LE_POW_2, SQRT_WORKS])

hol_thm SQRT_POS_LE := prove
 (hol!`!x. &0 <= x ==> &0 <= sqrt(x)`,
  MESON_TAC [SQRT_WORKS])

hol_thm SQRT_POW_2 := prove
 (hol!`!x. &0 <= x ==> sqrt(x) pow 2 = x`,
  MESON_TAC [SQRT_WORKS])

hol_thm SQRT_POW2 := prove
 (hol!`!x. sqrt(x) pow 2 = x <=> &0 <= x`,
  MESON_TAC [REAL_POW_2, REAL_LE_SQUARE, SQRT_POW_2])

hol_thm SQRT_MUL := prove
 (hol!`!x y. sqrt(x * y) = sqrt x * sqrt y`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SQRT_UNIQUE_GEN THEN
  REWRITE_TAC [REAL_SGN_MUL, REAL_POW_MUL, SQRT_WORKS_GEN, REAL_ABS_MUL])

hol_thm SQRT_INV := prove
 (hol!`!x. sqrt (inv x) = inv(sqrt x)`,
  GEN_TAC THEN MATCH_MP_TAC SQRT_UNIQUE_GEN THEN
  REWRITE_TAC [REAL_SGN_INV, REAL_POW_INV, REAL_ABS_INV, SQRT_WORKS_GEN])

hol_thm SQRT_DIV := prove
 (hol!`!x y. sqrt (x / y) = sqrt x / sqrt y`,
  REWRITE_TAC [real_div, SQRT_MUL, SQRT_INV])

hol_thm SQRT_LT_0 := prove
 (hol!`!x. &0 < sqrt x <=> &0 < x`,
  REWRITE_TAC [GSYM real_gt, GSYM REAL_SGN_EQ, REAL_SGN_SQRT])

hol_thm SQRT_EQ_0 := prove
 (hol!`!x. sqrt x = &0 <=> x = &0`,
  ONCE_REWRITE_TAC [GSYM REAL_SGN_EQ] THEN REWRITE_TAC [REAL_SGN_SQRT])

hol_thm SQRT_LE_0 := prove
 (hol!`!x. &0 <= sqrt x <=> &0 <= x`,
  REWRITE_TAC [REAL_ARITH hol!`&0 <= x <=> &0 < x \/ x = &0`] THEN
  REWRITE_TAC [SQRT_LT_0, SQRT_EQ_0])

hol_thm REAL_ABS_SQRT := prove
 (hol!`!x. abs(sqrt x) = sqrt(abs x)`,
  GEN_TAC THEN REWRITE_TAC [real_abs, SQRT_LE_0] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC [SQRT_NEG])

hol_thm SQRT_MONO_LT := prove
 (hol!`!x y. x < y ==> sqrt(x) < sqrt(y)`,
  SUBGOAL_THEN hol!`!x y. &0 <= x /\ x < y ==> sqrt x < sqrt y` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_POW_LT2_REV THEN
    EXISTS_TAC hol!`2` THEN ASM_REWRITE_TAC [SQRT_WORKS_GEN, SQRT_LE_0] THEN
    REPEAT (POP_ASSUM MP_TAC) THEN REAL_ARITH_TAC,
    REPEAT STRIP_TAC THEN ASM_CASES_TAC hol!`&0 <= x` THEN ASM_SIMP_TAC [] THEN
    ASM_CASES_TAC hol!`&0 <= y` THENL
     [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC hol!`&0` THEN
      ASM_REWRITE_TAC [GSYM REAL_NOT_LE, SQRT_LE_0],
      FIRST_X_ASSUM (MP_TAC ∘ SPECL [hol!`--y:real`, hol!`--x:real`]) THEN
      REWRITE_TAC [SQRT_NEG] THEN REPEAT (POP_ASSUM MP_TAC) THEN REAL_ARITH_TAC]])

hol_thm SQRT_MONO_LE := prove
 (hol!`!x y. x <= y ==> sqrt(x) <= sqrt(y)`,
  MESON_TAC [REAL_LE_LT, SQRT_MONO_LT])

hol_thm SQRT_MONO_LT_EQ := prove
 (hol!`!x y. sqrt(x) < sqrt(y) <=> x < y`,
  MESON_TAC [REAL_NOT_LT, SQRT_MONO_LT, SQRT_MONO_LE])

hol_thm SQRT_MONO_LE_EQ := prove
 (hol!`!x y. sqrt(x) <= sqrt(y) <=> x <= y`,
  MESON_TAC [REAL_NOT_LT, SQRT_MONO_LT, SQRT_MONO_LE])

hol_thm SQRT_INJ := prove
 (hol!`!x y. sqrt(x) = sqrt(y) <=> x = y`,
  SIMP_TAC [GSYM REAL_LE_ANTISYM, SQRT_MONO_LE_EQ])

hol_thm SQRT_EQ_1 := prove
 (hol!`!x. sqrt x = &1 <=> x = &1`,
  MESON_TAC [SQRT_INJ, SQRT_1])

hol_thm SQRT_POS_LT := prove
 (hol!`!x. &0 < x ==> &0 < sqrt(x)`,
  MESON_TAC [REAL_LT_LE, SQRT_POS_LE, SQRT_EQ_0])

hol_thm REAL_LE_LSQRT := prove
 (hol!`!x y. &0 <= y /\ x <= y pow 2 ==> sqrt(x) <= y`,
  MESON_TAC [SQRT_MONO_LE, REAL_POW_LE, POW_2_SQRT])

hol_thm REAL_LE_RSQRT := prove
 (hol!`!x y. x pow 2 <= y ==> x <= sqrt(y)`,
  SMT_TAC [REAL_LE_TOTAL, SQRT_MONO_LE, SQRT_POS_LE, REAL_POW_2,
            REAL_LE_SQUARE, REAL_LE_TRANS, POW_2_SQRT])

hol_thm REAL_LT_LSQRT := prove
 (hol!`!x y. &0 <= y /\ x < y pow 2 ==> sqrt x < y`,
  MESON_TAC [SQRT_MONO_LT, REAL_POW_LE, POW_2_SQRT])

hol_thm REAL_LT_RSQRT := prove
 (hol!`!x y. x pow 2 < y ==> x < sqrt(y)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC (REAL_ARITH hol!`abs x < a ==> x < a`) THEN
  REWRITE_TAC [GSYM POW_2_SQRT_ABS] THEN MATCH_MP_TAC SQRT_MONO_LT THEN
  ASM_REWRITE_TAC [REAL_POW_2, REAL_LE_SQUARE])

hol_thm SQRT_EVEN_POW2 := prove
 (hol!`!n. EVEN n ==> (sqrt(&2 pow n) = &2 pow (n DIV 2))`,
  SIMP_TAC [EVEN_EXISTS, LEFT_IMP_EXISTS_THM, DIV_MULT, ARITH_EQ] THEN
  MESON_TAC [SQRT_UNIQUE, REAL_POW_POW, MULT_SYM, REAL_POW_LE, REAL_POS])

hol_thm REAL_DIV_SQRT := prove
 (hol!`!x. &0 <= x ==> x / sqrt(x) = sqrt(x)`,
  REWRITE_TAC [REAL_LE_LT] THEN REPEAT STRIP_TAC THENL
   [ALL_TAC, ASM_MESON_TAC [SQRT_0, real_div, REAL_MUL_LZERO]] THEN
  ASM_SIMP_TAC [REAL_EQ_LDIV_EQ, SQRT_POS_LT, GSYM REAL_POW_2] THEN
  ASM_SIMP_TAC [SQRT_POW_2, REAL_LT_IMP_LE])

hol_thm REAL_RSQRT_LE := prove
 (hol!`!x y. &0 <= x /\ &0 <= y /\ x <= sqrt y ==> x pow 2 <= y`,
  MESON_TAC [REAL_POW_LE2, SQRT_POW_2])

hol_thm REAL_LSQRT_LE := prove
 (hol!`!x y. &0 <= x /\ sqrt x <= y ==> x <= y pow 2`,
  MESON_TAC [REAL_POW_LE2, SQRT_POS_LE, REAL_LE_TRANS, SQRT_POW_2])

hol_thm REAL_SQRT_POW_2 := prove
 (hol!`!x. sqrt x pow 2 = abs x`,
  REWRITE_TAC [SQRT_WORKS_GEN])

hol_thm REAL_ABS_LE_SQRT_POS := prove
 (hol!`!x y. &0 <= x /\ &0 <= y ==> abs(sqrt x - sqrt y) <= sqrt(abs(x - y))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_RSQRT THEN
  REWRITE_TAC [REAL_POW_2] THEN
  TRANS_TAC REAL_LE_TRANS hol!`abs(sqrt x - sqrt y) * abs(sqrt x + sqrt y)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [REAL_ABS_POS] THEN
    MATCH_MP_TAC (REAL_ARITH
     hol!`&0 <= x /\ &0 <= y ==> abs(x - y) <= abs(x + y)`) THEN
    ASM_SIMP_TAC [SQRT_POS_LE],
    REWRITE_TAC [GSYM REAL_ABS_MUL, REAL_ARITH
     hol!`(x - y:real) * (x + y) = x pow 2 - y pow 2`] THEN
    ASM_SIMP_TAC [SQRT_POW_2, REAL_LE_REFL]])

hol_thm REAL_ABS_LE_SQRT := prove
 (hol!`!x y. abs(sqrt x - sqrt y) <= sqrt(&2 * abs(x - y))`,
  MATCH_MP_TAC REAL_WLOG_LE THEN
  CONJ_TAC THENL [REWRITE_TAC [REAL_ABS_SUB], ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [hol!`x:real`, hol!`y:real`] THEN DISCH_TAC THEN
  ASM_CASES_TAC hol!`&0 <= x` THENL
   [TRANS_TAC REAL_LE_TRANS hol!`sqrt(abs(x - y))` THEN
    REWRITE_TAC [SQRT_MONO_LE_EQ, REAL_ARITH hol!`abs x <= &2 * abs x`] THEN
    MATCH_MP_TAC REAL_ABS_LE_SQRT_POS THEN
    REPEAT (POP_ASSUM MP_TAC) THEN REAL_ARITH_TAC,
    ALL_TAC] THEN
  ASM_CASES_TAC hol!`&0 <= y` THENL
   [ALL_TAC,
    ONCE_REWRITE_TAC [REAL_ARITH hol!`abs(x - y) = abs(--x - --y)`] THEN
    REWRITE_TAC [GSYM SQRT_NEG] THEN
    TRANS_TAC REAL_LE_TRANS hol!`sqrt(abs(--x - --y))` THEN
    REWRITE_TAC [SQRT_MONO_LE_EQ, REAL_ARITH hol!`abs x <= &2 * abs x`] THEN
    MATCH_MP_TAC REAL_ABS_LE_SQRT_POS THEN
    REPEAT (POP_ASSUM MP_TAC) THEN REAL_ARITH_TAC] THEN
  ASM_SIMP_TAC [SQRT_LE_0, REAL_ARITH
   hol!`~(&0 <= x) /\ &0 <= y ==> abs(x - y) = y - x`] THEN
  MATCH_MP_TAC REAL_LE_RSQRT THEN
  MP_TAC (SPEC hol!`sqrt(--x) - sqrt y` REAL_LE_POW_2) THEN
  REWRITE_TAC [REAL_ARITH
   hol!`(x - y:real) pow 2 = (x pow 2 + y pow 2) - &2 * x * y`] THEN
  REWRITE_TAC [REAL_SQRT_POW_2] THEN REWRITE_TAC [SQRT_NEG, REAL_ABS_NEG] THEN
  REPEAT (POP_ASSUM MP_TAC) THEN REAL_ARITH_TAC)

hol_load loadRealMl

/-- Load everything up to `real.ml`. -/
def loadReal : HolM Unit := do
  loadRealarith
  loadRealMl

end HOL
