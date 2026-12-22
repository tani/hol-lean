import HOL.Proof.Lists
/-
Theory of real numbers: `realax.ml` of HOL Light (John Harrison, University of Cambridge Computer
Laboratory; copyright University of Cambridge 1998, John Harrison 1998-2007; see its LICENSE).

The positive reals are constructed as equivalence classes of nearly multiplicative functions
from natural numbers to natural numbers, and the reals as classes of pairs of positive reals.
All theorems of upstream's file are here, with its statements and proofs.
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq

/-! ### The main infix overloaded operations -/

hol_step parse_as_infix ("++", 16, "right")
hol_step parse_as_infix ("**", 20, "right")
hol_step parse_as_infix ("<<=", 12, "right")
hol_step parse_as_infix ("===", 10, "right")

hol_step parse_as_infix ("treal_mul", 20, "right")
hol_step parse_as_infix ("treal_add", 16, "right")
hol_step parse_as_infix ("treal_le", 12, "right")
hol_step parse_as_infix ("treal_eq", 10, "right")

hol_step do
  for (s, ty) in [
    ("+", hol!`:A->A->A`), ("-", hol!`:A->A->A`), ("*", hol!`:A->A->A`), ("/", hol!`:A->A->A`),
    ("<", hol!`:A->A->bool`), ("<=", hol!`:A->A->bool`),
    (">", hol!`:A->A->bool`), (">=", hol!`:A->A->bool`),
    ("--", hol!`:A->A`), ("pow", hol!`:A->num->A`), ("inv", hol!`:A->A`), ("abs", hol!`:A->A`),
    ("max", hol!`:A->A->A`), ("min", hol!`:A->A->A`), ("&", hol!`:num->A`)] do
    make_overloadable s (← ty)

hol_step do
  for (s, tm) in [
    ("+", hol!`(+):num->num->num`), ("-", hol!`(-):num->num->num`),
    ("*", hol!`(*):num->num->num`), ("<", hol!`(<):num->num->bool`),
    ("<=", hol!`(<=):num->num->bool`), (">", hol!`(>):num->num->bool`),
    (">=", hol!`(>=):num->num->bool`)] do
    overload_interface (s, ← tm)

def prioritize_num : HolM Unit := do prioritize_overload (← mk_type ("num", []))

/-- `funpow` for functions without effects -/
def funpow {α : Type} (n : Nat) (f : α → α) (x : α) : α := Nat.repeat f n x

/-! ### Absolute distance function on the naturals. -/

hol_thm dist := new_definition
  hol!`dist(m,n) = (m - n) + (n - m)`

/-! ### Some easy theorems. -/

hol_thm DIST_REFL := prove
 (hol!`!n. dist(n,n) = 0`,
  REWRITE_TAC [dist, SUB_REFL, ADD_CLAUSES])

hol_thm DIST_LZERO := prove
 (hol!`!n. dist(0,n) = n`,
  REWRITE_TAC [dist, SUB_0, ADD_CLAUSES])

hol_thm DIST_RZERO := prove
 (hol!`!n. dist(n,0) = n`,
  REWRITE_TAC [dist, SUB_0, ADD_CLAUSES])

hol_thm DIST_SYM := prove
 (hol!`!m n. dist(m,n) = dist(n,m)`,
  REWRITE_TAC [dist] THEN MATCH_ACCEPT_TAC ADD_SYM)

hol_thm DIST_LADD := prove
 (hol!`!m p n. dist(m + n,m + p) = dist(n,p)`,
  REWRITE_TAC [dist, SUB_ADD_LCANCEL])

hol_thm DIST_RADD := prove
 (hol!`!m p n. dist(m + p,n + p) = dist(m,n)`,
  REWRITE_TAC [dist, SUB_ADD_RCANCEL])

hol_thm DIST_LADD_0 := prove
 (hol!`!m n. dist(m + n,m) = n`,
  REWRITE_TAC [dist, ADD_SUB2, ADD_SUBR2, ADD_CLAUSES])

hol_thm DIST_RADD_0 := prove
 (hol!`!m n. dist(m,m + n) = n`,
  ONCE_REWRITE_TAC [DIST_SYM] THEN MATCH_ACCEPT_TAC DIST_LADD_0)

hol_thm DIST_LMUL := prove
 (hol!`!m n p. m * dist(n,p) = dist(m * n,m * p)`,
  REWRITE_TAC [dist, LEFT_ADD_DISTRIB, LEFT_SUB_DISTRIB])

hol_thm DIST_RMUL := prove
 (hol!`!m n p. dist(m,n) * p = dist(m * p,n * p)`,
  REWRITE_TAC [dist, RIGHT_ADD_DISTRIB, RIGHT_SUB_DISTRIB])

hol_thm DIST_EQ_0 := prove
 (hol!`!m n. (dist(m,n) = 0) <=> (m = n)`,
  REWRITE_TAC [dist, ADD_EQ_0, SUB_EQ_0, LE_ANTISYM])

/-! ### Simplifying theorem about the distance operation. -/

hol_thm DIST_ELIM_THM := prove
 (hol!`P(dist(x,y)) <=> !d. ((x = y + d) ==> P(d)) /\ ((y = x + d) ==> P(d))`,
  DISJ_CASES_TAC (SPECL [hol!`x:num`, hol!`y:num`] LE_CASES) THEN
  POP_ASSUM (X_CHOOSE_THEN hol!`e:num` SUBST1_TAC ∘ REWRITE_RULE [LE_EXISTS]) THEN
  REWRITE_TAC [dist, ADD_SUB, ADD_SUB2, ADD_SUBR, ADD_SUBR2] THEN
  REWRITE_TAC [ADD_CLAUSES, EQ_ADD_LCANCEL] THEN
  GEN_REWRITE_TAC (RAND_CONV ∘ ONCE_DEPTH_CONV) [EQ_SYM_EQ] THEN
  REWRITE_TAC [GSYM ADD_ASSOC, EQ_ADD_LCANCEL_0, ADD_EQ_0] THEN
  ASM_CASES_TAC hol!`e = 0` THEN ASM_REWRITE_TAC [] THEN
  EQ_TAC THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THEN
  FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [])

/-! ### Now some more theorems. -/

def DIST_ELIM_TAC : Tactic :=
  let conv := HIGHER_REWRITE_CONV [SUB_ELIM_THM, COND_ELIM_THM, DIST_ELIM_THM] false
  CONV_TAC conv THEN TRY GEN_TAC THEN CONJ_TAC THEN
  DISCH_THEN (fun th => SUBST_ALL_TAC th THEN
                       (do let (l, r) ← dest_eq (concl (← th))
                           if is_var l && !vfree_in l r then ALL_TAC
                           else ASSUME_TAC th))

def DIST_ELIM_TAC' : Tactic :=
  REPEAT STRIP_TAC THEN REPEAT DIST_ELIM_TAC THEN
  REWRITE_TAC [GSYM NOT_LT, LT_EXISTS] THEN
  DISCH_THEN (CHOOSE_THEN SUBST_ALL_TAC) THEN POP_ASSUM MP_TAC THEN
  CONV_TAC (LAND_CONV NUM_CANCEL_CONV) THEN
  REWRITE_TAC [ADD_CLAUSES, NOT_SUC]

hol_thm DIST_LE_CASES := prove
 (hol!`!m n p. dist(m,n) <= p <=> (m <= n + p) /\ (n <= m + p)`,
  REPEAT GEN_TAC THEN REPEAT DIST_ELIM_TAC THEN
  REWRITE_TAC [GSYM ADD_ASSOC, LE_ADD, LE_ADD_LCANCEL])
hol_thm DIST_ADDBOUND := prove
 (hol!`!m n. dist(m,n) <= m + n`,
  REPEAT GEN_TAC THEN DIST_ELIM_TAC THENL
   [ONCE_REWRITE_TAC [ADD_SYM], ALL_TAC] THEN
  REWRITE_TAC [ADD_ASSOC, LE_ADDR])
hol_thm (DIST_TRIANGLE, DIST_ADD2, DIST_ADD2_REV) := do
  let ths ← (CONJUNCTS ∘ prove)
   (hol!`(!m n p. dist(m,p) <= dist(m,n) + dist(n,p)) /\
     (!m n p q. dist(m + n,p + q) <= dist(m,p) + dist(n,q)) /\
     (!m n p q. dist(m,p) <= dist(m + n,p + q) + dist(n,q))`,
    DIST_ELIM_TAC')
  return (← el 0 ths, ← el 1 ths, ← el 2 ths)

hol_thm DIST_TRIANGLE_LE := prove
 (hol!`!m n p q. dist(m,n) + dist(n,p) <= q ==> dist(m,p) <= q`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC hol!`dist(m,n) + dist(n,p)` THEN ASM_REWRITE_TAC [DIST_TRIANGLE])

hol_thm DIST_TRIANGLES_LE := prove
 (hol!`!m n p q r s.
        dist(m,n) <= r /\ dist(p,q) <= s ==> dist(m,p) <= dist(n,q) + r + s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DIST_TRIANGLE_LE THEN
  EXISTS_TAC hol!`n:num` THEN GEN_REWRITE_TAC RAND_CONV [ADD_SYM] THEN
  REWRITE_TAC [GSYM ADD_ASSOC] THEN MATCH_MP_TAC LE_ADD2 THEN
  ASM_REWRITE_TAC [] THEN MATCH_MP_TAC DIST_TRIANGLE_LE THEN
  EXISTS_TAC hol!`q:num` THEN GEN_REWRITE_TAC RAND_CONV [ADD_SYM] THEN
  REWRITE_TAC [LE_ADD_LCANCEL] THEN ONCE_REWRITE_TAC [DIST_SYM] THEN
  ASM_REWRITE_TAC [])

/-! ### Useful lemmas about bounds. -/

hol_thm BOUNDS_LINEAR := prove
 (hol!`!A B C. (!n. A * n <= B * n + C) <=> A <= B`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [CONV_TAC CONTRAPOS_CONV THEN REWRITE_TAC [NOT_LE] THEN
    DISCH_THEN (CHOOSE_THEN SUBST1_TAC ∘ REWRITE_RULE [LT_EXISTS]) THEN
    REWRITE_TAC [RIGHT_ADD_DISTRIB, LE_ADD_LCANCEL] THEN
    DISCH_THEN (MP_TAC ∘ SPEC hol!`SUC C`) THEN
    REWRITE_TAC [NOT_LE, MULT_CLAUSES, ADD_CLAUSES, LT_SUC_LE] THEN
    REWRITE_TAC [ADD_ASSOC, LE_ADDR],
    DISCH_THEN (CHOOSE_THEN SUBST1_TAC ∘ REWRITE_RULE [LE_EXISTS]) THEN
    REWRITE_TAC [RIGHT_ADD_DISTRIB, GSYM ADD_ASSOC, LE_ADD]])

hol_thm BOUNDS_LINEAR_0 := prove
 (hol!`!A B. (!n. A * n <= B) <=> (A = 0)`,
  REPEAT GEN_TAC THEN MP_TAC (SPECL [hol!`A:num`, hol!`0`, hol!`B:num`] BOUNDS_LINEAR) THEN
  REWRITE_TAC [MULT_CLAUSES, ADD_CLAUSES, LE])

hol_thm BOUNDS_DIVIDED := prove
 (hol!`!P. (?B. !n. P(n) <= B) <=>
       (?A B. !n. n * P(n) <= A * n + B)`,
  GEN_TAC THEN EQ_TAC THEN STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC [hol!`B:num`, hol!`0`] THEN
    GEN_TAC THEN REWRITE_TAC [ADD_CLAUSES] THEN
    GEN_REWRITE_TAC RAND_CONV [MULT_SYM] THEN
    ASM_REWRITE_TAC [LE_MULT_LCANCEL],
    EXISTS_TAC hol!`P(0) + A + B` THEN GEN_TAC THEN
    MP_TAC (SPECL [hol!`n:num`, hol!`(P:num->num) n`, hol!`P(0) + A + B`]
     LE_MULT_LCANCEL) THEN
    ASM_CASES_TAC hol!`n = 0` THEN ASM_REWRITE_TAC [LE_ADD] THEN
    DISCH_THEN (SUBST1_TAC ∘ SYM) THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC hol!`A * n + B` THEN
    ASM_REWRITE_TAC [] THEN REWRITE_TAC [LEFT_ADD_DISTRIB] THEN
    GEN_REWRITE_TAC RAND_CONV [ADD_SYM] THEN
    GEN_REWRITE_TAC (RAND_CONV ∘ ONCE_DEPTH_CONV) [MULT_SYM] THEN
    REWRITE_TAC [GSYM ADD_ASSOC, LE_ADD_LCANCEL] THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC hol!`B * n` THEN
    REWRITE_TAC [LE_ADD] THEN UNDISCH_TAC hol!`~(n = 0)` THEN
    SPEC_TAC (hol!`n:num`, hol!`n:num`) THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC [MULT_CLAUSES, LE_ADD]])

hol_thm BOUNDS_NOTZERO := prove
 (hol!`!P A B. (P 0 0 = 0) /\ (!m n. P m n <= A * (m + n) + B) ==>
       (?B. !m n. P m n <= B * (m + n))`,
  REPEAT STRIP_TAC THEN EXISTS_TAC hol!`A + B` THEN
  REPEAT GEN_TAC THEN ASM_CASES_TAC hol!`m + n = 0` THENL
   [RULE_ASSUM_TAC (REWRITE_RULE [ADD_EQ_0]) THEN ASM_REWRITE_TAC [LE_0],
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC hol!`A * (m + n) + B` THEN
    ASM_REWRITE_TAC [] THEN REWRITE_TAC [RIGHT_ADD_DISTRIB, LE_ADD_LCANCEL] THEN
    UNDISCH_TAC hol!`~(m + n = 0)` THEN SPEC_TAC (hol!`m + n`, hol!`p:num`) THEN
    INDUCT_TAC THEN REWRITE_TAC [MULT_CLAUSES, LE_ADD]])

hol_thm BOUNDS_IGNORE := prove
 (hol!`!P Q. (?B. !i. P(i) <= Q(i) + B) <=>
         (?B N. !i. N <= i ==> P(i) <= Q(i) + B)`,
  REPEAT GEN_TAC THEN EQ_TAC THEN STRIP_TAC THENL
   [EXISTS_TAC hol!`B:num` THEN ASM_REWRITE_TAC [],
    POP_ASSUM MP_TAC THEN SPEC_TAC (hol!`B:num`, hol!`B:num`) THEN
    SPEC_TAC (hol!`N:num`, hol!`N:num`) THEN INDUCT_TAC THENL
     [REWRITE_TAC [LE_0] THEN GEN_TAC THEN DISCH_TAC THEN
      EXISTS_TAC hol!`B:num` THEN ASM_REWRITE_TAC [],
      GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      EXISTS_TAC hol!`B + P(N:num)` THEN X_GEN_TAC hol!`i:num` THEN
      DISCH_TAC THEN ASM_CASES_TAC hol!`SUC N <= i` THENL
       [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC hol!`Q(i:num) + B` THEN
        REWRITE_TAC [LE_ADD, ADD_ASSOC] THEN FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC [],
        UNDISCH_TAC hol!`~(SUC N <= i)` THEN REWRITE_TAC [NOT_LE, LT] THEN
        ASM_REWRITE_TAC [GSYM NOT_LE] THEN DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC [ADD_ASSOC] THEN ONCE_REWRITE_TAC [ADD_SYM] THEN
        REWRITE_TAC [LE_ADD]]]])

/-! ### Define type of nearly-multiplicative functions. This is equivalent to
being nearly-additive, hence the name, but it is easier to work with this
formulation rather than actually derive it from nearly-additivity. -/

hol_thm is_nadd := new_definition
  hol!`is_nadd x <=> (?B. !m n. dist(m * x(n),n * x(m)) <= B * (m + n))`

hol_thm is_nadd_0 := prove
 (hol!`is_nadd (\n. 0)`,
  REWRITE_TAC [is_nadd, MULT_CLAUSES, DIST_REFL, LE_0])

hol_thm (nadd_abs, nadd_rep) :=
  new_basic_type_definition "nadd" ("mk_nadd","dest_nadd") is_nadd_0

hol_step do override_interface ("fn", ← hol!`dest_nadd`)

hol_step do override_interface ("afn", ← hol!`mk_nadd`)

/-! ### Properties of nearly-multiplicative / nearly-additive functions. -/

hol_thm NADD_CAUCHY := prove
 (hol!`!x. ?B. !m n. dist(m * fn x n,n * fn x m) <= B * (m + n)`,
  REWRITE_TAC [GSYM is_nadd, nadd_rep, nadd_abs, ETA_AX])

hol_thm NADD_BOUND := prove
 (hol!`!x. ?A B. !n. fn x n <= A * n + B`,
  GEN_TAC THEN X_CHOOSE_TAC hol!`B:num` (SPEC hol!`x:nadd` NADD_CAUCHY) THEN
  MAP_EVERY EXISTS_TAC [hol!`B + fn x 1`, hol!`B:num`] THEN GEN_TAC THEN
  POP_ASSUM (MP_TAC ∘ SPECL [hol!`n:num`, hol!`1`]) THEN
  REWRITE_TAC [DIST_LE_CASES, MULT_CLAUSES] THEN
  DISCH_THEN (MP_TAC ∘ CONJUNCT2) THEN
  REWRITE_TAC [LEFT_ADD_DISTRIB, RIGHT_ADD_DISTRIB, MULT_CLAUSES] THEN
  REWRITE_TAC [ADD_AC, MULT_AC])

hol_thm NADD_MULTIPLICATIVE := prove
 (hol!`!x. ?B. !m n. dist(fn x (m * n),m * fn x n) <= B * m + B`,
  GEN_TAC THEN X_CHOOSE_TAC hol!`B:num` (SPEC hol!`x:nadd` NADD_CAUCHY) THEN
  EXISTS_TAC hol!`B + fn x 0` THEN REPEAT GEN_TAC THEN
  ASM_CASES_TAC hol!`n = 0` THENL
   [MATCH_MP_TAC (LE_IMP DIST_ADDBOUND) THEN
    ASM_REWRITE_TAC [MULT_CLAUSES, RIGHT_ADD_DISTRIB, MULT_AC] THEN
    REWRITE_TAC [LE_EXISTS] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_CANCEL_CONV) THEN
    REWRITE_TAC [GSYM EXISTS_REFL], UNDISCH_TAC hol!`~(n = 0)`] THEN
  REWRITE_TAC [TAUT hol!`(~a ==> b) <=> a \/ b`, GSYM LE_MULT_LCANCEL,
              DIST_LMUL] THEN
  REWRITE_TAC [MULT_ASSOC] THEN GEN_REWRITE_TAC
   (LAND_CONV ∘ RAND_CONV ∘ RAND_CONV ∘ LAND_CONV) [MULT_SYM] THEN
  POP_ASSUM (MATCH_MP_TAC ∘ LE_IMP) THEN
  REWRITE_TAC [LE_EXISTS, RIGHT_ADD_DISTRIB, LEFT_ADD_DISTRIB, MULT_AC] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_CANCEL_CONV) THEN
  REWRITE_TAC [GSYM EXISTS_REFL])

hol_thm NADD_ADDITIVE := prove
 (hol!`!x. ?B. !m n. dist(fn x (m + n),fn x m + fn x n) <= B`,
  GEN_TAC THEN X_CHOOSE_TAC hol!`B:num` (SPEC hol!`x:nadd` NADD_CAUCHY) THEN
  EXISTS_TAC hol!`3 * B + fn x 0` THEN REPEAT GEN_TAC THEN
  ASM_CASES_TAC hol!`m + n = 0` THENL
   [RULE_ASSUM_TAC (REWRITE_RULE [ADD_EQ_0]) THEN ONCE_REWRITE_TAC [DIST_SYM] THEN
    ASM_REWRITE_TAC [ADD_CLAUSES, DIST_LADD_0, LE_ADDR],
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC hol!`3 * B` THEN
    REWRITE_TAC [LE_ADD] THEN UNDISCH_TAC hol!`~(m + n = 0)`] THEN
  REWRITE_TAC [TAUT hol!`(~a ==> b) <=> a \/ b`, GSYM LE_MULT_LCANCEL] THEN
  REWRITE_TAC [DIST_LMUL, LEFT_ADD_DISTRIB] THEN
  GEN_REWRITE_TAC (LAND_CONV ∘ RAND_CONV ∘ LAND_CONV) [RIGHT_ADD_DISTRIB] THEN
  MATCH_MP_TAC (LE_IMP DIST_ADD2) THEN
  SUBGOAL_THEN hol!`(m + n) * 3 * B = B * (m + m + n) + B * (n + m + n)`
  SUBST1_TAC THENL
   [REWRITE_TAC [SYM (apply_conv (REWRITE_CONV [ARITH]) hol!`1 + 1 + 1`)] THEN
    REWRITE_TAC [RIGHT_ADD_DISTRIB, LEFT_ADD_DISTRIB, MULT_CLAUSES] THEN
    REWRITE_TAC [MULT_AC] THEN CONV_TAC NUM_CANCEL_CONV THEN REFL_TAC,
    MATCH_MP_TAC LE_ADD2 THEN ASM_REWRITE_TAC []])

hol_thm NADD_SUC := prove
 (hol!`!x. ?B. !n. dist(fn x (SUC n),fn x n) <= B`,
  GEN_TAC THEN X_CHOOSE_TAC hol!`B:num` (SPEC hol!`x:nadd` NADD_ADDITIVE) THEN
  EXISTS_TAC hol!`B + fn x 1` THEN GEN_TAC THEN
  MATCH_MP_TAC (LE_IMP DIST_TRIANGLE) THEN
  EXISTS_TAC hol!`fn x n + fn x 1` THEN
  ASM_REWRITE_TAC [ADD1] THEN MATCH_MP_TAC LE_ADD2 THEN
  ASM_REWRITE_TAC [DIST_LADD_0, LE_REFL])

hol_thm NADD_DIST_LEMMA := prove
 (hol!`!x. ?B. !m n. dist(fn x (m + n),fn x m) <= B * n`,
  GEN_TAC THEN X_CHOOSE_TAC hol!`B:num` (SPEC hol!`x:nadd` NADD_SUC) THEN
  EXISTS_TAC hol!`B:num` THEN GEN_TAC THEN
  INDUCT_TAC THEN REWRITE_TAC [ADD_CLAUSES, DIST_REFL, LE_0] THEN
  MATCH_MP_TAC (LE_IMP DIST_TRIANGLE) THEN
  EXISTS_TAC hol!`fn x (m + n)` THEN
  REWRITE_TAC [ADD1, LEFT_ADD_DISTRIB] THEN
  GEN_REWRITE_TAC RAND_CONV [ADD_SYM] THEN
  MATCH_MP_TAC LE_ADD2 THEN ASM_REWRITE_TAC [GSYM ADD1, MULT_CLAUSES])

hol_thm NADD_DIST := prove
 (hol!`!x. ?B. !m n. dist(fn x m,fn x n) <= B * dist(m,n)`,
  GEN_TAC THEN X_CHOOSE_TAC hol!`B:num` (SPEC hol!`x:nadd` NADD_DIST_LEMMA) THEN
  EXISTS_TAC hol!`B:num` THEN REPEAT GEN_TAC THEN
  DISJ_CASES_THEN MP_TAC (SPECL [hol!`m:num`, hol!`n:num`] LE_CASES) THEN
  DISCH_THEN (CHOOSE_THEN SUBST1_TAC ∘ ONCE_REWRITE_RULE [LE_EXISTS]) THENL
   [ONCE_REWRITE_TAC [DIST_SYM], ALL_TAC] THEN
  ASM_REWRITE_TAC [DIST_LADD_0])

hol_thm NADD_ALTMUL := prove
 (hol!`!x y. ?A B. !n. dist(n * fn x (fn y n),fn x n * fn y n) <= A * n + B`,
  REPEAT GEN_TAC THEN X_CHOOSE_TAC hol!`B:num` (SPEC hol!`x:nadd` NADD_CAUCHY) THEN
  MP_TAC (SPEC hol!`y:nadd` NADD_BOUND) THEN
  DISCH_THEN (X_CHOOSE_THEN hol!`M:num` (X_CHOOSE_TAC hol!`L:num`)) THEN
  MAP_EVERY EXISTS_TAC [hol!`B * (1 + M)`, hol!`B * L`] THEN GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV ∘ RAND_CONV ∘ RAND_CONV) [MULT_SYM] THEN
  MATCH_MP_TAC LE_TRANS THEN  EXISTS_TAC hol!`B * (n + fn y n)` THEN
  ASM_REWRITE_TAC [] THEN REWRITE_TAC [LEFT_ADD_DISTRIB, RIGHT_ADD_DISTRIB] THEN
  REWRITE_TAC [MULT_CLAUSES, GSYM ADD_ASSOC, LE_ADD_LCANCEL] THEN
  ASM_REWRITE_TAC [GSYM LEFT_ADD_DISTRIB, GSYM MULT_ASSOC, LE_MULT_LCANCEL])

/-! ### Definition of the equivalence relation and proof that it *is* one. -/

hol_step do override_interface ("===", ← hol!`(nadd_eq):nadd->nadd->bool`)

hol_thm nadd_eq := new_definition
  hol!`x === y <=> ?B. !n. dist(fn x n,fn y n) <= B`

hol_thm NADD_EQ_REFL := prove
 (hol!`!x. x === x`,
  GEN_TAC THEN REWRITE_TAC [nadd_eq, DIST_REFL, LE_0])

hol_thm NADD_EQ_SYM := prove
 (hol!`!x y. x === y <=> y === x`,
  REPEAT GEN_TAC THEN REWRITE_TAC [nadd_eq] THEN
  GEN_REWRITE_TAC (RAND_CONV ∘ ONCE_DEPTH_CONV) [DIST_SYM] THEN REFL_TAC)

hol_thm NADD_EQ_TRANS := prove
 (hol!`!x y z. x === y /\ y === z ==> x === z`,
  REPEAT GEN_TAC THEN REWRITE_TAC [nadd_eq] THEN
  DISCH_THEN (CONJUNCTS_THEN2
    (X_CHOOSE_TAC hol!`B1:num`) (X_CHOOSE_TAC hol!`B2:num`)) THEN
  EXISTS_TAC hol!`B1 + B2` THEN X_GEN_TAC hol!`n:num` THEN
  MATCH_MP_TAC (LE_IMP DIST_TRIANGLE) THEN EXISTS_TAC hol!`fn y n` THEN
  MATCH_MP_TAC LE_ADD2 THEN ASM_REWRITE_TAC [])

/-! ### Injection of the natural numbers. -/

hol_step do override_interface ("&", ← hol!`nadd_of_num:num->nadd`)

hol_thm nadd_of_num := new_definition
  hol!`&k = afn(\n. k * n)`

hol_thm NADD_OF_NUM := prove
 (hol!`!k. fn(&k) = \n. k * n`,
  REWRITE_TAC [nadd_of_num, GSYM nadd_rep, is_nadd] THEN
  REWRITE_TAC [DIST_REFL, LE_0, MULT_AC])

hol_thm NADD_OF_NUM_WELLDEF := prove
 (hol!`!m n. (m = n) ==> &m === &n`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_ACCEPT_TAC NADD_EQ_REFL)

hol_thm NADD_OF_NUM_EQ := prove
 (hol!`!m n. (&m === &n) <=> (m = n)`,
  REPEAT GEN_TAC THEN EQ_TAC THEN REWRITE_TAC [NADD_OF_NUM_WELLDEF] THEN
  REWRITE_TAC [nadd_eq, NADD_OF_NUM] THEN
  REWRITE_TAC [GSYM DIST_RMUL, BOUNDS_LINEAR_0, DIST_EQ_0])

/-! ### Definition of (reflexive) ordering and the only special property needed. -/

hol_step do override_interface ("<<=", ← hol!`nadd_le:nadd->nadd->bool`)

hol_thm nadd_le := new_definition
  hol!`x <<= y <=> ?B. !n. fn x n <= fn y n + B`

hol_thm NADD_LE_WELLDEF_LEMMA := prove
 (hol!`!x x' y y'. x === x' /\ y === y' /\ x <<= y ==> x' <<= y'`,
  REPEAT GEN_TAC THEN REWRITE_TAC [nadd_eq, nadd_le] THEN
  REWRITE_TAC [DIST_LE_CASES, FORALL_AND_THM] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC hol!`B1:num`) MP_TAC) THEN
  DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC hol!`B2:num`) MP_TAC) THEN
  DISCH_THEN (X_CHOOSE_TAC hol!`B:num`) THEN
  EXISTS_TAC hol!`(B2 + B) + B1` THEN X_GEN_TAC hol!`n:num` THEN
  FIRST_ASSUM (MATCH_MP_TAC ∘ LE_IMP ∘ CONJUNCT2) THEN
  REWRITE_TAC [ADD_ASSOC, LE_ADD_RCANCEL] THEN
  FIRST_ASSUM (MATCH_MP_TAC ∘ LE_IMP) THEN ASM_REWRITE_TAC [LE_ADD_RCANCEL])

hol_thm NADD_LE_WELLDEF := prove
 (hol!`!x x' y y'. x === x' /\ y === y' ==> (x <<= y <=> x' <<= y')`,
  SMT_TAC [NADD_EQ_SYM, NADD_LE_WELLDEF_LEMMA])

hol_thm NADD_LE_REFL := prove
 (hol!`!x. x <<= x`,
  REWRITE_TAC [nadd_le, LE_ADD])

hol_thm NADD_LE_TRANS := prove
 (hol!`!x y z. x <<= y /\ y <<= z ==> x <<= z`,
  REPEAT GEN_TAC THEN REWRITE_TAC [nadd_le] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC hol!`B1:num`) MP_TAC) THEN
  DISCH_THEN (X_CHOOSE_TAC hol!`B2:num`) THEN
  EXISTS_TAC hol!`B2 + B1` THEN GEN_TAC THEN
  FIRST_ASSUM (MATCH_MP_TAC ∘ LE_IMP) THEN
  ASM_REWRITE_TAC [ADD_ASSOC, LE_ADD_RCANCEL])

hol_thm NADD_LE_ANTISYM := prove
 (hol!`!x y. x <<= y /\ y <<= x <=> (x === y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC [nadd_le, nadd_eq, DIST_LE_CASES] THEN
  EQ_TAC THENL
   [DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC hol!`B1:num`)
      (X_CHOOSE_TAC hol!`B2:num`)) THEN
    EXISTS_TAC hol!`B1 + B2` THEN GEN_TAC THEN CONJ_TAC THEN
    FIRST_ASSUM (MATCH_MP_TAC ∘ LE_IMP) THEN
    ASM_REWRITE_TAC [ADD_ASSOC, LE_ADD_RCANCEL, LE_ADD, LE_ADDR],
    DISCH_THEN (X_CHOOSE_TAC hol!`B:num`) THEN
    CONJ_TAC THEN EXISTS_TAC hol!`B:num` THEN ASM_REWRITE_TAC []])

hol_thm NADD_LE_TOTAL_LEMMA := prove
 (hol!`!x y. ~(x <<= y) ==> !B. ?n. ~(n = 0) /\ fn y n + B < fn x n`,
  REPEAT GEN_TAC THEN REWRITE_TAC [nadd_le, NOT_FORALL_THM, NOT_EXISTS_THM] THEN
  REWRITE_TAC [NOT_LE] THEN DISCH_TAC THEN GEN_TAC THEN
  POP_ASSUM (X_CHOOSE_TAC hol!`n:num` ∘ SPEC hol!`B + fn x 0`) THEN
  EXISTS_TAC hol!`n:num` THEN POP_ASSUM MP_TAC THEN
  ASM_CASES_TAC hol!`n = 0` THEN ASM_REWRITE_TAC [NOT_LT, ADD_ASSOC, LE_ADDR] THEN
  CONV_TAC CONTRAPOS_CONV THEN REWRITE_TAC [NOT_LT] THEN
  DISCH_THEN (MATCH_MP_TAC ∘ LE_IMP) THEN REWRITE_TAC [ADD_ASSOC, LE_ADD])

hol_thm NADD_LE_TOTAL := prove
 (hol!`!x y. x <<= y \/ y <<= x`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC I [TAUT hol!`a <=> ~ ~ a`] THEN
  X_CHOOSE_TAC hol!`B1:num` (SPEC hol!`x:nadd` NADD_CAUCHY) THEN
  X_CHOOSE_TAC hol!`B2:num` (SPEC hol!`y:nadd` NADD_CAUCHY) THEN
  PURE_ONCE_REWRITE_TAC [DE_MORGAN_THM] THEN
  DISCH_THEN (fun th => do
    MP_TAC (end_itlistM (fun a b => CONJ a b)
      (← (← CONJUNCTS th).mapM fun th => MATCH_MP NADD_LE_TOTAL_LEMMA th))) THEN
  REWRITE_TAC [AND_FORALL_THM] THEN DISCH_THEN (MP_TAC ∘ SPEC hol!`B1 + B2`) THEN
  REWRITE_TAC [RIGHT_AND_EXISTS_THM] THEN REWRITE_TAC [LEFT_AND_EXISTS_THM] THEN
  DISCH_THEN (X_CHOOSE_THEN hol!`m:num` (X_CHOOSE_THEN hol!`n:num` MP_TAC)) THEN
  DISCH_THEN (MP_TAC ∘ MATCH_MP
    (ITAUT hol!`(~a /\ b) /\ (~c /\ d) ==> ~(c \/ ~b) /\ ~(a \/ ~d)`)) THEN
  REWRITE_TAC [NOT_LT, GSYM LE_MULT_LCANCEL] THEN REWRITE_TAC [NOT_LE] THEN
  DISCH_THEN (MP_TAC ∘ MATCH_MP LT_ADD2) THEN REWRITE_TAC [NOT_LT] THEN
  REWRITE_TAC [LEFT_ADD_DISTRIB] THEN
  ONCE_REWRITE_TAC [apply_conv (AC ADD_AC)
    hol!`(a + b + c) + (d + e + f) = (d + b + e) + (a + c + f)`] THEN
  MATCH_MP_TAC LE_ADD2 THEN REWRITE_TAC [GSYM RIGHT_ADD_DISTRIB] THEN
  CONJ_TAC THEN GEN_REWRITE_TAC (RAND_CONV ∘ RAND_CONV) [MULT_SYM] THEN
  RULE_ASSUM_TAC (REWRITE_RULE [DIST_LE_CASES]) THEN ASM_REWRITE_TAC [])

hol_thm NADD_ARCH := prove
 (hol!`!x. ?n. x <<= &n`,
  REWRITE_TAC [nadd_le, NADD_OF_NUM, NADD_BOUND])

hol_thm NADD_OF_NUM_LE := prove
 (hol!`!m n. (&m <<= &n) <=> m <= n`,
  REPEAT GEN_TAC THEN REWRITE_TAC [nadd_le, NADD_OF_NUM] THEN
  REWRITE_TAC [BOUNDS_LINEAR])

/-! ### Addition. -/

hol_step do override_interface ("++", ← hol!`nadd_add:nadd->nadd->nadd`)

hol_thm nadd_add := new_definition
  hol!`x ++ y = afn(\n. fn x n + fn y n)`

hol_thm NADD_ADD := prove
 (hol!`!x y. fn(x ++ y) = \n. fn x n + fn y n`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC [nadd_add, GSYM nadd_rep, is_nadd] THEN
  X_CHOOSE_TAC hol!`B1:num` (SPEC hol!`x:nadd` NADD_CAUCHY) THEN
  X_CHOOSE_TAC hol!`B2:num` (SPEC hol!`y:nadd` NADD_CAUCHY) THEN
  EXISTS_TAC hol!`B1 + B2` THEN MAP_EVERY X_GEN_TAC [hol!`m:num`, hol!`n:num`] THEN
  GEN_REWRITE_TAC (LAND_CONV ∘ ONCE_DEPTH_CONV) [LEFT_ADD_DISTRIB] THEN
  MATCH_MP_TAC (LE_IMP DIST_ADD2) THEN REWRITE_TAC [RIGHT_ADD_DISTRIB] THEN
  MATCH_MP_TAC LE_ADD2 THEN ASM_REWRITE_TAC [])

hol_thm NADD_ADD_WELLDEF := prove
 (hol!`!x x' y y'. x === x' /\ y === y' ==> (x ++ y === x' ++ y')`,
  REPEAT GEN_TAC THEN REWRITE_TAC [nadd_eq, NADD_ADD] THEN
  DISCH_THEN (CONJUNCTS_THEN2
    (X_CHOOSE_TAC hol!`B1:num`) (X_CHOOSE_TAC hol!`B2:num`)) THEN
  EXISTS_TAC hol!`B1 + B2` THEN X_GEN_TAC hol!`n:num` THEN
  MATCH_MP_TAC (LE_IMP DIST_ADD2) THEN
  MATCH_MP_TAC LE_ADD2 THEN ASM_REWRITE_TAC [])

/-! ### Basic properties of addition. -/

hol_thm NADD_ADD_SYM := prove
 (hol!`!x y. (x ++ y) === (y ++ x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC [nadd_add] THEN
  GEN_REWRITE_TAC (RAND_CONV ∘ ONCE_DEPTH_CONV) [ADD_SYM] THEN
  REWRITE_TAC [NADD_EQ_REFL])

hol_thm NADD_ADD_ASSOC := prove
 (hol!`!x y z. (x ++ (y ++ z)) === ((x ++ y) ++ z)`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC [nadd_add] THEN
  REWRITE_TAC [NADD_ADD, ADD_ASSOC, NADD_EQ_REFL])

hol_thm NADD_ADD_LID := prove
 (hol!`!x. (&0 ++ x) === x`,
  GEN_TAC THEN REWRITE_TAC [nadd_eq, NADD_ADD, NADD_OF_NUM] THEN
  REWRITE_TAC [MULT_CLAUSES, ADD_CLAUSES, DIST_REFL, LE_0])

hol_thm NADD_ADD_LCANCEL := prove
 (hol!`!x y z. (x ++ y) === (x ++ z) ==> y === z`,
  REPEAT GEN_TAC THEN REWRITE_TAC [nadd_eq, NADD_ADD, DIST_LADD])

hol_thm NADD_LE_ADD := prove
 (hol!`!x y. x <<= (x ++ y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC [nadd_le, NADD_ADD] THEN
  EXISTS_TAC hol!`0` THEN REWRITE_TAC [ADD_CLAUSES, LE_ADD])

hol_thm NADD_LE_EXISTS := prove
 (hol!`!x y. x <<= y ==> ?d. y === x ++ d`,
  REPEAT GEN_TAC THEN REWRITE_TAC [nadd_le] THEN
  DISCH_THEN (X_CHOOSE_THEN hol!`B:num` MP_TAC) THEN
  REWRITE_TAC [LE_EXISTS, SKOLEM_THM] THEN
  DISCH_THEN (X_CHOOSE_THEN hol!`d:num->num` (ASSUME_TAC ∘ GSYM)) THEN
  EXISTS_TAC hol!`afn d` THEN REWRITE_TAC [nadd_eq, NADD_ADD] THEN
  EXISTS_TAC hol!`B:num` THEN X_GEN_TAC hol!`n:num` THEN
  SUBGOAL_THEN hol!`fn(afn d) = d` SUBST1_TAC THENL
   [REWRITE_TAC [GSYM nadd_rep, is_nadd] THEN
    X_CHOOSE_TAC hol!`B1:num` (SPEC hol!`x:nadd` NADD_CAUCHY) THEN
    X_CHOOSE_TAC hol!`B2:num` (SPEC hol!`y:nadd` NADD_CAUCHY) THEN
    EXISTS_TAC hol!`B1 + (B2 + B)` THEN REPEAT GEN_TAC THEN
    MATCH_MP_TAC (LE_IMP DIST_ADD2_REV) THEN
    MAP_EVERY EXISTS_TAC [hol!`m * fn x n`, hol!`n * fn x m`] THEN
    ONCE_REWRITE_TAC [RIGHT_ADD_DISTRIB] THEN
    GEN_REWRITE_TAC RAND_CONV [ADD_SYM] THEN
    MATCH_MP_TAC LE_ADD2 THEN ASM_REWRITE_TAC [] THEN
    ONCE_REWRITE_TAC [ADD_SYM] THEN
    ASM_REWRITE_TAC [GSYM LEFT_ADD_DISTRIB] THEN
    GEN_REWRITE_TAC (LAND_CONV ∘ ONCE_DEPTH_CONV) [LEFT_ADD_DISTRIB] THEN
    MATCH_MP_TAC (LE_IMP DIST_ADD2) THEN REWRITE_TAC [RIGHT_ADD_DISTRIB] THEN
    GEN_REWRITE_TAC RAND_CONV [ADD_SYM] THEN MATCH_MP_TAC LE_ADD2 THEN
    ONCE_REWRITE_TAC [ADD_SYM] THEN ASM_REWRITE_TAC [] THEN
    GEN_REWRITE_TAC (LAND_CONV ∘ ONCE_DEPTH_CONV) [MULT_SYM] THEN
    REWRITE_TAC [GSYM DIST_LMUL, DIST_ADDBOUND, LE_MULT_LCANCEL],
    ASM_REWRITE_TAC [DIST_RADD_0, LE_REFL]])

hol_thm NADD_OF_NUM_ADD := prove
 (hol!`!m n. &m ++ &n === &(m + n)`,
  REWRITE_TAC [nadd_eq, NADD_OF_NUM, NADD_ADD] THEN
  REWRITE_TAC [RIGHT_ADD_DISTRIB, DIST_REFL, LE_0])

/-! ### Multiplication. -/

hol_step do override_interface ("**", ← hol!`nadd_mul:nadd->nadd->nadd`)

hol_thm nadd_mul := new_definition
  hol!`x ** y = afn(\n. fn x (fn y n))`

hol_thm NADD_MUL := prove
 (hol!`!x y. fn(x ** y) = \n. fn x (fn y n)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC [nadd_mul, GSYM nadd_rep, is_nadd] THEN
  X_CHOOSE_TAC hol!`B:num` (SPEC hol!`y:nadd` NADD_CAUCHY) THEN
  X_CHOOSE_TAC hol!`C:num` (SPEC hol!`x:nadd` NADD_DIST) THEN
  X_CHOOSE_TAC hol!`D:num` (SPEC hol!`x:nadd` NADD_MULTIPLICATIVE) THEN
  MATCH_MP_TAC BOUNDS_NOTZERO THEN
  REWRITE_TAC [MULT_CLAUSES, DIST_REFL] THEN
  MAP_EVERY EXISTS_TAC [hol!`D + C * B`, hol!`D + D`] THEN
  REPEAT GEN_TAC THEN MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC hol!`(D * m + D) + (D * n + D) + C * B * (m + n)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC (LE_IMP DIST_TRIANGLE) THEN
    EXISTS_TAC hol!`fn x (m * fn y n)` THEN
    MATCH_MP_TAC LE_ADD2 THEN
    ONCE_REWRITE_TAC [DIST_SYM] THEN ASM_REWRITE_TAC [] THEN
    MATCH_MP_TAC (LE_IMP DIST_TRIANGLE) THEN
    EXISTS_TAC hol!`fn x (n * fn y m)` THEN
    MATCH_MP_TAC LE_ADD2 THEN
    ONCE_REWRITE_TAC [DIST_SYM] THEN ASM_REWRITE_TAC [] THEN
    MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC hol!`C * dist(m * fn y n,n * fn y m)` THEN
    ASM_REWRITE_TAC [LE_MULT_LCANCEL],
    MATCH_MP_TAC EQ_IMP_LE THEN
    REWRITE_TAC [LEFT_ADD_DISTRIB, RIGHT_ADD_DISTRIB, MULT_ASSOC, ADD_AC]])

/-! ### Properties of multiplication. -/

hol_thm NADD_MUL_SYM := prove
 (hol!`!x y. (x ** y) === (y ** x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC [nadd_eq, NADD_MUL] THEN
  X_CHOOSE_THEN hol!`A1:num` MP_TAC (SPECL [hol!`x:nadd`, hol!`y:nadd`] NADD_ALTMUL) THEN
  DISCH_THEN (X_CHOOSE_TAC hol!`B1:num`) THEN
  X_CHOOSE_THEN hol!`A2:num` MP_TAC (SPECL [hol!`y:nadd`, hol!`x:nadd`] NADD_ALTMUL) THEN
  DISCH_THEN (X_CHOOSE_TAC hol!`B2:num`) THEN REWRITE_TAC [BOUNDS_DIVIDED] THEN
  REWRITE_TAC [DIST_LMUL] THEN MAP_EVERY EXISTS_TAC [hol!`A1 + A2`, hol!`B1 + B2`] THEN
  GEN_TAC THEN REWRITE_TAC [RIGHT_ADD_DISTRIB] THEN
  ONCE_REWRITE_TAC [apply_conv (AC ADD_AC)
    hol!`(a + b) + (c + d) = (a + c) + (b + d)`] THEN
  MATCH_MP_TAC (LE_IMP DIST_TRIANGLE) THEN
  EXISTS_TAC hol!`fn x n * fn y n` THEN
  MATCH_MP_TAC LE_ADD2 THEN ASM_REWRITE_TAC [] THEN
  ONCE_REWRITE_TAC [DIST_SYM] THEN
  GEN_REWRITE_TAC (LAND_CONV ∘ funpow 2 RAND_CONV) [MULT_SYM] THEN
  ASM_REWRITE_TAC [])

hol_thm NADD_MUL_ASSOC := prove
 (hol!`!x y z. (x ** (y ** z)) === ((x ** y) ** z)`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC [nadd_mul] THEN
  REWRITE_TAC [NADD_MUL, NADD_EQ_REFL])

hol_thm NADD_MUL_LID := prove
 (hol!`!x. (&1 ** x) === x`,
  REWRITE_TAC [NADD_OF_NUM, nadd_mul, MULT_CLAUSES] THEN
  REWRITE_TAC [nadd_abs, NADD_EQ_REFL, ETA_AX])

hol_thm NADD_LDISTRIB := prove
 (hol!`!x y z. x ** (y ++ z) === (x ** y) ++ (x ** z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC [nadd_eq] THEN
  REWRITE_TAC [NADD_ADD, NADD_MUL] THEN
  X_CHOOSE_TAC hol!`B:num` (SPEC hol!`x:nadd` NADD_ADDITIVE) THEN
  EXISTS_TAC hol!`B:num` THEN ASM_REWRITE_TAC [])

hol_thm NADD_MUL_WELLDEF_LEMMA := prove
 (hol!`!x y y'. y === y' ==> (x ** y) === (x ** y')`,
  REPEAT GEN_TAC THEN REWRITE_TAC [nadd_eq, NADD_MUL] THEN
  DISCH_THEN (X_CHOOSE_TAC hol!`B1:num`) THEN
  X_CHOOSE_TAC hol!`B2:num` (SPEC hol!`x:nadd` NADD_DIST) THEN
  EXISTS_TAC hol!`B2 * B1` THEN X_GEN_TAC hol!`n:num` THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC hol!`B2 * dist(fn y n,fn y' n)` THEN
  ASM_REWRITE_TAC [LE_MULT_LCANCEL])

hol_thm NADD_MUL_WELLDEF := prove
 (hol!`!x x' y y'. x === x' /\ y === y'
               ==> (x ** y) === (x' ** y')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NADD_EQ_TRANS THEN
  EXISTS_TAC hol!`x' ** y` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NADD_EQ_TRANS THEN EXISTS_TAC hol!`y ** x'` THEN
    REWRITE_TAC [NADD_MUL_SYM] THEN MATCH_MP_TAC NADD_EQ_TRANS THEN
    EXISTS_TAC hol!`y ** x` THEN REWRITE_TAC [NADD_MUL_SYM], ALL_TAC] THEN
  MATCH_MP_TAC NADD_MUL_WELLDEF_LEMMA THEN ASM_REWRITE_TAC [])

hol_thm NADD_OF_NUM_MUL := prove
 (hol!`!m n. &m ** &n === &(m * n)`,
  REWRITE_TAC [nadd_eq, NADD_OF_NUM, NADD_MUL] THEN
  REWRITE_TAC [MULT_ASSOC, DIST_REFL, LE_0])

/-! ### A few handy lemmas. -/

hol_thm NADD_LE_0 := prove
 (hol!`!x. &0 <<= x`,
  GEN_TAC THEN
  REWRITE_TAC [nadd_le, NADD_OF_NUM, MULT_CLAUSES, LE_0])

hol_thm NADD_EQ_IMP_LE := prove
 (hol!`!x y. x === y ==> x <<= y`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC [nadd_eq, nadd_le, DIST_LE_CASES] THEN
  DISCH_THEN (X_CHOOSE_TAC hol!`B:num`) THEN EXISTS_TAC hol!`B:num` THEN
  ASM_REWRITE_TAC [])

hol_thm NADD_LE_LMUL := prove
 (hol!`!x y z. y <<= z ==> (x ** y) <<= (x ** z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (X_CHOOSE_TAC hol!`d:nadd` ∘ MATCH_MP NADD_LE_EXISTS) THEN
  MATCH_MP_TAC NADD_LE_TRANS THEN
  EXISTS_TAC hol!`x ** y ++ x ** d` THEN REWRITE_TAC [NADD_LE_ADD] THEN
  MATCH_MP_TAC NADD_EQ_IMP_LE THEN
  MATCH_MP_TAC NADD_EQ_TRANS THEN
  EXISTS_TAC hol!`x ** (y ++ d)` THEN
  ONCE_REWRITE_TAC [NADD_EQ_SYM] THEN
  REWRITE_TAC [NADD_LDISTRIB] THEN
  MATCH_MP_TAC NADD_MUL_WELLDEF THEN
  ASM_REWRITE_TAC [NADD_EQ_REFL])

hol_thm NADD_LE_RMUL := prove
 (hol!`!x y z. x <<= y ==> (x ** z) <<= (y ** z)`,
  MESON_TAC [NADD_LE_LMUL, NADD_LE_WELLDEF, NADD_MUL_SYM])

hol_thm NADD_LE_RADD := prove
 (hol!`!x y z. x ++ z <<= y ++ z <=> x <<= y`,
  REPEAT GEN_TAC THEN REWRITE_TAC [nadd_le, NADD_ADD] THEN
  GEN_REWRITE_TAC (LAND_CONV ∘ funpow 2 BINDER_CONV ∘ RAND_CONV)
    [ADD_SYM] THEN
  REWRITE_TAC [ADD_ASSOC, LE_ADD_RCANCEL] THEN
  GEN_REWRITE_TAC (LAND_CONV ∘ funpow 2 BINDER_CONV ∘ RAND_CONV)
    [ADD_SYM] THEN REFL_TAC)

hol_thm NADD_LE_LADD := prove
 (hol!`!x y z. x ++ y <<= x ++ z <=> y <<= z`,
  MESON_TAC [NADD_LE_RADD, NADD_ADD_SYM, NADD_LE_WELLDEF])

hol_thm NADD_RDISTRIB := prove
 (hol!`!x y z. (x ++ y) ** z === x ** z ++ y ** z`,
  MESON_TAC [NADD_LDISTRIB, NADD_MUL_SYM, NADD_ADD_WELLDEF,
    NADD_EQ_TRANS, NADD_EQ_REFL, NADD_EQ_SYM])

/-! ### The Archimedean property in a more useful form. -/

hol_thm NADD_ARCH_MULT := prove
 (hol!`!x k. ~(x === &0) ==> ?N. &k <<= &N ** x`,
  REPEAT GEN_TAC THEN REWRITE_TAC [nadd_eq, nadd_le, NOT_EXISTS_THM] THEN
  X_CHOOSE_TAC hol!`B:num` (SPEC hol!`x:nadd` NADD_CAUCHY) THEN
  DISCH_THEN (MP_TAC ∘ SPEC hol!`B + k`) THEN
  REWRITE_TAC [NOT_FORALL_THM, NADD_OF_NUM] THEN
  REWRITE_TAC [MULT_CLAUSES, DIST_RZERO, NOT_LE] THEN
  DISCH_THEN (X_CHOOSE_TAC hol!`N:num`) THEN
  MAP_EVERY EXISTS_TAC [hol!`N:num`, hol!`B * N`] THEN X_GEN_TAC hol!`i:num` THEN
  REWRITE_TAC [NADD_MUL, NADD_OF_NUM] THEN
  MATCH_MP_TAC (GEN_ALL (Prod.fst <$> EQ_IMP_RULE (SPEC_ALL LE_ADD_RCANCEL))) THEN
  EXISTS_TAC hol!`B * i` THEN
  REWRITE_TAC [GSYM ADD_ASSOC, GSYM LEFT_ADD_DISTRIB] THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC hol!`i * fn x N` THEN
  RULE_ASSUM_TAC (REWRITE_RULE [DIST_LE_CASES]) THEN ASM_REWRITE_TAC [] THEN
  REWRITE_TAC [GSYM RIGHT_ADD_DISTRIB] THEN
  GEN_REWRITE_TAC RAND_CONV [MULT_SYM] THEN
  REWRITE_TAC [LE_MULT_RCANCEL] THEN DISJ1_TAC THEN
  MATCH_MP_TAC LT_IMP_LE THEN ONCE_REWRITE_TAC [ADD_SYM] THEN
  FIRST_ASSUM ACCEPT_TAC)

hol_thm NADD_ARCH_ZERO := prove
 (hol!`!x k. (!n. &n ** x <<= k) ==> (x === &0)`,
  REPEAT GEN_TAC THEN CONV_TAC CONTRAPOS_CONV THEN DISCH_TAC THEN
  REWRITE_TAC [NOT_FORALL_THM] THEN
  X_CHOOSE_TAC hol!`p:num` (SPEC hol!`k:nadd` NADD_ARCH) THEN
  FIRST_ASSUM (MP_TAC ∘ MATCH_MP NADD_ARCH_MULT) THEN
  DISCH_THEN (X_CHOOSE_TAC hol!`N:num` ∘ SPEC hol!`p:num`) THEN
  EXISTS_TAC hol!`N + 1` THEN DISCH_TAC THEN UNDISCH_TAC hol!`~(x === &0)` THEN
  REWRITE_TAC [GSYM NADD_LE_ANTISYM, NADD_LE_0] THEN
  MATCH_MP_TAC (GEN_ALL (Prod.fst <$> EQ_IMP_RULE (SPEC_ALL NADD_LE_RADD))) THEN
  EXISTS_TAC hol!`&N ** x` THEN MATCH_MP_TAC NADD_LE_TRANS THEN
  EXISTS_TAC hol!`k:nadd` THEN CONJ_TAC THENL
   [SUBGOAL_THEN hol!`&(N + 1) ** x === x ++ &N ** x` MP_TAC THENL
     [ONCE_REWRITE_TAC [ADD_SYM] THEN
      MATCH_MP_TAC NADD_EQ_TRANS THEN
      EXISTS_TAC hol!`&1 ** x ++ &N ** x` THEN CONJ_TAC THENL
       [MATCH_MP_TAC NADD_EQ_TRANS THEN
        EXISTS_TAC hol!`(&1 ++ &N) ** x` THEN CONJ_TAC THENL
         [MESON_TAC [NADD_OF_NUM_ADD, NADD_MUL_WELLDEF, NADD_EQ_REFL,
            NADD_EQ_SYM],
          MESON_TAC [NADD_RDISTRIB, NADD_MUL_SYM, NADD_EQ_SYM, NADD_EQ_TRANS]],
        MESON_TAC [NADD_ADD_WELLDEF, NADD_EQ_REFL, NADD_MUL_LID]],
      ASM_MESON_TAC [NADD_LE_WELLDEF, NADD_EQ_REFL]],
    ASM_MESON_TAC [NADD_LE_TRANS, NADD_LE_WELLDEF, NADD_EQ_REFL,
      NADD_ADD_LID]])

hol_thm NADD_ARCH_LEMMA := prove
 (hol!`!x y z. (!n. &n ** x <<= &n ** y ++ z) ==> x <<= y`,
  REPEAT STRIP_TAC THEN
  DISJ_CASES_TAC (SPECL [hol!`x:nadd`, hol!`y:nadd`] NADD_LE_TOTAL) THEN
  ASM_REWRITE_TAC [] THEN
  FIRST_ASSUM (X_CHOOSE_TAC hol!`d:nadd` ∘ MATCH_MP NADD_LE_EXISTS) THEN
  MATCH_MP_TAC NADD_EQ_IMP_LE THEN
  MATCH_MP_TAC NADD_EQ_TRANS THEN EXISTS_TAC hol!`y ++ d` THEN
  ASM_REWRITE_TAC [] THEN
  MATCH_MP_TAC NADD_EQ_TRANS THEN EXISTS_TAC hol!`y ++ &0` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NADD_ADD_WELLDEF THEN REWRITE_TAC [NADD_EQ_REFL] THEN
    MATCH_MP_TAC NADD_ARCH_ZERO THEN EXISTS_TAC hol!`z:nadd` THEN
    ASM_MESON_TAC [NADD_MUL_WELLDEF, NADD_LE_WELLDEF, NADD_LDISTRIB,
      NADD_LE_LADD, NADD_EQ_REFL],
    ASM_MESON_TAC [NADD_ADD_LID, NADD_ADD_WELLDEF, NADD_EQ_TRANS,
      NADD_ADD_SYM]])

/-! ### Completeness. -/

hol_thm NADD_COMPLETE := prove
 (hol!`!P. (?x. P x) /\ (?M. !x. P x ==> x <<= M) ==>
       ?M. (!x. P x ==> x <<= M) /\
           !M'. (!x. P x ==> x <<= M') ==> M <<= M'`,
  GEN_TAC THEN DISCH_THEN
    (CONJUNCTS_THEN2 (X_CHOOSE_TAC hol!`a:nadd`) (X_CHOOSE_TAC hol!`m:nadd`)) THEN
  SUBGOAL_THEN
    hol!`!n. ?r. (?x. P x /\ &r <<= &n ** x) /\
             !r'. (?x. P x /\ &r' <<= &n ** x) ==> r' <= r` MP_TAC THENL
   [GEN_TAC THEN REWRITE_TAC [GSYM num_MAX] THEN CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [hol!`0`, hol!`a:nadd`] THEN ASM_REWRITE_TAC [NADD_LE_0],
      X_CHOOSE_TAC hol!`N:num` (SPEC hol!`m:nadd` NADD_ARCH) THEN
      EXISTS_TAC hol!`n * N` THEN X_GEN_TAC hol!`p:num` THEN
      DISCH_THEN (X_CHOOSE_THEN hol!`w:nadd` STRIP_ASSUME_TAC) THEN
      ONCE_REWRITE_TAC [GSYM NADD_OF_NUM_LE] THEN
      MATCH_MP_TAC NADD_LE_TRANS THEN EXISTS_TAC hol!`&n ** w` THEN
      ASM_REWRITE_TAC [] THEN MATCH_MP_TAC NADD_LE_TRANS THEN
      EXISTS_TAC hol!`&n ** &N` THEN CONJ_TAC THENL
       [MATCH_MP_TAC NADD_LE_LMUL THEN MATCH_MP_TAC NADD_LE_TRANS THEN
        EXISTS_TAC hol!`m:nadd` THEN ASM_REWRITE_TAC [] THEN
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [],
        MATCH_MP_TAC NADD_EQ_IMP_LE THEN
        MATCH_ACCEPT_TAC NADD_OF_NUM_MUL]],
    ONCE_REWRITE_TAC [SKOLEM_THM] THEN
    DISCH_THEN (X_CHOOSE_THEN hol!`r:num->num`
     (fun th => do
                let (th1, th2) ← CONJ_PAIR (SPEC hol!`n:num` th)
                MAP_EVERY (fun th => MP_TAC (GEN hol!`n:num` (pure th))) [th1, th2])) THEN
    DISCH_THEN (MP_TAC ∘ GEN hol!`n:num` ∘ SPECL [hol!`n:num`, hol!`SUC(r(n:num))`]) THEN
    REWRITE_TAC [LE_SUC_LT, LT_REFL, NOT_EXISTS_THM] THEN
    DISCH_THEN (ASSUME_TAC ∘ GENL [hol!`n:num`, hol!`x:nadd`] ∘ MATCH_MP
     (ITAUT hol!`(a \/ b) /\ ~(c /\ b) ==> c ==> a`) ∘ CONJ
      (SPECL [hol!`&n ** x`, hol!`&(SUC(r(n:num)))`] NADD_LE_TOTAL) ∘ SPEC_ALL) THEN
    DISCH_TAC] THEN
  SUBGOAL_THEN hol!`!n i. i * r(n) <= n * r(i) + n` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    FIRST_ASSUM (X_CHOOSE_THEN hol!`x:nadd` STRIP_ASSUME_TAC ∘ SPEC hol!`n:num`) THEN
    ONCE_REWRITE_TAC [GSYM NADD_OF_NUM_LE] THEN
    MATCH_MP_TAC NADD_LE_TRANS THEN
    EXISTS_TAC hol!`&i ** &n ** x` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NADD_LE_TRANS THEN
      EXISTS_TAC hol!`&i ** &(r(n:num))` THEN CONJ_TAC THENL
       [MATCH_MP_TAC NADD_EQ_IMP_LE THEN
        ONCE_REWRITE_TAC [NADD_EQ_SYM] THEN MATCH_ACCEPT_TAC NADD_OF_NUM_MUL,
        MATCH_MP_TAC NADD_LE_LMUL THEN ASM_REWRITE_TAC []],
      MATCH_MP_TAC NADD_LE_TRANS THEN
      EXISTS_TAC hol!`&n ** &(SUC(r(i:num)))` THEN CONJ_TAC THENL
       [MATCH_MP_TAC NADD_LE_TRANS THEN EXISTS_TAC hol!`&n ** &i ** x` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC NADD_EQ_IMP_LE THEN
          MATCH_MP_TAC NADD_EQ_TRANS THEN
          EXISTS_TAC hol!`(&i ** &n) ** x` THEN
          REWRITE_TAC [NADD_MUL_ASSOC] THEN
          MATCH_MP_TAC NADD_EQ_TRANS THEN
          EXISTS_TAC hol!`(&n ** &i) ** x` THEN
          REWRITE_TAC [ONCE_REWRITE_RULE [NADD_EQ_SYM] NADD_MUL_ASSOC] THEN
          MATCH_MP_TAC NADD_MUL_WELLDEF THEN
          REWRITE_TAC [NADD_MUL_SYM, NADD_EQ_REFL],
          MATCH_MP_TAC NADD_LE_LMUL THEN
          FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []],
        ONCE_REWRITE_TAC [ADD_SYM] THEN REWRITE_TAC [GSYM MULT_SUC] THEN
        MATCH_MP_TAC NADD_EQ_IMP_LE THEN
        REWRITE_TAC [NADD_OF_NUM_MUL]]], ALL_TAC] THEN
  EXISTS_TAC hol!`afn r` THEN SUBGOAL_THEN hol!`fn(afn r) = r` ASSUME_TAC THENL
   [REWRITE_TAC [GSYM nadd_rep] THEN REWRITE_TAC [is_nadd, DIST_LE_CASES] THEN
    EXISTS_TAC hol!`1` THEN REWRITE_TAC [MULT_CLAUSES] THEN
    REWRITE_TAC [FORALL_AND_THM] THEN
    GEN_REWRITE_TAC RAND_CONV [SWAP_FORALL_THM] THEN
    GEN_REWRITE_TAC (LAND_CONV ∘ funpow 2 BINDER_CONV ∘
      funpow 2 RAND_CONV) [ADD_SYM] THEN
    REWRITE_TAC [] THEN MAP_EVERY X_GEN_TAC [hol!`i:num`, hol!`n:num`] THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC hol!`n * r(i:num) + n` THEN
    ASM_REWRITE_TAC [ADD_ASSOC, LE_ADD], ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC hol!`x:nadd` THEN DISCH_TAC THEN
    MATCH_MP_TAC NADD_ARCH_LEMMA THEN
    EXISTS_TAC hol!`&2` THEN X_GEN_TAC hol!`n:num` THEN
    MATCH_MP_TAC NADD_LE_TRANS THEN
    EXISTS_TAC hol!`&(SUC(r(n:num)))` THEN CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [],
      ASM_REWRITE_TAC [nadd_le, NADD_ADD, NADD_MUL, NADD_OF_NUM] THEN
      ONCE_REWRITE_TAC [ADD_SYM] THEN
      REWRITE_TAC [ADD1, RIGHT_ADD_DISTRIB] THEN
      REWRITE_TAC [MULT_2, MULT_CLAUSES, ADD_ASSOC, LE_ADD_RCANCEL] THEN
      REWRITE_TAC [GSYM ADD_ASSOC] THEN ONCE_REWRITE_TAC [ADD_SYM] THEN
      ONCE_REWRITE_TAC [BOUNDS_IGNORE] THEN
      MAP_EVERY EXISTS_TAC [hol!`0`, hol!`n:num`] THEN
      X_GEN_TAC hol!`i:num` THEN DISCH_TAC THEN
      GEN_REWRITE_TAC LAND_CONV [MULT_SYM] THEN
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC hol!`n * r(i:num) + n` THEN
      ASM_REWRITE_TAC [LE_ADD_LCANCEL, ADD_CLAUSES]],
    X_GEN_TAC hol!`z:nadd` THEN DISCH_TAC THEN
    MATCH_MP_TAC NADD_ARCH_LEMMA THEN EXISTS_TAC hol!`&1` THEN
    X_GEN_TAC hol!`n:num` THEN MATCH_MP_TAC NADD_LE_TRANS THEN
    EXISTS_TAC hol!`&(r(n:num)) ++ &1` THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC [nadd_le, NADD_ADD, NADD_MUL, NADD_OF_NUM] THEN
      EXISTS_TAC hol!`0` THEN REWRITE_TAC [ADD_CLAUSES, MULT_CLAUSES] THEN
      GEN_TAC THEN GEN_REWRITE_TAC (RAND_CONV ∘ LAND_CONV) [MULT_SYM] THEN
      ASM_REWRITE_TAC [],
      REWRITE_TAC [NADD_LE_RADD] THEN
      FIRST_ASSUM (X_CHOOSE_THEN hol!`x:nadd` MP_TAC ∘ SPEC hol!`n:num`) THEN
      DISCH_THEN STRIP_ASSUME_TAC THEN
      MATCH_MP_TAC NADD_LE_TRANS THEN EXISTS_TAC hol!`&n ** x` THEN
      ASM_REWRITE_TAC [] THEN MATCH_MP_TAC NADD_LE_LMUL THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []]])

/-! ### A bit more on nearly-multiplicative functions. -/

hol_thm NADD_UBOUND := prove
 (hol!`!x. ?B N. !n. N <= n ==> fn x n <= B * n`,
  GEN_TAC THEN X_CHOOSE_THEN hol!`A1:num`
    (X_CHOOSE_TAC hol!`A2:num`) (SPEC hol!`x:nadd` NADD_BOUND) THEN
  EXISTS_TAC hol!`A1 + A2` THEN EXISTS_TAC hol!`1` THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC hol!`A1 * n + A2` THEN ASM_REWRITE_TAC [] THEN
  REWRITE_TAC [RIGHT_ADD_DISTRIB, LE_ADD_LCANCEL] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM (do el 3 (← CONJUNCTS MULT_CLAUSES))] THEN
  ASM_REWRITE_TAC [LE_MULT_LCANCEL])

hol_thm NADD_NONZERO := prove
 (hol!`!x. ~(x === &0) ==> ?N. !n. N <= n ==> ~(fn x n = 0)`,
  GEN_TAC THEN DISCH_THEN (MP_TAC ∘ MATCH_MP NADD_ARCH_MULT) THEN
  DISCH_THEN (MP_TAC ∘ SPEC hol!`1`) THEN
  REWRITE_TAC [nadd_le, NADD_MUL, NADD_OF_NUM, MULT_CLAUSES] THEN
  DISCH_THEN (X_CHOOSE_THEN hol!`A1:num` (X_CHOOSE_TAC hol!`A2:num`)) THEN
  EXISTS_TAC hol!`A2 + 1` THEN X_GEN_TAC hol!`n:num` THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM (fun th => do UNDISCH_TAC (check is_forall (concl (← th)))) THEN
  REWRITE_TAC [NOT_FORALL_THM, NOT_LE, GSYM LE_SUC_LT, ADD1] THEN
  EXISTS_TAC hol!`n:num` THEN ASM_REWRITE_TAC [MULT_CLAUSES, ADD_CLAUSES])

hol_thm NADD_LBOUND := prove
 (hol!`!x. ~(x === &0) ==> ?A N. !n. N <= n ==> n <= A * fn x n`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM (X_CHOOSE_TAC hol!`N:num` ∘ MATCH_MP NADD_NONZERO) THEN
  FIRST_ASSUM (MP_TAC ∘ MATCH_MP NADD_ARCH_MULT) THEN
  DISCH_THEN (MP_TAC ∘ SPEC hol!`1`) THEN
  REWRITE_TAC [nadd_le, NADD_MUL, NADD_OF_NUM, MULT_CLAUSES] THEN
  DISCH_THEN (X_CHOOSE_THEN hol!`A1:num` (X_CHOOSE_TAC hol!`A2:num`)) THEN
  EXISTS_TAC hol!`A1 + A2` THEN EXISTS_TAC hol!`N:num` THEN GEN_TAC THEN
  DISCH_THEN (ANTE_RES_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC hol!`A1 * fn x n + A2` THEN
  ASM_REWRITE_TAC [RIGHT_ADD_DISTRIB, LE_ADD_LCANCEL] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM (do el 3 (← CONJUNCTS MULT_CLAUSES))] THEN
  REWRITE_TAC [LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
  REWRITE_TAC [GSYM (apply_conv (REWRITE_CONV [ARITH_SUC]) hol!`SUC 0`)] THEN
  ASM_REWRITE_TAC [GSYM NOT_LT, LT])

/-! ### Auxiliary function for the multiplicative inverse. -/

hol_thm nadd_rinv := new_definition
 hol!`nadd_rinv(x) = \n. (n * n) DIV (fn x n)`

hol_thm NADD_MUL_LINV_LEMMA0 := prove
 (hol!`!x. ~(x === &0) ==> ?A B. !n. nadd_rinv x n <= A * n + B`,
  GEN_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC [BOUNDS_IGNORE] THEN
  FIRST_ASSUM (MP_TAC ∘ MATCH_MP NADD_LBOUND) THEN
  DISCH_THEN (X_CHOOSE_THEN hol!`A:num` (X_CHOOSE_TAC hol!`N:num`)) THEN
  MAP_EVERY EXISTS_TAC [hol!`A:num`, hol!`0`, hol!`SUC N`] THEN
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [ADD_CLAUSES] THEN
  MP_TAC (SPECL [hol!`nadd_rinv x n`, hol!`A * n`, hol!`n:num`] LE_MULT_RCANCEL) THEN
  UNDISCH_TAC hol!`SUC N <= n` THEN ASM_CASES_TAC hol!`n = 0` THEN
  ASM_REWRITE_TAC [LE, NOT_SUC] THEN DISCH_TAC THEN
  DISCH_THEN (SUBST1_TAC ∘ SYM) THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC hol!`nadd_rinv x n * A * fn x n` THEN
  ASM_REWRITE_TAC [LE_MULT_LCANCEL] THEN CONJ_TAC THENL
   [DISJ2_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC hol!`SUC N` THEN ASM_REWRITE_TAC [LE, LE_REFL],
    GEN_REWRITE_TAC LAND_CONV [MULT_SYM] THEN
    REWRITE_TAC [GSYM MULT_ASSOC, LE_MULT_LCANCEL] THEN
    DISJ2_TAC THEN ASM_CASES_TAC hol!`fn x n = 0` THEN
    ASM_REWRITE_TAC [MULT_CLAUSES, LE_0, nadd_rinv] THEN
    FIRST_ASSUM (MP_TAC ∘ MATCH_MP DIVISION) THEN
    DISCH_THEN (fun t => GEN_REWRITE_TAC RAND_CONV [CONJUNCT1 (SPEC_ALL t)]) THEN
    GEN_REWRITE_TAC LAND_CONV [MULT_SYM] THEN REWRITE_TAC [LE_ADD]])

hol_thm NADD_MUL_LINV_LEMMA1 := prove
 (hol!`!x n. ~(fn x n = 0) ==> dist(fn x n * nadd_rinv(x) n, n * n) <= fn x n`,
  REPEAT GEN_TAC THEN DISCH_THEN (MP_TAC ∘ MATCH_MP DIVISION) THEN
  DISCH_THEN (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC ∘ SPEC hol!`n * n`) THEN
  REWRITE_TAC [nadd_rinv] THEN
  GEN_REWRITE_TAC (LAND_CONV ∘ RAND_CONV ∘ LAND_CONV) [MULT_SYM] THEN
  REWRITE_TAC [DIST_RADD_0] THEN MATCH_MP_TAC LT_IMP_LE THEN
  FIRST_ASSUM MATCH_ACCEPT_TAC)

hol_thm NADD_MUL_LINV_LEMMA2 := prove
 (hol!`!x. ~(x === &0) ==> ?N. !n. N <= n ==>
         dist(fn x n * nadd_rinv(x) n, n * n) <= fn x n`,
  GEN_TAC THEN DISCH_THEN (MP_TAC ∘ MATCH_MP NADD_NONZERO) THEN
  DISCH_THEN (X_CHOOSE_TAC hol!`N:num`) THEN EXISTS_TAC hol!`N:num` THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NADD_MUL_LINV_LEMMA1 THEN
  FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [])

hol_thm NADD_MUL_LINV_LEMMA3 := prove
 (hol!`!x. ~(x === &0) ==> ?N. !m n. N <= n ==>
        dist(m * fn x m * fn x n * nadd_rinv(x) n,
             m * fn x m * n * n) <= m * fn x m * fn x n`,
  GEN_TAC THEN DISCH_THEN (MP_TAC ∘ MATCH_MP NADD_MUL_LINV_LEMMA2) THEN
  DISCH_THEN (X_CHOOSE_TAC hol!`N:num`) THEN EXISTS_TAC hol!`N:num` THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC [GSYM DIST_LMUL, MULT_ASSOC] THEN
  REWRITE_TAC [LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
  FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [])

hol_thm NADD_MUL_LINV_LEMMA4 := prove
 (hol!`!x. ~(x === &0) ==> ?N. !m n. N <= m /\ N <= n ==>
        (fn x m * fn x n) * dist(m * nadd_rinv(x) n,n * nadd_rinv(x) m) <=
          (m * n) * dist(m * fn x n,n * fn x m) + (fn x m * fn x n) * (m + n)`,
  GEN_TAC THEN DISCH_THEN (MP_TAC ∘ MATCH_MP NADD_MUL_LINV_LEMMA3) THEN
  DISCH_THEN (X_CHOOSE_TAC hol!`N:num`) THEN EXISTS_TAC hol!`N:num` THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC [DIST_LMUL, LEFT_ADD_DISTRIB] THEN
  GEN_REWRITE_TAC (RAND_CONV ∘ LAND_CONV) [DIST_SYM] THEN
  MATCH_MP_TAC DIST_TRIANGLES_LE THEN CONJ_TAC THENL
   [ANTE_RES_THEN (MP_TAC ∘ SPEC hol!`m:num`) (ASSUME hol!`N <= n`),
    ANTE_RES_THEN (MP_TAC ∘ SPEC hol!`n:num`) (ASSUME hol!`N <= m`)] THEN
  MATCH_MP_TAC EQ_IMP THEN REWRITE_TAC [MULT_AC])

hol_thm NADD_MUL_LINV_LEMMA5 := prove
 (hol!`!x. ~(x === &0) ==> ?B N. !m n. N <= m /\ N <= n ==>
        (fn x m * fn x n) * dist(m * nadd_rinv(x) n,n * nadd_rinv(x) m) <=
        B * (m * n) * (m + n)`,
  GEN_TAC THEN DISCH_THEN (MP_TAC ∘ MATCH_MP NADD_MUL_LINV_LEMMA4) THEN
  DISCH_THEN (X_CHOOSE_TAC hol!`N1:num`) THEN
  X_CHOOSE_TAC hol!`B1:num` (SPEC hol!`x:nadd` NADD_CAUCHY) THEN
  X_CHOOSE_THEN hol!`B2:num` (X_CHOOSE_TAC hol!`N2:num`)
    (SPEC hol!`x:nadd` NADD_UBOUND) THEN
  EXISTS_TAC hol!`B1 + B2 * B2` THEN EXISTS_TAC hol!`N1 + N2` THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC hol!`(m * n) * dist(m * fn x n,n * fn x m) +
              (fn x m * fn x n) * (m + n)` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC hol!`N1 + N2` THEN
    ASM_REWRITE_TAC [LE_ADD, LE_ADDR],
    REWRITE_TAC [RIGHT_ADD_DISTRIB] THEN MATCH_MP_TAC LE_ADD2] THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [MULT_SYM] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM MULT_ASSOC] THEN
    GEN_REWRITE_TAC (funpow 2 RAND_CONV) [MULT_SYM] THEN
    ASM_REWRITE_TAC [LE_MULT_LCANCEL],
    ONCE_REWRITE_TAC [apply_conv (AC MULT_AC)
    hol!`(a * b) * (c * d) * e = ((a * c) * (b * d)) * e`] THEN
    REWRITE_TAC [LE_MULT_RCANCEL] THEN DISJ1_TAC THEN
    MATCH_MP_TAC LE_MULT2 THEN CONJ_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC hol!`N1 + N2` THEN
    ASM_REWRITE_TAC [LE_ADD, LE_ADDR]])

hol_thm NADD_MUL_LINV_LEMMA6 := prove
 (hol!`!x. ~(x === &0) ==> ?B N. !m n. N <= m /\ N <= n ==>
        (m * n) * dist(m * nadd_rinv(x) n,n * nadd_rinv(x) m) <=
        B * (m * n) * (m + n)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM (MP_TAC ∘ MATCH_MP NADD_MUL_LINV_LEMMA5) THEN
  DISCH_THEN (X_CHOOSE_THEN hol!`B1:num` (X_CHOOSE_TAC hol!`N1:num`)) THEN
  FIRST_ASSUM (MP_TAC ∘ MATCH_MP NADD_LBOUND) THEN
  DISCH_THEN (X_CHOOSE_THEN hol!`B2:num` (X_CHOOSE_TAC hol!`N2:num`)) THEN
  EXISTS_TAC hol!`B1 * B2 * B2` THEN EXISTS_TAC hol!`N1 + N2` THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC hol!`(B2 * B2) * (fn x m * fn x n) *
              dist (m * nadd_rinv x n,n * nadd_rinv x m)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC [MULT_ASSOC, LE_MULT_RCANCEL] THEN DISJ1_TAC THEN
    ONCE_REWRITE_TAC [apply_conv (AC MULT_AC)
    hol!`((a * b) * c) * d = (a * c) * (b * d)`] THEN
    MATCH_MP_TAC LE_MULT2 THEN CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC,
    ONCE_REWRITE_TAC [apply_conv (AC MULT_AC)
    hol!`(a * b * c) * (d * e) * f = (b * c) * (a * (d * e) * f)`] THEN
    REWRITE_TAC [LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC hol!`N1 + N2` THEN
  ASM_REWRITE_TAC [LE_ADD, LE_ADDR])

hol_thm NADD_MUL_LINV_LEMMA7 := prove
 (hol!`!x. ~(x === &0) ==> ?B N. !m n. N <= m /\ N <= n ==>
        dist(m * nadd_rinv(x) n,n * nadd_rinv(x) m) <= B * (m + n)`,
  GEN_TAC THEN DISCH_THEN (MP_TAC ∘ MATCH_MP NADD_MUL_LINV_LEMMA6) THEN
  DISCH_THEN (X_CHOOSE_THEN hol!`B:num` (X_CHOOSE_TAC hol!`N:num`)) THEN
  MAP_EVERY EXISTS_TAC [hol!`B:num`, hol!`N + 1`] THEN
  MAP_EVERY X_GEN_TAC [hol!`m:num`, hol!`n:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN hol!`N <= m /\ N <= n` MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC hol!`N + 1` THEN
    ASM_REWRITE_TAC [LE_ADD],
    DISCH_THEN (ANTE_RES_THEN MP_TAC) THEN
    ONCE_REWRITE_TAC [apply_conv (AC MULT_AC)
    hol!`a * b * c = b * a * c`] THEN
    REWRITE_TAC [LE_MULT_LCANCEL] THEN
    DISCH_THEN (DISJ_CASES_THEN2 MP_TAC ACCEPT_TAC) THEN
    CONV_TAC CONTRAPOS_CONV THEN DISCH_THEN (K ALL_TAC) THEN
    ONCE_REWRITE_TAC [GSYM (CONJUNCT1 LE)] THEN
    REWRITE_TAC [NOT_LE, GSYM LE_SUC_LT] THEN
    REWRITE_TAC [EQT_ELIM (apply_conv (REWRITE_CONV [ARITH]) hol!`SUC 0 = 1 * 1`)] THEN
    MATCH_MP_TAC LE_MULT2 THEN CONJ_TAC THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC hol!`N + 1` THEN
    ASM_REWRITE_TAC [LE_ADDR]])

hol_thm NADD_MUL_LINV_LEMMA7a := prove
 (hol!`!x. ~(x === &0) ==> !N. ?A B. !m n. m <= N ==>
        dist(m * nadd_rinv(x) n,n * nadd_rinv(x) m) <= A * n + B`,
  GEN_TAC THEN DISCH_THEN (MP_TAC ∘ MATCH_MP NADD_MUL_LINV_LEMMA0) THEN
  DISCH_THEN (X_CHOOSE_THEN hol!`A0:num` (X_CHOOSE_TAC hol!`B0:num`)) THEN
  INDUCT_TAC THENL
   [MAP_EVERY EXISTS_TAC [hol!`nadd_rinv x 0`, hol!`0`] THEN
    REPEAT GEN_TAC THEN REWRITE_TAC [LE] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC [MULT_CLAUSES, DIST_LZERO, ADD_CLAUSES] THEN
    GEN_REWRITE_TAC RAND_CONV [MULT_SYM] THEN MATCH_ACCEPT_TAC LE_REFL,
    FIRST_ASSUM (X_CHOOSE_THEN hol!`A:num` (X_CHOOSE_TAC hol!`B:num`)) THEN
    EXISTS_TAC hol!`A + (nadd_rinv(x)(SUC N) + SUC N * A0)` THEN
    EXISTS_TAC hol!`SUC N * B0 + B` THEN
    REPEAT GEN_TAC THEN REWRITE_TAC [LE] THEN
    DISCH_THEN (DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THENL
     [MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC hol!`SUC N * nadd_rinv x n + n * nadd_rinv x (SUC N)` THEN
      REWRITE_TAC [DIST_ADDBOUND] THEN REWRITE_TAC [RIGHT_ADD_DISTRIB] THEN
      ONCE_REWRITE_TAC [apply_conv (AC ADD_AC)
    hol!`(a + b + c) + d + e = (c + d) + (b + a + e)`] THEN
      MATCH_MP_TAC LE_ADD2 THEN CONJ_TAC THENL
       [REWRITE_TAC [GSYM MULT_ASSOC, GSYM LEFT_ADD_DISTRIB] THEN
        ASM_REWRITE_TAC [LE_MULT_LCANCEL],
        GEN_REWRITE_TAC LAND_CONV [MULT_SYM] THEN
        MATCH_ACCEPT_TAC LE_ADD],
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC hol!`A * n + B` THEN CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [],
        REWRITE_TAC [ADD_ASSOC, LE_ADD_RCANCEL] THEN
        REWRITE_TAC [RIGHT_ADD_DISTRIB, GSYM ADD_ASSOC, LE_ADD]]]])

hol_thm NADD_MUL_LINV_LEMMA8 := prove
 (hol!`!x. ~(x === &0) ==>
        ?B. !m n. dist(m * nadd_rinv(x) n,n * nadd_rinv(x) m) <= B * (m + n)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM (MP_TAC ∘ MATCH_MP NADD_MUL_LINV_LEMMA7) THEN
  DISCH_THEN (X_CHOOSE_THEN hol!`B0:num` (X_CHOOSE_TAC hol!`N:num`)) THEN
  FIRST_ASSUM (MP_TAC ∘ SPEC hol!`N:num` ∘ MATCH_MP NADD_MUL_LINV_LEMMA7a) THEN
  DISCH_THEN (X_CHOOSE_THEN hol!`A:num` (X_CHOOSE_TAC hol!`B:num`)) THEN
  MATCH_MP_TAC BOUNDS_NOTZERO THEN REWRITE_TAC [DIST_REFL] THEN
  EXISTS_TAC hol!`A + B0` THEN EXISTS_TAC hol!`B:num` THEN REPEAT GEN_TAC THEN
  DISJ_CASES_THEN2 ASSUME_TAC MP_TAC (SPECL [hol!`N:num`, hol!`m:num`] LE_CASES) THENL
   [DISJ_CASES_THEN2 ASSUME_TAC MP_TAC (SPECL [hol!`N:num`, hol!`n:num`] LE_CASES)
    THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC hol!`B0 * (m + n)` THEN CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [],
        GEN_REWRITE_TAC (RAND_CONV ∘ funpow 2 LAND_CONV) [ADD_SYM] THEN
        REWRITE_TAC [RIGHT_ADD_DISTRIB, GSYM ADD_ASSOC, LE_ADD]],
      DISCH_THEN (ANTE_RES_THEN ASSUME_TAC) THEN
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC hol!`A * m + B` THEN
      ONCE_REWRITE_TAC [DIST_SYM] THEN
      ASM_REWRITE_TAC [LE_ADD_RCANCEL] THEN
      REWRITE_TAC [LEFT_ADD_DISTRIB, RIGHT_ADD_DISTRIB, GSYM ADD_ASSOC,
        LE_ADD]],
    DISCH_THEN (ANTE_RES_THEN ASSUME_TAC) THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC hol!`A * n + B` THEN
    ASM_REWRITE_TAC [LE_ADD_RCANCEL] THEN
    GEN_REWRITE_TAC (RAND_CONV ∘ RAND_CONV) [ADD_SYM] THEN
    REWRITE_TAC [LEFT_ADD_DISTRIB, RIGHT_ADD_DISTRIB, GSYM ADD_ASSOC,
      LE_ADD]])

/-! ### Now the multiplicative inverse proper. -/

hol_thm nadd_inv := new_definition
  hol!`nadd_inv(x) = if x === &0 then &0 else afn(nadd_rinv x)`

hol_step do override_interface ("inv", ← hol!`nadd_inv:nadd->nadd`)

hol_thm NADD_INV := prove
 (hol!`!x. fn(nadd_inv x) = if x === &0 then (\n. 0) else nadd_rinv x`,
  GEN_TAC THEN REWRITE_TAC [nadd_inv] THEN
  ASM_CASES_TAC hol!`x === &0` THEN ASM_REWRITE_TAC [NADD_OF_NUM, MULT_CLAUSES] THEN
  REWRITE_TAC [GSYM nadd_rep, is_nadd] THEN
  MATCH_MP_TAC NADD_MUL_LINV_LEMMA8 THEN POP_ASSUM ACCEPT_TAC)

hol_thm NADD_MUL_LINV := prove
 (hol!`!x. ~(x === &0) ==> inv(x) ** x === &1`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [nadd_eq, NADD_MUL] THEN
  ONCE_REWRITE_TAC [BOUNDS_DIVIDED] THEN
  X_CHOOSE_THEN hol!`A1:num` (X_CHOOSE_TAC hol!`B1:num`)
   (SPECL [hol!`inv(x)`, hol!`x:nadd`] NADD_ALTMUL) THEN
  REWRITE_TAC [DIST_LMUL, NADD_OF_NUM, MULT_CLAUSES] THEN
  FIRST_ASSUM (X_CHOOSE_TAC hol!`N:num` ∘ MATCH_MP NADD_MUL_LINV_LEMMA2) THEN
  X_CHOOSE_THEN hol!`A':num` (X_CHOOSE_TAC hol!`B':num`)
    (SPEC hol!`x:nadd` NADD_BOUND) THEN
  SUBGOAL_THEN hol!`?A2 B2. !n. dist(fn x n * nadd_rinv x n,n * n) <= A2 * n + B2`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC hol!`A':num` THEN ONCE_REWRITE_TAC [BOUNDS_IGNORE] THEN
    MAP_EVERY EXISTS_TAC [hol!`B':num`, hol!`N:num`] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC hol!`fn x n` THEN ASM_REWRITE_TAC [] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [],
    MAP_EVERY EXISTS_TAC [hol!`A1 + A2`, hol!`B1 + B2`] THEN
    GEN_TAC THEN MATCH_MP_TAC DIST_TRIANGLE_LE THEN
    EXISTS_TAC hol!`fn (inv x) n * fn x n` THEN
    REWRITE_TAC [RIGHT_ADD_DISTRIB] THEN
    ONCE_REWRITE_TAC [apply_conv (AC ADD_AC)
    hol!`(a + b) + c + d = (a + c) + (b + d)`] THEN
    MATCH_MP_TAC LE_ADD2 THEN ASM_REWRITE_TAC [] THEN
    GEN_REWRITE_TAC (LAND_CONV ∘ RAND_CONV ∘ LAND_CONV) [MULT_SYM] THEN
    ASM_REWRITE_TAC [NADD_INV]])

hol_thm NADD_INV_0 := prove
 (hol!`inv(&0) === &0`,
  REWRITE_TAC [nadd_inv, NADD_EQ_REFL])

/-! ### Welldefinedness follows from already established principles because if
x = y then y' = y' 1 = y' (x' x) = y' (x' y) = (y' y) x' = 1 x' = x' -/

def NADD_INV_WELLDEF.TAC (tm : HolM Term) (ths : List (HolM Thm)) : Tactic :=
  MATCH_MP_TAC NADD_EQ_TRANS THEN EXISTS_TAC tm THEN
  CONJ_TAC THENL [ALL_TAC, ASM_MESON_TAC ths]

open NADD_INV_WELLDEF in
hol_thm NADD_INV_WELLDEF := prove
 (hol!`!x y. x === y ==> inv(x) === inv(y)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC hol!`x === &0` THENL
   [SUBGOAL_THEN hol!`y === &0` ASSUME_TAC THENL
     [ASM_MESON_TAC [NADD_EQ_TRANS, NADD_EQ_SYM],
      ASM_REWRITE_TAC [nadd_inv, NADD_EQ_REFL]],
    SUBGOAL_THEN hol!`~(y === &0)` ASSUME_TAC THENL
     [ASM_MESON_TAC [NADD_EQ_TRANS, NADD_EQ_SYM], ALL_TAC]] THEN
  TAC hol!`inv(y) ** &1`
      [NADD_MUL_SYM, NADD_MUL_LID, NADD_EQ_TRANS] THEN
  TAC hol!`inv(y) ** (inv(x) ** x)`
      [NADD_MUL_LINV, NADD_MUL_WELLDEF, NADD_EQ_REFL] THEN
  TAC hol!`inv(y) ** (inv(x) ** y)`
      [NADD_MUL_WELLDEF, NADD_EQ_REFL, NADD_EQ_SYM] THEN
  TAC hol!`(inv(y) ** y) ** inv(x)`
      [NADD_MUL_ASSOC, NADD_MUL_SYM, NADD_EQ_TRANS,
       NADD_MUL_WELLDEF, NADD_EQ_REFL] THEN
  ASM_MESON_TAC [NADD_MUL_LINV, NADD_MUL_WELLDEF, NADD_EQ_REFL,
    NADD_MUL_LID, NADD_EQ_TRANS, NADD_EQ_SYM])

/-! ### Definition of the new type. -/

/-! Upstream `hreal_tybij` is a pair. -/
hol_thm (hreal_tybij_1, hreal_tybij_2) :=
  define_quotient_type "hreal" ("mk_hreal", "dest_hreal") hol!`(===)`

hol_step do
  for (s, tm) in [
    ("+", hol!`hreal_add:hreal->hreal->hreal`),
    ("*", hol!`hreal_mul:hreal->hreal->hreal`),
    ("<=", hol!`hreal_le:hreal->hreal->bool`)] do
    overload_interface (s, ← tm)

hol_step do
  for (s, tm) in [
    ("&", hol!`hreal_of_num:num->hreal`),
    ("inv", hol!`hreal_inv:hreal->hreal`)] do
    override_interface (s, ← tm)

hol_thm (hreal_of_num, hreal_of_num_th) :=
  lift_function hreal_tybij_2 (NADD_EQ_REFL, NADD_EQ_TRANS)
  "hreal_of_num" NADD_OF_NUM_WELLDEF

hol_thm (hreal_add, hreal_add_th) :=
  lift_function hreal_tybij_2 (NADD_EQ_REFL, NADD_EQ_TRANS)
  "hreal_add" NADD_ADD_WELLDEF

hol_thm (hreal_mul, hreal_mul_th) :=
  lift_function hreal_tybij_2 (NADD_EQ_REFL, NADD_EQ_TRANS)
  "hreal_mul" NADD_MUL_WELLDEF

hol_thm (hreal_le, hreal_le_th) :=
  lift_function hreal_tybij_2 (NADD_EQ_REFL, NADD_EQ_TRANS)
  "hreal_le" NADD_LE_WELLDEF

hol_thm (hreal_inv, hreal_inv_th) :=
  lift_function hreal_tybij_2 (NADD_EQ_REFL, NADD_EQ_TRANS)
  "hreal_inv" NADD_INV_WELLDEF

hol_thm HREAL_COMPLETE := do
  let th1 ← ASSUME hol!`(P:nadd->bool) = (\x. Q(mk_hreal((===) x)))`
  let th2 ← BETA_RULE (AP_THM th1 hol!`x:nadd`)
  let th3 ← lift_theorem (hreal_tybij_1, hreal_tybij_2)
              (NADD_EQ_REFL, NADD_EQ_SYM, NADD_EQ_TRANS)
              [hreal_of_num_th, hreal_add_th, hreal_mul_th, hreal_le_th, th2]
              (SPEC_ALL NADD_COMPLETE)
  let th4 ← MATCH_MP (DISCH_ALL th3) (REFL hol!`\x. Q(mk_hreal((===) x)):bool`)
  CONV_RULE (GEN_ALPHA_CONV hol!`P:hreal->bool`) (GEN_ALL th4)

hol_thms [HREAL_OF_NUM_EQ, HREAL_OF_NUM_LE, HREAL_OF_NUM_ADD, HREAL_OF_NUM_MUL, HREAL_LE_REFL,
  HREAL_LE_TRANS, HREAL_LE_ANTISYM, HREAL_LE_TOTAL, HREAL_LE_ADD, HREAL_LE_EXISTS, HREAL_ARCH,
  HREAL_ADD_SYM, HREAL_ADD_ASSOC, HREAL_ADD_LID, HREAL_ADD_LCANCEL, HREAL_MUL_SYM,
  HREAL_MUL_ASSOC, HREAL_MUL_LID, HREAL_ADD_LDISTRIB, HREAL_MUL_LINV, HREAL_INV_0] :=
  runAll ([NADD_OF_NUM_EQ, NADD_OF_NUM_LE, NADD_OF_NUM_ADD, NADD_OF_NUM_MUL,
  NADD_LE_REFL, NADD_LE_TRANS, NADD_LE_ANTISYM, NADD_LE_TOTAL, NADD_LE_ADD,
  NADD_LE_EXISTS, NADD_ARCH, NADD_ADD_SYM, NADD_ADD_ASSOC, NADD_ADD_LID,
  NADD_ADD_LCANCEL, NADD_MUL_SYM, NADD_MUL_ASSOC, NADD_MUL_LID, NADD_LDISTRIB,
  NADD_MUL_LINV, NADD_INV_0].map
    (lift_theorem (hreal_tybij_1, hreal_tybij_2)
    (NADD_EQ_REFL, NADD_EQ_SYM, NADD_EQ_TRANS)
    [hreal_of_num_th, hreal_add_th, hreal_mul_th, hreal_le_th, hreal_inv_th]))

/-! ### Consequential theorems needed later. -/

hol_thm HREAL_LE_EXISTS_DEF := prove
 (hol!`!m n. m <= n <=> ?d. n = m + d`,
  REPEAT GEN_TAC THEN EQ_TAC THEN REWRITE_TAC [HREAL_LE_EXISTS] THEN
  DISCH_THEN (CHOOSE_THEN SUBST1_TAC) THEN REWRITE_TAC [HREAL_LE_ADD])

hol_thm HREAL_EQ_ADD_LCANCEL := prove
 (hol!`!m n p. (m + n = m + p) <=> (n = p)`,
  REPEAT GEN_TAC THEN EQ_TAC THEN REWRITE_TAC [HREAL_ADD_LCANCEL] THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC)

hol_thm HREAL_EQ_ADD_RCANCEL := prove
 (hol!`!m n p. (m + p = n + p) <=> (m = n)`,
  ONCE_REWRITE_TAC [HREAL_ADD_SYM] THEN REWRITE_TAC [HREAL_EQ_ADD_LCANCEL])

hol_thm HREAL_LE_ADD_LCANCEL := prove
 (hol!`!m n p. (m + n <= m + p) <=> (n <= p)`,
  REWRITE_TAC [HREAL_LE_EXISTS_DEF, GSYM HREAL_ADD_ASSOC,
    HREAL_EQ_ADD_LCANCEL])

hol_thm HREAL_LE_ADD_RCANCEL := prove
 (hol!`!m n p. (m + p <= n + p) <=> (m <= n)`,
  ONCE_REWRITE_TAC [HREAL_ADD_SYM] THEN MATCH_ACCEPT_TAC HREAL_LE_ADD_LCANCEL)

hol_thm HREAL_ADD_RID := prove
 (hol!`!n. n + &0 = n`,
  ONCE_REWRITE_TAC [HREAL_ADD_SYM] THEN MATCH_ACCEPT_TAC HREAL_ADD_LID)

hol_thm HREAL_ADD_RDISTRIB := prove
 (hol!`!m n p. (m + n) * p = m * p + n * p`,
  ONCE_REWRITE_TAC [HREAL_MUL_SYM] THEN MATCH_ACCEPT_TAC HREAL_ADD_LDISTRIB)

hol_thm HREAL_MUL_LZERO := prove
 (hol!`!m. &0 * m = &0`,
  GEN_TAC THEN MP_TAC (SPECL [hol!`&0`, hol!`&1`, hol!`m:hreal`] HREAL_ADD_RDISTRIB) THEN
  REWRITE_TAC [HREAL_ADD_LID] THEN
  GEN_REWRITE_TAC (funpow 2 LAND_CONV) [GSYM HREAL_ADD_LID] THEN
  REWRITE_TAC [HREAL_EQ_ADD_RCANCEL] THEN
  DISCH_THEN (ACCEPT_TAC ∘ SYM))

hol_thm HREAL_MUL_RZERO := prove
 (hol!`!m. m * &0 = &0`,
  ONCE_REWRITE_TAC [HREAL_MUL_SYM] THEN MATCH_ACCEPT_TAC HREAL_MUL_LZERO)

hol_thm HREAL_ADD_AC := prove
 (hol!`(m + n = n + m) /\
   ((m + n) + p = m + (n + p)) /\
   (m + (n + p) = n + (m + p))`,
  REWRITE_TAC [HREAL_ADD_ASSOC, EQT_INTRO (SPEC_ALL HREAL_ADD_SYM)] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_ACCEPT_TAC HREAL_ADD_SYM)

hol_thm HREAL_LE_ADD2 := prove
 (hol!`!a b c d. a <= b /\ c <= d ==> a + c <= b + d`,
  REPEAT GEN_TAC THEN REWRITE_TAC [HREAL_LE_EXISTS_DEF] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC hol!`d1:hreal`)
    (X_CHOOSE_TAC hol!`d2:hreal`)) THEN
  EXISTS_TAC hol!`d1 + d2` THEN ASM_REWRITE_TAC [HREAL_ADD_AC])

hol_thm HREAL_LE_MUL_RCANCEL_IMP := prove
 (hol!`!a b c. a <= b ==> a * c <= b * c`,
  SMT_TAC [HREAL_ADD_RDISTRIB, HREAL_LE_EXISTS_DEF])

/-! ### Define operations on representatives of signed reals. -/

hol_thm treal_of_num := new_definition
  hol!`treal_of_num n = (&n, &0)`

hol_thm treal_neg := new_definition
  hol!`treal_neg ((x:hreal),(y:hreal)) = (y,x)`

hol_thm treal_add := new_definition
  hol!`(x1,y1) treal_add (x2,y2) = (x1 + x2, y1 + y2)`

hol_thm treal_mul := new_definition
  hol!`(x1,y1) treal_mul (x2,y2) = ((x1 * x2) + (y1 * y2),(x1 * y2) + (y1 * x2))`

hol_thm treal_le := new_definition
  hol!`(x1,y1) treal_le (x2,y2) <=> x1 + y2 <= x2 + y1`

hol_thm treal_inv := new_definition
  hol!`treal_inv(x,y) = if x = y then (&0, &0)
                    else if y <= x then (inv(@d. x = y + d), &0)
                    else (&0, inv(@d. y = x + d))`

/-! ### Define the equivalence relation and prove it *is* one. -/

hol_thm treal_eq := new_definition
  hol!`(x1,y1) treal_eq (x2,y2) <=> (x1 + y2 = x2 + y1)`

hol_thm TREAL_EQ_REFL := prove
 (hol!`!x. x treal_eq x`,
  REWRITE_TAC [FORALL_PAIR_THM, treal_eq])

hol_thm TREAL_EQ_SYM := prove
 (hol!`!x y. x treal_eq y <=> y treal_eq x`,
  REWRITE_TAC [FORALL_PAIR_THM, treal_eq, EQ_SYM_EQ])

hol_thm TREAL_EQ_TRANS := prove
 (hol!`!x y z. x treal_eq y /\ y treal_eq z ==> x treal_eq z`,
  REWRITE_TAC [FORALL_PAIR_THM, treal_eq] THEN REPEAT GEN_TAC THEN
  DISCH_THEN (MP_TAC ∘ fun th => do
    let (th1, th2) ← CONJ_PAIR th
    MK_COMB (AP_TERM hol!`(+)` th1, th2)) THEN
  GEN_REWRITE_TAC (LAND_CONV ∘ LAND_CONV) [HREAL_ADD_SYM] THEN
  REWRITE_TAC [GSYM HREAL_ADD_ASSOC, HREAL_EQ_ADD_LCANCEL] THEN
  REWRITE_TAC [HREAL_ADD_ASSOC, HREAL_EQ_ADD_RCANCEL] THEN
  DISCH_THEN (MATCH_ACCEPT_TAC ∘ ONCE_REWRITE_RULE [HREAL_ADD_SYM]))

/-! ### Useful to avoid unnecessary use of the equivalence relation. -/

hol_thm TREAL_EQ_AP := prove
 (hol!`!x y. (x = y) ==> x treal_eq y`,
  SIMP_TAC [TREAL_EQ_REFL])

/-! ### Commutativity properties for injector. -/

hol_thm TREAL_OF_NUM_EQ := prove
 (hol!`!m n. (treal_of_num m treal_eq treal_of_num n) <=> (m = n)`,
  REWRITE_TAC [treal_of_num, treal_eq, HREAL_OF_NUM_EQ, HREAL_ADD_RID])

hol_thm TREAL_OF_NUM_LE := prove
 (hol!`!m n. (treal_of_num m treal_le treal_of_num n) <=> m <= n`,
  REWRITE_TAC [treal_of_num, treal_le, HREAL_OF_NUM_LE, HREAL_ADD_RID])

hol_thm TREAL_OF_NUM_ADD := prove
 (hol!`!m n. (treal_of_num m treal_add treal_of_num n) treal_eq
         (treal_of_num(m + n))`,
  REWRITE_TAC [treal_of_num, treal_eq, treal_add,
   HREAL_OF_NUM_ADD, HREAL_ADD_RID, ADD_CLAUSES])

hol_thm TREAL_OF_NUM_MUL := prove
 (hol!`!m n. (treal_of_num m treal_mul treal_of_num n) treal_eq
         (treal_of_num(m * n))`,
  REWRITE_TAC [treal_of_num, treal_eq, treal_mul,
   HREAL_OF_NUM_MUL, HREAL_MUL_RZERO, HREAL_MUL_LZERO, HREAL_ADD_RID,
   HREAL_ADD_LID, HREAL_ADD_RID, MULT_CLAUSES])

/-! ### Strong forms of equality are useful to simplify welldefinedness proofs. -/

hol_thm TREAL_ADD_SYM_EQ := prove
 (hol!`!x y. x treal_add y = y treal_add x`,
  REWRITE_TAC [FORALL_PAIR_THM, treal_add, PAIR_EQ, HREAL_ADD_SYM])

hol_thm TREAL_MUL_SYM_EQ := prove
 (hol!`!x y. x treal_mul y = y treal_mul x`,
  REWRITE_TAC [FORALL_PAIR_THM, treal_mul, HREAL_MUL_SYM, HREAL_ADD_SYM])

/-! ### Prove the properties of operations on representatives. -/

hol_thm TREAL_ADD_SYM := prove
 (hol!`!x y. (x treal_add y) treal_eq (y treal_add x)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC TREAL_EQ_AP THEN
  MATCH_ACCEPT_TAC TREAL_ADD_SYM_EQ)

hol_thm TREAL_ADD_ASSOC := prove
 (hol!`!x y z. (x treal_add (y treal_add z)) treal_eq
           ((x treal_add y) treal_add z)`,
  SIMP_TAC [FORALL_PAIR_THM, TREAL_EQ_AP, treal_add, HREAL_ADD_ASSOC])

hol_thm TREAL_ADD_LID := prove
 (hol!`!x. ((treal_of_num 0) treal_add x) treal_eq x`,
  REWRITE_TAC [FORALL_PAIR_THM, treal_of_num, treal_add, treal_eq,
              HREAL_ADD_LID])

hol_thm TREAL_ADD_LINV := prove
 (hol!`!x. ((treal_neg x) treal_add x) treal_eq (treal_of_num 0)`,
  REWRITE_TAC [FORALL_PAIR_THM, treal_neg, treal_add, treal_eq, treal_of_num,
              HREAL_ADD_LID, HREAL_ADD_RID, HREAL_ADD_SYM])

hol_thm TREAL_MUL_SYM := prove
 (hol!`!x y. (x treal_mul y) treal_eq (y treal_mul x)`,
  SIMP_TAC [TREAL_EQ_AP, TREAL_MUL_SYM_EQ])

hol_thm TREAL_MUL_ASSOC := prove
 (hol!`!x y z. (x treal_mul (y treal_mul z)) treal_eq
           ((x treal_mul y) treal_mul z)`,
  SIMP_TAC [FORALL_PAIR_THM, TREAL_EQ_AP, treal_mul, HREAL_ADD_LDISTRIB,
           HREAL_ADD_RDISTRIB, GSYM HREAL_MUL_ASSOC, HREAL_ADD_AC])

hol_thm TREAL_MUL_LID := prove
 (hol!`!x. ((treal_of_num 1) treal_mul x) treal_eq x`,
  SIMP_TAC [FORALL_PAIR_THM, treal_of_num, treal_mul, treal_eq] THEN
  REWRITE_TAC [HREAL_MUL_LZERO, HREAL_MUL_LID, HREAL_ADD_LID, HREAL_ADD_RID])

hol_thm TREAL_ADD_LDISTRIB := prove
 (hol!`!x y z. (x treal_mul (y treal_add z)) treal_eq
           ((x treal_mul y) treal_add (x treal_mul z))`,
  SIMP_TAC [FORALL_PAIR_THM, TREAL_EQ_AP, treal_mul, treal_add,
           HREAL_ADD_LDISTRIB, PAIR_EQ, HREAL_ADD_AC])

hol_thm TREAL_LE_REFL := prove
 (hol!`!x. x treal_le x`,
  REWRITE_TAC [FORALL_PAIR_THM, treal_le, HREAL_LE_REFL])

hol_thm TREAL_LE_ANTISYM := prove
 (hol!`!x y. x treal_le y /\ y treal_le x <=> (x treal_eq y)`,
  REWRITE_TAC [FORALL_PAIR_THM, treal_le, treal_eq, HREAL_LE_ANTISYM])

hol_thm TREAL_LE_TRANS := prove
 (hol!`!x y z. x treal_le y /\ y treal_le z ==> x treal_le z`,
  REWRITE_TAC [FORALL_PAIR_THM, treal_le] THEN REPEAT GEN_TAC THEN
  DISCH_THEN (MP_TAC ∘ MATCH_MP HREAL_LE_ADD2) THEN
  GEN_REWRITE_TAC (LAND_CONV ∘ LAND_CONV) [HREAL_ADD_SYM] THEN
  REWRITE_TAC [GSYM HREAL_ADD_ASSOC, HREAL_LE_ADD_LCANCEL] THEN
  REWRITE_TAC [HREAL_ADD_ASSOC, HREAL_LE_ADD_RCANCEL] THEN
  DISCH_THEN (MATCH_ACCEPT_TAC ∘ ONCE_REWRITE_RULE [HREAL_ADD_SYM]))

hol_thm TREAL_LE_TOTAL := prove
 (hol!`!x y. x treal_le y \/ y treal_le x`,
  REWRITE_TAC [FORALL_PAIR_THM, treal_le, HREAL_LE_TOTAL])

hol_thm TREAL_LE_LADD_IMP := prove
 (hol!`!x y z. (y treal_le z) ==> (x treal_add y) treal_le (x treal_add z)`,
  REWRITE_TAC [FORALL_PAIR_THM, treal_le, treal_add] THEN
  REWRITE_TAC [GSYM HREAL_ADD_ASSOC, HREAL_LE_ADD_LCANCEL] THEN
  ONCE_REWRITE_TAC [HREAL_ADD_SYM] THEN
  REWRITE_TAC [GSYM HREAL_ADD_ASSOC, HREAL_LE_ADD_LCANCEL])

hol_thm TREAL_LE_MUL := prove
 (hol!`!x y. (treal_of_num 0) treal_le x /\ (treal_of_num 0) treal_le y
         ==> (treal_of_num 0) treal_le (x treal_mul y)`,
  REWRITE_TAC [FORALL_PAIR_THM, treal_of_num, treal_le, treal_mul] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC [HREAL_ADD_LID, HREAL_ADD_RID] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN (CHOOSE_THEN SUBST1_TAC ∘ MATCH_MP HREAL_LE_EXISTS) THEN
  REWRITE_TAC [HREAL_ADD_LDISTRIB, HREAL_LE_ADD_LCANCEL,
    GSYM HREAL_ADD_ASSOC] THEN
  GEN_REWRITE_TAC RAND_CONV [HREAL_ADD_SYM] THEN
  ASM_REWRITE_TAC [HREAL_LE_ADD_LCANCEL] THEN
  MATCH_MP_TAC HREAL_LE_MUL_RCANCEL_IMP THEN ASM_REWRITE_TAC [])

hol_thm TREAL_INV_0 := prove
 (hol!`treal_inv (treal_of_num 0) treal_eq (treal_of_num 0)`,
  REWRITE_TAC [treal_inv, treal_eq, treal_of_num])

hol_thm TREAL_MUL_LINV := prove
 (hol!`!x. ~(x treal_eq treal_of_num 0) ==>
        (treal_inv(x) treal_mul x) treal_eq (treal_of_num 1)`,
  REWRITE_TAC [FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [hol!`x:hreal`, hol!`y:hreal`] THEN
  PURE_REWRITE_TAC [treal_eq, treal_of_num, treal_mul, treal_inv] THEN
  PURE_REWRITE_TAC [HREAL_ADD_LID, HREAL_ADD_RID] THEN DISCH_TAC THEN
  PURE_ASM_REWRITE_TAC [COND_CLAUSES] THEN COND_CASES_TAC THEN
  PURE_REWRITE_TAC [treal_mul, treal_eq] THEN
  REWRITE_TAC [HREAL_ADD_LID, HREAL_ADD_RID,
              HREAL_MUL_LZERO, HREAL_MUL_RZERO] THENL
   [ALL_TAC,
    DISJ_CASES_THEN MP_TAC (SPECL [hol!`x:hreal`, hol!`y:hreal`] HREAL_LE_TOTAL) THEN
    ASM_REWRITE_TAC [] THEN DISCH_TAC] THEN
  FIRST_ASSUM (MP_TAC ∘ MATCH_MP HREAL_LE_EXISTS) THEN
  DISCH_THEN (MP_TAC ∘ SELECT_RULE) THEN
  DISCH_THEN (fun th => ASSUME_TAC (SYM th) THEN
                       GEN_REWRITE_TAC (LAND_CONV ∘ RAND_CONV) [th]) THEN
  REWRITE_TAC [HREAL_ADD_LDISTRIB] THEN
  GEN_REWRITE_TAC RAND_CONV [HREAL_ADD_SYM] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC HREAL_MUL_LINV THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_ASSUM (fun th => do UNDISCH_TAC (check is_eq (concl (← th)))) THEN
  ASM_REWRITE_TAC [HREAL_ADD_RID] THEN
  PURE_ONCE_REWRITE_TAC [EQ_SYM_EQ] THEN ASM_REWRITE_TAC [])

/-! ### Show that the operations respect the equivalence relation. -/

hol_thm TREAL_OF_NUM_WELLDEF := prove
 (hol!`!m n. (m = n) ==> (treal_of_num m) treal_eq (treal_of_num n)`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_ACCEPT_TAC TREAL_EQ_REFL)

hol_thm TREAL_NEG_WELLDEF := prove
 (hol!`!x1 x2. x1 treal_eq x2 ==> (treal_neg x1) treal_eq (treal_neg x2)`,
  REWRITE_TAC [FORALL_PAIR_THM, treal_neg, treal_eq] THEN REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC [HREAL_ADD_SYM] THEN ASM_REWRITE_TAC [])

hol_thm TREAL_ADD_WELLDEFR := prove
 (hol!`!x1 x2 y. x1 treal_eq x2 ==> (x1 treal_add y) treal_eq (x2 treal_add y)`,
  REWRITE_TAC [FORALL_PAIR_THM, treal_add, treal_eq] THEN
  REWRITE_TAC [HREAL_EQ_ADD_RCANCEL, HREAL_ADD_ASSOC] THEN
  ONCE_REWRITE_TAC [HREAL_ADD_SYM] THEN
  REWRITE_TAC [HREAL_EQ_ADD_RCANCEL, HREAL_ADD_ASSOC])

hol_thm TREAL_ADD_WELLDEF := prove
 (hol!`!x1 x2 y1 y2. x1 treal_eq x2 /\ y1 treal_eq y2 ==>
     (x1 treal_add y1) treal_eq (x2 treal_add y2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC TREAL_EQ_TRANS THEN EXISTS_TAC hol!`x1 treal_add y2` THEN
  CONJ_TAC THENL [ONCE_REWRITE_TAC [TREAL_ADD_SYM_EQ], ALL_TAC] THEN
  MATCH_MP_TAC TREAL_ADD_WELLDEFR THEN ASM_REWRITE_TAC [])

hol_thm TREAL_MUL_WELLDEFR := prove
 (hol!`!x1 x2 y. x1 treal_eq x2 ==> (x1 treal_mul y) treal_eq (x2 treal_mul y)`,
  REWRITE_TAC [FORALL_PAIR_THM, treal_mul, treal_eq] THEN REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC [apply_conv (AC HREAL_ADD_AC)
    hol!`(a + b) + (c + d) = (a + d) + (b + c)`] THEN
  REWRITE_TAC [GSYM HREAL_ADD_RDISTRIB] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC [] THEN AP_TERM_TAC THEN
  ONCE_REWRITE_TAC [HREAL_ADD_SYM] THEN POP_ASSUM SUBST1_TAC THEN REFL_TAC)

hol_thm TREAL_MUL_WELLDEF := prove
 (hol!`!x1 x2 y1 y2. x1 treal_eq x2 /\ y1 treal_eq y2 ==>
     (x1 treal_mul y1) treal_eq (x2 treal_mul y2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC TREAL_EQ_TRANS THEN EXISTS_TAC hol!`x1 treal_mul y2` THEN
  CONJ_TAC THENL [ONCE_REWRITE_TAC [TREAL_MUL_SYM_EQ], ALL_TAC] THEN
  MATCH_MP_TAC TREAL_MUL_WELLDEFR THEN ASM_REWRITE_TAC [])

hol_thm TREAL_EQ_IMP_LE := prove
 (hol!`!x y. x treal_eq y ==> x treal_le y`,
  SIMP_TAC [FORALL_PAIR_THM, treal_eq, treal_le, HREAL_LE_REFL])

hol_thm TREAL_LE_WELLDEF := prove
 (hol!`!x1 x2 y1 y2. x1 treal_eq x2 /\ y1 treal_eq y2 ==>
     (x1 treal_le y1 <=> x2 treal_le y2)`,
  SMT_TAC [TREAL_EQ_IMP_LE, TREAL_EQ_SYM, TREAL_LE_TRANS])

hol_thm TREAL_INV_WELLDEF.lemma := prove
   (hol!`(@d. x = x + d) = &0`,
    MATCH_MP_TAC SELECT_UNIQUE THEN BETA_TAC THEN
    GEN_TAC THEN GEN_REWRITE_TAC (funpow 2 LAND_CONV) [GSYM HREAL_ADD_RID] THEN
    REWRITE_TAC [HREAL_EQ_ADD_LCANCEL] THEN
    MATCH_ACCEPT_TAC EQ_SYM_EQ)

open TREAL_INV_WELLDEF in
hol_thm TREAL_INV_WELLDEF := prove
 (hol!`!x y. x treal_eq y ==> (treal_inv x) treal_eq (treal_inv y)`,
  REWRITE_TAC [FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [hol!`x1:hreal`, hol!`x2:hreal`, hol!`y1:hreal`, hol!`y2:hreal`] THEN
  PURE_REWRITE_TAC [treal_eq, treal_inv] THEN
  ASM_CASES_TAC hol!`x1 :hreal = x2` THEN
  ASM_CASES_TAC hol!`y1 :hreal = y2` THEN ASM_REWRITE_TAC [] THEN
  REWRITE_TAC [TREAL_EQ_REFL] THEN
  DISCH_THEN (MP_TAC ∘ GEN_REWRITE_RULE RAND_CONV [HREAL_ADD_SYM]) THEN
  REWRITE_TAC [HREAL_EQ_ADD_LCANCEL, HREAL_EQ_ADD_RCANCEL] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC [HREAL_LE_REFL, lemma, HREAL_INV_0, TREAL_EQ_REFL] THEN
  ASM_CASES_TAC hol!`x2 <= x1` THEN ASM_REWRITE_TAC [] THENL
   [FIRST_ASSUM (ASSUME_TAC ∘ SYM ∘ SELECT_RULE ∘ MATCH_MP HREAL_LE_EXISTS) THEN
    UNDISCH_TAC hol!`x1 + y2 = x2 + y1` THEN
    FIRST_ASSUM (SUBST1_TAC ∘ SYM) THEN
    REWRITE_TAC [HREAL_EQ_ADD_LCANCEL, GSYM HREAL_ADD_ASSOC] THEN
    DISCH_THEN (SUBST1_TAC ∘ SYM) THEN
    REWRITE_TAC [ONCE_REWRITE_RULE [HREAL_ADD_SYM] HREAL_LE_ADD] THEN
    GEN_REWRITE_TAC (RAND_CONV ∘ LAND_CONV ∘ RAND_CONV ∘ BINDER_CONV ∘
      LAND_CONV) [HREAL_ADD_SYM] THEN
    REWRITE_TAC [HREAL_EQ_ADD_LCANCEL, TREAL_EQ_REFL],
    DISJ_CASES_THEN MP_TAC
      (SPECL [hol!`x1:hreal`, hol!`x2:hreal`] HREAL_LE_TOTAL) THEN
    ASM_REWRITE_TAC [] THEN DISCH_TAC THEN
    FIRST_ASSUM (ASSUME_TAC ∘ SYM ∘ SELECT_RULE ∘ MATCH_MP HREAL_LE_EXISTS) THEN
    UNDISCH_TAC hol!`x1 + y2 = x2 + y1` THEN
    FIRST_ASSUM (SUBST1_TAC ∘ SYM) THEN
    REWRITE_TAC [HREAL_EQ_ADD_LCANCEL, GSYM HREAL_ADD_ASSOC] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC [ONCE_REWRITE_RULE [HREAL_ADD_SYM] HREAL_LE_ADD] THEN
    COND_CASES_TAC THENL
     [UNDISCH_TAC hol!`(@d. x2 = x1 + d) + y1 <= y1:hreal` THEN
      GEN_REWRITE_TAC (LAND_CONV ∘ RAND_CONV) [GSYM HREAL_ADD_LID] THEN
      REWRITE_TAC [ONCE_REWRITE_RULE [HREAL_ADD_SYM] HREAL_LE_ADD_LCANCEL] THEN
      DISCH_TAC THEN SUBGOAL_THEN hol!`(@d. x2 = x1 + d) = &0` MP_TAC THENL
       [ASM_REWRITE_TAC [GSYM HREAL_LE_ANTISYM] THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM HREAL_ADD_LID] THEN
        REWRITE_TAC [HREAL_LE_ADD],
        DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC hol!`x1 + &0 = x2` THEN
        ASM_REWRITE_TAC [HREAL_ADD_RID]],
      GEN_REWRITE_TAC (funpow 3 RAND_CONV ∘ BINDER_CONV ∘ LAND_CONV)
        [HREAL_ADD_SYM] THEN
      REWRITE_TAC [HREAL_EQ_ADD_LCANCEL, TREAL_EQ_REFL]]])

/-! ### Now define the quotient type -- the reals at last! -/

/-! Upstream `real_tybij` is a pair. -/
hol_thm (real_tybij_1, real_tybij_2) :=
  define_quotient_type "real" ("mk_real", "dest_real") hol!`(treal_eq)`

hol_thm (real_of_num, real_of_num_th) :=
  lift_function real_tybij_2 (TREAL_EQ_REFL, TREAL_EQ_TRANS)
  "real_of_num" TREAL_OF_NUM_WELLDEF

hol_thm (real_neg, real_neg_th) :=
  lift_function real_tybij_2 (TREAL_EQ_REFL, TREAL_EQ_TRANS)
  "real_neg" TREAL_NEG_WELLDEF

hol_thm (real_add, real_add_th) :=
  lift_function real_tybij_2 (TREAL_EQ_REFL, TREAL_EQ_TRANS)
  "real_add" TREAL_ADD_WELLDEF

hol_thm (real_mul, real_mul_th) :=
  lift_function real_tybij_2 (TREAL_EQ_REFL, TREAL_EQ_TRANS)
  "real_mul" TREAL_MUL_WELLDEF

hol_thm (real_le, real_le_th) :=
  lift_function real_tybij_2 (TREAL_EQ_REFL, TREAL_EQ_TRANS)
  "real_le" TREAL_LE_WELLDEF

hol_thm (real_inv, real_inv_th) :=
  lift_function real_tybij_2 (TREAL_EQ_REFL, TREAL_EQ_TRANS)
  "real_inv" TREAL_INV_WELLDEF

hol_thms [REAL_ADD_SYM, REAL_ADD_ASSOC, REAL_ADD_LID, REAL_ADD_LINV, REAL_MUL_SYM, REAL_MUL_ASSOC,
  REAL_MUL_LID, REAL_ADD_LDISTRIB, REAL_LE_REFL, REAL_LE_ANTISYM, REAL_LE_TRANS, REAL_LE_TOTAL,
  REAL_LE_LADD_IMP, REAL_LE_MUL, REAL_INV_0, REAL_MUL_LINV, REAL_OF_NUM_EQ, REAL_OF_NUM_LE,
  REAL_OF_NUM_ADD, REAL_OF_NUM_MUL] :=
  runAll ([TREAL_ADD_SYM, TREAL_ADD_ASSOC, TREAL_ADD_LID, TREAL_ADD_LINV,
     TREAL_MUL_SYM, TREAL_MUL_ASSOC, TREAL_MUL_LID,
     TREAL_ADD_LDISTRIB,
     TREAL_LE_REFL, TREAL_LE_ANTISYM, TREAL_LE_TRANS, TREAL_LE_TOTAL,
     TREAL_LE_LADD_IMP, TREAL_LE_MUL,
     TREAL_INV_0, TREAL_MUL_LINV,
     TREAL_OF_NUM_EQ, TREAL_OF_NUM_LE, TREAL_OF_NUM_ADD, TREAL_OF_NUM_MUL].map
    (lift_theorem (real_tybij_1, real_tybij_2)
    (TREAL_EQ_REFL, TREAL_EQ_SYM, TREAL_EQ_TRANS)
    [real_of_num_th, real_neg_th, real_add_th,
     real_mul_th, real_le_th, real_inv_th]))

/-! ### Set up a friendly interface. -/

hol_step parse_as_prefix "--"

hol_step parse_as_infix ("/", 22, "left")

hol_step parse_as_infix ("pow", 24, "left")

hol_step do
  for (s, tm) in [
    ("+", hol!`real_add:real->real->real`),
    ("-", hol!`real_sub:real->real->real`),
    ("*", hol!`real_mul:real->real->real`),
    ("/", hol!`real_div:real->real->real`),
    ("<", hol!`real_lt:real->real->bool`),
    ("<=", hol!`real_le:real->real->bool`),
    (">", hol!`real_gt:real->real->bool`),
    (">=", hol!`real_ge:real->real->bool`),
    ("--", hol!`real_neg:real->real`),
    ("pow", hol!`real_pow:real->num->real`),
    ("inv", hol!`real_inv:real->real`),
    ("abs", hol!`real_abs:real->real`),
    ("max", hol!`real_max:real->real->real`),
    ("min", hol!`real_min:real->real->real`),
    ("&", hol!`real_of_num:num->real`)] do
    overload_interface (s, ← tm)

def prioritize_real : HolM Unit := do prioritize_overload (← mk_type ("real", []))

/-! ### Additional definitions. -/

hol_thm real_sub := new_definition
  hol!`x - y = x + --y`

hol_thm real_lt := new_definition
  hol!`x < y <=> ~(y <= x)`

hol_thm real_ge := new_definition
  hol!`x >= y <=> y <= x`

hol_thm real_gt := new_definition
  hol!`x > y <=> y < x`

hol_thm real_abs := new_definition
  hol!`abs(x) = if &0 <= x then x else --x`

hol_thm real_pow := new_recursive_definition num_RECURSION
  hol!`(x pow 0 = &1) /\
   (!n. x pow (SUC n) = x * (x pow n))`

hol_thm real_div := new_definition
  hol!`x / y = x * inv(y)`

hol_thm real_max := new_definition
  hol!`real_max m n = if m <= n then n else m`

hol_thm real_min := new_definition
  hol!`real_min m n = if m <= n then m else n`

/-! ### Derive the supremum property for an arbitrary bounded nonempty set -/

hol_thm REAL_HREAL_LEMMA1 := prove
 (hol!`?r:hreal->real.
       (!x. &0 <= x <=> ?y. x = r y) /\
       (!y z. y <= z <=> r y <= r z)`,
  EXISTS_TAC hol!`\y. mk_real((treal_eq)(y,hreal_of_num 0))` THEN
  REWRITE_TAC [GSYM real_le_th] THEN
  REWRITE_TAC [treal_le, HREAL_ADD_LID, HREAL_ADD_RID] THEN
  GEN_TAC THEN EQ_TAC THENL
   [MP_TAC (INST [(hol!`dest_real x`, hol!`r:hreal#hreal->bool`)] real_tybij_2) THEN
    REWRITE_TAC [real_tybij_1] THEN
    DISCH_THEN (X_CHOOSE_THEN hol!`p:hreal#hreal` MP_TAC) THEN
    DISCH_THEN (MP_TAC ∘ AP_TERM hol!`mk_real`) THEN
    REWRITE_TAC [real_tybij_1] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC [GSYM real_of_num_th, GSYM real_le_th] THEN
    SUBST1_TAC (GSYM (ISPEC hol!`p:hreal#hreal` PAIR)) THEN
    PURE_REWRITE_TAC [treal_of_num, treal_le] THEN
    PURE_REWRITE_TAC [HREAL_ADD_LID, HREAL_ADD_RID] THEN
    DISCH_THEN (X_CHOOSE_THEN hol!`d:hreal` SUBST1_TAC ∘
      MATCH_MP HREAL_LE_EXISTS) THEN
    EXISTS_TAC hol!`d:hreal` THEN AP_TERM_TAC THEN
    ONCE_REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC hol!`q:hreal#hreal` THEN
    SUBST1_TAC (GSYM (ISPEC hol!`q:hreal#hreal` PAIR)) THEN
    PURE_REWRITE_TAC [treal_eq] THEN
    GEN_REWRITE_TAC (LAND_CONV ∘ RAND_CONV) [HREAL_ADD_SYM] THEN
    REWRITE_TAC [GSYM HREAL_ADD_ASSOC, HREAL_EQ_ADD_LCANCEL] THEN
    REWRITE_TAC [HREAL_ADD_RID],
    DISCH_THEN (CHOOSE_THEN SUBST1_TAC) THEN
    REWRITE_TAC [GSYM real_of_num_th, GSYM real_le_th] THEN
    REWRITE_TAC [treal_of_num, treal_le] THEN
    REWRITE_TAC [HREAL_ADD_LID, HREAL_ADD_RID] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM HREAL_ADD_LID] THEN
    REWRITE_TAC [HREAL_LE_ADD]])

hol_thm REAL_HREAL_LEMMA2 := prove
 (hol!`?h r. (!x:hreal. h(r x) = x) /\
         (!x. &0 <= x ==> (r(h x) = x)) /\
         (!x:hreal. &0 <= r x) /\
         (!x y. x <= y <=> r x <= r y)`,
  STRIP_ASSUME_TAC REAL_HREAL_LEMMA1 THEN
  EXISTS_TAC hol!`\x:real. @y:hreal. x = r y` THEN
  EXISTS_TAC hol!`r:hreal->real` THEN
  ASM_REWRITE_TAC [BETA_THM] THEN
  SUBGOAL_THEN hol!`!y z. ((r:hreal->real) y = r z) <=> (y = z)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC [GSYM REAL_LE_ANTISYM, GSYM HREAL_LE_ANTISYM], ALL_TAC] THEN
  ASM_REWRITE_TAC [GEN_REWRITE_RULE (LAND_CONV ∘ BINDER_CONV) [EQ_SYM_EQ]
    (SPEC_ALL SELECT_REFL), GSYM EXISTS_REFL] THEN
  GEN_TAC THEN DISCH_THEN (ACCEPT_TAC ∘ SYM ∘ SELECT_RULE))

hol_thm REAL_COMPLETE_SOMEPOS := prove
 (hol!`!P. (?x. P x /\ &0 <= x) /\
       (?M. !x. P x ==> x <= M)
       ==> ?M. (!x. P x ==> x <= M) /\
               !M'. (!x. P x ==> x <= M') ==> M <= M'`,
  REPEAT STRIP_TAC THEN STRIP_ASSUME_TAC REAL_HREAL_LEMMA2 THEN
  MP_TAC (SPEC hol!`\y:hreal. (P:real->bool)(r y)` HREAL_COMPLETE) THEN
  BETA_TAC THEN
  (return fun gl => do
     (← SUBGOAL_THEN (funpowM 2 (fun t => return (← dest_imp t).1) gl.2) MP_TAC) gl) THENL
   [CONJ_TAC THENL
     [EXISTS_TAC hol!`(h:real->hreal) x` THEN
      UNDISCH_TAC hol!`(P:real->bool) x` THEN
      MATCH_MP_TAC (TAUT hol!`(b <=> a) ==> a ==> b`) THEN
      AP_TERM_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [],
      EXISTS_TAC hol!`(h:real->hreal) M` THEN
      X_GEN_TAC hol!`y:hreal` THEN DISCH_THEN (ANTE_RES_THEN MP_TAC) THEN
      ASM_REWRITE_TAC [] THEN
      MATCH_MP_TAC (TAUT hol!`(b <=> a) ==> a ==> b`) THEN
      AP_TERM_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC hol!`x:real` THEN
      ASM_REWRITE_TAC [] THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC []],
    MATCH_MP_TAC (TAUT hol!`(b ==> c) ==> a ==> (a ==> b) ==> c`) THEN
    DISCH_THEN (X_CHOOSE_THEN hol!`B:hreal` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC hol!`(r:hreal->real) B` THEN CONJ_TAC THENL
   [X_GEN_TAC hol!`z:real` THEN DISCH_TAC THEN
    DISJ_CASES_TAC (SPECL [hol!`&0`, hol!`z:real`] REAL_LE_TOTAL) THENL
     [ANTE_RES_THEN (SUBST1_TAC ∘ SYM) (ASSUME hol!`&0 <= z`) THEN
      FIRST_ASSUM (fun th => GEN_REWRITE_TAC I [GSYM th]) THEN
      FIRST_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC hol!`(P:real->bool) z` THEN
      MATCH_MP_TAC (TAUT hol!`(b <=> a) ==> a ==> b`) THEN
      AP_TERM_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC [],
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC hol!`&0` THEN
      ASM_REWRITE_TAC []],
    X_GEN_TAC hol!`C:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN hol!`B:hreal <= (h(C:real))` MP_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN
      SUBGOAL_THEN hol!`(r:hreal->real)(h C) = C` (fun th => ASM_REWRITE_TAC [th]),
      ASM_REWRITE_TAC [] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC hol!`x:real` THEN
    ASM_REWRITE_TAC [] THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC []])

hol_thm REAL_COMPLETE.lemma := prove
   (hol!`y = (y - x) + x`,
    REWRITE_TAC [real_sub, GSYM REAL_ADD_ASSOC, REAL_ADD_LINV] THEN
    ONCE_REWRITE_TAC [REAL_ADD_SYM] THEN REWRITE_TAC [REAL_ADD_LID])

open REAL_COMPLETE in
hol_thm REAL_COMPLETE := prove
 (hol!`!P. (?x. P x) /\
       (?M. !x. P x ==> x <= M)
       ==> ?M. (!x. P x ==> x <= M) /\
               !M'. (!x. P x ==> x <= M') ==> M <= M'`,
  REPEAT STRIP_TAC THEN
  DISJ_CASES_TAC (SPECL [hol!`&0`, hol!`x:real`] REAL_LE_TOTAL) THENL
   [MATCH_MP_TAC REAL_COMPLETE_SOMEPOS THEN CONJ_TAC THENL
     [EXISTS_TAC hol!`x:real`, EXISTS_TAC hol!`M:real`] THEN
    ASM_REWRITE_TAC [],
    FIRST_ASSUM (MP_TAC ∘ MATCH_MP REAL_LE_LADD_IMP) THEN
    DISCH_THEN (MP_TAC ∘ SPEC hol!`--x`) THEN
    REWRITE_TAC [REAL_ADD_LINV] THEN
    ONCE_REWRITE_TAC [REAL_ADD_SYM] THEN REWRITE_TAC [REAL_ADD_LID] THEN
    DISCH_TAC THEN
    MP_TAC (SPEC hol!`\y. P(y + x) :bool` REAL_COMPLETE_SOMEPOS) THEN
    BETA_TAC THEN
    (return fun gl => do
     (← SUBGOAL_THEN (funpowM 2 (fun t => return (← dest_imp t).1) gl.2) MP_TAC) gl) THENL
     [CONJ_TAC THENL
       [EXISTS_TAC hol!`&0` THEN ASM_REWRITE_TAC [REAL_LE_REFL, REAL_ADD_LID],
        EXISTS_TAC hol!`M + --x` THEN GEN_TAC THEN
        DISCH_THEN (ANTE_RES_THEN MP_TAC) THEN
        DISCH_THEN (MP_TAC ∘ SPEC hol!`--x` ∘ MATCH_MP REAL_LE_LADD_IMP) THEN
        DISCH_THEN (MP_TAC ∘ ONCE_REWRITE_RULE [REAL_ADD_SYM]) THEN
        REWRITE_TAC [GSYM REAL_ADD_ASSOC] THEN
        REWRITE_TAC [ONCE_REWRITE_RULE [REAL_ADD_SYM] REAL_ADD_LINV] THEN
        REWRITE_TAC [ONCE_REWRITE_RULE [REAL_ADD_SYM] REAL_ADD_LID]],
      MATCH_MP_TAC (TAUT hol!`(b ==> c) ==> a ==> (a ==> b) ==> c`) THEN
      DISCH_THEN (X_CHOOSE_THEN hol!`B:real` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC hol!`B + x` THEN CONJ_TAC THENL
     [GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV ∘ RAND_CONV) [lemma] THEN
      DISCH_THEN (ANTE_RES_THEN
        (MP_TAC ∘ SPEC hol!`x:real` ∘ MATCH_MP REAL_LE_LADD_IMP)) THEN
      ONCE_REWRITE_TAC [REAL_ADD_SYM] THEN
      REWRITE_TAC [real_sub, GSYM REAL_ADD_ASSOC, REAL_ADD_LINV] THEN
      REWRITE_TAC [ONCE_REWRITE_RULE [REAL_ADD_SYM] REAL_ADD_LID] THEN
      REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC [REAL_ADD_SYM] THEN
      ASM_REWRITE_TAC [],
      REPEAT STRIP_TAC THEN SUBGOAL_THEN hol!`B <= M' - x` MP_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN X_GEN_TAC hol!`z:real` THEN DISCH_TAC THEN
        SUBGOAL_THEN hol!`z + x <= M'` MP_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [],
          DISCH_THEN (MP_TAC ∘ SPEC hol!`--x` ∘ MATCH_MP REAL_LE_LADD_IMP) THEN
          ONCE_REWRITE_TAC [REAL_ADD_SYM] THEN
          REWRITE_TAC [real_sub] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN
          AP_TERM_TAC THEN REWRITE_TAC [GSYM REAL_ADD_ASSOC] THEN
          REWRITE_TAC [ONCE_REWRITE_RULE [REAL_ADD_SYM] REAL_ADD_LINV] THEN
          REWRITE_TAC [ONCE_REWRITE_RULE [REAL_ADD_SYM] REAL_ADD_LID]],
         DISCH_THEN (MP_TAC ∘ SPEC hol!`x:real` ∘ MATCH_MP REAL_LE_LADD_IMP) THEN
         MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THENL
          [MATCH_ACCEPT_TAC REAL_ADD_SYM,
           ONCE_REWRITE_TAC [REAL_ADD_SYM] THEN REWRITE_TAC [real_sub] THEN
           REWRITE_TAC [GSYM REAL_ADD_ASSOC, REAL_ADD_LINV] THEN
           REWRITE_TAC [ONCE_REWRITE_RULE [REAL_ADD_SYM] REAL_ADD_LID]]]]])

hol_step do
  for (s, tm) in [
    ("+", hol!`hreal_add:hreal->hreal->hreal`),
    ("*", hol!`hreal_mul:hreal->hreal->hreal`),
    ("<=", hol!`hreal_le:hreal->hreal->bool`),
    ("inv", hol!`hreal_inv:hreal->hreal`)] do
    reduce_interface (s, ← tm)

hol_step List.forM ["**", "++", "<<=", "===", "fn", "afn"] remove_interface

hol_load loadRealaxMl

/-- Load everything up to `realax.ml`. -/
def loadRealax : HolM Unit := do
  loadLists
  loadRealaxMl

end HOL
