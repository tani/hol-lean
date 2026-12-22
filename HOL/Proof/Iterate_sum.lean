import HOL.Proof.Iterate_nsum
/-
The last part of `iterate.ml` of HOL Light (John Harrison, University of Cambridge
Computer Laboratory; copyright John Harrison 1998-2007, Lars Schewe 2007; see its LICENSE):
sums `sum` of real numbers, the conversion `EXPAND_SUM_CONV`, and polynomial functions.
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq

/-! ### Sums of real numbers. -/

hol_step prioritize_real

hol_thm sum := new_definition
  hol!`sum:(A->bool)->(A->real)->real = iterate (+)`

hol_thm NEUTRAL_REAL_ADD := prove
 (hol!`neutral((+):real->real->real) = &0`,
  REWRITE_TAC [neutral] THEN MATCH_MP_TAC SELECT_UNIQUE THEN
  MESON_TAC [REAL_ADD_LID, REAL_ADD_RID])

hol_thm MONOIDAL_REAL_ADD := prove
 (hol!`monoidal((+):real->real->real)`,
  REWRITE_TAC [monoidal, NEUTRAL_REAL_ADD] THEN REAL_ARITH_TAC)

hol_thm SUM_DEGENERATE := prove
 (hol!`!f s:A->bool. ~(FINITE {x | x IN s /\ ~(f x = &0)}) ==> sum s f = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC [sum] THEN
  SIMP_TAC [iterate, support, NEUTRAL_REAL_ADD])

hol_thm SUM_CLAUSES := prove
 (hol!`(!f:A->real. sum {} f = &0) /\
   (!x (f:B->real) s.
        FINITE(s)
        ==> (sum (x INSERT s) f =
             if x IN s then sum s f else f(x) + sum s f))`,
  REWRITE_TAC [sum, GSYM NEUTRAL_REAL_ADD] THEN
  ONCE_REWRITE_TAC [SWAP_FORALL_THM] THEN
  MATCH_MP_TAC ITERATE_CLAUSES THEN REWRITE_TAC [MONOIDAL_REAL_ADD])

hol_thm SUM_UNION := prove
 (hol!`!f s t:A->bool.
        FINITE s /\ FINITE t /\ DISJOINT s t
        ==> sum (s UNION t) f = sum s f + sum t f`,
  SIMP_TAC [sum, ITERATE_UNION, MONOIDAL_REAL_ADD])

hol_thm SUM_DIFF := prove
 (hol!`!f s t:A->bool. FINITE s /\ t SUBSET s ==> (sum (s DIFF t) f = sum s f - sum t f)`,
  SIMP_TAC [REAL_EQ_SUB_LADD, sum, ITERATE_DIFF, MONOIDAL_REAL_ADD])

hol_thm SUM_INCL_EXCL := prove
 (hol!`!s t (f:A->real).
     FINITE s /\ FINITE t
     ==> sum s f + sum t f = sum (s UNION t) f + sum (s INTER t) f`,
  REWRITE_TAC [sum, GSYM NEUTRAL_REAL_ADD] THEN
  MATCH_MP_TAC ITERATE_INCL_EXCL THEN REWRITE_TAC [MONOIDAL_REAL_ADD])

hol_thm SUM_SUPPORT := prove
 (hol!`!f s:A->bool. sum (support (+) f s) f = sum s f`,
  SIMP_TAC [sum, iterate, SUPPORT_SUPPORT])

hol_thm SUM_ADD := prove
 (hol!`!f g s:A->bool. FINITE s ==> (sum s (\x. f(x) + g(x)) = sum s f + sum s g)`,
  SIMP_TAC [sum, ITERATE_OP, MONOIDAL_REAL_ADD])

hol_thm SUM_ADD_GEN := prove
 (hol!`!f g s:A->bool.
       FINITE {x | x IN s /\ ~(f x = &0)} /\ FINITE {x | x IN s /\ ~(g x = &0)}
       ==> sum s (\x. f x + g x) = sum s f + sum s g`,
  REWRITE_TAC [GSYM NEUTRAL_REAL_ADD, GSYM support, sum] THEN
  MATCH_MP_TAC ITERATE_OP_GEN THEN ACCEPT_TAC MONOIDAL_REAL_ADD)

hol_thm SUM_EQ_0 := prove
 (hol!`!f s. (!x:A. x IN s ==> (f(x) = &0)) ==> (sum s f = &0)`,
  REWRITE_TAC [sum, GSYM NEUTRAL_REAL_ADD] THEN
  SIMP_TAC [ITERATE_EQ_NEUTRAL, MONOIDAL_REAL_ADD])

hol_thm SUM_0 := prove
 (hol!`!s:A->bool. sum s (\n. &0) = &0`,
  SIMP_TAC [SUM_EQ_0])

hol_thm SUM_LMUL := prove
 (hol!`!f c s:A->bool. sum s (\x. c * f(x)) = c * sum s f`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC hol!`c = &0` THEN
  ASM_REWRITE_TAC [REAL_MUL_LZERO, SUM_0] THEN REWRITE_TAC [sum] THEN
  ONCE_REWRITE_TAC [ITERATE_EXPAND_CASES] THEN
  SUBGOAL_THEN hol!`support (+) (\x:A. c * f(x)) s = support (+) f s` SUBST1_TAC
  THENL [ASM_SIMP_TAC [support, REAL_ENTIRE, NEUTRAL_REAL_ADD], ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC [NEUTRAL_REAL_ADD, REAL_MUL_RZERO] THEN
  UNDISCH_TAC hol!`FINITE (support (+) f (s:A->bool))` THEN
  SPEC_TAC (hol!`support (+) f (s:A->bool)`, hol!`t:A->bool`) THEN
  REWRITE_TAC [GSYM sum] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC [SUM_CLAUSES, REAL_MUL_RZERO, REAL_MUL_LZERO,
           REAL_ADD_LDISTRIB])

hol_thm SUM_RMUL := prove
 (hol!`!f c s:A->bool. sum s (\x. f(x) * c) = sum s f * c`,
  ONCE_REWRITE_TAC [REAL_MUL_SYM] THEN REWRITE_TAC [SUM_LMUL])

hol_thm SUM_NEG := prove
 (hol!`!f s:A->bool. sum s (\x. --(f(x))) = --(sum s f)`,
  ONCE_REWRITE_TAC [REAL_ARITH hol!`--x = --(&1) * x`] THEN
  SIMP_TAC [SUM_LMUL])

hol_thm SUM_SUB := prove
 (hol!`!f g s:A->bool. FINITE s ==> sum s (\x. f(x) - g(x)) = sum s f - sum s g`,
  ONCE_REWRITE_TAC [real_sub] THEN SIMP_TAC [SUM_NEG, SUM_ADD])

hol_thm SUM_LE := prove
 (hol!`!f g s:A->bool.
        FINITE(s) /\ (!x. x IN s ==> f(x) <= g(x)) ==> sum s f <= sum s g`,
  ONCE_REWRITE_TAC [IMP_CONJ] THEN
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC [SUM_CLAUSES, REAL_LE_REFL, REAL_LE_ADD2, IN_INSERT])

hol_thm SUM_LT := prove
 (hol!`!f g s:A->bool.
        FINITE(s) /\ (!x. x IN s ==> f(x) <= g(x)) /\
        (?x. x IN s /\ f(x) < g(x))
         ==> sum s f < sum s g`,
  REPEAT GEN_TAC THEN
  REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN (X_CHOOSE_THEN hol!`a:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN hol!`s = (a:A) INSERT (s DELETE a)` SUBST1_TAC THENL
   [UNDISCH_TAC hol!`a:A IN s` THEN SET_TAC [], ALL_TAC] THEN
  ASM_SIMP_TAC [SUM_CLAUSES, FINITE_DELETE, IN_DELETE] THEN
  ASM_SIMP_TAC [REAL_LTE_ADD2, SUM_LE, IN_DELETE, FINITE_DELETE])

hol_thm SUM_LT_ALL := prove
 (hol!`!f g s:A->bool.
        FINITE s /\ ~(s = {}) /\ (!x. x IN s ==> f(x) < g(x))
        ==> sum s f < sum s g`,
  SMT_TAC [MEMBER_NOT_EMPTY, REAL_LT_IMP_LE, SUM_LT])

hol_thm SUM_POS_LT := prove
 (hol!`!f s:A->bool.
        FINITE s /\
        (!x. x IN s ==> &0 <= f x) /\
        (?x. x IN s /\ &0 < f x)
        ==> &0 < sum s f`,
  SMT_TAC [SUM_0, SUM_LT])

hol_thm SUM_POS_LT_ALL := prove
 (hol!`!s f:A->real.
     FINITE s /\ ~(s = {}) /\ (!i. i IN s ==> &0 < f i) ==> &0 < sum s f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_POS_LT THEN
  ASM_MESON_TAC [MEMBER_NOT_EMPTY, REAL_LT_IMP_LE])

hol_thm SUM_EQ := prove
 (hol!`!f g s:A->bool. (!x. x IN s ==> (f x = g x)) ==> (sum s f = sum s g)`,
  REWRITE_TAC [sum] THEN
  MATCH_MP_TAC ITERATE_EQ THEN REWRITE_TAC [MONOIDAL_REAL_ADD])

hol_thm SUM_ABS := prove
 (hol!`!f s:A->bool. FINITE(s) ==> abs(sum s f) <= sum s (\x. abs(f x))`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC [SUM_CLAUSES, REAL_ABS_NUM, REAL_LE_REFL,
           REAL_ARITH hol!`abs(a) <= b ==> abs(x + a) <= abs(x) + b`])

hol_thm SUM_ABS_LE := prove
 (hol!`!f:A->real g s:A->bool.
        FINITE s /\ (!x. x IN s ==> abs(f x) <= g x)
        ==> abs(sum s f) <= sum s g`,
  SMT_TAC [REAL_LE_TRANS, SUM_ABS, SUM_LE])

hol_thm SUM_CONST := prove
 (hol!`!c s:A->bool. FINITE s ==> (sum s (\n. c) = &(CARD s) * c)`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC [SUM_CLAUSES, CARD_CLAUSES, GSYM REAL_OF_NUM_SUC] THEN
  REPEAT STRIP_TAC THEN REAL_ARITH_TAC)

hol_thm SUM_POS_LE := prove
 (hol!`!s:A->bool. (!x. x IN s ==> &0 <= f x) ==> &0 <= sum s f`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC hol!`FINITE {x:A | x IN s /\ ~(f x = &0)}` THEN
  ASM_SIMP_TAC [SUM_DEGENERATE, REAL_LE_REFL] THEN
  ONCE_REWRITE_TAC [GSYM SUM_SUPPORT] THEN
  REWRITE_TAC [support, NEUTRAL_REAL_ADD] THEN
  MP_TAC (ISPECL [hol!`\x:A. &0`, hol!`f:A->real`, hol!`{x:A | x IN s /\ ~(f x = &0)}`]
        SUM_LE) THEN
  ASM_SIMP_TAC [SUM_0, IN_ELIM_THM])

hol_thm SUM_POS_BOUND := prove
 (hol!`!f b s:A->bool.
        FINITE s /\ (!x. x IN s ==> &0 <= f x) /\ sum s f <= b
        ==> !x:A. x IN s ==> f x <= b`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC [IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC [SUM_CLAUSES, NOT_IN_EMPTY, IN_INSERT] THEN
  SMT_TAC [SUM_POS_LE,
   REAL_ARITH hol!`&0 <= x /\ &0 <= y /\ x + y <= b ==> x <= b /\ y <= b`])

hol_thm SUM_POS_EQ_0 := prove
 (hol!`!f s:A->bool.
        FINITE s /\ (!x. x IN s ==> &0 <= f x) /\ (sum s f = &0)
        ==> !x. x IN s ==> f x = &0`,
  REWRITE_TAC [GSYM REAL_LE_ANTISYM] THEN
  MESON_TAC [SUM_POS_BOUND, SUM_POS_LE])

hol_thm SUM_ZERO_EXISTS := prove
 (hol!`!(u:A->real) s.
         FINITE s /\ sum s u = &0
         ==> (!i. i IN s ==> u i = &0) \/
             (?j k. j IN s /\ u j < &0 /\ k IN s /\ u k > &0)`,
  REPEAT STRIP_TAC THEN REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
   (MESON [REAL_ARITH hol!`(&0 <= --u <=> ~(u > &0)) /\ (&0 <= u <=> ~(u < &0))`]
     hol!`(?j k:A. j IN s /\ u j < &0 /\ k IN s /\ u k > &0) \/
      (!i. i IN s ==> &0 <= u i) \/ (!i. i IN s ==> &0 <= --(u i))`) THEN
  ASM_REWRITE_TAC [] THEN DISJ1_TAC THENL
   [ALL_TAC, ONCE_REWRITE_TAC [REAL_ARITH hol!`x = &0 <=> --x = &0`]] THEN
  MATCH_MP_TAC SUM_POS_EQ_0 THEN ASM_REWRITE_TAC [SUM_NEG, REAL_NEG_0])

hol_thm SUM_DELETE := prove
 (hol!`!f s a:A. FINITE s /\ a IN s ==> sum (s DELETE a) f = sum s f - f(a)`,
  SIMP_TAC [REAL_ARITH hol!`y = z - x <=> x + y = z:real`, sum, ITERATE_DELETE,
           MONOIDAL_REAL_ADD])

hol_thm SUM_DELETE_CASES := prove
 (hol!`!f s a:A. FINITE s
             ==> sum (s DELETE a) f = if a IN s then sum s f - f(a)
                                      else sum s f`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC [SET_RULE hol!`~(a IN s) ==> (s DELETE a = s)`, SUM_DELETE])

hol_thm SUM_SING := prove
 (hol!`!f x:A. sum {x} f = f(x)`,
  SIMP_TAC [SUM_CLAUSES, FINITE_RULES, NOT_IN_EMPTY, REAL_ADD_RID])

hol_thm SUM_DELTA := prove
 (hol!`!s a. sum s (\x. if x = a:A then b else &0) = if a IN s then b else &0`,
  REWRITE_TAC [sum, GSYM NEUTRAL_REAL_ADD] THEN
  SIMP_TAC [ITERATE_DELTA, MONOIDAL_REAL_ADD])

hol_thm SUM_SWAP := prove
 (hol!`!f:A->B->real s t.
      FINITE(s) /\ FINITE(t)
      ==> (sum s (\i. sum t (f i)) = sum t (\j. sum s (\i. f i j)))`,
  GEN_TAC THEN REWRITE_TAC [IMP_CONJ, RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC [SUM_CLAUSES, SUM_0, SUM_ADD, ETA_AX])

hol_thm SUM_IMAGE := prove
 (hol!`!(f:A->B) g s.
        (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
        ==> sum (IMAGE f s) g = sum s (g o f)`,
  REWRITE_TAC [sum, GSYM NEUTRAL_REAL_ADD] THEN
  MATCH_MP_TAC ITERATE_IMAGE THEN REWRITE_TAC [MONOIDAL_REAL_ADD])

hol_thm SUM_SUPERSET := prove
 (hol!`!f:A->real u v.
        u SUBSET v /\ (!x. x IN v /\ ~(x IN u) ==> (f(x) = &0))
        ==> (sum v f = sum u f)`,
  SIMP_TAC [sum, GSYM NEUTRAL_REAL_ADD, ITERATE_SUPERSET, MONOIDAL_REAL_ADD])

hol_thm SUM_UNIV := prove
 (hol!`!f:A->real s. support (+) f (:A) SUBSET s ==> sum s f = sum (:A) f`,
  REWRITE_TAC [sum] THEN MATCH_MP_TAC ITERATE_UNIV THEN
  REWRITE_TAC [MONOIDAL_REAL_ADD])

hol_thm SUM_UNION_RZERO := prove
 (hol!`!f:A->real u v.
        FINITE u /\ (!x. x IN v /\ ~(x IN u) ==> (f(x) = &0))
        ==> sum (u UNION v) f = sum u f`,
  SMT_TAC [SUM_SUPERSET])

hol_thm SUM_UNION_LZERO := prove
 (hol!`!f:A->real u v.
        FINITE v /\ (!x. x IN u /\ ~(x IN v) ==> (f(x) = &0))
        ==> sum (u UNION v) f = sum v f`,
  SMT_TAC [SUM_UNION_RZERO, UNION_COMM])

hol_thm SUM_RESTRICT := prove
 (hol!`!f s:A->bool.
        FINITE s ==> sum s (\x. if x IN s then f(x) else &0) = sum s f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC [])

hol_thm SUM_BOUND := prove
 (hol!`!s f b. FINITE s /\ (!x:A. x IN s ==> f(x) <= b)
           ==> sum s f <= &(CARD s) * b`,
  SIMP_TAC [GSYM SUM_CONST, SUM_LE])

hol_thm SUM_BOUND_GEN := prove
 (hol!`!s f b. FINITE s /\ ~(s = {}) /\ (!x:A. x IN s ==> f(x) <= b / &(CARD s))
           ==> sum s f <= b`,
  SMT_TAC [SUM_BOUND, REAL_DIV_LMUL, REAL_OF_NUM_EQ, HAS_SIZE_0,
            HAS_SIZE])

hol_thm SUM_ABS_BOUND := prove
 (hol!`!s f b. FINITE s /\ (!x:A. x IN s ==> abs(f(x)) <= b)
           ==> abs(sum s f) <= &(CARD s) * b`,
  SMT_TAC [REAL_LE_TRANS, SUM_ABS, SUM_BOUND])

hol_thm SUM_BOUND_LT := prove
 (hol!`!s f b. FINITE s /\ (!x:A. x IN s ==> f x <= b) /\ (?x. x IN s /\ f x < b)
           ==> sum s f < &(CARD s) * b`,
  SMT_TAC [SUM_CONST, SUM_LT])

hol_thm SUM_BOUND_LT_ALL := prove
 (hol!`!s f b. FINITE s /\ ~(s = {}) /\ (!x:A. x IN s ==> f(x) < b)
           ==> sum s f <  &(CARD s) * b`,
  SMT_TAC [MEMBER_NOT_EMPTY, REAL_LT_IMP_LE, SUM_BOUND_LT])

hol_thm SUM_BOUND_LT_GEN := prove
 (hol!`!s f b. FINITE s /\ ~(s = {}) /\ (!x:A. x IN s ==> f(x) < b / &(CARD s))
           ==> sum s f < b`,
  SMT_TAC [SUM_BOUND_LT_ALL, REAL_DIV_LMUL, REAL_OF_NUM_EQ, HAS_SIZE_0,
            HAS_SIZE])

hol_thm SUM_UNION_EQ := prove
 (hol!`!s t u:A->bool.
        FINITE u /\ s INTER t = {} /\ s UNION t = u
        ==> sum s f + sum t f = sum u f`,
  MESON_TAC [SUM_UNION, DISJOINT, FINITE_SUBSET, SUBSET_UNION])

hol_thm SUM_EQ_SUPERSET := prove
 (hol!`!f s t:A->bool.
        FINITE t /\ t SUBSET s /\
        (!x. x IN t ==> (f x = g x)) /\
        (!x. x IN s /\ ~(x IN t) ==> (f(x) = &0))
        ==> (sum s f = sum t g)`,
  MESON_TAC [SUM_SUPERSET, SUM_EQ])

hol_thm SUM_RESTRICT_SET := prove
 (hol!`!P s f. sum {x:A | x IN s /\ P x} f = sum s (\x. if P x then f x else &0)`,
  REWRITE_TAC [sum, GSYM NEUTRAL_REAL_ADD] THEN
  MATCH_MP_TAC ITERATE_RESTRICT_SET THEN REWRITE_TAC [MONOIDAL_REAL_ADD])

hol_thm SUM_SUM_RESTRICT := prove
 (hol!`!(R:A->B->bool) f s t.
        FINITE s /\ FINITE t
        ==> (sum s (\x. sum {y | y IN t /\ R x y} (\y. f x y)) =
             sum t (\y. sum {x | x IN s /\ R x y} (\x. f x y)))`,
  REPEAT GEN_TAC THEN SIMP_TAC [SUM_RESTRICT_SET] THEN
  DISCH_THEN (fun th => REWRITE_TAC [MATCH_MP SUM_SWAP th]))

hol_thm CARD_EQ_SUM := prove
 (hol!`!s:A->bool. FINITE s ==> (&(CARD s) = sum s (\x. &1))`,
  SIMP_TAC [SUM_CONST, REAL_MUL_RID])

hol_thm SUM_MULTICOUNT_GEN := prove
 (hol!`!R:A->B->bool s t k.
        FINITE s /\ FINITE t /\
        (!j. j IN t ==> (CARD {i | i IN s /\ R i j} = k(j)))
        ==> (sum s (\i. &(CARD {j | j IN t /\ R i j})) =
             sum t (\i. &(k i)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC [CONJ_ASSOC] THEN
  DISCH_THEN (CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC hol!`sum s (\i:A. sum {j:B | j IN t /\ R i j} (\j. &1))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN ASM_REWRITE_TAC [] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC [CARD_EQ_SUM, FINITE_RESTRICT],
    FIRST_ASSUM (fun th =>
      ONCE_REWRITE_TAC [MATCH_MP SUM_SUM_RESTRICT th]) THEN
    MATCH_MP_TAC SUM_EQ THEN
    ASM_SIMP_TAC [SUM_CONST, FINITE_RESTRICT] THEN
    REWRITE_TAC [REAL_MUL_RID]])

hol_thm SUM_MULTICOUNT := prove
 (hol!`!R:A->B->bool s t k.
        FINITE s /\ FINITE t /\
        (!j. j IN t ==> (CARD {i | i IN s /\ R i j} = k))
        ==> (sum s (\i. &(CARD {j | j IN t /\ R i j})) = &(k * CARD t))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC hol!`sum t (\i:B. &k)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUM_MULTICOUNT_GEN THEN ASM_REWRITE_TAC [],
    ASM_SIMP_TAC [SUM_CONST, REAL_OF_NUM_MUL] THEN REWRITE_TAC [MULT_AC]])

hol_thm SUM_IMAGE_GEN := prove
 (hol!`!f:A->B g s.
        FINITE s
        ==> sum s g =
            sum (IMAGE f s) (\y. sum {x | x IN s /\ f x = y} g)`,
  REWRITE_TAC [sum] THEN MATCH_MP_TAC ITERATE_IMAGE_GEN THEN
  REWRITE_TAC [MONOIDAL_REAL_ADD])

hol_thm SUM_GROUP := prove
 (hol!`!f:A->B g s t.
        FINITE s /\ IMAGE f s SUBSET t
        ==> sum t (\y. sum {x | x IN s /\ f(x) = y} g) = sum s g`,
  REPEAT STRIP_TAC THEN
  MP_TAC (ISPECL [hol!`f:A->B`, hol!`g:A->real`, hol!`s:A->bool`] SUM_IMAGE_GEN) THEN
  ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SUM_SUPERSET THEN ASM_REWRITE_TAC [] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_EQ_0 THEN ASM SET_TAC [])

hol_thm SUM_GROUP_RELATION := prove
 (hol!`!R:A->B->bool g s t.
         FINITE s /\
         (!x. x IN s ==> ?!y. y IN t /\ R x y)
         ==> sum t (\y. sum {x | x IN s /\ R x y} g) = sum s g`,
  REPEAT STRIP_TAC THEN
  MP_TAC (ISPECL [hol!`\x:A. @y:B. y IN t /\ R x y`, hol!`g:A->real`,
                 hol!`s:A->bool`, hol!`t:B->bool`]
        SUM_GROUP) THEN
  ASM_REWRITE_TAC [SUBSET, FORALL_IN_IMAGE] THEN
  ANTS_TAC THENL [ASM_MESON_TAC [], DISCH_THEN (SUBST1_TAC ∘ SYM)] THEN
  MATCH_MP_TAC SUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC [] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM SET_TAC [])

hol_thm REAL_OF_NUM_SUM := prove
 (hol!`!f s:A->bool. FINITE s ==> (&(nsum s f) = sum s (\x. &(f x)))`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC [SUM_CLAUSES, NSUM_CLAUSES, GSYM REAL_OF_NUM_ADD])

hol_thm SUM_SUBSET := prove
 (hol!`!u v f. FINITE u /\ FINITE v /\
           (!x. x IN (u DIFF v) ==> f(x) <= &0) /\
           (!x:A. x IN (v DIFF u) ==> &0 <= f(x))
           ==> sum u f <= sum v f`,
  REPEAT STRIP_TAC THEN
  MP_TAC (ISPECL [hol!`f:A->real`, hol!`u INTER v :A->bool`] SUM_UNION) THEN
  DISCH_THEN (fun th => MP_TAC (SPEC hol!`v DIFF u :A->bool` th) THEN
                       MP_TAC (SPEC hol!`u DIFF v :A->bool` th)) THEN
  REWRITE_TAC [SET_RULE hol!`(u INTER v) UNION (u DIFF v) = u`,
              SET_RULE hol!`(u INTER v) UNION (v DIFF u) = v`] THEN
  ASM_SIMP_TAC [FINITE_DIFF, FINITE_INTER] THEN
  REPEAT (ANTS_TAC THENL [SET_TAC [], DISCH_THEN SUBST1_TAC]) THEN
  MATCH_MP_TAC (REAL_ARITH hol!`&0 <= --x /\ &0 <= y ==> a + x <= a + y`) THEN
  ASM_SIMP_TAC [GSYM SUM_NEG, FINITE_DIFF] THEN CONJ_TAC THEN
  MATCH_MP_TAC SUM_POS_LE THEN
  ASM_SIMP_TAC [FINITE_DIFF, REAL_LE_RNEG, REAL_ADD_LID])

hol_thm SUM_SUBSET_SIMPLE := prove
 (hol!`!u v f.
        FINITE v /\ u SUBSET v /\ (!x:A. x IN (v DIFF u) ==> &0 <= f(x))
        ==> sum u f <= sum v f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_SUBSET THEN
  ASM_MESON_TAC [IN_DIFF, SUBSET, FINITE_SUBSET])

hol_thm SUM_MUL_BOUND := prove
 (hol!`!a b s:A->bool.
        FINITE s /\ (!i. i IN s ==> &0 <= a i /\ &0 <= b i)
        ==> sum s (\i. a i * b i) <= sum s a * sum s b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC [GSYM SUM_LMUL] THEN
  MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC [] THEN
  X_GEN_TAC hol!`i:A` THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_SIMP_TAC [] THEN GEN_REWRITE_TAC LAND_CONV [GSYM SUM_SING] THEN
  MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
  ASM_SIMP_TAC [SING_SUBSET, IN_DIFF])

hol_thm SUM_IMAGE_NONZERO := prove
 (hol!`!d:B->real i:A->B s.
    FINITE s /\
    (!x y. x IN s /\ y IN s /\ ~(x = y) /\ i x = i y ==> d(i x) = &0)
    ==> sum (IMAGE i s) d = sum s (d o i)`,
  REWRITE_TAC [GSYM NEUTRAL_REAL_ADD, sum] THEN
  MATCH_MP_TAC ITERATE_IMAGE_NONZERO THEN REWRITE_TAC [MONOIDAL_REAL_ADD])

hol_thm SUM_BIJECTION := prove
 (hol!`!f p s:A->bool.
        (!x. x IN s ==> p(x) IN s) /\
        (!y. y IN s ==> ?!x. x IN s /\ p(x) = y)
        ==> sum s f = sum s (f o p)`,
  REWRITE_TAC [sum] THEN MATCH_MP_TAC ITERATE_BIJECTION THEN
  REWRITE_TAC [MONOIDAL_REAL_ADD])

hol_thm SUM_SUM_PRODUCT := prove
 (hol!`!s:A->bool t:A->B->bool x.
        FINITE s /\ (!i. i IN s ==> FINITE(t i))
        ==> sum s (\i. sum (t i) (x i)) =
            sum {i,j | i IN s /\ j IN t i} (\(i,j). x i j)`,
  REWRITE_TAC [sum] THEN MATCH_MP_TAC ITERATE_ITERATE_PRODUCT THEN
  REWRITE_TAC [MONOIDAL_REAL_ADD])

hol_thm SUM_EQ_GENERAL := prove
 (hol!`!s:A->bool t:B->bool f g h.
        (!y. y IN t ==> ?!x. x IN s /\ h(x) = y) /\
        (!x. x IN s ==> h(x) IN t /\ g(h x) = f x)
        ==> sum s f = sum t g`,
  REWRITE_TAC [sum] THEN MATCH_MP_TAC ITERATE_EQ_GENERAL THEN
  REWRITE_TAC [MONOIDAL_REAL_ADD])

hol_thm SUM_EQ_GENERAL_INVERSES := prove
 (hol!`!s:A->bool t:B->bool f g h k.
        (!y. y IN t ==> k(y) IN s /\ h(k y) = y) /\
        (!x. x IN s ==> h(x) IN t /\ k(h x) = x /\ g(h x) = f x)
        ==> sum s f = sum t g`,
  REWRITE_TAC [sum] THEN MATCH_MP_TAC ITERATE_EQ_GENERAL_INVERSES THEN
  REWRITE_TAC [MONOIDAL_REAL_ADD])

hol_thm SUM_INJECTION := prove
 (hol!`!f p s:A->bool.
           FINITE s /\
           (!x. x IN s ==> p x IN s) /\
           (!x y. x IN s /\ y IN s /\ p x = p y ==> x = y)
           ==> sum s (f o p) = sum s f`,
  REWRITE_TAC [sum] THEN MATCH_MP_TAC ITERATE_INJECTION THEN
  REWRITE_TAC [MONOIDAL_REAL_ADD])

hol_thm SUM_UNION_NONZERO := prove
 (hol!`!f s t:A->bool.
        FINITE s /\ FINITE t /\ (!x. x IN s INTER t ==> f(x) = &0)
        ==> sum (s UNION t) f = sum s f + sum t f`,
  REWRITE_TAC [sum, GSYM NEUTRAL_REAL_ADD] THEN
  MATCH_MP_TAC ITERATE_UNION_NONZERO THEN REWRITE_TAC [MONOIDAL_REAL_ADD])

hol_thm SUM_UNIONS_NONZERO := prove
 (hol!`!f s. FINITE s /\ (!t:A->bool. t IN s ==> FINITE t) /\
         (!t1 t2 x. t1 IN s /\ t2 IN s /\ ~(t1 = t2) /\ x IN t1 /\ x IN t2
                    ==> f x = &0)
         ==> sum (UNIONS s) f = sum s (\t. sum t f)`,
  GEN_TAC THEN ONCE_REWRITE_TAC [IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC [UNIONS_0, UNIONS_INSERT, SUM_CLAUSES, IN_INSERT] THEN
  MAP_EVERY X_GEN_TAC [hol!`t:A->bool`, hol!`s:(A->bool)->bool`] THEN
  DISCH_THEN (fun th => STRIP_TAC THEN MP_TAC th) THEN
  ONCE_REWRITE_TAC [IMP_CONJ] THEN ASM_SIMP_TAC [SUM_CLAUSES] THEN
  ANTS_TAC THENL  [ASM_MESON_TAC [], DISCH_THEN (SUBST_ALL_TAC ∘ SYM)] THEN
  STRIP_TAC THEN MATCH_MP_TAC SUM_UNION_NONZERO THEN
  ASM_SIMP_TAC [FINITE_UNIONS, IN_INTER, IN_UNIONS] THEN ASM_MESON_TAC [])

hol_thm SUM_CASES := prove
 (hol!`!s P f g. FINITE s
             ==> sum s (\x:A. if P x then f x else g x) =
                 sum {x | x IN s /\ P x} f + sum {x | x IN s /\ ~P x} g`,
  REWRITE_TAC [sum, GSYM NEUTRAL_REAL_ADD] THEN
  MATCH_MP_TAC ITERATE_CASES THEN REWRITE_TAC [MONOIDAL_REAL_ADD])

hol_thm SUM_CASES_1 := prove
 (hol!`!s a:A. FINITE s /\ a IN s
           ==> sum s (\x. if x = a then y else f(x)) = sum s f + (y - f a)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC [SUM_CASES] THEN
  ASM_SIMP_TAC [GSYM DELETE, SUM_DELETE] THEN
  ASM_SIMP_TAC [SET_RULE hol!`a IN s ==> {x | x IN s /\ x = a} = {a}`] THEN
  REWRITE_TAC [SUM_SING] THEN REAL_ARITH_TAC)

hol_thm SUM_LE_INCLUDED := prove
 (hol!`!f:A->real g:B->real s t i.
        FINITE s /\ FINITE t /\
        (!y. y IN t ==> &0 <= g y) /\
        (!x. x IN s ==> ?y. y IN t /\ i y = x /\ f(x) <= g(y))
        ==> sum s f <= sum t g`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC hol!`sum (IMAGE (i:B->A) t) (\y. sum {x | x IN t /\ i x = y} g)` THEN
  CONJ_TAC THENL
   [ALL_TAC,
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    MATCH_MP_TAC (GSYM SUM_IMAGE_GEN) THEN ASM_REWRITE_TAC []] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC hol!`sum s (\y. sum {x | x IN t /\ (i:B->A) x = y} g)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC hol!`x:A` THEN
    DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC ∘ SPEC hol!`x:A`) THEN
    ASM_REWRITE_TAC [LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC hol!`y:B` THEN
    STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC hol!`sum {y:B} g` THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC [SUM_SING], ALL_TAC],
    ALL_TAC] THEN
  MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN ASM_SIMP_TAC [FINITE_IMAGE] THEN
  ASM_SIMP_TAC [SUM_POS_LE, FINITE_RESTRICT, IN_ELIM_THM] THEN
  ASM SET_TAC [])

hol_thm SUM_IMAGE_LE := prove
 (hol!`!f:A->B g s.
        FINITE s /\
        (!x. x IN s ==> &0 <= g(f x))
        ==> sum (IMAGE f s) g <= sum s (g o f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_LE_INCLUDED THEN
  ASM_SIMP_TAC [FINITE_IMAGE, FORALL_IN_IMAGE] THEN
  ASM_REWRITE_TAC [o_THM] THEN EXISTS_TAC hol!`f:A->B` THEN
  MESON_TAC [REAL_LE_REFL])

hol_thm SUM_CLOSED := prove
 (hol!`!P f:A->real s.
        P(&0) /\ (!x y. P x /\ P y ==> P(x + y)) /\ (!a. a IN s ==> P(f a))
        ==> P(sum s f)`,
  REPEAT STRIP_TAC THEN MP_TAC (MATCH_MP ITERATE_CLOSED MONOIDAL_REAL_ADD) THEN
  DISCH_THEN (MP_TAC ∘ SPEC hol!`P:real->bool`) THEN
  ASM_SIMP_TAC [NEUTRAL_REAL_ADD, GSYM sum])

hol_thm SUM_RELATED := prove
 (hol!`!R (f:A->real) g s.
        R (&0) (&0) /\
        (!m n m' n'. R m n /\ R m' n' ==> R (m + m') (n + n')) /\
        FINITE s /\ (!x. x IN s ==> R (f x) (g x))
        ==> R (sum s f) (sum s g)`,
  SMT_TAC [ITERATE_RELATED, MONOIDAL_REAL_ADD, NEUTRAL_REAL_ADD, sum])

hol_thm SUM_CLOSED_NONEMPTY := prove
 (hol!`!P f:A->real s.
        FINITE s /\ ~(s = {}) /\
        (!x y. P x /\ P y ==> P(x + y)) /\ (!a. a IN s ==> P(f a))
        ==> P(sum s f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC (MATCH_MP ITERATE_CLOSED_NONEMPTY MONOIDAL_REAL_ADD) THEN
  DISCH_THEN (MP_TAC ∘ SPEC hol!`P:real->bool`) THEN
  ASM_SIMP_TAC [NEUTRAL_REAL_ADD, GSYM sum])

hol_thm SUM_RELATED_NONEMPTY := prove
 (hol!`!R (f:A->real) g s.
        (!m n m' n'. R m n /\ R m' n' ==> R (m + m') (n + n')) /\
        FINITE s /\ ~(s = {}) /\ (!x. x IN s ==> R (f x) (g x))
        ==> R (sum s f) (sum s g)`,
  REWRITE_TAC [IMP_CONJ, RIGHT_FORALL_IMP_THM] THEN
  GEN_TAC THEN REPEAT DISCH_TAC THEN
  MP_TAC (ISPEC hol!`R:real->real->bool`
    (MATCH_MP ITERATE_RELATED_NONEMPTY MONOIDAL_REAL_ADD)) THEN
  ASM_REWRITE_TAC [GSYM sum, NEUTRAL_REAL_ADD] THEN ASM_MESON_TAC [])

hol_thm REAL_OF_NUM_SUM_GEN := prove
 (hol!`!f s:A->bool.
       FINITE {i | i IN s /\ ~(f i = 0)} ==> &(nsum s f) = sum s (\x. &(f x))`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC [GSYM SUM_SUPPORT, GSYM NSUM_SUPPORT] THEN
  REWRITE_TAC [support, NEUTRAL_ADD, NEUTRAL_REAL_ADD, REAL_OF_NUM_EQ] THEN
  ASM_SIMP_TAC [REAL_OF_NUM_SUM])

/-! ### Specialize them to sums over intervals of numbers. -/

hol_thm SUM_ADD_NUMSEG := prove
 (hol!`!f g m n. sum(m..n) (\i. f(i) + g(i)) = sum(m..n) f + sum(m..n) g`,
  SIMP_TAC [SUM_ADD, FINITE_NUMSEG])

hol_thm SUM_SUB_NUMSEG := prove
 (hol!`!f g m n. sum(m..n) (\i. f(i) - g(i)) = sum(m..n) f - sum(m..n) g`,
   SIMP_TAC [SUM_SUB, FINITE_NUMSEG])

hol_thm SUM_LE_NUMSEG := prove
 (hol!`!f g m n. (!i. m <= i /\ i <= n ==> f(i) <= g(i))
             ==> sum(m..n) f <= sum(m..n) g`,
  SIMP_TAC [SUM_LE, FINITE_NUMSEG, IN_NUMSEG])

hol_thm SUM_EQ_NUMSEG := prove
 (hol!`!f g m n. (!i. m <= i /\ i <= n ==> (f(i) = g(i)))
             ==> (sum(m..n) f = sum(m..n) g)`,
  MESON_TAC [SUM_EQ, FINITE_NUMSEG, IN_NUMSEG])

hol_thm SUM_ABS_NUMSEG := prove
 (hol!`!f m n. abs(sum(m..n) f) <= sum(m..n) (\i. abs(f i))`,
  SIMP_TAC [SUM_ABS, FINITE_NUMSEG])

hol_thm SUM_CONST_NUMSEG := prove
 (hol!`!c m n. sum(m..n) (\n. c) = &((n + 1) - m) * c`,
  SIMP_TAC [SUM_CONST, FINITE_NUMSEG, CARD_NUMSEG])

hol_thm SUM_EQ_0_NUMSEG := prove
 (hol!`!f m n. (!i. m <= i /\ i <= n ==> (f(i) = &0)) ==> (sum(m..n) f = &0)`,
  SIMP_TAC [SUM_EQ_0, IN_NUMSEG])

hol_thm SUM_TRIV_NUMSEG := prove
 (hol!`!f m n. n < m ==> (sum(m..n) f = &0)`,
  MESON_TAC [SUM_EQ_0_NUMSEG, LE_TRANS, NOT_LT])

hol_thm SUM_POS_LE_NUMSEG := prove
 (hol!`!m n f. (!p. m <= p /\ p <= n ==> &0 <= f(p)) ==> &0 <= sum(m..n) f`,
  SIMP_TAC [SUM_POS_LE, FINITE_NUMSEG, IN_NUMSEG])

hol_thm SUM_POS_EQ_0_NUMSEG := prove
 (hol!`!f m n. (!p. m <= p /\ p <= n ==> &0 <= f(p)) /\ (sum(m..n) f = &0)
           ==> !p. m <= p /\ p <= n ==> (f(p) = &0)`,
  SMT_TAC [SUM_POS_EQ_0, FINITE_NUMSEG, IN_NUMSEG])

hol_thm SUM_SING_NUMSEG := prove
 (hol!`!f n. sum(n..n) f = f(n)`,
  SIMP_TAC [SUM_SING, NUMSEG_SING])

hol_thm SUM_CLAUSES_NUMSEG := prove
 (hol!`(!m. sum(m..0) f = if m = 0 then f(0) else &0) /\
   (!m n. sum(m..SUC n) f = if m <= SUC n then sum(m..n) f + f(SUC n)
                            else sum(m..n) f)`,
  MP_TAC (MATCH_MP ITERATE_CLAUSES_NUMSEG MONOIDAL_REAL_ADD) THEN
  REWRITE_TAC [NEUTRAL_REAL_ADD, sum])

hol_thm SUM_CLAUSES_NUMSEG_LT := prove
 (hol!`sum {i | i < 0} f = &0 /\
   (!k. sum {i | i < SUC k} f = sum {i | i < k} f + f k)`,
  MP_TAC (MATCH_MP ITERATE_CLAUSES_NUMSEG_LT MONOIDAL_REAL_ADD) THEN
  REWRITE_TAC [NEUTRAL_REAL_ADD, sum])

hol_thm SUM_CLAUSES_NUMSEG_LE := prove
 (hol!`sum {i | i <= 0} f = f 0 /\
   (!k. sum {i | i <= SUC k} f = sum {i | i <= k} f + f(SUC k))`,
  MP_TAC (MATCH_MP ITERATE_CLAUSES_NUMSEG_LE MONOIDAL_REAL_ADD) THEN
  REWRITE_TAC [NEUTRAL_REAL_ADD, sum])

hol_thm SUM_SWAP_NUMSEG := prove
 (hol!`!a b c d f.
     sum(a..b) (\i. sum(c..d) (f i)) = sum(c..d) (\j. sum(a..b) (\i. f i j))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SUM_SWAP THEN
  REWRITE_TAC [FINITE_NUMSEG])

hol_thm SUM_ADD_SPLIT := prove
 (hol!`!f m n p.
        m <= n + 1 ==> (sum (m..(n+p)) f = sum(m..n) f + sum(n+1..n+p) f)`,
  SIMP_TAC [NUMSEG_ADD_SPLIT, SUM_UNION, DISJOINT_NUMSEG, FINITE_NUMSEG,
           ARITH_RULE hol!`x < x + 1`])

hol_thm SUM_OFFSET := prove
 (hol!`!p f m n. sum(m+p..n+p) f = sum(m..n) (\i. f(i + p))`,
  SIMP_TAC [NUMSEG_OFFSET_IMAGE, SUM_IMAGE,
           EQ_ADD_RCANCEL, FINITE_NUMSEG] THEN
  REWRITE_TAC [o_DEF])

hol_thm SUM_OFFSET_0 := prove
 (hol!`!f m n. m <= n ==> (sum(m..n) f = sum(0..n-m) (\i. f(i + m)))`,
  SIMP_TAC [GSYM SUM_OFFSET, ADD_CLAUSES, SUB_ADD])

hol_thm SUM_CLAUSES_LEFT := prove
 (hol!`!f m n. m <= n ==> sum(m..n) f = f(m) + sum(m+1..n) f`,
  SIMP_TAC [GSYM NUMSEG_LREC, SUM_CLAUSES, FINITE_NUMSEG, IN_NUMSEG] THEN
  ARITH_TAC)

hol_thm SUM_CLAUSES_RIGHT := prove
 (hol!`!f m n. 0 < n /\ m <= n ==> sum(m..n) f = sum(m..n-1) f + f(n)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  SIMP_TAC [LT_REFL, SUM_CLAUSES_NUMSEG, SUC_SUB1])

hol_thm SUM_PAIR := prove
 (hol!`!f m n. sum(2*m..2*n+1) f = sum(m..n) (\i. f(2*i) + f(2*i+1))`,
  MP_TAC (MATCH_MP ITERATE_PAIR MONOIDAL_REAL_ADD) THEN
  REWRITE_TAC [sum, NEUTRAL_REAL_ADD])

hol_thm SUM_REFLECT := prove
 (hol!`!x m n. sum(m..n) x = if n < m then &0 else sum(0..n-m) (\i. x(n - i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC [sum] THEN
  GEN_REWRITE_TAC LAND_CONV [MATCH_MP ITERATE_REFLECT MONOIDAL_REAL_ADD] THEN
  REWRITE_TAC [NEUTRAL_REAL_ADD])

hol_thm REAL_OF_NUM_SUM_NUMSEG := prove
 (hol!`!f m n. (&(nsum(m..n) f) = sum (m..n) (\i. &(f i)))`,
  SIMP_TAC [REAL_OF_NUM_SUM, FINITE_NUMSEG])

/-! ### Partial summation and other theorems specific to number segments. -/

hol_thm SUM_PARTIAL_SUC := prove
 (hol!`!f g m n.
        sum (m..n) (\k. f(k) * (g(k + 1) - g(k))) =
            if m <= n then f(n + 1) * g(n + 1) - f(m) * g(m) -
                           sum (m..n) (\k. g(k + 1) * (f(k + 1) - f(k)))
            else &0`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC [SUM_TRIV_NUMSEG, GSYM NOT_LE] THEN
  ASM_REWRITE_TAC [SUM_CLAUSES_NUMSEG] THENL
   [COND_CASES_TAC THEN ASM_SIMP_TAC [] THENL [REAL_ARITH_TAC, ASM_ARITH_TAC],
    ALL_TAC] THEN
  FIRST_X_ASSUM (MP_TAC ∘ GEN_REWRITE_RULE I [LE]) THEN
  DISCH_THEN (DISJ_CASES_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  ASM_SIMP_TAC [GSYM NOT_LT, SUM_TRIV_NUMSEG, ARITH_RULE hol!`n < SUC n`] THEN
  ASM_SIMP_TAC [GSYM ADD1, ADD_CLAUSES] THEN REAL_ARITH_TAC)

hol_thm SUM_PARTIAL_PRE := prove
 (hol!`!f g m n.
        sum (m..n) (\k. f(k) * (g(k) - g(k - 1))) =
            if m <= n then f(n + 1) * g(n) - f(m) * g(m - 1) -
                           sum (m..n) (\k. g k * (f(k + 1) - f(k)))
            else &0`,
  REPEAT GEN_TAC THEN
  MP_TAC (ISPECL [hol!`f:num->real`, hol!`\k. (g:num->real)(k - 1)`,
                 hol!`m:num`, hol!`n:num`] SUM_PARTIAL_SUC) THEN
  REWRITE_TAC [ADD_SUB] THEN DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC [])

hol_thm SUM_DIFFS := prove
 (hol!`!m n. sum(m..n) (\k. f(k) - f(k + 1)) =
          if m <= n then f(m) - f(n + 1) else &0`,
  ONCE_REWRITE_TAC [REAL_ARITH hol!`a - b = -- &1 * (b - a)`] THEN
  ONCE_REWRITE_TAC [SUM_PARTIAL_SUC] THEN
  REWRITE_TAC [REAL_SUB_REFL, REAL_MUL_RZERO, SUM_0] THEN
  REAL_ARITH_TAC)

hol_thm SUM_DIFFS_ALT := prove
 (hol!`!m n. sum(m..n) (\k. f(k + 1) - f(k)) =
          if m <= n then f(n + 1) - f(m) else &0`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC [GSYM REAL_NEG_SUB] THEN
  SIMP_TAC [SUM_NEG, SUM_DIFFS] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC [REAL_NEG_SUB, REAL_NEG_0])

hol_thm SUM_COMBINE_R := prove
 (hol!`!f m n p. m <= n + 1 /\ n <= p
             ==> sum(m..n) f + sum(n+1..p) f = sum(m..p) f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_UNION_EQ THEN
  REWRITE_TAC [FINITE_NUMSEG, EXTENSION, IN_INTER, IN_UNION, NOT_IN_EMPTY,
              IN_NUMSEG] THEN
  ASM_ARITH_TAC)

hol_thm SUM_COMBINE_L := prove
 (hol!`!f m n p. 0 < n /\ m <= n /\ n <= p + 1
             ==> sum(m..n-1) f + sum(n..p) f = sum(m..p) f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_UNION_EQ THEN
  REWRITE_TAC [FINITE_NUMSEG, EXTENSION, IN_INTER, IN_UNION, NOT_IN_EMPTY,
              IN_NUMSEG] THEN
  ASM_ARITH_TAC)

/-! ### Extend congruences to deal with sum. Note that we must have the eta
redex or we'll get a loop since f(x) will lambda-reduce recursively. -/

hol_thm basic_congs.SUM_CONG := prove
 (hol!`(!f g s:A->bool.
        (!x. x IN s ==> f(x) = g(x))
        ==> sum s (\i. f(i)) = sum s g) /\
   (!f g a b. (!i. a <= i /\ i <= b ==> f(i) = g(i))
              ==> sum(a..b) (\i. f(i)) = sum(a..b) g) /\
   (!f g p. (!x. p x ==> f x = g x)
            ==> sum {y | p y} (\i. f(i)) = sum {y | p y} g)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_EQ THEN
  ASM_SIMP_TAC [IN_ELIM_THM, IN_NUMSEG])

hol_step do extend_basic_congs ((← CONJUNCTS basic_congs.SUM_CONG).map fun th => SPEC_ALL th)

/-! ### Expand "sum (m..n) f" where m and n are numerals. -/

hol_thms [EXPAND_SUM_CONV.pth_0, EXPAND_SUM_CONV.pth_1, EXPAND_SUM_CONV.pth_2] :=
  (CONJUNCTS ∘ prove)
   (hol!`(n < m ==> sum(m..n) f = &0) /\
     sum(m..m) f = f m /\
     (m <= n ==> sum (m..n) f = f m + sum (m + 1..n) f)`,
    REWRITE_TAC [SUM_CLAUSES_LEFT, SUM_SING_NUMSEG, SUM_TRIV_NUMSEG])

def EXPAND_SUM_CONV : TermConv := fun tm => do
  (← EXPAND_NSUM_CONV.expand "EXPAND_SUM_CONV" "sum" hol!`f:num->real`
    EXPAND_SUM_CONV.pth_0 EXPAND_SUM_CONV.pth_1 EXPAND_SUM_CONV.pth_2) tm

/-! ### Some special algebraic rearrangements. -/

hol_thm REAL_SUB_POW := prove
 (hol!`!x y n.
        1 <= n ==> x pow n - y pow n =
                   (x - y) * sum(0..n-1) (\i. x pow i * y pow (n - 1 - i))`,
  REWRITE_TAC [GSYM SUM_LMUL] THEN
  REWRITE_TAC [REAL_ARITH
   hol!`(x - y) * (a * b):real = (x * a) * b - a * (y * b)`] THEN
  SIMP_TAC [GSYM real_pow, ADD1, ARITH_RULE
    hol!`1 <= n /\ x <= n - 1
     ==> n - 1 - x = n - (x + 1) /\ SUC(n - 1 - x) = n - x`] THEN
  REWRITE_TAC [SUM_DIFFS_ALT, LE_0] THEN
  SIMP_TAC [SUB_0, SUB_ADD, SUB_REFL, real_pow, REAL_MUL_LID, REAL_MUL_RID])

hol_thm REAL_SUB_POW_R1 := prove
 (hol!`!x n. 1 <= n ==> x pow n - &1 = (x - &1) * sum(0..n-1) (\i. x pow i)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (MP_TAC ∘ SPECL [hol!`x:real`, hol!`&1`] ∘ MATCH_MP REAL_SUB_POW) THEN
  REWRITE_TAC [REAL_POW_ONE, REAL_MUL_RID])

hol_thm REAL_SUB_POW_L1 := prove
 (hol!`!x n. 1 <= n ==> &1 - x pow n = (&1 - x) * sum(0..n-1) (\i. x pow i)`,
  ONCE_REWRITE_TAC [GSYM REAL_NEG_SUB] THEN
  SIMP_TAC [REAL_SUB_POW_R1] THEN REWRITE_TAC [REAL_MUL_LNEG])

/-! ### Some useful facts about real polynomial functions. -/

hol_thm REAL_SUB_POLYFUN := prove
 (hol!`!a x y n.
    1 <= n
    ==> sum(0..n) (\i. a i * x pow i) - sum(0..n) (\i. a i * y pow i) =
        (x - y) *
        sum(0..n-1) (\j. sum(j+1..n) (\i. a i * y pow (i - j - 1)) * x pow j)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC [GSYM SUM_SUB_NUMSEG, GSYM REAL_SUB_LDISTRIB] THEN
  GEN_REWRITE_TAC LAND_CONV [MATCH_MP SUM_CLAUSES_LEFT (SPEC_ALL LE_0)] THEN
  REWRITE_TAC [REAL_SUB_REFL, real_pow, REAL_MUL_RZERO, REAL_ADD_LID] THEN
  SIMP_TAC [REAL_SUB_POW, ADD_CLAUSES] THEN
  ONCE_REWRITE_TAC [REAL_ARITH hol!`a * x * s:real = x * a * s`] THEN
  REWRITE_TAC [SUM_LMUL] THEN AP_TERM_TAC THEN
  SIMP_TAC [GSYM SUM_LMUL, GSYM SUM_RMUL, SUM_SUM_PRODUCT, FINITE_NUMSEG] THEN
  MATCH_MP_TAC SUM_EQ_GENERAL_INVERSES THEN
  REPEAT (EXISTS_TAC hol!`\(x:num,y:num). (y,x)`) THEN
  REWRITE_TAC [FORALL_IN_GSPEC, IN_ELIM_PAIR_THM, IN_NUMSEG] THEN
  REWRITE_TAC [ARITH_RULE hol!`a - b - c:num = a - (b + c)`, ADD_SYM] THEN
  REWRITE_TAC [REAL_MUL_AC] THEN ARITH_TAC)

hol_thm REAL_SUB_POLYFUN_ALT := prove
 (hol!`!a x y n.
    1 <= n
    ==> sum(0..n) (\i. a i * x pow i) - sum(0..n) (\i. a i * y pow i) =
        (x - y) *
        sum(0..n-1) (\j. sum(0..n-j-1) (\k. a(j+k+1) * y pow k) * x pow j)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC [REAL_SUB_POLYFUN] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC hol!`j:num` THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC [] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC SUM_EQ_GENERAL_INVERSES THEN
  MAP_EVERY EXISTS_TAC
   [hol!`\i. i - (j + 1)`, hol!`\k. j + k + 1`] THEN
  REWRITE_TAC [IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
  TRY (BINOP_TAC THEN AP_TERM_TAC) THEN ASM_ARITH_TAC)

hol_thm REAL_POLYFUN_ROOTBOUND := prove
 (hol!`!n c. ~(!i. i IN 0..n ==> c i = &0)
         ==> FINITE {x | sum(0..n) (\i. c i * x pow i) = &0} /\
             CARD {x | sum(0..n) (\i. c i * x pow i) = &0} <= n`,
  REWRITE_TAC [NOT_FORALL_THM, NOT_IMP] THEN INDUCT_TAC THENL
   [REWRITE_TAC [NUMSEG_SING, IN_SING, UNWIND_THM2, SUM_CLAUSES_NUMSEG] THEN
    SIMP_TAC [real_pow, REAL_MUL_RID, EMPTY_GSPEC, CARD_CLAUSES, FINITE_EMPTY,
             LE_REFL],
    X_GEN_TAC hol!`c:num->real` THEN REWRITE_TAC [IN_NUMSEG] THEN
    DISCH_TAC THEN ASM_CASES_TAC hol!`(c:num->real) (SUC n) = &0` THENL
     [ASM_SIMP_TAC [SUM_CLAUSES_NUMSEG, LE_0, REAL_MUL_LZERO, REAL_ADD_RID] THEN
      REWRITE_TAC [LE, LEFT_OR_DISTRIB] THEN DISJ2_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC [IN_NUMSEG, LE],
      ASM_CASES_TAC hol!`{x | sum (0..SUC n) (\i. c i * x pow i) = &0} = {}` THEN
      ASM_REWRITE_TAC [FINITE_RULES, CARD_CLAUSES, LE_0] THEN
      FIRST_X_ASSUM (MP_TAC ∘ GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
      REWRITE_TAC [IN_ELIM_THM, LEFT_IMP_EXISTS_THM] THEN
      X_GEN_TAC hol!`r:real` THEN DISCH_TAC THEN
      MP_TAC (GEN hol!`x:real` (ISPECL [hol!`c:num->real`, hol!`x:real`, hol!`r:real`, hol!`SUC n`]
        REAL_SUB_POLYFUN)) THEN
      ASM_REWRITE_TAC [ARITH_RULE hol!`1 <= SUC n`, REAL_SUB_RZERO] THEN
      DISCH_THEN (fun th => REWRITE_TAC [th, REAL_ENTIRE, REAL_SUB_0]) THEN
      REWRITE_TAC [SET_RULE hol!`{x | x = c \/ P x} = c INSERT {x | P x}`] THEN
      MATCH_MP_TAC (SMT [FINITE_INSERT, CARD_CLAUSES,
                         ARITH_RULE hol!`x <= n ==> SUC x <= SUC n /\ x <= SUC n`]
        hol!`FINITE s /\ CARD s <= n
         ==> FINITE(r INSERT s) /\ CARD(r INSERT s) <= SUC n`) THEN
      REWRITE_TAC [SUC_SUB1] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      EXISTS_TAC hol!`n:num` THEN REWRITE_TAC [IN_NUMSEG, ADD1, LE_REFL, LE_0] THEN
      REWRITE_TAC [SUM_SING_NUMSEG, ARITH_RULE hol!`(n + 1) - n - 1 = 0`] THEN
      ASM_REWRITE_TAC [GSYM ADD1, real_pow, REAL_MUL_RID]]])

hol_thm REAL_POLYFUN_FINITE_ROOTS := prove
 (hol!`!n c. FINITE {x | sum(0..n) (\i. c i * x pow i) = &0} <=>
         ?i. i IN 0..n /\ ~(c i = &0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC [TAUT hol!`a /\ ~b <=> ~(a ==> b)`] THEN
  REWRITE_TAC [GSYM NOT_FORALL_THM] THEN EQ_TAC THEN
  SIMP_TAC [REAL_POLYFUN_ROOTBOUND] THEN
  ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM] THEN
  SIMP_TAC [REAL_MUL_LZERO, SUM_0] THEN
  REWRITE_TAC [SET_RULE hol!`{x | T} = (:real)`, real_INFINITE, GSYM INFINITE])

hol_thm REAL_POLYFUN_EQ_0 := prove
 (hol!`!n c. (!x. sum(0..n) (\i. c i * x pow i) = &0) <=>
         (!i. i IN 0..n ==> c i = &0)`,
  REPEAT GEN_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [GEN_REWRITE_TAC I [TAUT hol!`p <=> ~ ~p`] THEN DISCH_THEN (MP_TAC ∘ MATCH_MP
     REAL_POLYFUN_ROOTBOUND) THEN
    ASM_REWRITE_TAC [real_INFINITE, GSYM INFINITE, DE_MORGAN_THM,
                    SET_RULE hol!`{x | T} = (:real)`],
    ASM_SIMP_TAC [IN_NUMSEG, LE_0, REAL_MUL_LZERO, SUM_0]])

hol_thm REAL_POLYFUN_EQ_CONST := prove
 (hol!`!n c k. (!x. sum(0..n) (\i. c i * x pow i) = k) <=>
           c 0 = k /\ (!i. i IN 1..n ==> c i = &0)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC
   hol!`!x. sum(0..n) (\i. (if i = 0 then c 0 - k else c i) * x pow i) = &0` THEN
  CONJ_TAC THENL
   [SIMP_TAC [SUM_CLAUSES_LEFT, LE_0, real_pow, REAL_MUL_RID] THEN
    REWRITE_TAC [REAL_ARITH hol!`(c - k) + s = &0 <=> c + s = k`] THEN
    AP_TERM_TAC THEN ABS_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN MATCH_MP_TAC SUM_EQ THEN GEN_TAC THEN
    REWRITE_TAC [IN_NUMSEG] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC [ARITH],
    REWRITE_TAC [REAL_POLYFUN_EQ_0, IN_NUMSEG, LE_0] THEN
    GEN_REWRITE_TAC LAND_CONV [MESON []
     hol!`(!n. P n) <=> P 0 /\ (!n. ~(n = 0) ==> P n)`] THEN
    SIMP_TAC [LE_0, REAL_SUB_0] THEN MESON_TAC [LE_1]])

/-! ### A general notion of polynomial function. -/

hol_thm polynomial_function := new_definition
 hol!`polynomial_function p <=> ?m c. !x. p x = sum(0..m) (\i. c i * x pow i)`

hol_thm POLYNOMIAL_FUNCTION_CONST := prove
 (hol!`!c. polynomial_function (\x. c)`,
  GEN_TAC THEN REWRITE_TAC [polynomial_function] THEN
  MAP_EVERY EXISTS_TAC [hol!`0`, hol!`(\i. c):num->real`] THEN
  REWRITE_TAC [SUM_SING_NUMSEG, real_pow, REAL_MUL_RID])

hol_thm POLYNOMIAL_FUNCTION_ID := prove
 (hol!`polynomial_function (\x. x)`,
  REWRITE_TAC [polynomial_function] THEN
  MAP_EVERY EXISTS_TAC [hol!`SUC 0`, hol!`\i. if i = 1 then &1 else &0`] THEN
  REWRITE_TAC [SUM_CLAUSES_NUMSEG, LE_0, ARITH] THEN REAL_ARITH_TAC)

hol_thm POLYNOMIAL_FUNCTION_I := prove
 (hol!`polynomial_function I`,
  REWRITE_TAC [I_DEF, POLYNOMIAL_FUNCTION_ID])

hol_thm POLYNOMIAL_FUNCTION_ADD := prove
 (hol!`!p q. polynomial_function p /\ polynomial_function q
         ==> polynomial_function (\x. p x + q x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC [IMP_CONJ, polynomial_function, LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC  [hol!`m:num`, hol!`a:num->real`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [hol!`n:num`, hol!`b:num->real`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC [] THEN EXISTS_TAC hol!`MAX m n` THEN EXISTS_TAC
   hol!`\i:num. (if i <= m then a i else &0) + (if i <= n then b i else &0)` THEN
  GEN_TAC THEN REWRITE_TAC [REAL_ADD_RDISTRIB, SUM_ADD_NUMSEG] THEN
  REWRITE_TAC [COND_RAND, COND_RATOR, REAL_MUL_LZERO] THEN
  REWRITE_TAC [GSYM SUM_RESTRICT_SET] THEN BINOP_TAC THEN
  BINOP_TAC THEN REWRITE_TAC [] THEN
  REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_NUMSEG] THEN ARITH_TAC)

hol_thm POLYNOMIAL_FUNCTION_LMUL := prove
 (hol!`!p c. polynomial_function p ==> polynomial_function (\x. c * p x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC [IMP_CONJ, polynomial_function, LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC  [hol!`n:num`, hol!`a:num->real`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [hol!`n:num`, hol!`\i. c * (a:num->real) i`] THEN
  ASM_REWRITE_TAC [SUM_LMUL, GSYM REAL_MUL_ASSOC])

hol_thm POLYNOMIAL_FUNCTION_RMUL := prove
 (hol!`!p c. polynomial_function p ==> polynomial_function (\x. p x * c)`,
  ONCE_REWRITE_TAC [REAL_MUL_SYM] THEN REWRITE_TAC [POLYNOMIAL_FUNCTION_LMUL])

hol_thm POLYNOMIAL_FUNCTION_NEG := prove
 (hol!`!p. polynomial_function(\x. --(p x)) <=> polynomial_function p`,
  GEN_TAC THEN EQ_TAC THEN
  DISCH_THEN (MP_TAC ∘ SPEC hol!`--(&1)` ∘ MATCH_MP POLYNOMIAL_FUNCTION_LMUL) THEN
  REWRITE_TAC [REAL_MUL_LNEG, REAL_MUL_LID, ETA_AX, REAL_NEG_NEG])

hol_thm POLYNOMIAL_FUNCTION_SUB := prove
 (hol!`!p q. polynomial_function p /\ polynomial_function q
         ==> polynomial_function (\x. p x - q x)`,
  SIMP_TAC [real_sub, POLYNOMIAL_FUNCTION_NEG, POLYNOMIAL_FUNCTION_ADD])

hol_thm POLYNOMIAL_FUNCTION_MUL := prove
 (hol!`!p q. polynomial_function p /\ polynomial_function q
         ==> polynomial_function (\x. p x * q x)`,
  REWRITE_TAC [IMP_CONJ, RIGHT_FORALL_IMP_THM] THEN
  GEN_TAC THEN DISCH_TAC THEN
  GEN_REWRITE_TAC (BINDER_CONV ∘ LAND_CONV) [polynomial_function] THEN
  SIMP_TAC [LEFT_IMP_EXISTS_THM] THEN
  ONCE_REWRITE_TAC [MESON [] hol!`(!q m c. P q m c) <=> (!m c q. P q m c)`] THEN
  ONCE_REWRITE_TAC [GSYM FUN_EQ_THM] THEN
  REWRITE_TAC [LEFT_FORALL_IMP_THM, EXISTS_REFL] THEN
  INDUCT_TAC THEN
  ASM_SIMP_TAC [SUM_SING_NUMSEG, real_pow, POLYNOMIAL_FUNCTION_RMUL] THEN
  X_GEN_TAC hol!`c:num->real` THEN SIMP_TAC [SUM_CLAUSES_LEFT, LE_0, ADD1] THEN
  REWRITE_TAC [REAL_ADD_LDISTRIB, real_pow] THEN
  MATCH_MP_TAC POLYNOMIAL_FUNCTION_ADD THEN
  ASM_SIMP_TAC [POLYNOMIAL_FUNCTION_RMUL] THEN
  REWRITE_TAC [SPEC hol!`1` SUM_OFFSET] THEN
  REWRITE_TAC [REAL_POW_ADD, REAL_POW_1, REAL_MUL_ASSOC, SUM_RMUL] THEN
  FIRST_X_ASSUM (MP_TAC ∘ SPEC hol!`\i. (c:num->real)(i + 1)`) THEN
  ABBREV_TAC hol!`q = \x. p x * sum (0..m) (\i. c (i + 1) * x pow i)` THEN
  RULE_ASSUM_TAC (REWRITE_RULE [FUN_EQ_THM]) THEN ASM_REWRITE_TAC [] THEN
  REWRITE_TAC [polynomial_function, LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [hol!`n:num`, hol!`a:num->real`] THEN STRIP_TAC THEN
  EXISTS_TAC hol!`n + 1` THEN
  EXISTS_TAC hol!`\i. if i = 0 then &0 else (a:num->real)(i - 1)` THEN
  SIMP_TAC [SUM_CLAUSES_LEFT, LE_0] THEN
  ASM_REWRITE_TAC [SPEC hol!`1` SUM_OFFSET, ADD_EQ_0, ARITH_EQ, ADD_SUB] THEN
  REWRITE_TAC [REAL_POW_ADD, REAL_MUL_ASSOC, SUM_RMUL] THEN REAL_ARITH_TAC)

hol_thm POLYNOMIAL_FUNCTION_SUM := prove
 (hol!`!s:A->bool p.
        FINITE s /\ (!i. i IN s ==> polynomial_function(\x. p x i))
        ==> polynomial_function (\x. sum s (p x))`,
  REWRITE_TAC [IMP_CONJ, RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC [SUM_CLAUSES, POLYNOMIAL_FUNCTION_CONST] THEN
  SIMP_TAC [FORALL_IN_INSERT, POLYNOMIAL_FUNCTION_ADD])

hol_thm POLYNOMIAL_FUNCTION_POW := prove
 (hol!`!p n. polynomial_function p ==> polynomial_function (\x. p x pow n)`,
  REWRITE_TAC [RIGHT_FORALL_IMP_THM] THEN GEN_TAC THEN DISCH_TAC THEN
  INDUCT_TAC THEN
  ASM_SIMP_TAC [real_pow, POLYNOMIAL_FUNCTION_CONST, POLYNOMIAL_FUNCTION_MUL])

hol_thm POLYNOMIAL_FUNCTION_INDUCT := prove
 (hol!`!P. P (\x. x) /\ (!c. P (\x. c)) /\
      (!p q. P p /\ P q ==> P (\x. p x + q x)) /\
      (!p q. P p /\ P q ==> P (\x. p x * q x))
      ==> !p. polynomial_function p ==> P p`,
  GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC [polynomial_function, LEFT_IMP_EXISTS_THM] THEN
  ONCE_REWRITE_TAC [MESON [] hol!`(!q m c. P q m c) <=> (!m c q. P q m c)`] THEN
  ONCE_REWRITE_TAC [GSYM FUN_EQ_THM] THEN
  SIMP_TAC [LEFT_FORALL_IMP_THM, EXISTS_REFL] THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC [SUM_SING_NUMSEG, real_pow] THEN
  GEN_TAC THEN SIMP_TAC [SUM_CLAUSES_LEFT, ADD1, LE_0] THEN
  FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [real_pow] THEN
  REWRITE_TAC [SPEC hol!`1` SUM_OFFSET] THEN
  REWRITE_TAC [REAL_POW_ADD, REAL_POW_1, REAL_MUL_ASSOC, SUM_RMUL] THEN
  ASM_SIMP_TAC [])

hol_thm POLYNOMIAL_FUNCTION_o := prove
 (hol!`!p q. polynomial_function p /\ polynomial_function q
         ==> polynomial_function (p o q)`,
  ONCE_REWRITE_TAC [SWAP_FORALL_THM] THEN
  REWRITE_TAC [IMP_CONJ_ALT, RIGHT_FORALL_IMP_THM] THEN
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC POLYNOMIAL_FUNCTION_INDUCT THEN
  SIMP_TAC [o_DEF, POLYNOMIAL_FUNCTION_ADD, POLYNOMIAL_FUNCTION_MUL] THEN
  ASM_REWRITE_TAC [ETA_AX, POLYNOMIAL_FUNCTION_CONST])

hol_thm POLYNOMIAL_FUNCTION_FINITE_ROOTS := prove
 (hol!`!p a. polynomial_function p
         ==> (FINITE {x | p x = a} <=> ~(!x. p x = a))`,
  ONCE_REWRITE_TAC [GSYM REAL_SUB_0] THEN
  SUBGOAL_THEN
   hol!`!p. polynomial_function p ==> (FINITE {x | p x = &0} <=> ~(!x. p x = &0))`
   (fun th =>
      SIMP_TAC [th, POLYNOMIAL_FUNCTION_SUB, POLYNOMIAL_FUNCTION_CONST]) THEN
  GEN_TAC THEN REWRITE_TAC [polynomial_function] THEN
  STRIP_TAC THEN EQ_TAC THEN ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM] THENL
   [SIMP_TAC [UNIV_GSPEC, GSYM INFINITE, real_INFINITE],
    ASM_REWRITE_TAC [REAL_POLYFUN_FINITE_ROOTS] THEN
    SIMP_TAC [NOT_EXISTS_THM, TAUT hol!`~(p /\ ~q) <=> p ==> q`] THEN
    REWRITE_TAC [REAL_MUL_LZERO, SUM_0]])

/-! ### Make natural numbers the default again. -/

hol_step prioritize_num


hol_load loadIterateSumMl

/-- Load everything up to `iterate.ml`. -/
def loadIterate : HolM Unit := do
  loadIterateNsum
  loadIterateSumMl

end HOL
