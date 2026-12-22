import HOL.Proof.Iterate
/-
The second part of `iterate.ml` of HOL Light (John Harrison, University of Cambridge
Computer Laboratory; copyright John Harrison 1998-2007, Lars Schewe 2007; see its LICENSE):
`nproduct`, `iproduct`, `product` and `isum`, sums `nsum` of natural numbers, and the conversion
`EXPAND_NSUM_CONV`.
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq

/-! ### Four iterated operations where we just more or less express the basic
definition and clausal form of the recursion, but don't develop any
more lemmas; for products load "Library/products.ml" and for sums of
intgers load "Library/isum.ml". -/

hol_thm nproduct := new_definition
  hol!`nproduct:(A->bool)->(A->num)->num = iterate(( * ):num->num->num)`

hol_thm NEUTRAL_MUL := prove
 (hol!`neutral(( * ):num->num->num) = 1`,
  REWRITE_TAC [neutral] THEN MATCH_MP_TAC SELECT_UNIQUE THEN
  MESON_TAC [MULT_CLAUSES, MULT_EQ_1])

hol_thm MONOIDAL_MUL := prove
 (hol!`monoidal(( * ):num->num->num)`,
  REWRITE_TAC [monoidal, NEUTRAL_MUL] THEN ARITH_TAC)

hol_thm NPRODUCT_CLAUSES := prove
 (hol!`(!f:A->num. nproduct {} f = 1) /\
   (!x (f:B->num) s.
        FINITE(s)
        ==> (nproduct (x INSERT s) f =
             if x IN s then nproduct s f else f(x) * nproduct s f))`,
  REWRITE_TAC [nproduct, GSYM NEUTRAL_MUL] THEN
  ONCE_REWRITE_TAC [SWAP_FORALL_THM] THEN
  MATCH_MP_TAC ITERATE_CLAUSES THEN REWRITE_TAC [MONOIDAL_MUL])

hol_thm iproduct := new_definition
  hol!`iproduct:(A->bool)->(A->int)->int = iterate (( * ):int->int->int)`

hol_thm NEUTRAL_INT_MUL := prove
 (hol!`neutral(( * ):int->int->int) = &1`,
  REWRITE_TAC [neutral] THEN MATCH_MP_TAC SELECT_UNIQUE THEN
  MESON_TAC [INT_MUL_LID, INT_MUL_RID])

hol_thm MONOIDAL_INT_MUL := prove
 (hol!`monoidal(( * ):int->int->int)`,
  REWRITE_TAC [monoidal, NEUTRAL_INT_MUL] THEN INT_ARITH_TAC)

hol_thm IPRODUCT_CLAUSES := prove
 (hol!`(!f:A->int. iproduct {} f = &1) /\
   (!x (f:B->int) s.
        FINITE(s)
        ==> (iproduct (x INSERT s) f =
             if x IN s then iproduct s f else f(x) * iproduct s f))`,
  REWRITE_TAC [iproduct, GSYM NEUTRAL_INT_MUL] THEN
  ONCE_REWRITE_TAC [SWAP_FORALL_THM] THEN
  MATCH_MP_TAC ITERATE_CLAUSES THEN REWRITE_TAC [MONOIDAL_INT_MUL])

hol_thm product := new_definition
  hol!`product:(A->bool)->(A->real)->real = iterate (( * ):real->real->real)`

hol_thm NEUTRAL_REAL_MUL := prove
 (hol!`neutral(( * ):real->real->real) = &1`,
  REWRITE_TAC [neutral] THEN MATCH_MP_TAC SELECT_UNIQUE THEN
  MESON_TAC [REAL_MUL_LID, REAL_MUL_RID])

hol_thm MONOIDAL_REAL_MUL := prove
 (hol!`monoidal(( * ):real->real->real)`,
  REWRITE_TAC [monoidal, NEUTRAL_REAL_MUL] THEN REAL_ARITH_TAC)

hol_thm PRODUCT_CLAUSES := prove
 (hol!`(!f:A->real. product {} f = &1) /\
   (!x (f:B->real) s.
        FINITE(s)
        ==> (product (x INSERT s) f =
             if x IN s then product s f else f(x) * product s f))`,
  REWRITE_TAC [product, GSYM NEUTRAL_REAL_MUL] THEN
  ONCE_REWRITE_TAC [SWAP_FORALL_THM] THEN
  MATCH_MP_TAC ITERATE_CLAUSES THEN REWRITE_TAC [MONOIDAL_REAL_MUL])

hol_thm isum := new_definition
 hol!`isum:(A->bool)->(A->int)->int = iterate((+):int->int->int)`

hol_thm NEUTRAL_INT_ADD := prove
 (hol!`neutral((+):int->int->int) = &0`,
  REWRITE_TAC [neutral] THEN MATCH_MP_TAC SELECT_UNIQUE THEN
  MESON_TAC [INT_ADD_LID, INT_ADD_RID])

hol_thm MONOIDAL_INT_ADD := prove
 (hol!`monoidal((+):int->int->int)`,
  REWRITE_TAC [monoidal, NEUTRAL_INT_ADD] THEN INT_ARITH_TAC)

hol_thm ISUM_CLAUSES := prove
 (hol!`(!f:A->int. isum {} f = &0) /\
   (!x (f:B->int) s.
        FINITE(s)
        ==> (isum (x INSERT s) f =
             if x IN s then isum s f else f(x) + isum s f))`,
  REWRITE_TAC [isum, GSYM NEUTRAL_INT_ADD] THEN
  ONCE_REWRITE_TAC [SWAP_FORALL_THM] THEN
  MATCH_MP_TAC ITERATE_CLAUSES THEN REWRITE_TAC [MONOIDAL_INT_ADD])

/-! ### Sums of natural numbers. -/

hol_step prioritize_num

hol_thm nsum := new_definition
  hol!`nsum:(A->bool)->(A->num)->num = iterate (+)`

hol_thm NEUTRAL_ADD := prove
 (hol!`neutral((+):num->num->num) = 0`,
  REWRITE_TAC [neutral] THEN MATCH_MP_TAC SELECT_UNIQUE THEN
  MESON_TAC [ADD_CLAUSES])

hol_thm MONOIDAL_ADD := prove
 (hol!`monoidal((+):num->num->num)`,
  REWRITE_TAC [monoidal, NEUTRAL_ADD] THEN ARITH_TAC)

hol_thm NSUM_DEGENERATE := prove
 (hol!`!f s:A->bool. ~(FINITE {x | x IN s /\ ~(f x = 0)}) ==> nsum s f = 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC [nsum] THEN
  SIMP_TAC [iterate, support, NEUTRAL_ADD])

hol_thm NSUM_CLAUSES := prove
 (hol!`(!f:A->num. nsum {} f = 0) /\
   (!x (f:B->num) s.
        FINITE(s)
        ==> (nsum (x INSERT s) f =
             if x IN s then nsum s f else f(x) + nsum s f))`,
  REWRITE_TAC [nsum, GSYM NEUTRAL_ADD] THEN
  ONCE_REWRITE_TAC [SWAP_FORALL_THM] THEN
  MATCH_MP_TAC ITERATE_CLAUSES THEN REWRITE_TAC [MONOIDAL_ADD])

hol_thm NSUM_UNION := prove
 (hol!`!f s t:A->bool.
        FINITE s /\ FINITE t /\ DISJOINT s t
        ==> nsum (s UNION t) f = nsum s f + nsum t f`,
  SIMP_TAC [nsum, ITERATE_UNION, MONOIDAL_ADD])

hol_thm NSUM_DIFF := prove
 (hol!`!f s t:A->bool.
        FINITE s /\ t SUBSET s
        ==> nsum (s DIFF t) f = nsum s f - nsum t f`,
  SMT_TAC [ITERATE_DIFF, MONOIDAL_ADD, nsum])

hol_thm NSUM_INCL_EXCL := prove
 (hol!`!s t (f:A->num).
     FINITE s /\ FINITE t
     ==> nsum s f + nsum t f = nsum (s UNION t) f + nsum (s INTER t) f`,
  REWRITE_TAC [nsum, GSYM NEUTRAL_ADD] THEN
  MATCH_MP_TAC ITERATE_INCL_EXCL THEN REWRITE_TAC [MONOIDAL_ADD])

hol_thm NSUM_SUPPORT := prove
 (hol!`!f s:A->bool. nsum (support (+) f s) f = nsum s f`,
  SIMP_TAC [nsum, iterate, SUPPORT_SUPPORT])

hol_thm NSUM_ADD := prove
 (hol!`!f g s:A->bool.
        FINITE s ==> (nsum s (\x. f(x) + g(x)) = nsum s f + nsum s g)`,
  SIMP_TAC [nsum, ITERATE_OP, MONOIDAL_ADD])

hol_thm NSUM_ADD_GEN := prove
 (hol!`!f g s:A->bool.
        FINITE {x | x IN s /\ ~(f x = 0)} /\ FINITE {x | x IN s /\ ~(g x = 0)}
        ==> nsum s (\x. f x + g x) = nsum s f + nsum s g`,
  REWRITE_TAC [GSYM NEUTRAL_ADD, GSYM support, nsum] THEN
  MATCH_MP_TAC ITERATE_OP_GEN THEN ACCEPT_TAC MONOIDAL_ADD)

hol_thm NSUM_EQ_0 := prove
 (hol!`!f s:A->bool. (!x. x IN s ==> f(x) = 0) ==> nsum s f = 0`,
  REWRITE_TAC [nsum, GSYM NEUTRAL_ADD] THEN
  SIMP_TAC [ITERATE_EQ_NEUTRAL, MONOIDAL_ADD])

hol_thm NSUM_0 := prove
 (hol!`!s:A->bool. nsum s (\n. 0) = 0`,
  SIMP_TAC [NSUM_EQ_0])

hol_thm NSUM_LMUL := prove
 (hol!`!f c s:A->bool. nsum s (\x. c * f(x)) = c * nsum s f`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC hol!`c = 0` THEN
  ASM_REWRITE_TAC [MULT_CLAUSES, NSUM_0] THEN REWRITE_TAC [nsum] THEN
  ONCE_REWRITE_TAC [ITERATE_EXPAND_CASES] THEN
  SUBGOAL_THEN hol!`support (+) (\x:A. c * f(x)) s = support (+) f s` SUBST1_TAC
  THENL [ASM_SIMP_TAC [support, MULT_EQ_0, NEUTRAL_ADD], ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC [NEUTRAL_ADD, MULT_CLAUSES] THEN
  UNDISCH_TAC hol!`FINITE (support (+) f (s:A->bool))` THEN
  SPEC_TAC (hol!`support (+) f (s:A->bool)`, hol!`t:A->bool`) THEN
  REWRITE_TAC [GSYM nsum] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC [NSUM_CLAUSES, MULT_CLAUSES, LEFT_ADD_DISTRIB])

hol_thm NSUM_RMUL := prove
 (hol!`!f c s:A->bool. nsum s (\x. f(x) * c) = nsum s f * c`,
  ONCE_REWRITE_TAC [MULT_SYM] THEN REWRITE_TAC [NSUM_LMUL])

hol_thm NSUM_LE := prove
 (hol!`!f g s:A->bool.
        FINITE(s) /\ (!x. x IN s ==> f(x) <= g(x))
        ==> nsum s f <= nsum s g`,
  ONCE_REWRITE_TAC [IMP_CONJ] THEN
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC [NSUM_CLAUSES, LE_REFL, LE_ADD2, IN_INSERT])

hol_thm NSUM_LT := prove
 (hol!`!f g s:A->bool.
         FINITE(s) /\ (!x. x IN s ==> f(x) <= g(x)) /\
         (?x. x IN s /\ f(x) < g(x))
         ==> nsum s f < nsum s g`,
  REPEAT GEN_TAC THEN
  REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN (X_CHOOSE_THEN hol!`a:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN hol!`s = (a:A) INSERT (s DELETE a)` SUBST1_TAC THENL
   [UNDISCH_TAC hol!`a:A IN s` THEN SET_TAC [], ALL_TAC] THEN
  ASM_SIMP_TAC [NSUM_CLAUSES, FINITE_DELETE, IN_DELETE] THEN
  ASM_SIMP_TAC [LTE_ADD2, NSUM_LE, IN_DELETE, FINITE_DELETE])

hol_thm NSUM_LT_ALL := prove
 (hol!`!f g s:A->bool.
        FINITE s /\ ~(s = {}) /\ (!x. x IN s ==> f(x) < g(x))
        ==> nsum s f < nsum s g`,
  SMT_TAC [MEMBER_NOT_EMPTY, LT_IMP_LE, NSUM_LT])

hol_thm NSUM_EQ := prove
 (hol!`!f g s:A->bool. (!x. x IN s ==> f x = g x) ==> nsum s f = nsum s g`,
  REWRITE_TAC [nsum] THEN
  MATCH_MP_TAC ITERATE_EQ THEN REWRITE_TAC [MONOIDAL_ADD])

hol_thm NSUM_CONST := prove
 (hol!`!c s:A->bool. FINITE s ==> (nsum s (\n. c) = (CARD s) * c)`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC [NSUM_CLAUSES, CARD_CLAUSES] THEN
  REPEAT STRIP_TAC THEN ARITH_TAC)

hol_thm NSUM_POS_BOUND := prove
 (hol!`!f b s:A->bool. FINITE s /\ nsum s f <= b ==> !x:A. x IN s ==> f x <= b`,
  SMT_TAC [FINITE_INDUCT_STRONG, NSUM_CLAUSES])

hol_thm NSUM_EQ_0_IFF := prove
 (hol!`!s:A->bool. FINITE s ==> (nsum s f = 0 <=> !x. x IN s ==> f x = 0)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN ASM_SIMP_TAC [NSUM_EQ_0] THEN
  ASM_MESON_TAC [ARITH_RULE hol!`n = 0 <=> n <= 0`, NSUM_POS_BOUND])

hol_thm NSUM_POS_LT := prove
 (hol!`!f s:A->bool.
        FINITE s /\ (?x. x IN s /\ 0 < f x)
        ==> 0 < nsum s f`,
  SIMP_TAC [ARITH_RULE hol!`0 < n <=> ~(n = 0)`, NSUM_EQ_0_IFF] THEN MESON_TAC [])

hol_thm NSUM_POS_LT_ALL := prove
 (hol!`!s f:A->num.
     FINITE s /\ ~(s = {}) /\ (!i. i IN s ==> 0 < f i) ==> 0 < nsum s f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSUM_POS_LT THEN
  ASM_MESON_TAC [MEMBER_NOT_EMPTY, REAL_LT_IMP_LE])

hol_thm NSUM_DELETE := prove
 (hol!`!f s a:A. FINITE s /\ a IN s ==> f(a) + nsum(s DELETE a) f = nsum s f`,
  SIMP_TAC [nsum, ITERATE_DELETE, MONOIDAL_ADD])

hol_thm NSUM_SING := prove
 (hol!`!f x:A. nsum {x} f = f(x)`,
  SIMP_TAC [NSUM_CLAUSES, FINITE_RULES, NOT_IN_EMPTY, ADD_CLAUSES])

hol_thm NSUM_DELTA := prove
 (hol!`!s a. nsum s (\x. if x = a:A then b else 0) = if a IN s then b else 0`,
  REWRITE_TAC [nsum, GSYM NEUTRAL_ADD] THEN
  SIMP_TAC [ITERATE_DELTA, MONOIDAL_ADD])

hol_thm NSUM_SWAP := prove
 (hol!`!f:A->B->num s t.
      FINITE(s) /\ FINITE(t)
      ==> (nsum s (\i. nsum t (f i)) = nsum t (\j. nsum s (\i. f i j)))`,
  GEN_TAC THEN REWRITE_TAC [IMP_CONJ, RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC [NSUM_CLAUSES, NSUM_0, NSUM_ADD, ETA_AX])

hol_thm NSUM_IMAGE := prove
 (hol!`!(f:A->B) g s.
        (!x y. x IN s /\ y IN s /\ (f x = f y) ==> (x = y))
        ==> (nsum (IMAGE f s) g = nsum s (g o f))`,
  REWRITE_TAC [nsum, GSYM NEUTRAL_ADD] THEN
  MATCH_MP_TAC ITERATE_IMAGE THEN REWRITE_TAC [MONOIDAL_ADD])

hol_thm NSUM_SUPERSET := prove
 (hol!`!f:A->num u v.
        u SUBSET v /\ (!x. x IN v /\ ~(x IN u) ==> (f(x) = 0))
        ==> (nsum v f = nsum u f)`,
  SIMP_TAC [nsum, GSYM NEUTRAL_ADD, ITERATE_SUPERSET, MONOIDAL_ADD])

hol_thm NSUM_UNIV := prove
 (hol!`!f:A->num s. support (+) f (:A) SUBSET s ==> nsum s f = nsum (:A) f`,
  REWRITE_TAC [nsum] THEN MATCH_MP_TAC ITERATE_UNIV THEN
  REWRITE_TAC [MONOIDAL_ADD])

hol_thm NSUM_UNION_RZERO := prove
 (hol!`!f:A->num u v.
        FINITE u /\ (!x. x IN v /\ ~(x IN u) ==> (f(x) = 0))
        ==> nsum (u UNION v) f = nsum u f`,
  SMT_TAC [NSUM_SUPERSET])

hol_thm NSUM_UNION_LZERO := prove
 (hol!`!f:A->num u v.
        FINITE v /\ (!x. x IN u /\ ~(x IN v) ==> (f(x) = 0))
        ==> nsum (u UNION v) f = nsum v f`,
  SMT_TAC [NSUM_UNION_RZERO, UNION_COMM])

hol_thm NSUM_RESTRICT := prove
 (hol!`!f s:A->bool.
        FINITE s ==> nsum s (\x. if x IN s then f(x) else 0) = nsum s f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSUM_EQ THEN ASM_SIMP_TAC [])

hol_thm NSUM_BOUND := prove
 (hol!`!s f b. FINITE s /\ (!x:A. x IN s ==> f(x) <= b)
           ==> nsum s f <= (CARD s) * b`,
  SIMP_TAC [GSYM NSUM_CONST, NSUM_LE])

hol_thm NSUM_BOUND_GEN := prove
 (hol!`!s f b. FINITE s /\ ~(s = {}) /\ (!x:A. x IN s ==> f(x) <= b DIV (CARD s))
           ==> nsum s f <= b`,
  SIMP_TAC [IMP_CONJ, CARD_EQ_0, LE_RDIV_EQ] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN hol!`nsum s (\x. CARD(s:A->bool) * f x) <= CARD s * b` MP_TAC THENL
   [ASM_SIMP_TAC [NSUM_BOUND],
    ASM_SIMP_TAC [NSUM_LMUL, LE_MULT_LCANCEL, CARD_EQ_0]])

hol_thm NSUM_BOUND_LT := prove
 (hol!`!s f b. FINITE s /\ (!x:A. x IN s ==> f x <= b) /\ (?x. x IN s /\ f x < b)
           ==> nsum s f < (CARD s) * b`,
  SMT_TAC [NSUM_CONST, NSUM_LT])

hol_thm NSUM_BOUND_LT_ALL := prove
 (hol!`!s f b. FINITE s /\ ~(s = {}) /\ (!x:A. x IN s ==> f(x) < b)
           ==> nsum s f < (CARD s) * b`,
  SMT_TAC [MEMBER_NOT_EMPTY, LT_IMP_LE, NSUM_BOUND_LT])

hol_thm NSUM_BOUND_LT_GEN := prove
 (hol!`!s f b. FINITE s /\ ~(s = {}) /\ (!x:A. x IN s ==> f(x) < b DIV (CARD s))
           ==> nsum s f < b`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LTE_TRANS THEN
  EXISTS_TAC hol!`nsum (s:A->bool) (\a. f(a) + 1)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_LT_ALL THEN ASM_SIMP_TAC [] THEN ARITH_TAC,
    MATCH_MP_TAC NSUM_BOUND_GEN THEN
    ASM_REWRITE_TAC [ARITH_RULE hol!`a + 1 <= b <=> a < b`]])

hol_thm NSUM_UNION_EQ := prove
 (hol!`!s t u:A->bool.
        FINITE u /\ (s INTER t = {}) /\ (s UNION t = u)
        ==> nsum s f + nsum t f = nsum u f`,
  MESON_TAC [NSUM_UNION, DISJOINT, FINITE_SUBSET, SUBSET_UNION])

hol_thm NSUM_EQ_SUPERSET := prove
 (hol!`!f s t:A->bool.
        FINITE t /\ t SUBSET s /\
        (!x. x IN t ==> (f x = g x)) /\
        (!x. x IN s /\ ~(x IN t) ==> (f(x) = 0))
        ==> (nsum s f = nsum t g)`,
  MESON_TAC [NSUM_SUPERSET, NSUM_EQ])

hol_thm NSUM_RESTRICT_SET := prove
 (hol!`!P s f. nsum {x:A | x IN s /\ P x} f = nsum s (\x. if P x then f(x) else 0)`,
  REWRITE_TAC [nsum, GSYM NEUTRAL_ADD] THEN
  MATCH_MP_TAC ITERATE_RESTRICT_SET THEN REWRITE_TAC [MONOIDAL_ADD])

hol_thm NSUM_NSUM_RESTRICT := prove
 (hol!`!(R:A->B->bool) f s t.
        FINITE s /\ FINITE t
        ==> (nsum s (\x. nsum {y | y IN t /\ R x y} (\y. f x y)) =
             nsum t (\y. nsum {x | x IN s /\ R x y} (\x. f x y)))`,
  REPEAT GEN_TAC THEN SIMP_TAC [NSUM_RESTRICT_SET] THEN
  DISCH_THEN (fun th => REWRITE_TAC [MATCH_MP NSUM_SWAP th]))

hol_thm CARD_EQ_NSUM := prove
 (hol!`!s:A->bool. FINITE s ==> ((CARD s) = nsum s (\x. 1))`,
  SIMP_TAC [NSUM_CONST, MULT_CLAUSES])

hol_thm NSUM_MULTICOUNT_GEN := prove
 (hol!`!R:A->B->bool s t k.
        FINITE s /\ FINITE t /\
        (!j. j IN t ==> (CARD {i | i IN s /\ R i j} = k(j)))
        ==> (nsum s (\i. (CARD {j | j IN t /\ R i j})) =
             nsum t (\i. (k i)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC [CONJ_ASSOC] THEN
  DISCH_THEN (CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC hol!`nsum s (\i:A. nsum {j:B | j IN t /\ R i j} (\j. 1))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_EQ THEN ASM_REWRITE_TAC [] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC [CARD_EQ_NSUM, FINITE_RESTRICT],
    FIRST_ASSUM (fun t => ONCE_REWRITE_TAC [MATCH_MP NSUM_NSUM_RESTRICT t]) THEN
    MATCH_MP_TAC NSUM_EQ THEN ASM_SIMP_TAC [NSUM_CONST, FINITE_RESTRICT] THEN
    REWRITE_TAC [MULT_CLAUSES]])

hol_thm NSUM_MULTICOUNT := prove
 (hol!`!R:A->B->bool s t k.
        FINITE s /\ FINITE t /\
        (!j. j IN t ==> (CARD {i | i IN s /\ R i j} = k))
        ==> (nsum s (\i. (CARD {j | j IN t /\ R i j})) = (k * CARD t))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC hol!`nsum t (\i:B. k)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_MULTICOUNT_GEN THEN ASM_REWRITE_TAC [],
    ASM_SIMP_TAC [NSUM_CONST] THEN REWRITE_TAC [MULT_AC]])

hol_thm NSUM_IMAGE_GEN := prove
 (hol!`!f:A->B g s.
        FINITE s
        ==> nsum s g =
            nsum (IMAGE f s) (\y. nsum {x | x IN s /\ f x = y} g)`,
  REWRITE_TAC [nsum] THEN MATCH_MP_TAC ITERATE_IMAGE_GEN THEN
  REWRITE_TAC [MONOIDAL_ADD])

hol_thm NSUM_GROUP := prove
 (hol!`!f:A->B g s t.
        FINITE s /\ IMAGE f s SUBSET t
        ==> nsum t (\y. nsum {x | x IN s /\ f(x) = y} g) = nsum s g`,
  REPEAT STRIP_TAC THEN
  MP_TAC (ISPECL [hol!`f:A->B`, hol!`g:A->num`, hol!`s:A->bool`] NSUM_IMAGE_GEN) THEN
  ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC NSUM_SUPERSET THEN ASM_REWRITE_TAC [] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSUM_EQ_0 THEN ASM SET_TAC [])

hol_thm NSUM_GROUP_RELATION := prove
 (hol!`!R:A->B->bool g s t.
         FINITE s /\
         (!x. x IN s ==> ?!y. y IN t /\ R x y)
         ==> nsum t (\y. nsum {x | x IN s /\ R x y} g) = nsum s g`,
  REPEAT STRIP_TAC THEN
  MP_TAC (ISPECL [hol!`\x:A. @y:B. y IN t /\ R x y`, hol!`g:A->num`,
                 hol!`s:A->bool`, hol!`t:B->bool`]
        NSUM_GROUP) THEN
  ASM_REWRITE_TAC [SUBSET, FORALL_IN_IMAGE] THEN
  ANTS_TAC THENL [ASM_MESON_TAC [], DISCH_THEN (SUBST1_TAC ∘ SYM)] THEN
  MATCH_MP_TAC NSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC [] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM SET_TAC [])

hol_thm NSUM_SUBSET := prove
 (hol!`!u v f. FINITE u /\ FINITE v /\ (!x:A. x IN (u DIFF v) ==> f(x) = 0)
           ==> nsum u f <= nsum v f`,
  REPEAT STRIP_TAC THEN
  MP_TAC (ISPECL [hol!`f:A->num`, hol!`u INTER v :A->bool`] NSUM_UNION) THEN
  DISCH_THEN (fun th => MP_TAC (SPEC hol!`v DIFF u :A->bool` th) THEN
                       MP_TAC (SPEC hol!`u DIFF v :A->bool` th)) THEN
  REWRITE_TAC [SET_RULE hol!`(u INTER v) UNION (u DIFF v) = u`,
              SET_RULE hol!`(u INTER v) UNION (v DIFF u) = v`] THEN
  ASM_SIMP_TAC [FINITE_DIFF, FINITE_INTER] THEN
  REPEAT (ANTS_TAC THENL [SET_TAC [], DISCH_THEN SUBST1_TAC]) THEN
  ASM_SIMP_TAC [NSUM_EQ_0] THEN ARITH_TAC)

hol_thm NSUM_SUBSET_SIMPLE := prove
 (hol!`!u v f:A->num. FINITE v /\ u SUBSET v ==> nsum u f <= nsum v f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSUM_SUBSET THEN
  ASM_MESON_TAC [IN_DIFF, SUBSET, FINITE_SUBSET])

hol_thm NSUM_LE_GEN := prove
 (hol!`!f g s. (!x:A. x IN s ==> f x <= g x) /\ FINITE {x | x IN s /\ ~(g x = 0)}
           ==> nsum s f <= nsum s g`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC [GSYM NSUM_SUPPORT] THEN
  REWRITE_TAC [support, NEUTRAL_ADD] THEN
  TRANS_TAC LE_TRANS hol!`nsum {x | x IN s /\ ~(g(x:A) = 0)} f` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_SUBSET THEN
    ASM_REWRITE_TAC [IN_ELIM_THM, IN_DIFF] THEN
    CONJ_TAC THENL [ALL_TAC, ASM_MESON_TAC [LE]] THEN
    FIRST_X_ASSUM (MATCH_MP_TAC ∘ MATCH_MP (REWRITE_RULE [IMP_CONJ]
      FINITE_SUBSET)) THEN
    REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN ASM_MESON_TAC [LE],
    MATCH_MP_TAC NSUM_LE THEN ASM_SIMP_TAC [IN_ELIM_THM]])

hol_thm NSUM_MUL_BOUND := prove
 (hol!`!a b s:A->bool.
        FINITE s
        ==> nsum s (\i. a i * b i) <= nsum s a * nsum s b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC [GSYM NSUM_LMUL] THEN
  MATCH_MP_TAC NSUM_LE THEN ASM_REWRITE_TAC [LE_MULT_RCANCEL] THEN
  X_GEN_TAC hol!`i:A` THEN DISCH_TAC THEN DISJ1_TAC THEN
  ASM_SIMP_TAC [] THEN GEN_REWRITE_TAC LAND_CONV [GSYM NSUM_SING] THEN
  MATCH_MP_TAC NSUM_SUBSET_SIMPLE THEN
  ASM_SIMP_TAC [SING_SUBSET, IN_DIFF])

hol_thm NSUM_IMAGE_NONZERO := prove
 (hol!`!d:B->num i:A->B s.
    FINITE s /\
    (!x y. x IN s /\ y IN s /\ ~(x = y) /\ i x = i y ==> d(i x) = 0)
    ==> nsum (IMAGE i s) d = nsum s (d o i)`,
  REWRITE_TAC [GSYM NEUTRAL_ADD, nsum] THEN
  MATCH_MP_TAC ITERATE_IMAGE_NONZERO THEN REWRITE_TAC [MONOIDAL_ADD])

hol_thm NSUM_BIJECTION := prove
 (hol!`!f p s:A->bool.
        (!x. x IN s ==> p(x) IN s) /\
        (!y. y IN s ==> ?!x. x IN s /\ p(x) = y)
        ==> nsum s f = nsum s (f o p)`,
  REWRITE_TAC [nsum] THEN MATCH_MP_TAC ITERATE_BIJECTION THEN
  REWRITE_TAC [MONOIDAL_ADD])

hol_thm NSUM_NSUM_PRODUCT := prove
 (hol!`!s:A->bool t:A->B->bool x.
        FINITE s /\ (!i. i IN s ==> FINITE(t i))
        ==> nsum s (\i. nsum (t i) (x i)) =
            nsum {i,j | i IN s /\ j IN t i} (\(i,j). x i j)`,
  REWRITE_TAC [nsum] THEN MATCH_MP_TAC ITERATE_ITERATE_PRODUCT THEN
  REWRITE_TAC [MONOIDAL_ADD])

hol_thm NSUM_EQ_GENERAL := prove
 (hol!`!s:A->bool t:B->bool f g h.
        (!y. y IN t ==> ?!x. x IN s /\ h(x) = y) /\
        (!x. x IN s ==> h(x) IN t /\ g(h x) = f x)
        ==> nsum s f = nsum t g`,
  REWRITE_TAC [nsum] THEN MATCH_MP_TAC ITERATE_EQ_GENERAL THEN
  REWRITE_TAC [MONOIDAL_ADD])

hol_thm NSUM_EQ_GENERAL_INVERSES := prove
 (hol!`!s:A->bool t:B->bool f g h k.
        (!y. y IN t ==> k(y) IN s /\ h(k y) = y) /\
        (!x. x IN s ==> h(x) IN t /\ k(h x) = x /\ g(h x) = f x)
        ==> nsum s f = nsum t g`,
  REWRITE_TAC [nsum] THEN MATCH_MP_TAC ITERATE_EQ_GENERAL_INVERSES THEN
  REWRITE_TAC [MONOIDAL_ADD])

hol_thm NSUM_INJECTION := prove
 (hol!`!f p s:A->bool.
        FINITE s /\
        (!x. x IN s ==> p x IN s) /\
        (!x y. x IN s /\ y IN s /\ p x = p y ==> x = y)
        ==> nsum s (f o p) = nsum s f`,
  REWRITE_TAC [nsum] THEN MATCH_MP_TAC ITERATE_INJECTION THEN
  REWRITE_TAC [MONOIDAL_ADD])

hol_thm NSUM_UNION_NONZERO := prove
 (hol!`!f s t:A->bool.
        FINITE s /\ FINITE t /\ (!x. x IN s INTER t ==> f(x) = 0)
        ==> nsum (s UNION t) f = nsum s f + nsum t f`,
  REWRITE_TAC [nsum, GSYM NEUTRAL_ADD] THEN
  MATCH_MP_TAC ITERATE_UNION_NONZERO THEN REWRITE_TAC [MONOIDAL_ADD])

hol_thm NSUM_UNIONS_NONZERO := prove
 (hol!`!f s. FINITE s /\ (!t:A->bool. t IN s ==> FINITE t) /\
         (!t1 t2 x. t1 IN s /\ t2 IN s /\ ~(t1 = t2) /\ x IN t1 /\ x IN t2
                    ==> f x = 0)
         ==> nsum (UNIONS s) f = nsum s (\t. nsum t f)`,
  GEN_TAC THEN ONCE_REWRITE_TAC [IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC [UNIONS_0, UNIONS_INSERT, NSUM_CLAUSES, IN_INSERT] THEN
  MAP_EVERY X_GEN_TAC [hol!`t:A->bool`, hol!`s:(A->bool)->bool`] THEN
  DISCH_THEN (fun th => STRIP_TAC THEN MP_TAC th) THEN
  ONCE_REWRITE_TAC [IMP_CONJ] THEN ASM_SIMP_TAC [NSUM_CLAUSES] THEN
  ANTS_TAC THENL  [ASM_MESON_TAC [], DISCH_THEN (SUBST_ALL_TAC ∘ SYM)] THEN
  STRIP_TAC THEN MATCH_MP_TAC NSUM_UNION_NONZERO THEN
  ASM_SIMP_TAC [FINITE_UNIONS, IN_INTER, IN_UNIONS] THEN ASM_MESON_TAC [])

hol_thm NSUM_CASES := prove
 (hol!`!s P f g. FINITE s
             ==> nsum s (\x:A. if P x then f x else g x) =
                 nsum {x | x IN s /\ P x} f + nsum {x | x IN s /\ ~P x} g`,
  REWRITE_TAC [nsum, GSYM NEUTRAL_ADD] THEN
  MATCH_MP_TAC ITERATE_CASES THEN REWRITE_TAC [MONOIDAL_ADD])

hol_thm NSUM_CLOSED := prove
 (hol!`!P f:A->num s.
        P(0) /\ (!x y. P x /\ P y ==> P(x + y)) /\ (!a. a IN s ==> P(f a))
        ==> P(nsum s f)`,
  REPEAT STRIP_TAC THEN MP_TAC (MATCH_MP ITERATE_CLOSED MONOIDAL_ADD) THEN
  DISCH_THEN (MP_TAC ∘ SPEC hol!`P:num->bool`) THEN
  ASM_SIMP_TAC [NEUTRAL_ADD, GSYM nsum])

hol_thm NSUM_RELATED := prove
 (hol!`!R (f:A->num) g s.
        R 0 0 /\
        (!m n m' n'. R m n /\ R m' n' ==> R (m + m') (n + n')) /\
        FINITE s /\ (!x. x IN s ==> R (f x) (g x))
        ==> R (nsum s f) (nsum s g)`,
  SMT_TAC [ITERATE_RELATED, MONOIDAL_ADD, NEUTRAL_ADD, nsum])

hol_thm NSUM_CLOSED_NONEMPTY := prove
 (hol!`!P f:A->num s.
        FINITE s /\ ~(s = {}) /\
        (!x y. P x /\ P y ==> P(x + y)) /\ (!a. a IN s ==> P(f a))
        ==> P(nsum s f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC (MATCH_MP ITERATE_CLOSED_NONEMPTY MONOIDAL_ADD) THEN
  DISCH_THEN (MP_TAC ∘ SPEC hol!`P:num->bool`) THEN
  ASM_SIMP_TAC [NEUTRAL_ADD, GSYM nsum])

hol_thm NSUM_RELATED_NONEMPTY := prove
 (hol!`!R (f:A->num) g s.
        (!m n m' n'. R m n /\ R m' n' ==> R (m + m') (n + n')) /\
        FINITE s /\ ~(s = {}) /\ (!x. x IN s ==> R (f x) (g x))
        ==> R (nsum s f) (nsum s g)`,
  REWRITE_TAC [IMP_CONJ, RIGHT_FORALL_IMP_THM] THEN
  GEN_TAC THEN REPEAT DISCH_TAC THEN
  MP_TAC (ISPEC hol!`R:num->num->bool`
    (MATCH_MP ITERATE_RELATED_NONEMPTY MONOIDAL_ADD)) THEN
  ASM_REWRITE_TAC [GSYM nsum, NEUTRAL_ADD] THEN ASM_MESON_TAC [])

hol_thm NSUM_ADD_NUMSEG := prove
 (hol!`!f g m n. nsum(m..n) (\i. f(i) + g(i)) = nsum(m..n) f + nsum(m..n) g`,
  SIMP_TAC [NSUM_ADD, FINITE_NUMSEG])

hol_thm NSUM_LE_NUMSEG := prove
 (hol!`!f g m n. (!i. m <= i /\ i <= n ==> f(i) <= g(i))
             ==> nsum(m..n) f <= nsum(m..n) g`,
  SIMP_TAC [NSUM_LE, FINITE_NUMSEG, IN_NUMSEG])

hol_thm NSUM_EQ_NUMSEG := prove
 (hol!`!f g m n. (!i. m <= i /\ i <= n ==> (f(i) = g(i)))
             ==> (nsum(m..n) f = nsum(m..n) g)`,
  MESON_TAC [NSUM_EQ, FINITE_NUMSEG, IN_NUMSEG])

hol_thm NSUM_CONST_NUMSEG := prove
 (hol!`!c m n. nsum(m..n) (\n. c) = ((n + 1) - m) * c`,
  SIMP_TAC [NSUM_CONST, FINITE_NUMSEG, CARD_NUMSEG])

hol_thm NSUM_EQ_0_NUMSEG := prove
 (hol!`!f m n. (!i. m <= i /\ i <= n ==> (f(i) = 0)) ==> (nsum(m..n) f = 0)`,
  SIMP_TAC [NSUM_EQ_0, IN_NUMSEG])

hol_thm NSUM_EQ_0_IFF_NUMSEG := prove
 (hol!`!f m n. nsum (m..n) f = 0 <=> !i. m <= i /\ i <= n ==> f i = 0`,
  SIMP_TAC [NSUM_EQ_0_IFF, FINITE_NUMSEG, IN_NUMSEG])

hol_thm NSUM_TRIV_NUMSEG := prove
 (hol!`!f m n. n < m ==> (nsum(m..n) f = 0)`,
  MESON_TAC [NSUM_EQ_0_NUMSEG, LE_TRANS, NOT_LT])

hol_thm NSUM_SING_NUMSEG := prove
 (hol!`!f n. nsum(n..n) f = f(n)`,
  SIMP_TAC [NSUM_SING, NUMSEG_SING])

hol_thm NSUM_CLAUSES_NUMSEG := prove
 (hol!`(!m. nsum(m..0) f = if m = 0 then f(0) else 0) /\
   (!m n. nsum(m..SUC n) f = if m <= SUC n then nsum(m..n) f + f(SUC n)
                             else nsum(m..n) f)`,
  MP_TAC (MATCH_MP ITERATE_CLAUSES_NUMSEG MONOIDAL_ADD) THEN
  REWRITE_TAC [NEUTRAL_ADD, nsum])

hol_thm NSUM_CLAUSES_NUMSEG_LT := prove
 (hol!`nsum {i | i < 0} f = 0 /\
   (!k. nsum {i | i < SUC k} f = nsum {i | i < k} f + f k)`,
  MP_TAC (MATCH_MP ITERATE_CLAUSES_NUMSEG_LT MONOIDAL_ADD) THEN
  REWRITE_TAC [NEUTRAL_ADD, nsum])

hol_thm NSUM_CLAUSES_NUMSEG_LE := prove
 (hol!`nsum {i | i <= 0} f = f 0 /\
   (!k. nsum {i | i <= SUC k} f = nsum {i | i <= k} f + f(SUC k))`,
  MP_TAC (MATCH_MP ITERATE_CLAUSES_NUMSEG_LE MONOIDAL_ADD) THEN
  REWRITE_TAC [NEUTRAL_ADD, nsum])

hol_thm NSUM_SWAP_NUMSEG := prove
 (hol!`!a b c d f.
     nsum(a..b) (\i. nsum(c..d) (f i)) =
     nsum(c..d) (\j. nsum(a..b) (\i. f i j))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC NSUM_SWAP THEN REWRITE_TAC [FINITE_NUMSEG])

hol_thm NSUM_ADD_SPLIT := prove
 (hol!`!f m n p.
        m <= n + 1 ==> (nsum (m..(n+p)) f = nsum(m..n) f + nsum(n+1..n+p) f)`,
  SIMP_TAC [NUMSEG_ADD_SPLIT, NSUM_UNION, DISJOINT_NUMSEG, FINITE_NUMSEG,
           ARITH_RULE hol!`x < x + 1`])

hol_thm NSUM_OFFSET := prove
 (hol!`!p f m n. nsum(m+p..n+p) f = nsum(m..n) (\i. f(i + p))`,
  SIMP_TAC [NUMSEG_OFFSET_IMAGE, NSUM_IMAGE, EQ_ADD_RCANCEL, FINITE_NUMSEG] THEN
  REWRITE_TAC [o_DEF])

hol_thm NSUM_OFFSET_0 := prove
 (hol!`!f m n. m <= n ==> (nsum(m..n) f = nsum(0..n-m) (\i. f(i + m)))`,
  SIMP_TAC [GSYM NSUM_OFFSET, ADD_CLAUSES, SUB_ADD])

hol_thm NSUM_CLAUSES_LEFT := prove
 (hol!`!f m n. m <= n ==> nsum(m..n) f = f(m) + nsum(m+1..n) f`,
  SIMP_TAC [GSYM NUMSEG_LREC, NSUM_CLAUSES, FINITE_NUMSEG, IN_NUMSEG] THEN
  ARITH_TAC)

hol_thm NSUM_CLAUSES_RIGHT := prove
 (hol!`!f m n. 0 < n /\ m <= n ==> nsum(m..n) f = nsum(m..n-1) f + f(n)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  SIMP_TAC [LT_REFL, NSUM_CLAUSES_NUMSEG, SUC_SUB1])

hol_thm NSUM_NUMSEG_LAST := prove
 (hol!`!k j. 1 <= j ==> nsum(1..j) k = nsum(1..j-1) k + k j`,
  SIMP_TAC [NSUM_CLAUSES_RIGHT, ARITH_RULE hol!`1 <= j ==> 0 < j`])

hol_thm NSUM_NUMSEG_MONO := prove
 (hol!`!k a b. a <= b ==> nsum(1..a) k <= nsum(1..b) k`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSUM_SUBSET_SIMPLE THEN
  REWRITE_TAC [FINITE_NUMSEG, SUBSET_NUMSEG] THEN ASM_ARITH_TAC)

hol_thm NSUM_PAIR := prove
 (hol!`!f m n. nsum(2*m..2*n+1) f = nsum(m..n) (\i. f(2*i) + f(2*i+1))`,
  MP_TAC (MATCH_MP ITERATE_PAIR MONOIDAL_ADD) THEN
  REWRITE_TAC [nsum, NEUTRAL_ADD])

hol_thm NSUM_REFLECT := prove
 (hol!`!x m n. nsum(m..n) x = if n < m then 0 else nsum(0..n-m) (\i. x(n - i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC [nsum] THEN
  GEN_REWRITE_TAC LAND_CONV [MATCH_MP ITERATE_REFLECT MONOIDAL_ADD] THEN
  REWRITE_TAC [NEUTRAL_ADD])

hol_thm MOD_NSUM_MOD := prove
 (hol!`!f:A->num n s.
        FINITE s ==> (nsum s f) MOD n = nsum s (\i. f(i) MOD n) MOD n`,
  GEN_TAC THEN GEN_TAC THEN
  ASM_CASES_TAC hol!`n = 0` THEN ASM_REWRITE_TAC [MOD_ZERO, ETA_AX] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN SIMP_TAC [NSUM_CLAUSES] THEN
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM MOD_ADD_MOD] THEN
  ASM_REWRITE_TAC [] THEN ONCE_REWRITE_TAC [GSYM MOD_ADD_MOD] THEN
  REWRITE_TAC [MOD_MOD_REFL])

hol_thm MOD_NSUM_MOD_NUMSEG := prove
 (hol!`!f a b n.
        (nsum(a..b) f) MOD n = nsum(a..b) (\i. f i MOD n) MOD n`,
  MESON_TAC [MOD_NSUM_MOD, FINITE_NUMSEG])

hol_thm CONG_NSUM := prove
 (hol!`!n (f:A->num) g s.
        FINITE s /\ (!x. x IN s ==> (f x == g x) (mod n))
        ==> (nsum s f == nsum s g) (mod n)`,
  REPEAT STRIP_TAC THEN MP_TAC (ISPECL
   [hol!`\x y:num. (x == y) (mod n)`, hol!`f:A->num`, hol!`g:A->num`, hol!`s:A->bool`]
        NSUM_RELATED) THEN
  ASM_REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONV_TAC NUMBER_RULE)

/-! Base-e digit sums over 1..n, written with the weights e^(i-1). -/

hol_thm NSUM_DIGITS_BOUND := prove
 (hol!`!e n a.
        (!i. i IN 1..n ==> a i < e)
        ==> nsum(1..n) (\i. e EXP (i - 1) * a i) < e EXP n`,
  GEN_TAC THEN REWRITE_TAC [IN_NUMSEG] THEN INDUCT_TAC THEN
  REWRITE_TAC [NSUM_CLAUSES_NUMSEG, ARITH_RULE hol!`1 <= SUC n`, EXP, ARITH] THEN
  REWRITE_TAC [ARITH_RULE hol!`SUC n - 1 = n`] THEN
  X_GEN_TAC hol!`a:num->num` THEN DISCH_TAC THEN
  MATCH_MP_TAC (ARITH_RULE
   hol!`s < e /\ e * (x + 1) <= e * b ==> s + e * x < b * e`) THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC [ARITH_RULE hol!`i <= n ==> i <= SUC n`],
    REWRITE_TAC [LE_MULT_LCANCEL, ARITH_RULE hol!`b + 1 <= c <=> b < c`] THEN
    DISJ2_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC])

hol_thm NSUM_DIGITS_UNIQUE := prove
 (hol!`!e n a b.
        (!i. i IN 1..n ==> a i < e /\ b i < e) /\
        nsum(1..n) (\i. e EXP (i - 1) * a i) =
        nsum(1..n) (\i. e EXP (i - 1) * b i)
        ==> !i. i IN 1..n ==> a i = b i`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC [IN_NUMSEG] THEN ARITH_TAC, ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC [NSUM_CLAUSES_NUMSEG, ARITH_RULE hol!`1 <= SUC n`] THEN
  REWRITE_TAC [ARITH_RULE hol!`SUC n - 1 = n`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   hol!`a(SUC n):num = b(SUC n) /\
    nsum(1..n) (\i. e EXP (i - 1) * a i) =
    nsum(1..n) (\i. e EXP (i - 1) * b i)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC (MESON [DIVMOD_UNIQ]
     hol!`!M N q r q' r'.
        (M = q * N + r /\ r < N) /\ (M = q' * N + r' /\ r' < (N:num))
        ==> q = q' /\ r = r'`) THEN
    MAP_EVERY EXISTS_TAC
     [hol!`nsum(1..n) (\i. e EXP (i - 1) * a i) + e EXP n * a(SUC n)`,
      hol!`e EXP n`] THEN
    REPEAT CONJ_TAC THENL
     [ARITH_TAC,
      MATCH_MP_TAC NSUM_DIGITS_BOUND,
      ASM_ARITH_TAC,
      MATCH_MP_TAC NSUM_DIGITS_BOUND] THEN
    RULE_ASSUM_TAC (REWRITE_RULE [IN_NUMSEG]) THEN REWRITE_TAC [IN_NUMSEG] THEN
    ASM_MESON_TAC [ARITH_RULE hol!`i <= n ==> i <= SUC n`],
    ALL_TAC] THEN
  X_GEN_TAC hol!`i:num` THEN REWRITE_TAC [IN_NUMSEG] THEN STRIP_TAC THEN
  ASM_CASES_TAC hol!`i = SUC n` THEN ASM_REWRITE_TAC [] THEN
  FIRST_X_ASSUM (MP_TAC ∘ SPECL [hol!`a:num->num`, hol!`b:num->num`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC [IN_NUMSEG] THEN
    RULE_ASSUM_TAC (REWRITE_RULE [IN_NUMSEG]) THEN
    ASM_MESON_TAC [ARITH_RULE hol!`i <= n ==> i <= SUC n`],
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC [IN_NUMSEG] THEN ASM_ARITH_TAC])

hol_thm basic_congs.NSUM_CONG := prove
 (hol!`(!f g s:A->bool.
        (!x. x IN s ==> f(x) = g(x))
        ==> nsum s (\i. f(i)) = nsum s g) /\
   (!f g a b. (!i. a <= i /\ i <= b ==> f(i) = g(i))
              ==> nsum(a..b) (\i. f(i)) = nsum(a..b) g) /\
   (!f g p. (!x. p x ==> f x = g x)
            ==> nsum {y | p y} (\i. f(i)) = nsum {y | p y} g)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSUM_EQ THEN
  ASM_SIMP_TAC [IN_ELIM_THM, IN_NUMSEG])

hol_step do extend_basic_congs ((← CONJUNCTS basic_congs.NSUM_CONG).map fun th => SPEC_ALL th)

/-! ### Thanks to finite sums, we can express cardinality of finite union. -/

hol_thm CARD_UNIONS_IMAGE := prove
 (hol!`!(f:K->A->bool) s.
        FINITE s /\ (!t. t IN s ==> FINITE(f t)) /\
        (!t u. t IN s /\ u IN s /\ ~(t = u) ==> f t INTER f u = {})
        ==> CARD(UNIONS(IMAGE f s)) = nsum s (\i. CARD(f i))`,
  GEN_TAC THEN ONCE_REWRITE_TAC [IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN REWRITE_TAC [IMAGE_CLAUSES] THEN
  REWRITE_TAC [UNIONS_0, UNIONS_INSERT, NOT_IN_EMPTY, IN_INSERT] THEN
  REWRITE_TAC [CARD_CLAUSES, NSUM_CLAUSES] THEN REPEAT GEN_TAC THEN
  DISCH_THEN (fun th => STRIP_TAC THEN MP_TAC th) THEN
  ASM_SIMP_TAC [NSUM_CLAUSES] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (SUBST1_TAC ∘ SYM) STRIP_ASSUME_TAC) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_UNION_EQ THEN
  ASM_SIMP_TAC [FINITE_IMAGE, FINITE_UNIONS, FINITE_UNION, INTER_UNIONS] THEN
  ASM SET_TAC [])

hol_thm CARD_UNIONS := prove
 (hol!`!s:(A->bool)->bool.
        FINITE s /\ (!t. t IN s ==> FINITE t) /\
        (!t u. t IN s /\ u IN s /\ ~(t = u) ==> t INTER u = {})
        ==> CARD(UNIONS s) = nsum s CARD`,
  MP_TAC (ISPEC hol!`\x:A->bool. x` CARD_UNIONS_IMAGE) THEN
  REWRITE_TAC [IMAGE_ID, ETA_AX])

/-! ### Expand "nsum (m..n) f" where m and n are numerals. -/

hol_thms [EXPAND_NSUM_CONV.pth_0, EXPAND_NSUM_CONV.pth_1, EXPAND_NSUM_CONV.pth_2] :=
  (CONJUNCTS ∘ prove)
   (hol!`(n < m ==> nsum(m..n) f = 0) /\
     nsum(m..m) f = f m /\
     (m <= n ==> nsum (m..n) f = f m + nsum (m + 1..n) f)`,
    REWRITE_TAC [NSUM_CLAUSES_LEFT, NSUM_SING_NUMSEG, NSUM_TRIV_NUMSEG])

/-- The common part of `EXPAND_NSUM_CONV` and `EXPAND_SUM_CONV`: `c` is the name of the constant, `f_tm`
the variable for the function in the theorems. -/
partial def EXPAND_NSUM_CONV.expand (name c : String) (f_tm : HolM Term) (pth_0 pth_1 pth_2 : HolM Thm) :
    Conv := do
  let ns_tm ← hol!`(..)`
  let f_tm ← f_tm
  let m_tm ← hol!`m:num`
  let n_tm ← hol!`n:num`
  let pth_0 ← pth_0
  let pth_1 ← pth_1
  let pth_2 ← pth_2
  let rec conv (tm : Term) : HolM Thm := do
    let (smn, ftm) ← dest_comb tm
    let (s, mn) ← dest_comb smn
    unless (match s with | .const n _ => n == c | _ => false) do failwith name
    let (mtm, ntm) ← dest_binop ns_tm mn
    let m ← dest_numeral mtm
    let n ← dest_numeral ntm
    let inst := [(ftm, f_tm), (mtm, m_tm), (ntm, n_tm)].map fun (t, v) => (pure t, pure v)
    if n < m then
      let th1 ← INST inst (pure pth_0)
      MP th1 (EQT_ELIM (do NUM_LT_CONV (← lhand (concl th1))))
    else if n = m then CONV_RULE (RAND_CONV (TRY_CONV BETA_CONV)) (INST inst (pure pth_1))
    else
      let th1 ← INST inst (pure pth_2)
      let th2 := MP th1 (EQT_ELIM (do NUM_LE_CONV (← lhand (concl th1))))
      CONV_RULE (RAND_CONV (COMB2_CONV (RAND_CONV (TRY_CONV BETA_CONV))
        (LAND_CONV (LAND_CONV NUM_ADD_CONV) THENC conv))) th2
  return conv

def EXPAND_NSUM_CONV : TermConv := fun tm => do
  (← EXPAND_NSUM_CONV.expand "EXPAND_NSUM_CONV" "nsum" hol!`f:num->num`
    EXPAND_NSUM_CONV.pth_0 EXPAND_NSUM_CONV.pth_1 EXPAND_NSUM_CONV.pth_2) tm

hol_load loadIterateNsumMl

/-- Load everything up to the second part of `iterate.ml`. -/
def loadIterateNsum : HolM Unit := do
  loadIterateBasic
  loadIterateNsumMl

end HOL
