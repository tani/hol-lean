import HOL.Proof.Sets_sup
/-
The first part of `iterate.ml` of HOL Light (John Harrison, University of Cambridge
Computer Laboratory; copyright John Harrison 1998-2007, Lars Schewe 2007; see its LICENSE):
segments of the natural numbers, `m..n`, with the conversion `NUMSEG_CONV`, and the iteration of an
operation over a set, `iterate` for commutative operations and `iterato` along an order.

All theorems of upstream's file are in this file and in `Iterate_nsum.lean` and `Iterate_sum.lean`,
in upstream's order, with its statements and proofs.
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq

hol_step prioritize_num

/-! ### A natural notation for segments of the naturals. -/

hol_step parse_as_infix ("..", (15, "right"))

hol_thm numseg := new_definition
  hol!`m..n = {x:num | m <= x /\ x <= n}`

hol_thm FINITE_NUMSEG := prove
 (hol!`!m n. FINITE(m..n)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC hol!`{x:num | x <= n}` THEN REWRITE_TAC [FINITE_NUMSEG_LE] THEN
  SIMP_TAC [SUBSET, IN_ELIM_THM, numseg])

hol_thm NUMSEG_COMBINE_R := prove
 (hol!`!m p n. m <= p + 1 /\ p <= n ==> ((m..p) UNION ((p+1)..n) = m..n)`,
  REWRITE_TAC [EXTENSION, IN_UNION, numseg, IN_ELIM_THM] THEN ARITH_TAC)

hol_thm NUMSEG_COMBINE_L := prove
 (hol!`!m p n. m <= p /\ p <= n + 1 ==> ((m..(p-1)) UNION (p..n) = m..n)`,
  REWRITE_TAC [EXTENSION, IN_UNION, numseg, IN_ELIM_THM] THEN ARITH_TAC)

hol_thm NUMSEG_LREC := prove
 (hol!`!m n. m <= n ==> (m INSERT ((m+1)..n) = m..n)`,
  REWRITE_TAC [EXTENSION, IN_INSERT, numseg, IN_ELIM_THM] THEN ARITH_TAC)

hol_thm NUMSEG_RREC := prove
 (hol!`!m n. m <= n ==> (n INSERT (m..(n-1)) = m..n)`,
  REWRITE_TAC [EXTENSION, IN_INSERT, numseg, IN_ELIM_THM] THEN ARITH_TAC)

hol_thm NUMSEG_REC := prove
 (hol!`!m n. m <= SUC n ==> (m..SUC n = (SUC n) INSERT (m..n))`,
  SIMP_TAC [GSYM NUMSEG_RREC, SUC_SUB1])

hol_thm IN_NUMSEG := prove
 (hol!`!m n p. p IN (m..n) <=> m <= p /\ p <= n`,
  REWRITE_TAC [numseg, IN_ELIM_THM])

hol_thm IN_NUMSEG_0 := prove
 (hol!`!m n. m IN (0..n) <=> m <= n`,
  REWRITE_TAC [IN_NUMSEG, LE_0])

hol_thm NUMSEG_SING := prove
 (hol!`!n. n..n = {n}`,
  REWRITE_TAC [EXTENSION, IN_SING, IN_NUMSEG] THEN ARITH_TAC)

hol_thm NUMSEG_EMPTY := prove
 (hol!`!m n. (m..n = {}) <=> n < m`,
  REWRITE_TAC [EXTENSION, NOT_IN_EMPTY, IN_NUMSEG] THEN
  MESON_TAC [NOT_LE, LE_TRANS, LE_REFL])

hol_thm EMPTY_NUMSEG := prove
 (hol!`!m n. n < m ==> m..n = {}`,
  REWRITE_TAC [NUMSEG_EMPTY])

hol_thm FINITE_SUBSET_NUMSEG := prove
 (hol!`!s:num->bool. FINITE s <=> ?n. s SUBSET 0..n`,
  GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC [SUBSET, IN_NUMSEG, LE_0] THEN
    SPEC_TAC (hol!`s:num->bool`, hol!`s:num->bool`) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    REWRITE_TAC [IN_INSERT, NOT_IN_EMPTY] THEN
    SMT_TAC [LE_CASES, LE_REFL, LE_TRANS],
    MESON_TAC [FINITE_SUBSET, FINITE_NUMSEG]])

hol_thm CARD_NUMSEG_LEMMA := prove
 (hol!`!m d. CARD(m..(m+d)) = d + 1`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC [ADD_CLAUSES, NUMSEG_REC, NUMSEG_SING, FINITE_RULES,
               ARITH_RULE hol!`m <= SUC(m + d)`, CARD_CLAUSES, FINITE_NUMSEG,
               NOT_IN_EMPTY, ARITH, IN_NUMSEG, ARITH_RULE hol!`~(SUC n <= n)`])

hol_thm CARD_NUMSEG := prove
 (hol!`!m n. CARD(m..n) = (n + 1) - m`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN MP_TAC (ARITH_RULE hol!`n:num < m \/ m <= n`) THENL
   [ASM_MESON_TAC [NUMSEG_EMPTY, CARD_CLAUSES,
                  ARITH_RULE hol!`n < m ==> ((n + 1) - m = 0)`],
    SIMP_TAC [LE_EXISTS, LEFT_IMP_EXISTS_THM, CARD_NUMSEG_LEMMA] THEN
    REPEAT STRIP_TAC THEN ARITH_TAC])

hol_thm HAS_SIZE_NUMSEG := prove
 (hol!`!m n. (m..n) HAS_SIZE ((n + 1) - m)`,
  REWRITE_TAC [HAS_SIZE, FINITE_NUMSEG, CARD_NUMSEG])

hol_thm CARD_NUMSEG_1 := prove
 (hol!`!n. CARD(1..n) = n`,
  REWRITE_TAC [CARD_NUMSEG] THEN ARITH_TAC)

hol_thm HAS_SIZE_NUMSEG_1 := prove
 (hol!`!n. (1..n) HAS_SIZE n`,
  REWRITE_TAC [CARD_NUMSEG, HAS_SIZE, FINITE_NUMSEG] THEN ARITH_TAC)

hol_thm NUMSEG_CLAUSES := prove
 (hol!`(!m. m..0 = if m = 0 then {0} else {}) /\
   (!m n. m..SUC n = if m <= SUC n then (SUC n) INSERT (m..n) else m..n)`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC [IN_NUMSEG, NOT_IN_EMPTY, IN_INSERT] THEN
  POP_ASSUM MP_TAC THEN ARITH_TAC)

hol_thm FINITE_INDEX_NUMSEG := prove
 (hol!`!s:A->bool.
        FINITE s <=>
        ?f. (!i j. i IN 1..CARD s /\ j IN 1..CARD s /\ f i = f j ==> i = j) /\
            s = IMAGE f (1..CARD s)`,
  GEN_TAC THEN
  EQ_TAC THENL [DISCH_TAC, MESON_TAC [FINITE_IMAGE, FINITE_NUMSEG]] THEN
  MP_TAC (ISPECL [hol!`1..CARD(s:A->bool)`, hol!`s:A->bool`]
        CARD_EQ_BIJECTIONS) THEN
  ASM_REWRITE_TAC [FINITE_NUMSEG, CARD_NUMSEG_1] THEN
  MATCH_MP_TAC MONO_EXISTS THEN SET_TAC [])

hol_thm FINITE_INDEX_NUMBERS := prove
 (hol!`!s:A->bool.
        FINITE s <=>
        ?k:num->bool f. (!i j. i IN k /\ j IN k /\ f i = f j ==> i = j) /\
                        FINITE k /\ s = IMAGE f k`,
  SMT_TAC [FINITE_INDEX_NUMSEG, FINITE_NUMSEG, FINITE_IMAGE])

hol_thm INTER_NUMSEG := prove
 (hol!`!m n p q. (m..n) INTER (p..q) = (MAX m p)..(MIN n q)`,
  REWRITE_TAC [EXTENSION, IN_INTER, IN_NUMSEG] THEN ARITH_TAC)

hol_thm DISJOINT_NUMSEG := prove
 (hol!`!m n p q. DISJOINT (m..n) (p..q) <=> n < p \/ q < m \/ n < m \/ q < p`,
  REWRITE_TAC [DISJOINT, NUMSEG_EMPTY, INTER_NUMSEG] THEN ARITH_TAC)

hol_thm NUMSEG_ADD_SPLIT := prove
 (hol!`!m n p. m <= n + 1 ==> (m..(n+p) = (m..n) UNION (n+1..n+p))`,
  REWRITE_TAC [EXTENSION, IN_UNION, IN_NUMSEG] THEN ARITH_TAC)

hol_thm NUMSEG_OFFSET_IMAGE := prove
 (hol!`!m n p. (m+p..n+p) = IMAGE (\i. i + p) (m..n)`,
  REWRITE_TAC [EXTENSION, IN_IMAGE, IN_NUMSEG] THEN
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN (fun th => EXISTS_TAC hol!`x - p:num` THEN MP_TAC th), ALL_TAC] THEN
  ARITH_TAC)

hol_thm SUBSET_NUMSEG := prove
 (hol!`!m n p q. (m..n) SUBSET (p..q) <=> n < m \/ p <= m /\ n <= q`,
  REPEAT GEN_TAC THEN REWRITE_TAC [SUBSET, IN_NUMSEG] THEN
  EQ_TAC THENL [MESON_TAC [LE_TRANS, NOT_LE, LE_REFL], ARITH_TAC])

hol_thm UPWARD_CLOSED_NUMSEG := prove
 (hol!`!s S. S SUBSET 1..s /\ (!i j. i IN S /\ i <= j /\ j <= s ==> j IN S)
         ==> S = ((s + 1) - CARD S)..s`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC hol!`S:num->bool = {}` THENL
   [ASM_REWRITE_TAC [CARD_CLAUSES] THEN CONV_TAC SYM_CONV THEN
    REWRITE_TAC [NUMSEG_EMPTY] THEN ARITH_TAC,
    ALL_TAC] THEN
  MP_TAC (ISPEC hol!`\j:num. j IN S` num_WOP) THEN
  REWRITE_TAC [] THEN ASM_REWRITE_TAC [MEMBER_NOT_EMPTY] THEN
  DISCH_THEN (X_CHOOSE_THEN hol!`m:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN hol!`1 <= m /\ m <= s` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC hol!`S SUBSET 1..s` THEN REWRITE_TAC [SUBSET, IN_NUMSEG] THEN
    ASM_MESON_TAC [],
    ALL_TAC] THEN
  SUBGOAL_THEN hol!`S = m..s` ASSUME_TAC THENL
   [REWRITE_TAC [EXTENSION, IN_NUMSEG] THEN X_GEN_TAC hol!`j:num` THEN
    EQ_TAC THENL
     [DISCH_TAC THEN CONJ_TAC THENL
       [ASM_MESON_TAC [NOT_LT],
        UNDISCH_TAC hol!`S SUBSET 1..s` THEN REWRITE_TAC [SUBSET, IN_NUMSEG] THEN
        ASM_MESON_TAC []],
      STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      EXISTS_TAC hol!`m:num` THEN ASM_REWRITE_TAC []],
    ALL_TAC] THEN
  ASM_REWRITE_TAC [CARD_NUMSEG] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC)

hol_thm UPWARD_CLOSED_NUMSEG_EQ := prove
 (hol!`!s U V.
        U SUBSET 1..s /\ (!i j. i IN U /\ i <= j /\ j <= s ==> j IN U) /\
        V SUBSET 1..s /\ (!i j. i IN V /\ i <= j /\ j <= s ==> j IN V) /\
        CARD U = CARD V
        ==> U = V`,
  SMT_TAC [UPWARD_CLOSED_NUMSEG])

/-! ### Equivalence with the more ad-hoc comprehension notation. -/

hol_thm NUMSEG_LE := prove
 (hol!`!n. {x | x <= n} = 0..n`,
  REWRITE_TAC [EXTENSION, IN_NUMSEG, IN_ELIM_THM] THEN ARITH_TAC)

hol_thm NUMSEG_LT := prove
 (hol!`!n. {x | x < n} = if n = 0 then {} else 0..(n-1)`,
  GEN_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC [EXTENSION, IN_NUMSEG, IN_ELIM_THM, NOT_IN_EMPTY] THEN
  ASM_ARITH_TAC)

/-! ### Conversion to evaluate m..n for specific numerals. -/

hol_thm NUMSEG_CONV.pth_0 := MESON [NUMSEG_EMPTY] hol!`n < m ==> m..n = {}`
hol_thm NUMSEG_CONV.pth_1 := MESON [NUMSEG_SING] hol!`m..m = {m}`
hol_thm NUMSEG_CONV.pth_2 := MESON [NUMSEG_LREC, ADD1] hol!`m <= n ==> m..n = m INSERT (SUC m..n)`

partial def NUMSEG_CONV : TermConv := fun tm => do
  let (nstm, nt) ← dest_comb tm
  let (nst, mt) ← dest_comb nstm
  unless nst matches .const ".." _ do failwith "NUMSEG_CONV"
  let m ← dest_numeral mt
  let n ← dest_numeral nt
  let inst := [(mt, ← hol!`m:num`), (nt, ← hol!`n:num`)].map fun (t, v) => (pure t, pure v)
  if n < m then MP_CONV NUM_LT_CONV (INST inst NUMSEG_CONV.pth_0)
  else if n = m then INST inst NUMSEG_CONV.pth_1
  else
    let th := MP_CONV NUM_LE_CONV (INST inst NUMSEG_CONV.pth_2)
    CONV_RULE (RAND_CONV (RAND_CONV (LAND_CONV NUM_SUC_CONV THENC NUMSEG_CONV))) th

/-! ### Topological sorting of a finite set. -/

hol_thm TOPOLOGICAL_SORT := prove
 (hol!`!(<<). (!x y:A. x << y /\ y << x ==> x = y) /\
          (!x y z. x << y /\ y << z ==> x << z)
          ==> !n s. s HAS_SIZE n
                    ==> ?f. s = IMAGE f (1..n) /\
                            (!j k. j IN 1..n /\ k IN 1..n /\ j < k
                                   ==> ~(f k << f j))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN hol!`!n s. s HAS_SIZE n /\ ~(s = {})
                      ==> ?a:A. a IN s /\ !b. b IN (s DELETE a) ==> ~(b << a)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN
    REWRITE_TAC [HAS_SIZE_0, HAS_SIZE_SUC, TAUT hol!`~(a /\ ~a)`] THEN
    X_GEN_TAC hol!`s:A->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM (MP_TAC ∘ GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
    DISCH_THEN (X_CHOOSE_TAC hol!`a:A`) THEN
    FIRST_X_ASSUM (MP_TAC ∘ SPEC hol!`a:A`) THEN ASM_REWRITE_TAC [] THEN
    DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC ∘ SPEC hol!`s DELETE (a:A)`) THEN
    ASM_SIMP_TAC [SET_RULE hol!`a IN s ==> (s DELETE a = {} <=> s = {a})`] THEN
    ASM_CASES_TAC hol!`s = {a:A}` THEN ASM_REWRITE_TAC [] THENL
     [EXISTS_TAC hol!`a:A` THEN SET_TAC [], ALL_TAC] THEN
    DISCH_THEN (X_CHOOSE_THEN hol!`b:A` STRIP_ASSUME_TAC) THEN
    ASM_CASES_TAC hol!`((a:A) << (b:A)) :bool` THENL
     [EXISTS_TAC hol!`a:A`, EXISTS_TAC hol!`b:A`] THEN ASM SET_TAC [],
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [SIMP_TAC [HAS_SIZE_0, NUMSEG_CLAUSES, ARITH, IMAGE_CLAUSES, NOT_IN_EMPTY],
    ALL_TAC] THEN
  REWRITE_TAC [HAS_SIZE_SUC] THEN X_GEN_TAC hol!`s:A->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC ∘ SPECL [hol!`SUC n`, hol!`s:A->bool`]) THEN
  ASM_REWRITE_TAC [HAS_SIZE_SUC] THEN
  DISCH_THEN (X_CHOOSE_THEN hol!`a:A` MP_TAC) THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC ∘ SPEC hol!`s DELETE (a:A)`) THEN ASM_SIMP_TAC [] THEN
  DISCH_THEN (X_CHOOSE_THEN hol!`f:num->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC hol!`\k. if k = 1 then a:A else f(k - 1)` THEN
  SIMP_TAC [ARITH_RULE hol!`1 <= k ==> ~(SUC k = 1)`, SUC_SUB1] THEN
  SUBGOAL_THEN hol!`!i. i IN 1..SUC n <=> i = 1 \/ 1 < i /\ (i - 1) IN 1..n`
   (fun th => REWRITE_TAC [EXTENSION, IN_IMAGE, th])
  THENL [REWRITE_TAC [IN_NUMSEG] THEN ARITH_TAC, ALL_TAC] THEN CONJ_TAC THENL
   [X_GEN_TAC hol!`b:A` THEN ASM_CASES_TAC hol!`b:A = a` THENL
     [ASM_MESON_TAC [], ALL_TAC] THEN
    FIRST_ASSUM (fun th => ONCE_REWRITE_TAC [MATCH_MP
     (SET_RULE hol!`~(b = a) ==> (b IN s <=> b IN (s DELETE a))`) th]) THEN
    ONCE_REWRITE_TAC [COND_RAND] THEN
    ASM_REWRITE_TAC [IN_IMAGE, IN_NUMSEG] THEN
    EQ_TAC THENL [ALL_TAC, MESON_TAC []] THEN
    DISCH_THEN (X_CHOOSE_TAC hol!`i:num`) THEN EXISTS_TAC hol!`i + 1` THEN
    ASM_SIMP_TAC [ARITH_RULE hol!`1 <= x ==> 1 < x + 1 /\ ~(x + 1 = 1)`, ADD_SUB],
    MAP_EVERY X_GEN_TAC [hol!`j:num`, hol!`k:num`] THEN
    MAP_EVERY ASM_CASES_TAC [hol!`j = 1`, hol!`k = 1`] THEN
    ASM_REWRITE_TAC [LT_REFL] THENL
     [STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC [],
      ARITH_TAC,
      STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC]])

/-! ### Analogous finiteness theorem for segments of integers. -/

hol_thm FINITE_INT_SEG := prove
 (hol!`(!l r. FINITE {x:int | l <= x /\ x <= r}) /\
   (!l r. FINITE {x:int | l <= x /\ x < r}) /\
   (!l r. FINITE {x:int | l < x /\ x <= r}) /\
   (!l r. FINITE {x:int | l < x /\ x < r})`,
  MATCH_MP_TAC (TAUT hol!`(a ==> b) /\ a ==> a /\ b`) THEN CONJ_TAC THENL
   [DISCH_TAC THEN REPEAT CONJ_TAC THEN POP_ASSUM MP_TAC THEN
    REPEAT (MATCH_MP_TAC MONO_FORALL THEN GEN_TAC) THEN
    MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] FINITE_SUBSET) THEN
    REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN INT_ARITH_TAC,
    REPEAT GEN_TAC THEN ASM_CASES_TAC hol!`&0:int <= r - l` THEN
    ASM_SIMP_TAC [INT_ARITH hol!`~(&0 <= r - l:int) ==> ~(l <= x /\ x <= r)`] THEN
    ASM_SIMP_TAC [EMPTY_GSPEC, FINITE_EMPTY] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC hol!`IMAGE (\n. l + &n) (0..num_of_int(r - l))` THEN
    ASM_SIMP_TAC [FINITE_IMAGE, FINITE_NUMSEG] THEN
    REWRITE_TAC [SUBSET, IN_IMAGE, IN_ELIM_THM] THEN
    REWRITE_TAC [GSYM INT_OF_NUM_LE, IN_NUMSEG] THEN
    X_GEN_TAC hol!`x:int` THEN STRIP_TAC THEN EXISTS_TAC hol!`num_of_int(x - l)` THEN
    ASM_SIMP_TAC [INT_OF_NUM_OF_INT, INT_SUB_LE] THEN ASM_INT_ARITH_TAC])

/-! ### Generic iteration of operation over set with finite support. -/

hol_thm neutral := new_definition
  hol!`neutral op = @x:A. !y. (op x y = y) /\ (op y x = y)`

hol_thm monoidal := new_definition
  hol!`monoidal op <=> (!x y. op x y = op y x) /\
                   (!x y z. op x (op y z) = op (op x y) z) /\
                   (!x:A. op (neutral op) x = x)`

hol_thm MONOIDAL_AC := prove
 (hol!`!op. monoidal op
        ==> (!a:A. op (neutral op) a = a) /\
            (!a. op a (neutral op) = a) /\
            (!a b. op a b = op b a) /\
            (!a b c. op (op a b) c = op a (op b c)) /\
            (!a b c. op a (op b c) = op b (op a c))`,
  REWRITE_TAC [monoidal] THEN MESON_TAC [])

hol_thm support := new_definition
  hol!`support op (f:A->B) s = {x | x IN s /\ ~(f x = neutral op)}`

hol_thm iterate := new_definition
  hol!`iterate op s (f:A->B) =
        if FINITE(support op f s)
        then ITSET (\x a. op (f x) a) (support op f s) (neutral op)
        else neutral op`

hol_thm IN_SUPPORT := prove
 (hol!`!op (f:A->B) x s. x IN (support op f s) <=> x IN s /\ ~(f x = neutral op)`,
  REWRITE_TAC [support, IN_ELIM_THM])

hol_thm SUPPORT_SUPPORT := prove
 (hol!`!op (f:A->B) s. support op f (support op f s) = support op f s`,
  REWRITE_TAC [support, IN_ELIM_THM, EXTENSION] THEN REWRITE_TAC [CONJ_ACI])

hol_thm SUPPORT_EMPTY := prove
 (hol!`!op (f:A->B) s. (!x. x IN s ==> f(x) = neutral op) <=> support op f s = {}`,
  REWRITE_TAC [IN_SUPPORT, EXTENSION, IN_ELIM_THM, NOT_IN_EMPTY] THEN
  MESON_TAC [])

hol_thm SUPPORT_SUBSET := prove
 (hol!`!op (f:A->B) s. (support op f s) SUBSET s`,
  SIMP_TAC [SUBSET, IN_SUPPORT])

hol_thm FINITE_SUPPORT := prove
 (hol!`!op (f:A->B) s. FINITE s ==> FINITE(support op f s)`,
  MESON_TAC [SUPPORT_SUBSET, FINITE_SUBSET])

hol_thm SUPPORT_CLAUSES := prove
 (hol!`(!(f:A->C). support op f {} = {}) /\
   (!(f:A->C) x s. support op f (x INSERT s) =
        if f(x) = neutral op then support op f s
        else x INSERT (support op f s)) /\
   (!(f:A->C) x s. support op f (s DELETE x) = (support op f s) DELETE x) /\
   (!(f:A->C) s t. support op f (s UNION t) =
                   (support op f s) UNION (support op f t)) /\
   (!(f:A->C) s t. support op f (s INTER t) =
                   (support op f s) INTER (support op f t)) /\
   (!(f:A->C) s t. support op f (s DIFF t) =
                   (support op f s) DIFF (support op f t)) /\
   (!(f:A->B) (g:B->C) s.
                   support op g (IMAGE f s) = IMAGE f (support op (g o f) s))`,
  REWRITE_TAC [support, EXTENSION, IN_ELIM_THM, IN_INSERT, IN_DELETE, o_THM,
    IN_IMAGE, NOT_IN_EMPTY, IN_UNION, IN_INTER, IN_DIFF, COND_RAND] THEN
  REPEAT STRIP_TAC THEN TRY COND_CASES_TAC THEN ASM_SMT_TAC [])

hol_thm SUPPORT_DELTA := prove
 (hol!`!op s (f:A->B) a.
        support op (\x. if x = a then f(x) else neutral op) s =
        if a IN s then support op f {a} else {}`,
  REWRITE_TAC [EXTENSION, support, IN_ELIM_THM, IN_SING] THEN
  REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC [IN_ELIM_THM, NOT_IN_EMPTY])

hol_thm FINITE_SUPPORT_DELTA := prove
 (hol!`!op (f:A->B) a.
        FINITE(support op (\x. if x = a then f(x) else neutral op) s)`,
  REWRITE_TAC [SUPPORT_DELTA] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN SIMP_TAC [FINITE_RULES, FINITE_SUPPORT])

/-! ### Key lemmas about the generic notion. -/

hol_thm ITERATE_SUPPORT := prove
 (hol!`!op (f:A->B) s. iterate op (support op f s) f = iterate op s f`,
  SIMP_TAC [iterate, SUPPORT_SUPPORT])

hol_thm ITERATE_EXPAND_CASES := prove
 (hol!`!op (f:A->B) s.
        iterate op s f =
        if FINITE(support op f s) then iterate op (support op f s) f
        else neutral op`,
  SIMP_TAC [iterate, SUPPORT_SUPPORT])

hol_thm ITERATE_CLAUSES_GEN := prove
 (hol!`!op. monoidal op
        ==> (!(f:A->B). iterate op {} f = neutral op) /\
            (!f x s. FINITE(support op (f:A->B) s)
                     ==> (iterate op (x INSERT s) f =
                                if x IN s then iterate op s f
                                else op (f x) (iterate op s f)))`,
  GEN_TAC THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC [AND_FORALL_THM] THEN GEN_TAC THEN
  MP_TAC (ISPECL [hol!`\x a. (op:B->B->B) ((f:A->B)(x)) a`, hol!`neutral op :B`]
   FINITE_RECURSION) THEN
  ANTS_TAC THENL [ASM_SMT_TAC [monoidal], ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC [iterate, SUPPORT_CLAUSES, FINITE_RULES] THEN
  GEN_REWRITE_TAC (LAND_CONV ∘ RATOR_CONV ∘ LAND_CONV) [COND_RAND] THEN
  ASM_REWRITE_TAC [SUPPORT_CLAUSES, FINITE_INSERT, COND_ID] THEN
  ASM_CASES_TAC hol!`(f:A->B) x = neutral op` THEN
  ASM_SIMP_TAC [IN_SUPPORT] THEN COND_CASES_TAC THEN ASM_SMT_TAC [monoidal])

hol_thm ITERATE_CLAUSES := prove
 (hol!`!op. monoidal op
        ==> (!(f:A->C). iterate op {} f = neutral op) /\
            (!(f:B->C) x s.
                FINITE(s)
                ==> (iterate op (x INSERT s) f =
                     if x IN s then iterate op s f
                     else op (f x) (iterate op s f)))`,
  SIMP_TAC [ITERATE_CLAUSES_GEN, FINITE_SUPPORT])

hol_thm ITERATE_UNION.lemma := prove
   (hol!`(s UNION (x INSERT t) = x INSERT (s UNION t)) /\
     (DISJOINT s (x INSERT t) <=> ~(x IN s) /\ DISJOINT s t)`,
    SET_TAC [])

hol_thm ITERATE_UNION := prove
 (hol!`!op. monoidal op
        ==> !(f:A->B) s t.
                FINITE s /\ FINITE t /\ DISJOINT s t
                ==> (iterate op (s UNION t) f =
                     op (iterate op s f) (iterate op t f))`,
  GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC [IMP_CONJ, RIGHT_FORALL_IMP_THM] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC [ITERATE_CLAUSES, IN_UNION, UNION_EMPTY, REAL_ADD_RID, ITERATE_UNION.lemma,
               FINITE_UNION] THEN
  ASM_SMT_TAC [monoidal])

hol_thm ITERATE_UNION_GEN := prove
 (hol!`!op. monoidal op
        ==> !(f:A->B) s t. FINITE(support op f s) /\ FINITE(support op f t) /\
                           DISJOINT (support op f s) (support op f t)
                           ==> (iterate op (s UNION t) f =
                                op (iterate op s f) (iterate op t f))`,
  ONCE_REWRITE_TAC [GSYM ITERATE_SUPPORT] THEN
  SIMP_TAC [SUPPORT_CLAUSES, ITERATE_UNION])

hol_thm ITERATE_DIFF.lemma := prove
   (hol!`t SUBSET s ==> (s = (s DIFF t) UNION t) /\ DISJOINT (s DIFF t) t`,
    SET_TAC [])

hol_thm ITERATE_DIFF := prove
 (hol!`!op. monoidal op
        ==> !(f:A->B) s t.
                FINITE s /\ t SUBSET s
                ==> (op (iterate op (s DIFF t) f) (iterate op t f) =
                     iterate op s f)`,
  SMT_TAC [ITERATE_DIFF.lemma, ITERATE_UNION, FINITE_UNION, FINITE_SUBSET, SUBSET_DIFF])

hol_thm ITERATE_DIFF_GEN := prove
 (hol!`!op. monoidal op
        ==> !f:A->B s t. FINITE (support op f s) /\
                         (support op f t) SUBSET (support op f s)
                         ==> (op (iterate op (s DIFF t) f) (iterate op t f) =
                              iterate op s f)`,
  ONCE_REWRITE_TAC [GSYM ITERATE_SUPPORT] THEN
  SIMP_TAC [SUPPORT_CLAUSES, ITERATE_DIFF])

hol_thm ITERATE_INCL_EXCL := prove
 (hol!`!op. monoidal op
        ==> !s t (f:A->B).
                FINITE s /\ FINITE t
                ==> op (iterate op s f) (iterate op t f) =
                    op (iterate op (s UNION t) f)
                       (iterate op (s INTER t) f)`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC [SET_RULE
    hol!`a UNION b = ((a DIFF b) UNION (b DIFF a)) UNION (a INTER b)`] THEN
  GEN_REWRITE_TAC (LAND_CONV ∘ LAND_CONV ∘ ONCE_DEPTH_CONV)
    [SET_RULE hol!`s:A->bool = s DIFF t UNION s INTER t`] THEN
  GEN_REWRITE_TAC (LAND_CONV ∘ RAND_CONV ∘ ONCE_DEPTH_CONV)
    [SET_RULE hol!`t:A->bool = t DIFF s UNION s INTER t`] THEN
  ASM_SIMP_TAC [ITERATE_UNION, FINITE_UNION, FINITE_DIFF, FINITE_INTER,
    SET_RULE hol!`DISJOINT (s DIFF s' UNION s' DIFF s) (s INTER s')`,
    SET_RULE hol!`DISJOINT (s DIFF s') (s' DIFF s)`,
    SET_RULE hol!`DISJOINT (s DIFF s') (s' INTER s)`,
    SET_RULE hol!`DISJOINT (s DIFF s') (s INTER s')`] THEN
  FIRST_X_ASSUM (fun th => REWRITE_TAC [MATCH_MP MONOIDAL_AC th]))

hol_thm ITERATE_CLOSED := prove
 (hol!`!op. monoidal op
        ==> !P. P(neutral op) /\ (!x y. P x /\ P y ==> P (op x y))
                ==> !f:A->B s. (!x. x IN s /\ ~(f x = neutral op) ==> P(f x))
                               ==> P(iterate op s f)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC [ITERATE_EXPAND_CASES] THEN
  REPEAT (POP_ASSUM MP_TAC) THEN REWRITE_TAC [GSYM IN_SUPPORT] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC [] THEN POP_ASSUM MP_TAC THEN
  SPEC_TAC (hol!`support op (f:A->B) s`, hol!`s:A->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC [ITERATE_CLAUSES, FINITE_INSERT, IN_INSERT])

hol_thm ITERATE_RELATED := prove
 (hol!`!op. monoidal op
        ==> !R. R (neutral op) (neutral op) /\
                (!x1 y1 x2 y2. R x1 x2 /\ R y1 y2 ==> R (op x1 y1) (op x2 y2))
                ==> !f:A->B g s.
                      FINITE s /\
                      (!x. x IN s ==> R (f x) (g x))
                      ==> R (iterate op s f) (iterate op s g)`,
  GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  GEN_TAC THEN REWRITE_TAC [IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC [ITERATE_CLAUSES, FINITE_INSERT, IN_INSERT])

hol_thm ITERATE_EQ_NEUTRAL := prove
 (hol!`!op. monoidal op
        ==> !f:A->B s. (!x. x IN s ==> (f(x) = neutral op))
                       ==> (iterate op s f = neutral op)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN hol!`support op (f:A->B) s = {}` ASSUME_TAC THENL
   [ASM_SMT_TAC [EXTENSION, NOT_IN_EMPTY, IN_SUPPORT],
    ASM_SMT_TAC [ITERATE_CLAUSES, FINITE_RULES, ITERATE_SUPPORT]])

hol_thm ITERATE_SING := prove
 (hol!`!op. monoidal op ==> !f:A->B x. (iterate op {x} f = f x)`,
  SIMP_TAC [ITERATE_CLAUSES, FINITE_RULES, NOT_IN_EMPTY] THEN
  MESON_TAC [monoidal])

hol_thm ITERATE_CLOSED_NONEMPTY := prove
 (hol!`!op. monoidal op
        ==> !P. (!x y. P x /\ P y ==> P (op x y))
                ==> !f:A->B s. FINITE s /\ ~(s = {}) /\
                               (!x. x IN s ==> P(f x))
                               ==> P(iterate op s f)`,
  GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
  REWRITE_TAC [IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC [FORALL_IN_INSERT, NOT_IN_EMPTY, NOT_INSERT_EMPTY] THEN
  MAP_EVERY X_GEN_TAC [hol!`a:A`, hol!`t:A->bool`] THEN
  ASM_CASES_TAC hol!`t:A->bool = {}` THEN
  ASM_SIMP_TAC [ITERATE_SING] THEN  ASM_SIMP_TAC [ITERATE_CLAUSES])

hol_thm ITERATE_RELATED_NONEMPTY := prove
 (hol!`!op. monoidal op
        ==> !R. (!x1 y1 x2 y2. R x1 x2 /\ R y1 y2 ==> R (op x1 y1) (op x2 y2))
                ==> !f:A->B g s.
                      FINITE s /\
                      ~(s = {}) /\
                      (!x. x IN s ==> R (f x) (g x))
                      ==> R (iterate op s f) (iterate op s g)`,
  GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
  GEN_TAC THEN REWRITE_TAC [IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC [FORALL_IN_INSERT, NOT_IN_EMPTY, NOT_INSERT_EMPTY] THEN
  MAP_EVERY X_GEN_TAC [hol!`a:A`, hol!`t:A->bool`] THEN
  ASM_CASES_TAC hol!`t:A->bool = {}` THEN
  ASM_SIMP_TAC [ITERATE_SING] THEN  ASM_SIMP_TAC [ITERATE_CLAUSES])

hol_thm ITERATE_DELETE := prove
 (hol!`!op. monoidal op
        ==> !f:A->B s a. FINITE s /\ a IN s
                         ==> op (f a) (iterate op (s DELETE a) f) =
                             iterate op s f`,
  MESON_TAC [ITERATE_CLAUSES, FINITE_DELETE, IN_DELETE, INSERT_DELETE])

hol_thm ITERATE_DELTA := prove
 (hol!`!op. monoidal op
        ==> !(f:A->B) a s.
                iterate op s (\x. if x = a then f(x) else neutral op) =
                if a IN s then f(a) else neutral op`,
  GEN_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC [GSYM ITERATE_SUPPORT] THEN
  REWRITE_TAC [SUPPORT_DELTA] THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC [ITERATE_CLAUSES] THEN REWRITE_TAC [SUPPORT_CLAUSES] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC [ITERATE_CLAUSES, ITERATE_SING])

hol_thm ITERATE_IMAGE := prove
 (hol!`!op. monoidal op
       ==> !f:A->B g:B->C s.
                (!x y. x IN s /\ y IN s /\ (f x = f y) ==> (x = y))
                ==> (iterate op (IMAGE f s) g = iterate op s (g o f))`,
  GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN GEN_TAC THEN
  SUBGOAL_THEN
   hol!`!s. FINITE s /\
        (!x y:A. x IN s /\ y IN s /\ (f x = f y) ==> (x = y))
        ==> (iterate op (IMAGE f s) (g:B->C) = iterate op s (g o f))`
  ASSUME_TAC THENL
   [REWRITE_TAC [IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    ASM_SIMP_TAC [ITERATE_CLAUSES, IMAGE_CLAUSES, FINITE_IMAGE] THEN
    REWRITE_TAC [o_THM, IN_INSERT] THEN ASM_SMT_TAC [IN_IMAGE],
    GEN_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC [ITERATE_EXPAND_CASES] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC (TAUT
     hol!`(a <=> a') /\ (a' ==> (b = b'))
      ==> (if a then b else c) = (if a' then b' else c)`) THEN
    REWRITE_TAC [SUPPORT_CLAUSES] THEN REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE_INJ_EQ THEN ASM_SMT_TAC [IN_SUPPORT],
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC [IN_SUPPORT]]])

hol_thm ITERATE_BIJECTION := prove
 (hol!`!op. monoidal op
        ==>  !f:A->B p s.
                (!x. x IN s ==> p(x) IN s) /\
                (!y. y IN s ==> ?!x. x IN s /\ p(x) = y)
                ==> iterate op s f = iterate op s (f o p)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC hol!`iterate op (IMAGE (p:A->A) s) (f:A->B)` THEN CONJ_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC [EXTENSION, IN_IMAGE],
    FIRST_X_ASSUM (MATCH_MP_TAC ∘ MATCH_MP
      (INST_TYPE [(pure aty, pure bty)] ITERATE_IMAGE))] THEN
  ASM_MESON_TAC [])

hol_thm ITERATE_ITERATE_PRODUCT := prove
 (hol!`!op. monoidal op
        ==> !s:A->bool t:A->B->bool x:A->B->C.
                FINITE s /\ (!i. i IN s ==> FINITE(t i))
                ==> iterate op s (\i. iterate op (t i) (x i)) =
                    iterate op {i,j | i IN s /\ j IN t i} (\(i,j). x i j)`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC [IMP_CONJ, RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC [NOT_IN_EMPTY, SET_RULE hol!`{a,b | F} = {}`, ITERATE_CLAUSES] THEN
  REWRITE_TAC [SET_RULE hol!`{i,j | i IN a INSERT s /\ j IN t i} =
            IMAGE (\j. a,j) (t a) UNION {i,j | i IN s /\ j IN t i}`] THEN
  ASM_SIMP_TAC [FINITE_INSERT, ITERATE_CLAUSES, IN_INSERT] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM (fun th =>
   (return fun gl => do
     (← MP_TAC (apply_conv (PART_MATCH (fun t => do lhand (← rand t)) (MATCH_MP ITERATE_UNION th))
       (rand gl.2))) gl)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC [FINITE_IMAGE, FINITE_PRODUCT_DEPENDENT, IN_INSERT] THEN
    REWRITE_TAC [DISJOINT, EXTENSION, IN_IMAGE, IN_INTER, NOT_IN_EMPTY,
                IN_ELIM_THM, EXISTS_PAIR_THM, FORALL_PAIR_THM, PAIR_EQ] THEN
    ASM_SMT_TAC [],
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  FIRST_ASSUM (fun th =>
   (return fun gl => do
     (← MP_TAC (apply_conv (PART_MATCH (fun t => do lhand (← rand t)) (MATCH_MP ITERATE_IMAGE th))
       (rand gl.2))) gl)) THEN
  ANTS_TAC THENL
   [SIMP_TAC [FORALL_PAIR_THM] THEN CONV_TAC (ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
    ASM_SIMP_TAC [PAIR_EQ],
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [o_DEF] THEN
    CONV_TAC (ONCE_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC [ETA_AX]])

hol_thm ITERATE_EQ := prove
 (hol!`!op. monoidal op
        ==> !f:A->B g s.
              (!x. x IN s ==> f x = g x) ==> iterate op s f = iterate op s g`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC [ITERATE_EXPAND_CASES] THEN
  SUBGOAL_THEN hol!`support op g s = support op (f:A->B) s` SUBST1_TAC THENL
   [REWRITE_TAC [EXTENSION, IN_SUPPORT] THEN ASM_MESON_TAC [], ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC [] THEN
  SUBGOAL_THEN
   hol!`FINITE(support op (f:A->B) s) /\
    (!x. x IN (support op f s) ==> f x = g x)`
  MP_TAC THENL [ASM_MESON_TAC [IN_SUPPORT], REWRITE_TAC [IMP_CONJ]] THEN
  SPEC_TAC (hol!`support op (f:A->B) s`, hol!`t:A->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN ASM_SIMP_TAC [ITERATE_CLAUSES] THEN
  MESON_TAC [IN_INSERT])

hol_thm ITERATE_RESTRICT_SET := prove
 (hol!`!op. monoidal op
        ==> !P s f:A->B. iterate op {x | x IN s /\ P x} f =
                         iterate op s (\x. if P x then f x else neutral op)`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC [GSYM ITERATE_SUPPORT] THEN
  REWRITE_TAC [support, IN_ELIM_THM] THEN
  REWRITE_TAC [MESON [] hol!`~((if P x then f x else a) = a) <=> P x /\ ~(f x = a)`,
              GSYM CONJ_ASSOC] THEN
  FIRST_X_ASSUM (MATCH_MP_TAC ∘ MATCH_MP ITERATE_EQ) THEN
  SIMP_TAC [IN_ELIM_THM])

hol_thm ITERATE_EQ_GENERAL := prove
 (hol!`!op. monoidal op
        ==> !s:A->bool t:B->bool f:A->C g h.
                (!y. y IN t ==> ?!x. x IN s /\ h(x) = y) /\
                (!x. x IN s ==> h(x) IN t /\ g(h x) = f x)
                ==> iterate op s f = iterate op t g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN hol!`t = IMAGE (h:A->B) s` SUBST1_TAC THENL
   [REWRITE_TAC [EXTENSION, IN_IMAGE] THEN ASM_MESON_TAC [], ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC hol!`iterate op s ((g:B->C) o (h:A->B))` THEN CONJ_TAC THENL
   [ASM_SMT_TAC [ITERATE_EQ, o_THM],
    CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM (MATCH_MP_TAC ∘ MATCH_MP ITERATE_IMAGE) THEN
    ASM_MESON_TAC []])

hol_thm ITERATE_EQ_GENERAL_INVERSES := prove
 (hol!`!op. monoidal op
        ==> !s:A->bool t:B->bool f:A->C g h k.
                (!y. y IN t ==> k(y) IN s /\ h(k y) = y) /\
                (!x. x IN s ==> h(x) IN t /\ k(h x) = x /\ g(h x) = f x)
                ==> iterate op s f = iterate op t g`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM (MATCH_MP_TAC ∘ MATCH_MP ITERATE_EQ_GENERAL) THEN
  EXISTS_TAC hol!`h:A->B` THEN ASM_MESON_TAC [])

hol_thm ITERATE_INJECTION := prove
 (hol!`!op. monoidal op
          ==> !f:A->B p:A->A s.
                      FINITE s /\
                      (!x. x IN s ==> p x IN s) /\
                      (!x y. x IN s /\ y IN s /\ p x = p y ==> x = y)
                      ==> iterate op s (f o p) = iterate op s f`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  FIRST_X_ASSUM (MATCH_MP_TAC ∘ MATCH_MP ITERATE_BIJECTION) THEN
  MP_TAC (ISPECL [hol!`s:A->bool`, hol!`p:A->A`] SURJECTIVE_IFF_INJECTIVE) THEN
  ASM_REWRITE_TAC [SUBSET, IN_IMAGE] THEN ASM_MESON_TAC [])

hol_thm ITERATE_UNION_NONZERO := prove
 (hol!`!op. monoidal op
        ==> !f:A->B s t.
                FINITE(s) /\ FINITE(t) /\
                (!x. x IN (s INTER t) ==> f x = neutral(op))
                ==> iterate op (s UNION t) f =
                    op (iterate op s f) (iterate op t f)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC [GSYM ITERATE_SUPPORT] THEN
  REWRITE_TAC [SUPPORT_CLAUSES] THEN
  FIRST_ASSUM (MATCH_MP_TAC ∘ MATCH_MP ITERATE_UNION) THEN
  ASM_SIMP_TAC [FINITE_SUPPORT, DISJOINT, IN_INTER, IN_SUPPORT, EXTENSION] THEN
  ASM_MESON_TAC [IN_INTER, NOT_IN_EMPTY])

hol_thm ITERATE_OP := prove
 (hol!`!op. monoidal op
        ==> !(f:A->B) g s.
                FINITE s
                ==> iterate op s (\x. op (f x) (g x)) =
                    op (iterate op s f) (iterate op s g)`,
  GEN_TAC THEN DISCH_TAC THEN
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC [ITERATE_CLAUSES, MONOIDAL_AC])

hol_thm ITERATE_SUPERSET := prove
 (hol!`!op. monoidal op
        ==> !f:A->B u v.
                u SUBSET v /\
                (!x. x IN v /\ ~(x IN u) ==> f(x) = neutral op)
                ==> iterate op v f = iterate op u f`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC [GSYM ITERATE_SUPPORT] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC [support, EXTENSION, IN_ELIM_THM] THEN ASM_MESON_TAC [SUBSET])

hol_thm ITERATE_UNIV := prove
 (hol!`!op. monoidal op
        ==> !f:A->B s. support op f UNIV SUBSET s
                  ==> iterate op s f = iterate op UNIV f`,
  REWRITE_TAC [support, SUBSET, IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  FIRST_X_ASSUM (MATCH_MP_TAC ∘ MATCH_MP ITERATE_SUPERSET) THEN
  ASM SET_TAC [])

hol_thm ITERATE_SWAP := prove
 (hol!`!op. monoidal op
        ==> !f:A->B->C s t.
                FINITE s /\ FINITE t
                ==> iterate op s (\i. iterate op t (f i)) =
                    iterate op t (\j. iterate op s (\i. f i j))`,
  GEN_TAC THEN DISCH_TAC THEN
  GEN_TAC THEN REWRITE_TAC [IMP_CONJ, RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC [ITERATE_CLAUSES] THEN
  ASM_SIMP_TAC [ITERATE_EQ_NEUTRAL, GSYM ITERATE_OP])

hol_thm ITERATE_IMAGE_NONZERO := prove
 (hol!`!op. monoidal op
        ==> !g:B->C f:A->B s.
                    FINITE s /\
                    (!x y. x IN s /\ y IN s /\ ~(x = y) /\ f x = f y
                           ==> g(f x) = neutral op)
                    ==> iterate op (IMAGE f s) g = iterate op s (g o f)`,
  GEN_TAC THEN DISCH_TAC THEN
  GEN_TAC THEN GEN_TAC THEN ONCE_REWRITE_TAC [IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC [IMAGE_CLAUSES, ITERATE_CLAUSES, FINITE_IMAGE] THEN
  MAP_EVERY X_GEN_TAC [hol!`a:A`, hol!`s:A->bool`] THEN
  REWRITE_TAC [IN_INSERT] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN hol!`iterate op s ((g:B->C) o (f:A->B)) = iterate op (IMAGE f s) g`
  SUBST1_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN
  REWRITE_TAC [IN_IMAGE] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC [o_THM] THEN
  SUBGOAL_THEN hol!`(g:B->C) ((f:A->B) a) = neutral op` SUBST1_TAC THEN
  ASM_SMT_TAC [MONOIDAL_AC])

hol_thm ITERATE_IMAGE_GEN := prove
 (hol!`!op. monoidal op
        ==> !f:A->B g:A->C s.
                FINITE s
                ==> iterate op s g =
                    iterate op (IMAGE f s)
                       (\y. iterate op {x | x IN s /\ f x = y} g)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC
   hol!`iterate op s (\x:A. iterate op {y:B | y IN IMAGE f s /\ (f x = y)}
       (\y. (g:A->C) x))` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM (MATCH_MP_TAC ∘ MATCH_MP ITERATE_EQ) THEN
    ASM_REWRITE_TAC [] THEN X_GEN_TAC hol!`x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN hol!`{y | y IN IMAGE (f:A->B) s /\ f x = y} = {(f x)}`
    SUBST1_TAC THENL [ASM SET_TAC [], ASM_SIMP_TAC [ITERATE_SING]],
    ASM_SIMP_TAC [ITERATE_RESTRICT_SET] THEN
    FIRST_ASSUM (fun th => (return fun gl => do
     (← MP_TAC (apply_conv (PART_MATCH (fun t => do lhand (← rand t)) (MATCH_MP ITERATE_SWAP th))
       (lhand gl.2))) gl)) THEN
    ASM_SIMP_TAC [FINITE_IMAGE]])

hol_thm ITERATE_CASES := prove
 (hol!`!op. monoidal op
        ==> !s P f g:A->B.
                FINITE s
                ==> iterate op s (\x. if P x then f x else g x) =
                    op (iterate op {x | x IN s /\ P x} f)
                       (iterate op {x | x IN s /\ ~P x} g)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   hol!`op (iterate op {x | x IN s /\ P x} (\x. if P x then f x else (g:A->B) x))
       (iterate op {x | x IN s /\ ~P x} (\x. if P x then f x else g x))` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM (fun th => ASM_SIMP_TAC [GSYM (MATCH_MP ITERATE_UNION th),
      FINITE_RESTRICT,
      SET_RULE hol!`DISJOINT {x | x IN s /\ P x} {x | x IN s /\ ~P x}`]) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN SET_TAC [],
    BINOP_TAC THEN FIRST_ASSUM (MATCH_MP_TAC ∘ MATCH_MP ITERATE_EQ) THEN
    SIMP_TAC [IN_ELIM_THM]])

hol_thm ITERATE_OP_GEN := prove
 (hol!`!op. monoidal op
        ==> !f g:A->B s.
                FINITE(support op f s) /\ FINITE(support op g s)
                ==> iterate op s (\x. op (f x) (g x)) =
                    op (iterate op s f) (iterate op s g)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC [GSYM ITERATE_SUPPORT] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC hol!`iterate op (support op f s UNION support op g s)
                         (\x. op ((f:A->B) x) (g x))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV,
    ASM_SIMP_TAC [ITERATE_OP, FINITE_UNION] THEN BINOP_TAC] THEN
  FIRST_ASSUM (MATCH_MP_TAC ∘ MATCH_MP ITERATE_SUPERSET) THEN
  REWRITE_TAC [support, IN_ELIM_THM, SUBSET, IN_UNION] THEN
  ASM_SMT_TAC [monoidal])

hol_thm ITERATE_CLAUSES_NUMSEG := prove
 (hol!`!op. monoidal op
        ==> (!m. iterate op (m..0) f = if m = 0 then f(0) else neutral op) /\
            (!m n. iterate op (m..SUC n) f :A =
                   if m <= SUC n then op (iterate op (m..n) f) (f(SUC n))
                   else iterate op (m..n) f)`,
  REWRITE_TAC [NUMSEG_CLAUSES] THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC [ITERATE_CLAUSES, FINITE_NUMSEG, IN_NUMSEG, FINITE_EMPTY] THEN
  REWRITE_TAC [ARITH_RULE hol!`~(SUC n <= n)`, NOT_IN_EMPTY] THEN
  ASM_SMT_TAC [monoidal])

hol_thm ITERATE_CLAUSES_NUMSEG_LT := prove
 (hol!`!op. monoidal op
        ==> iterate op {i | i < 0} f :A = neutral op /\
            (!k. iterate op {i | i < SUC k} f =
                 op (iterate op {i | i < k} f) (f k))`,
  SIMP_TAC [NUMSEG_CLAUSES_LT, ITERATE_CLAUSES, FINITE_NUMSEG_LT] THEN
  REWRITE_TAC [IN_ELIM_THM, LT_REFL, monoidal] THEN MESON_TAC [])

hol_thm ITERATE_CLAUSES_NUMSEG_LE := prove
 (hol!`!op. monoidal op
        ==> iterate op {i | i <= 0} f :A = f 0 /\
            (!k. iterate op {i | i <= SUC k} f =
                 op (iterate op {i | i <= k} f) (f(SUC k)))`,
  SIMP_TAC [NUMSEG_CLAUSES_LE, ITERATE_CLAUSES,
           FINITE_NUMSEG_LE, ITERATE_SING] THEN
  REWRITE_TAC [monoidal, IN_ELIM_THM, ARITH_RULE hol!`~(SUC k <= k)`] THEN
  MESON_TAC [])

hol_thm ITERATE_PAIR := prove
 (hol!`!op. monoidal op
        ==> !f m n. iterate op (2*m..2*n+1) f :A =
                    iterate op (m..n) (\i. op (f(2*i)) (f(2*i+1)))`,
  GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN GEN_TAC THEN
  INDUCT_TAC THEN CONV_TAC NUM_REDUCE_CONV THENL
   [ASM_SIMP_TAC [apply_conv num_CONV hol!`1`, ITERATE_CLAUSES_NUMSEG] THEN
    REWRITE_TAC [ARITH_RULE hol!`2 * m <= SUC 0 <=> m = 0`] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC [MULT_EQ_0, ARITH],
    REWRITE_TAC [ARITH_RULE hol!`2 * SUC n + 1 = SUC(SUC(2 * n + 1))`] THEN
    ASM_SIMP_TAC [ITERATE_CLAUSES_NUMSEG] THEN
    REWRITE_TAC [ARITH_RULE hol!`2 * m <= SUC(SUC(2 * n + 1)) <=> m <= SUC n`,
                ARITH_RULE hol!`2 * m <= SUC(2 * n + 1) <=> m <= SUC n`] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC [] THEN
    REWRITE_TAC [ARITH_RULE hol!`2 * SUC n = SUC(2 * n + 1)`,
                ARITH_RULE hol!`2 * SUC n + 1 = SUC(SUC(2 * n + 1))`] THEN
    ASM_MESON_TAC [monoidal]])

hol_thm ITERATE_REFLECT := prove
 (hol!`!op:A->A->A.
        monoidal op
        ==> !x m n. iterate op (m..n) x =
                    if n < m then neutral op
                    else iterate op (0..n-m) (\i. x(n - i))`,
  REWRITE_TAC [GSYM NUMSEG_EMPTY] THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THENL
   [ASM_SMT_TAC [ITERATE_CLAUSES],
    RULE_ASSUM_TAC (REWRITE_RULE [NUMSEG_EMPTY, NOT_LT])] THEN
  FIRST_ASSUM (MP_TAC ∘
   ISPECL [hol!`\i:num. n - i`, hol!`x:num->A`, hol!`0..n-m`] ∘
   MATCH_MP (INST_TYPE [(hol!`:X`, hol!`:A`)] ITERATE_IMAGE)) THEN
  REWRITE_TAC [o_DEF, IN_NUMSEG] THEN
  ANTS_TAC THENL [ARITH_TAC, DISCH_THEN (SUBST1_TAC ∘ SYM)] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC [EXTENSION, IN_IMAGE, IN_NUMSEG] THEN
  REWRITE_TAC [UNWIND_THM2, ARITH_RULE
    hol!`x = n - y /\ 0 <= y /\ y <= n - m <=>
     y = n - x /\ x <= n /\ y <= n - m`] THEN
  ASM_ARITH_TAC)

/-! ### A more general notion of iteration, using a specific order (<<=)
and hence applying to non-commutative operations, as well as giving
more refined notions of domain ("dom") and neutral element ("neut").
Otherwise it tries to be stylistically similar to "iterate" above. -/

hol_thm iterato := (new_specification ["iterato"] ∘ prove)
 (hol!`?itty.
      !dom neut op (<<=) k (f:K->A).
         itty dom neut op (<<=) k f =
         if FINITE {i | i IN k /\ f i IN dom DIFF {neut}} /\
            ~({i | i IN k /\ f i IN dom DIFF {neut}} = {})
         then let i = if ?i. i IN k /\ f i IN dom DIFF {neut} /\
                             !j. j <<= i /\ j IN k /\ f j IN dom DIFF {neut}
                                 ==> j = i
                       then @i. i IN k /\ f i IN dom DIFF {neut} /\
                                !j. j <<= i /\ j IN k /\
                                    f j IN dom DIFF {neut}
                                    ==> j = i
                       else @i. i IN k /\ f i IN dom DIFF {neut} in
              op (f i) (itty dom neut op (<<=)
                          {j | j IN k DELETE i /\ f j IN dom DIFF {neut}} f)
         else neut`,
  REPLICATE_TAC 4 (ONCE_REWRITE_TAC [GSYM SKOLEM_THM]) THEN REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC I [EXISTS_SWAP_FUN_THM] THEN REWRITE_TAC [] THEN
  GEN_REWRITE_TAC BINDER_CONV [SWAP_FORALL_THM] THEN
  ONCE_REWRITE_TAC [GSYM SKOLEM_THM] THEN GEN_TAC THEN
  MATCH_MP_TAC (MATCH_MP WF_REC (ISPEC
   hol!`\k. CARD {i | i IN k /\ (f:K->A) i IN dom DIFF {neut}}` WF_MEASURE)) THEN
  REWRITE_TAC [MEASURE] THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC [] THEN
  LET_TAC THEN CONV_TAC (ONCE_DEPTH_CONV let_CONV) THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC [SET_RULE
   hol!`{i | i IN k DIFF {a} /\ P i} = {i | i IN k /\ P i} DELETE a`] THEN
  MATCH_MP_TAC CARD_PSUBSET THEN ASM_REWRITE_TAC [] THEN
  REWRITE_TAC [PSUBSET_ALT] THEN CONJ_TAC THENL [SET_TAC [], ALL_TAC] THEN
  REWRITE_TAC [IN_ELIM_THM, IN_DELETE, GSYM CONJ_ASSOC] THEN
  REWRITE_TAC [SET_RULE hol!`p /\ q /\ ~(p /\ ~r /\ q) <=> r /\ p /\ q`] THEN
  REWRITE_TAC [UNWIND_THM2] THEN
  FIRST_X_ASSUM (MP_TAC ∘ REWRITE_RULE [GSYM MEMBER_NOT_EMPTY] ∘ CONJUNCT2) THEN
  REWRITE_TAC [IN_ELIM_THM, IN_DELETE] THEN ASM_SMT_TAC [])

hol_thm ITERATO_SUPPORT := prove
 (hol!`!dom neut op (<<=) k (f:K->A).
        iterato dom neut op (<<=) {i | i IN k /\ f i IN dom DIFF {neut}} f =
        iterato dom neut op (<<=) k f`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC [iterato] THEN
  REWRITE_TAC [CONJ_ASSOC, SET_RULE hol!`y IN {x | x IN s /\ P x} /\ P y <=>
                        y IN {x | x IN s /\ P x}`] THEN
  REWRITE_TAC [IN_ELIM_THM, GSYM CONJ_ASSOC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC [] THEN LET_TAC THEN
  CONV_TAC (ONCE_DEPTH_CONV let_CONV) THEN AP_TERM_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC [])

hol_thm ITERATO_EXPAND_CASES := prove
 (hol!`!dom neut op (<<=) k (f:K->A).
        iterato dom neut op (<<=) k f =
        if FINITE {i | i IN k /\ f i IN dom DIFF {neut}}
        then iterato dom neut op (<<=) {i | i IN k /\ f i IN dom DIFF {neut}} f
        else neut`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THENL
   [REWRITE_TAC [ITERATO_SUPPORT],
    GEN_REWRITE_TAC LAND_CONV [iterato] THEN ASM_REWRITE_TAC []])

hol_thm ITERATO_CLAUSES_GEN := prove
 (hol!`!dom neut op (<<=) (f:K->A).
        (iterato dom neut op (<<=) {} f = neut) /\
        (!i k. FINITE {j | j IN k /\ f j IN dom DIFF {neut}} /\
               (!j. j IN k ==> i = j \/ i <<= j \/ j <<= i) /\
               (!j. j <<= i /\ j IN k /\ f j IN dom DIFF {neut} ==> j = i)
               ==> iterato dom neut op (<<=) (i INSERT k) f =
                   if f i IN dom ==> f i = neut \/ i IN k
                   then iterato dom neut op (<<=) k f
                   else op (f i) (iterato dom neut op (<<=) k f))`,
  REPEAT GEN_TAC THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [iterato] THEN
    ASM_REWRITE_TAC [NOT_IN_EMPTY, EMPTY_GSPEC],
    REPEAT GEN_TAC THEN STRIP_TAC] THEN
  ASM_CASES_TAC hol!`(i:K) IN k` THEN
  ASM_SIMP_TAC [COND_SWAP, SET_RULE hol!`i IN k ==> i INSERT k = k`] THEN
  REWRITE_TAC [SET_RULE hol!`x IN dom ==> x = a <=> ~(x IN dom DIFF {a})`] THEN
  REWRITE_TAC [COND_SWAP] THEN COND_CASES_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [iterato] THEN
    FIRST_X_ASSUM (MP_TAC ∘ GEN_REWRITE_RULE I [IN_DIFF]) THEN
    REWRITE_TAC [IN_SING] THEN STRIP_TAC,
    ONCE_REWRITE_TAC [GSYM ITERATO_SUPPORT] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC []] THEN
  MATCH_MP_TAC (MESON []
   hol!`q /\ p /\ x = z ==> (if p /\ q then x else y) = z`) THEN
  REPEAT CONJ_TAC THENL
   [ASM SET_TAC [],
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC hol!`i INSERT {j | j IN k /\ (f:K->A) j IN dom DIFF {neut}}` THEN
    ASM_REWRITE_TAC [FINITE_INSERT] THEN ASM_SMT_TAC [],
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM (fun th => do let _ ← check (is_exists ∘ concl) (← th); ALL_TAC),
    FIRST_X_ASSUM (MP_TAC ∘ SPEC hol!`i:K` ∘ REWRITE_RULE [NOT_EXISTS_THM]) THEN
    ASM_SMT_TAC []] THEN
  SUBGOAL_THEN
   hol!`(@i'. i' IN i INSERT k /\
          (f:K->A) i' IN dom DIFF {neut} /\
          (!j. j <<= i' /\ j IN i INSERT k /\ f j IN dom DIFF {neut}
               ==> j = i')) = i`
  SUBST1_TAC THENL
   [ALL_TAC,
    CONV_TAC (ONCE_DEPTH_CONV let_CONV) THEN
    ASM_SIMP_TAC [SET_RULE hol!`~(i IN k) ==> (i INSERT k) DELETE i = k`] THEN
    REWRITE_TAC [ITERATO_SUPPORT]] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC hol!`j:K` THEN
  REWRITE_TAC [] THEN EQ_TAC THEN SIMP_TAC [] THENL [ALL_TAC, ASM_SMT_TAC []] THEN
  ASM_CASES_TAC hol!`j:K = i` THEN ASM_REWRITE_TAC [IN_INSERT] THEN ASM_SMT_TAC [])

hol_thm ITERATO_CLAUSES := prove
 (hol!`!dom neut op (<<=) (f:K->A).
        (iterato dom neut op (<<=) {} f = neut) /\
        (!i k. FINITE {i | i IN k /\ f i IN dom DIFF {neut}} /\
               (!j. j IN k ==> i <<= j /\ ~(j <<= i))
               ==> iterato dom neut op (<<=) (i INSERT k) f =
                   if f i IN dom ==> f i = neut \/ i IN k
                   then iterato dom neut op (<<=) k f
                   else op (f i) (iterato dom neut op (<<=) k f))`,
  SMT_TAC [ITERATO_CLAUSES_GEN])

hol_thm ITERATO_CLAUSES_EXISTS := prove
 (hol!`!dom neut op (<<=) (f:K->A).
        (iterato dom neut op (<<=) {} f = neut) /\
        (!k. FINITE {i | i IN k /\ f i IN dom DIFF {neut}} /\
             ~({i | i IN k /\ f i IN dom DIFF {neut}} = {})
             ==> ?i. i IN k /\ f i IN dom DIFF {neut} /\
                     iterato dom neut op (<<=) k f =
                     op (f i) (iterato dom neut op (<<=) (k DELETE i) f))`,
  REPEAT GEN_TAC THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [iterato] THEN
    ASM_REWRITE_TAC [NOT_IN_EMPTY, EMPTY_GSPEC],
    REPEAT GEN_TAC THEN STRIP_TAC] THEN
  GEN_REWRITE_TAC (BINDER_CONV ∘ RAND_CONV ∘ RAND_CONV ∘ LAND_CONV)
   [iterato] THEN
  ASM_REWRITE_TAC [] THEN LET_TAC THEN
  GEN_REWRITE_TAC (BINDER_CONV ∘ funpow 4 RAND_CONV)
   [GSYM ITERATO_SUPPORT] THEN
  FIRST_X_ASSUM (MATCH_MP_TAC ∘ MATCH_MP (MESON []
   hol!`t = i ==> (t = i ==> P i) ==> ?j. P j`)) THEN
  REWRITE_TAC [] THEN COND_CASES_TAC THENL [DISCH_TAC, ASM_SMT_TAC []] THEN
  FIRST_X_ASSUM (MP_TAC ∘ SELECT_RULE) THEN ASM_REWRITE_TAC [] THEN SIMP_TAC [])

hol_thm ITERATO_EQ := prove
 (hol!`!dom neut op (<<=) k f (g:K->A).
        (!i. i IN k ==> f i = g i)
        ==> iterato dom neut op (<<=) k f = iterato dom neut op (<<=) k g`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC [ITERATO_EXPAND_CASES] THEN
  ASM_SIMP_TAC [TAUT hol!`p /\ q <=> ~(p ==> ~q)`] THEN
  REWRITE_TAC [NOT_IMP] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC [] THEN
  SUBGOAL_THEN
   hol!`!i. i IN {i | i IN k /\ (g:K->A) i IN dom DIFF {neut}} ==> f i = g i`
  MP_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN
  UNDISCH_TAC hol!`FINITE {i | i IN k /\ (g:K->A) i IN dom DIFF {neut}}` THEN
  SPEC_TAC (hol!`{i | i IN k /\ (g:K->A) i IN dom DIFF {neut}}`, hol!`k:K->bool`) THEN
  POP_ASSUM_LIST (K ALL_TAC) THEN MATCH_MP_TAC (MESON []
   hol!`(!n k. FINITE k /\ CARD k = n ==> P k) ==> (!k. FINITE k ==> P k)`) THEN
  REWRITE_TAC [IMP_IMP] THEN MATCH_MP_TAC num_WF THEN
  X_GEN_TAC hol!`n:num` THEN DISCH_TAC THEN X_GEN_TAC hol!`k:K->bool` THEN
  STRIP_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE
   [IMP_IMP, RIGHT_IMP_FORALL_THM, GSYM CONJ_ASSOC]) THEN
  ASM_CASES_TAC hol!`k:K->bool = {}` THEN
  ASM_REWRITE_TAC [ITERATO_CLAUSES_EXISTS] THEN ONCE_REWRITE_TAC [iterato] THEN
    SUBGOAL_THEN hol!`!s i. i IN k /\ (f:K->A) i IN s <=> i IN k /\ g i IN s`
  ASSUME_TAC THENL [ASM_MESON_TAC [], ASM_REWRITE_TAC [CONJ_ASSOC]] THEN
  ASM_REWRITE_TAC [GSYM CONJ_ASSOC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC [] THEN LET_TAC THEN
  CONV_TAC (TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN hol!`(i:K) IN k` ASSUME_TAC THENL
   [EXPAND_TAC "i" THEN
    RULE_ASSUM_TAC (REWRITE_RULE [GSYM MEMBER_NOT_EMPTY, IN_ELIM_THM]) THEN
    FIRST_X_ASSUM (MP_TAC ∘ CONJUNCT2) THEN SMT_TAC [],
    ALL_TAC] THEN
  BINOP_TAC THENL [ASM_SMT_TAC [], ALL_TAC] THEN
  ASM_REWRITE_TAC [SET_RULE
   hol!`{j | j IN s DELETE i /\ P j} = {j | j IN s /\ P j} DELETE i`] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC [FINITE_DELETE, FINITE_RESTRICT, IN_DELETE, IN_ELIM_THM] THEN
  REWRITE_TAC [ONCE_REWRITE_RULE [CONJ_SYM] UNWIND_THM1] THEN
  FIRST_X_ASSUM (fun th => GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  MATCH_MP_TAC CARD_PSUBSET THEN ASM SET_TAC [])

hol_thm ITERATO_INDUCT := prove
 (hol!`!dom neut op (<<=) k (f:K->A) P.
        P neut /\
        (!i x. i IN k /\ f i IN dom /\ ~(f i = neut) /\ P x ==> P (op (f i) x))
        ==> P(iterato dom neut op (<<=) k f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC [SET_RULE
   hol!`i IN k /\ f i IN s /\ ~(f i = z) /\ Q <=>
    i IN {j | j IN k /\ f j IN s DIFF {z}} /\ Q`] THEN
  ONCE_REWRITE_TAC [ITERATO_EXPAND_CASES] THEN
  ONCE_REWRITE_TAC [COND_RAND] THEN SIMP_TAC [] THEN
  REWRITE_TAC [TAUT
   hol!`(a /\ p ==> if q then r else T) <=> a ==> q ==> p ==> r`] THEN
  STRIP_TAC THEN
  SPEC_TAC (hol!`{i | i IN k /\ (f:K->A) i IN dom DIFF {neut}}`, hol!`k:K->bool`) THEN
  MATCH_MP_TAC (MESON []
   hol!`(!n k. FINITE k /\ CARD k = n ==> P k) ==> (!k. FINITE k ==> P k)`) THEN
  REWRITE_TAC [IMP_IMP] THEN MATCH_MP_TAC num_WF THEN
  X_GEN_TAC hol!`n:num` THEN DISCH_TAC THEN
  X_GEN_TAC hol!`k:K->bool` THEN STRIP_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE
   [IMP_IMP, RIGHT_IMP_FORALL_THM, GSYM CONJ_ASSOC]) THEN
  ASM_CASES_TAC hol!`k:K->bool = {}` THEN
  ASM_REWRITE_TAC [ITERATO_CLAUSES_EXISTS] THEN
  MP_TAC (ISPECL
   [hol!`dom:A->bool`, hol!`neut:A`, hol!`op:A->A->A`, hol!`(<<=):K->K->bool`, hol!`f:K->A`]
   ITERATO_CLAUSES_EXISTS) THEN
  DISCH_THEN (MP_TAC ∘ SPEC hol!`k:K->bool` ∘ CONJUNCT2) THEN
  ASM_SIMP_TAC [FINITE_RESTRICT] THEN MATCH_MP_TAC (TAUT
   hol!`(p ==> r) /\ (q ==> r) ==> (~p ==> q) ==> r`) THEN
  CONJ_TAC THENL
   [ONCE_REWRITE_TAC [GSYM ITERATO_SUPPORT] THEN SIMP_TAC [] THEN
    ASM_REWRITE_TAC [ITERATO_CLAUSES_EXISTS],
    DISCH_THEN (X_CHOOSE_THEN hol!`i:K` MP_TAC)] THEN
  REWRITE_TAC [IN_DIFF, IN_SING] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST1_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC hol!`n - 1` THEN
  ASM_SIMP_TAC [CARD_DELETE, FINITE_DELETE, IN_DELETE] THEN
  REWRITE_TAC [ARITH_RULE hol!`n - 1 < n <=> ~(n = 0)`] THEN
  ASM_MESON_TAC [CARD_EQ_0])

hol_thm ITERATO_CLOSED := prove
 (hol!`!dom neut op (<<=) k (f:K->A) P.
        P neut /\
        (!x y. P x /\ P y ==> P(op x y)) /\
        (!i. i IN k /\ f i IN dom /\ ~(f i = neut) ==> P(f i))
        ==> P(iterato dom neut op (<<=) k f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ITERATO_INDUCT THEN ASM_SIMP_TAC [])

hol_thm ITERATO_ITERATE := prove
 (hol!`!(op:A->A->A) ((<<=):K->K->bool).
        monoidal op ==> iterato (:A) (neutral op) op (<<=) = iterate op`,
  REPEAT STRIP_TAC THEN REWRITE_TAC [FUN_EQ_THM] THEN
  MAP_EVERY X_GEN_TAC [hol!`k:K->bool`, hol!`f:K->A`] THEN
  ONCE_REWRITE_TAC [ITERATE_EXPAND_CASES, ITERATO_EXPAND_CASES] THEN
  REWRITE_TAC [support, IN_UNIV, IN_DIFF, IN_SING] THEN MATCH_MP_TAC (MESON []
   hol!`(p ==> x = y) ==> (if p then x else z) = (if p then y else z)`) THEN
  SPEC_TAC (hol!`{i | i IN k /\ ~((f:K->A) i = neutral op)}`, hol!`k:K->bool`) THEN
  MATCH_MP_TAC (MESON []
   hol!`(!n k. FINITE k /\ CARD k = n ==> P k) ==> (!k. FINITE k ==> P k)`) THEN
  REWRITE_TAC [IMP_IMP] THEN MATCH_MP_TAC num_WF THEN
  X_GEN_TAC hol!`n:num` THEN DISCH_TAC THEN
  X_GEN_TAC hol!`k:K->bool` THEN STRIP_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE
   [IMP_IMP, RIGHT_IMP_FORALL_THM, GSYM CONJ_ASSOC]) THEN
  ASM_CASES_TAC hol!`k:K->bool = {}` THEN
  ASM_SIMP_TAC [ITERATE_CLAUSES, ITERATO_CLAUSES_EXISTS] THEN
  MP_TAC (ISPECL
   [hol!`(:A)`, hol!`neutral op:A`, hol!`op:A->A->A`, hol!`(<<=):K->K->bool`, hol!`f:K->A`]
   ITERATO_CLAUSES_EXISTS) THEN
  DISCH_THEN (MP_TAC ∘ SPEC hol!`k:K->bool` ∘ CONJUNCT2) THEN
  ASM_SIMP_TAC [FINITE_RESTRICT] THEN MATCH_MP_TAC (TAUT
   hol!`(p ==> r) /\ (q ==> r) ==> (~p ==> q) ==> r`) THEN
  CONJ_TAC THENL
   [ONCE_REWRITE_TAC [GSYM ITERATO_SUPPORT, GSYM ITERATE_SUPPORT] THEN
    REWRITE_TAC [support, IN_UNIV, IN_DIFF, IN_SING] THEN
    ASM_SIMP_TAC [ITERATE_CLAUSES, ITERATO_CLAUSES_EXISTS],
    DISCH_THEN (X_CHOOSE_THEN hol!`i:K` MP_TAC)] THEN
  REWRITE_TAC [IN_DIFF, IN_SING] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  FIRST_X_ASSUM (MP_TAC ∘ SPECL [hol!`n - 1`, hol!`k DELETE (i:K)`]) THEN
  REWRITE_TAC [ARITH_RULE hol!`n - 1 < n <=> ~(n = 0)`] THEN
  ASM_SIMP_TAC [FINITE_DELETE, CARD_DELETE] THEN
  ANTS_TAC THENL [ASM_MESON_TAC [CARD_EQ_0], DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM (MP_TAC ∘ ISPECL [hol!`f:K->A`, hol!`i:K`, hol!`k DELETE (i:K)`] ∘
    CONJUNCT2 ∘ MATCH_MP ITERATE_CLAUSES) THEN
  ASM_REWRITE_TAC [FINITE_DELETE, IN_DELETE] THEN
  ASM_SIMP_TAC [SET_RULE hol!`i IN k ==> i INSERT (k DELETE i) = k`])

hol_thm ITERATO_CLAUSES_NUMSEG_LEFT := prove
 (hol!`!dom neut op (f:num->A) m n.
       iterato dom neut op (<=) (m..n) f =
         if m <= n then
           if f m IN dom ==> f m = neut
           then iterato dom neut op (<=) (m+1..n) f
           else op (f m) (iterato dom neut op (<=) (m+1..n) f)
         else neut`,
  REPEAT GEN_TAC THEN MP_TAC (ISPECL
     [hol!`dom:A->bool`, hol!`neut:A`, hol!`op:A->A->A`,
      hol!`(<=):num->num->bool`, hol!`f:num->A`] ITERATO_CLAUSES_GEN) THEN
  COND_CASES_TAC THENL
   [DISCH_THEN (fun th => ASM_SIMP_TAC [GSYM NUMSEG_LREC] THEN MP_TAC th),
    DISCH_THEN (MP_TAC ∘ CONJUNCT1) THEN
    ASM_MESON_TAC [NUMSEG_EMPTY, NOT_LE]] THEN
  DISCH_THEN (MP_TAC ∘ SPECL [hol!`m:num`, hol!`m+1..n`] ∘ CONJUNCT2) THEN
  ANTS_TAC THENL
   [SIMP_TAC [FINITE_RESTRICT, FINITE_NUMSEG, IN_NUMSEG] THEN ARITH_TAC,
    REWRITE_TAC [IN_NUMSEG, ARITH_RULE hol!`~(m + 1 <= m)`]])

hol_load loadIterateMl

/-- Load everything up to the first part of `iterate.ml`. -/
def loadIterateBasic : HolM Unit := do
  loadSets
  loadIterateMl

end HOL
