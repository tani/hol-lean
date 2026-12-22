import HOL.Proof.Sets_prod
/-
The last part of `sets.ml` of HOL Light (John Harrison, University of Cambridge
Computer Laboratory; copyright University of Cambridge 1998, John Harrison 1998-2016, Marco Maggesi
2012-2017, Andrea Gabrielli 2012-2017; see its LICENSE):
arbitrary and finite unions and intersections, bijections between finite sets, comparison of
cardinalities, supremum and infimum of sets of real numbers, and inductive definitions of sets.
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq

/-! ### Useful idioms for being a suitable union/intersection of somethings. -/

hol_step parse_as_infix ("UNION_OF", (20, "right"))
hol_step parse_as_infix ("INTERSECTION_OF", (20, "right"))

hol_thm UNION_OF := new_definition
 hol!`P UNION_OF Q =
   \s:A->bool. ?u. P u /\ (!c. c IN u ==> Q c) /\ UNIONS u = s`

hol_thm INTERSECTION_OF := new_definition
 hol!`P INTERSECTION_OF Q =
   \s:A->bool. ?u. P u /\ (!c. c IN u ==> Q c) /\ INTERS u = s`

hol_thm UNION_OF_INC := prove
 (hol!`!P Q s:A->bool. P {s} /\ Q s ==> (P UNION_OF Q) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC [UNION_OF] THEN
  EXISTS_TAC hol!`{s:A->bool}` THEN ASM_SIMP_TAC [UNIONS_1, IN_SING])

hol_thm INTERSECTION_OF_INC := prove
 (hol!`!P Q s:A->bool. P {s} /\ Q s ==> (P INTERSECTION_OF Q) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC [INTERSECTION_OF] THEN
  EXISTS_TAC hol!`{s:A->bool}` THEN ASM_SIMP_TAC [INTERS_1, IN_SING])

hol_thm UNION_OF_MONO := prove
 (hol!`!P Q Q' s:A->bool.
        (P UNION_OF Q) s /\ (!x. Q x ==> Q' x) ==> (P UNION_OF Q') s`,
  REWRITE_TAC [UNION_OF] THEN MESON_TAC [])

hol_thm INTERSECTION_OF_MONO := prove
 (hol!`!P Q Q' s:A->bool.
        (P INTERSECTION_OF Q) s /\ (!x. Q x ==> Q' x)
        ==> (P INTERSECTION_OF Q') s`,
  REWRITE_TAC [INTERSECTION_OF] THEN MESON_TAC [])

hol_thm FORALL_UNION_OF := prove
 (hol!`(!s:A->bool. (P UNION_OF Q) s ==> R s) <=>
   (!t. P t /\ (!c. c IN t ==> Q c) ==> R(UNIONS t))`,
  REWRITE_TAC [UNION_OF] THEN MESON_TAC [])

hol_thm FORALL_INTERSECTION_OF := prove
 (hol!`(!s:A->bool. (P INTERSECTION_OF Q) s ==> R s) <=>
   (!t. P t /\ (!c. c IN t ==> Q c) ==> R(INTERS t))`,
  REWRITE_TAC [INTERSECTION_OF] THEN MESON_TAC [])

hol_thm UNION_OF_EMPTY := prove
 (hol!`!P Q:(A->bool)->bool. P {} ==> (P UNION_OF Q) {}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC [UNION_OF] THEN
  EXISTS_TAC hol!`{}:(A->bool)->bool` THEN
  ASM_REWRITE_TAC [UNIONS_0, NOT_IN_EMPTY])

hol_thm INTERSECTION_OF_EMPTY := prove
 (hol!`!P Q:(A->bool)->bool. P {} ==> (P INTERSECTION_OF Q) UNIV`,
  REPEAT STRIP_TAC THEN REWRITE_TAC [INTERSECTION_OF] THEN
  EXISTS_TAC hol!`{}:(A->bool)->bool` THEN
  ASM_REWRITE_TAC [INTERS_0, NOT_IN_EMPTY])

/-! ### The ARBITRARY and FINITE cases of UNION_OF / INTERSECTION_OF -/

hol_thm ARBITRARY := new_definition
 hol!`ARBITRARY (s:(A->bool)->bool) <=> T`

hol_thm ARBITRARY_UNION_OF_ALT := prove
 (hol!`!B s:A->bool.
        (ARBITRARY UNION_OF B) s <=>
        !x. x IN s ==>  ?u. u IN B /\ x IN u /\ u SUBSET s`,
  GEN_TAC THEN REWRITE_TAC [FORALL_AND_THM, TAUT
   hol!`(p <=> q) <=> (p ==> q) /\ (q ==> p)`] THEN
  REWRITE_TAC [FORALL_UNION_OF, ARBITRARY] THEN
  CONJ_TAC THENL [SET_TAC [], ALL_TAC] THEN
  X_GEN_TAC hol!`s:A->bool` THEN DISCH_TAC THEN
  REWRITE_TAC [ARBITRARY, UNION_OF] THEN
  EXISTS_TAC hol!`{u:A->bool | u IN B /\ u SUBSET s}` THEN ASM SET_TAC [])

hol_thm ARBITRARY_UNION_OF_EMPTY := prove
 (hol!`!P:(A->bool)->bool. (ARBITRARY UNION_OF P) {}`,
  SIMP_TAC [UNION_OF_EMPTY, ARBITRARY])

hol_thm ARBITRARY_INTERSECTION_OF_EMPTY := prove
 (hol!`!P:(A->bool)->bool. (ARBITRARY INTERSECTION_OF P) UNIV`,
  SIMP_TAC [INTERSECTION_OF_EMPTY, ARBITRARY])

hol_thm ARBITRARY_UNION_OF_INC := prove
 (hol!`!P s:A->bool. P s ==> (ARBITRARY UNION_OF P) s`,
  SIMP_TAC [UNION_OF_INC, ARBITRARY])

hol_thm ARBITRARY_INTERSECTION_OF_INC := prove
 (hol!`!P s:A->bool. P s ==> (ARBITRARY INTERSECTION_OF P) s`,
  SIMP_TAC [INTERSECTION_OF_INC, ARBITRARY])

hol_thm ARBITRARY_UNION_OF_COMPLEMENT := prove
 (hol!`!P s. (ARBITRARY UNION_OF P) s <=>
         (ARBITRARY INTERSECTION_OF (\s. P((:A) DIFF s))) ((:A) DIFF s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC [UNION_OF, INTERSECTION_OF] THEN
  EQ_TAC THEN
  DISCH_THEN (X_CHOOSE_THEN hol!`u:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC hol!`IMAGE (\c. (:A) DIFF c) u` THEN
  ASM_SIMP_TAC [ARBITRARY, FORALL_IN_IMAGE, COMPL_COMPL] THEN
  ONCE_REWRITE_TAC [UNIONS_INTERS, INTERS_UNIONS] THEN
  REWRITE_TAC [SET_RULE hol!`{f y | y IN IMAGE g s} = IMAGE (\x. f(g x)) s`] THEN
  ASM_REWRITE_TAC [IMAGE_ID, COMPL_COMPL])

hol_thm ARBITRARY_INTERSECTION_OF_COMPLEMENT := prove
 (hol!`!P s. (ARBITRARY INTERSECTION_OF P) s <=>
         (ARBITRARY UNION_OF (\s. P((:A) DIFF s))) ((:A) DIFF s)`,
  REWRITE_TAC [ARBITRARY_UNION_OF_COMPLEMENT] THEN
  REWRITE_TAC [ETA_AX, COMPL_COMPL])

hol_thm ARBITRARY_UNION_OF_IDEMPOT := prove
 (hol!`!P:(A->bool)->bool.
        ARBITRARY UNION_OF ARBITRARY UNION_OF P = ARBITRARY UNION_OF P`,
  GEN_TAC THEN REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC hol!`s:A->bool` THEN
  EQ_TAC THEN REWRITE_TAC [ARBITRARY_UNION_OF_INC] THEN
  REWRITE_TAC [UNION_OF, LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC hol!`u:(A->bool)->bool` THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN (CONJUNCTS_THEN2 MP_TAC (SUBST1_TAC ∘ SYM)) THEN
  GEN_REWRITE_TAC (LAND_CONV ∘ ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC [SKOLEM_THM, LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC hol!`f:(A->bool)->(A->bool)->bool` THEN DISCH_TAC THEN
  EXISTS_TAC
    hol!`IMAGE SND {s,t | s IN u /\ t IN (f:(A->bool)->(A->bool)->bool) s}` THEN
  ASM_SIMP_TAC [ARBITRARY] THEN
  REWRITE_TAC [FORALL_IN_IMAGE, FORALL_IN_GSPEC] THEN
  CONJ_TAC THENL [ASM SET_TAC [], REWRITE_TAC [UNIONS_IMAGE]] THEN
  REWRITE_TAC [EXISTS_IN_GSPEC] THEN ASM SET_TAC [])

hol_thm ARBITRARY_INTERSECTION_OF_IDEMPOT := prove
 (hol!`!P:(A->bool)->bool.
        ARBITRARY INTERSECTION_OF ARBITRARY INTERSECTION_OF P =
        ARBITRARY INTERSECTION_OF P`,
  REWRITE_TAC [COMPL_COMPL, ETA_AX, REWRITE_RULE [GSYM FUN_EQ_THM, ETA_AX]
              ARBITRARY_INTERSECTION_OF_COMPLEMENT] THEN
  REWRITE_TAC [ARBITRARY_UNION_OF_IDEMPOT])

hol_thm ARBITRARY_UNION_OF_UNIONS := prove
 (hol!`!P u:(A->bool)->bool.
        (!s. s IN u ==> (ARBITRARY UNION_OF P) s)
        ==> (ARBITRARY UNION_OF P) (UNIONS u)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC [GSYM ARBITRARY_UNION_OF_IDEMPOT] THEN
  ONCE_REWRITE_TAC [UNION_OF] THEN REWRITE_TAC [] THEN
  EXISTS_TAC hol!`u:(A->bool)->bool` THEN ASM_REWRITE_TAC [ARBITRARY])

hol_thm ARBITRARY_UNION_OF_UNION := prove
 (hol!`!P s t:A->bool.
        (ARBITRARY UNION_OF P) s /\ (ARBITRARY UNION_OF P) t
        ==> (ARBITRARY UNION_OF P) (s UNION t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC [GSYM UNIONS_2] THEN
  MATCH_MP_TAC ARBITRARY_UNION_OF_UNIONS THEN
  ASM_REWRITE_TAC [ARBITRARY, FORALL_IN_INSERT] THEN
  REWRITE_TAC [ARBITRARY, NOT_IN_EMPTY])

hol_thm ARBITRARY_INTERSECTION_OF_INTERS := prove
 (hol!`!P u:(A->bool)->bool.
        (!s. s IN u ==> (ARBITRARY INTERSECTION_OF P) s)
        ==> (ARBITRARY INTERSECTION_OF P) (INTERS u)`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC [GSYM ARBITRARY_INTERSECTION_OF_IDEMPOT] THEN
  ONCE_REWRITE_TAC [INTERSECTION_OF] THEN REWRITE_TAC [] THEN
  EXISTS_TAC hol!`u:(A->bool)->bool` THEN ASM_REWRITE_TAC [ARBITRARY])

hol_thm ARBITRARY_INTERSECTION_OF_INTER := prove
 (hol!`!P s t:A->bool.
        (ARBITRARY INTERSECTION_OF P) s /\ (ARBITRARY INTERSECTION_OF P) t
        ==> (ARBITRARY INTERSECTION_OF P) (s INTER t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC [GSYM INTERS_2] THEN
  MATCH_MP_TAC ARBITRARY_INTERSECTION_OF_INTERS THEN
  ASM_REWRITE_TAC [ARBITRARY, FORALL_IN_INSERT] THEN
  REWRITE_TAC [ARBITRARY, NOT_IN_EMPTY])

hol_thm ARBITRARY_UNION_OF_INTER_EQ := prove
 (hol!`!P:(A->bool)->bool.
        (!s t. (ARBITRARY UNION_OF P) s /\ (ARBITRARY UNION_OF P) t
               ==> (ARBITRARY UNION_OF P) (s INTER t)) <=>
        (!s t. P s /\ P t ==> (ARBITRARY UNION_OF P) (s INTER t))`,
  GEN_TAC THEN
  EQ_TAC THENL [MESON_TAC [ARBITRARY_UNION_OF_INC], DISCH_TAC] THEN
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV ∘ ONCE_DEPTH_CONV) [UNION_OF] THEN
  REWRITE_TAC [] THEN DISCH_THEN (STRIP_ASSUME_TAC ∘ GSYM) THEN
  ASM_REWRITE_TAC [INTER_UNIONS] THEN
  REPLICATE_TAC 2
   (MATCH_MP_TAC ARBITRARY_UNION_OF_UNIONS THEN
    ASM_SIMP_TAC [SIMPLE_IMAGE, ARBITRARY, FORALL_IN_IMAGE] THEN
    REPEAT STRIP_TAC))

hol_thm ARBITRARY_UNION_OF_INTER := prove
 (hol!`!P:(A->bool)->bool.
        (!s t. P s /\ P t ==> P(s INTER t))
        ==> (!s t. (ARBITRARY UNION_OF P) s /\ (ARBITRARY UNION_OF P) t
                   ==> (ARBITRARY UNION_OF P) (s INTER t))`,
  REWRITE_TAC [ARBITRARY_UNION_OF_INTER_EQ] THEN
  MESON_TAC [ARBITRARY_UNION_OF_INC])

hol_thm ARBITRARY_INTERSECTION_OF_UNION_EQ := prove
 (hol!`!P:(A->bool)->bool.
        (!s t. (ARBITRARY INTERSECTION_OF P) s /\
               (ARBITRARY INTERSECTION_OF P) t
               ==> (ARBITRARY INTERSECTION_OF P) (s UNION t)) <=>
        (!s t. P s /\ P t ==> (ARBITRARY INTERSECTION_OF P) (s UNION t))`,
  ONCE_REWRITE_TAC [ARBITRARY_INTERSECTION_OF_COMPLEMENT] THEN
  REWRITE_TAC [SET_RULE
    hol!`UNIV DIFF (s UNION t) = (UNIV DIFF s) INTER (UNIV DIFF t)`] THEN
  REWRITE_TAC [MESON [COMPL_COMPL] hol!`(!s. P(UNIV DIFF s)) <=> (!s. P s)`] THEN
  REWRITE_TAC [ARBITRARY_UNION_OF_INTER_EQ] THEN
  REWRITE_TAC [SET_RULE
   hol!`s INTER t = UNIV DIFF ((UNIV DIFF s) UNION (UNIV DIFF t))`] THEN
  REWRITE_TAC [MESON [COMPL_COMPL] hol!`(!s. P(UNIV DIFF s)) <=> (!s. P s)`] THEN
  REWRITE_TAC [COMPL_COMPL])

hol_thm ARBITRARY_INTERSECTION_OF_UNION := prove
 (hol!`!P:(A->bool)->bool.
        (!s t. P s /\ P t ==> P(s UNION t))
        ==> (!s t. (ARBITRARY INTERSECTION_OF P) s /\
                   (ARBITRARY INTERSECTION_OF P) t
                   ==> (ARBITRARY INTERSECTION_OF P) (s UNION t))`,
  REWRITE_TAC [ARBITRARY_INTERSECTION_OF_UNION_EQ] THEN
  MESON_TAC [ARBITRARY_INTERSECTION_OF_INC])

hol_thm FINITE_UNION_OF_EMPTY := prove
 (hol!`!P:(A->bool)->bool. (FINITE UNION_OF P) {}`,
  SIMP_TAC [UNION_OF_EMPTY, FINITE_EMPTY])

hol_thm FINITE_INTERSECTION_OF_EMPTY := prove
 (hol!`!P:(A->bool)->bool. (FINITE INTERSECTION_OF P) UNIV`,
  SIMP_TAC [INTERSECTION_OF_EMPTY, FINITE_EMPTY])

hol_thm FINITE_UNION_OF_INC := prove
 (hol!`!P s:A->bool. P s ==> (FINITE UNION_OF P) s`,
  SIMP_TAC [UNION_OF_INC, FINITE_SING])

hol_thm FINITE_INTERSECTION_OF_INC := prove
 (hol!`!P s:A->bool. P s ==> (FINITE INTERSECTION_OF P) s`,
  SIMP_TAC [INTERSECTION_OF_INC, FINITE_SING])

hol_thm FINITE_UNION_OF_COMPLEMENT := prove
 (hol!`!P s. (FINITE UNION_OF P) s <=>
         (FINITE INTERSECTION_OF (\s. P((:A) DIFF s))) ((:A) DIFF s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC [UNION_OF, INTERSECTION_OF] THEN
  EQ_TAC THEN
  DISCH_THEN (X_CHOOSE_THEN hol!`u:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC hol!`IMAGE (\c. (:A) DIFF c) u` THEN
  ASM_SIMP_TAC [FINITE_IMAGE, FORALL_IN_IMAGE, COMPL_COMPL] THEN
  ONCE_REWRITE_TAC [UNIONS_INTERS, INTERS_UNIONS] THEN
  REWRITE_TAC [SET_RULE hol!`{f y | y IN IMAGE g s} = IMAGE (\x. f(g x)) s`] THEN
  ASM_REWRITE_TAC [IMAGE_ID, COMPL_COMPL])

hol_thm FINITE_INTERSECTION_OF_COMPLEMENT := prove
 (hol!`!P s. (FINITE INTERSECTION_OF P) s <=>
         (FINITE UNION_OF (\s. P((:A) DIFF s))) ((:A) DIFF s)`,
  REWRITE_TAC [FINITE_UNION_OF_COMPLEMENT] THEN
  REWRITE_TAC [ETA_AX, COMPL_COMPL])

hol_thm FINITE_UNION_OF_IDEMPOT := prove
 (hol!`!P:(A->bool)->bool.
        FINITE UNION_OF FINITE UNION_OF P = FINITE UNION_OF P`,
  GEN_TAC THEN REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC hol!`s:A->bool` THEN
  EQ_TAC THEN REWRITE_TAC [FINITE_UNION_OF_INC] THEN
  REWRITE_TAC [UNION_OF, LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC hol!`u:(A->bool)->bool` THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN (CONJUNCTS_THEN2 MP_TAC (SUBST1_TAC ∘ SYM)) THEN
  GEN_REWRITE_TAC (LAND_CONV ∘ ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC [SKOLEM_THM, LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC hol!`f:(A->bool)->(A->bool)->bool` THEN DISCH_TAC THEN
  EXISTS_TAC
    hol!`IMAGE SND {s,t | s IN u /\ t IN (f:(A->bool)->(A->bool)->bool) s}` THEN
  ASM_SIMP_TAC [FINITE_IMAGE, FINITE_PRODUCT_DEPENDENT] THEN
  REWRITE_TAC [FORALL_IN_IMAGE, FORALL_IN_GSPEC] THEN
  CONJ_TAC THENL [ASM SET_TAC [], REWRITE_TAC [UNIONS_IMAGE]] THEN
  REWRITE_TAC [EXISTS_IN_GSPEC] THEN ASM SET_TAC [])

hol_thm FINITE_INTERSECTION_OF_IDEMPOT := prove
 (hol!`!P:(A->bool)->bool.
        FINITE INTERSECTION_OF FINITE INTERSECTION_OF P =
        FINITE INTERSECTION_OF P`,
  REWRITE_TAC [COMPL_COMPL, ETA_AX, REWRITE_RULE [GSYM FUN_EQ_THM, ETA_AX]
              FINITE_INTERSECTION_OF_COMPLEMENT] THEN
  REWRITE_TAC [FINITE_UNION_OF_IDEMPOT])

hol_thm FINITE_UNION_OF_UNIONS := prove
 (hol!`!P u:(A->bool)->bool.
        FINITE u /\ (!s. s IN u ==> (FINITE UNION_OF P) s)
        ==> (FINITE UNION_OF P) (UNIONS u)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC [GSYM FINITE_UNION_OF_IDEMPOT] THEN
  ONCE_REWRITE_TAC [UNION_OF] THEN REWRITE_TAC [] THEN
  EXISTS_TAC hol!`u:(A->bool)->bool` THEN ASM_REWRITE_TAC [])

hol_thm FINITE_UNION_OF_UNION := prove
 (hol!`!P s t:A->bool.
        (FINITE UNION_OF P) s /\ (FINITE UNION_OF P) t
        ==> (FINITE UNION_OF P) (s UNION t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC [GSYM UNIONS_2] THEN
  MATCH_MP_TAC FINITE_UNION_OF_UNIONS THEN
  ASM_REWRITE_TAC [FINITE_INSERT, FORALL_IN_INSERT] THEN
  REWRITE_TAC [FINITE_EMPTY, NOT_IN_EMPTY])

hol_thm FINITE_INTERSECTION_OF_INTERS := prove
 (hol!`!P u:(A->bool)->bool.
        FINITE u /\ (!s. s IN u ==> (FINITE INTERSECTION_OF P) s)
        ==> (FINITE INTERSECTION_OF P) (INTERS u)`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC [GSYM FINITE_INTERSECTION_OF_IDEMPOT] THEN
  ONCE_REWRITE_TAC [INTERSECTION_OF] THEN REWRITE_TAC [] THEN
  EXISTS_TAC hol!`u:(A->bool)->bool` THEN ASM_REWRITE_TAC [])

hol_thm FINITE_INTERSECTION_OF_INTER := prove
 (hol!`!P s t:A->bool.
        (FINITE INTERSECTION_OF P) s /\ (FINITE INTERSECTION_OF P) t
        ==> (FINITE INTERSECTION_OF P) (s INTER t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC [GSYM INTERS_2] THEN
  MATCH_MP_TAC FINITE_INTERSECTION_OF_INTERS THEN
  ASM_REWRITE_TAC [FINITE_INSERT, FORALL_IN_INSERT] THEN
  REWRITE_TAC [FINITE_EMPTY, NOT_IN_EMPTY])

hol_thm FINITE_UNION_OF_INTER_EQ := prove
 (hol!`!P:(A->bool)->bool.
        (!s t. (FINITE UNION_OF P) s /\ (FINITE UNION_OF P) t
                   ==> (FINITE UNION_OF P) (s INTER t)) <=>
        (!s t. P s /\ P t ==> (FINITE UNION_OF P) (s INTER t))`,
  GEN_TAC THEN
  EQ_TAC THENL [MESON_TAC [FINITE_UNION_OF_INC], DISCH_TAC] THEN
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV ∘ ONCE_DEPTH_CONV) [UNION_OF] THEN
  REWRITE_TAC [] THEN DISCH_THEN (STRIP_ASSUME_TAC ∘ GSYM) THEN
  ASM_REWRITE_TAC [INTER_UNIONS] THEN
  REPLICATE_TAC 2
   (MATCH_MP_TAC FINITE_UNION_OF_UNIONS THEN
    ASM_SIMP_TAC [SIMPLE_IMAGE, FINITE_IMAGE, FORALL_IN_IMAGE] THEN
    REPEAT STRIP_TAC))

hol_thm FINITE_UNION_OF_INTER := prove
 (hol!`!P:(A->bool)->bool.
        (!s t. P s /\ P t ==> P(s INTER t))
        ==> (!s t. (FINITE UNION_OF P) s /\ (FINITE UNION_OF P) t
                   ==> (FINITE UNION_OF P) (s INTER t))`,
  REWRITE_TAC [FINITE_UNION_OF_INTER_EQ] THEN
  MESON_TAC [FINITE_UNION_OF_INC])

hol_thm FINITE_INTERSECTION_OF_UNION_EQ := prove
 (hol!`!P:(A->bool)->bool.
        (!s t. (FINITE INTERSECTION_OF P) s /\
               (FINITE INTERSECTION_OF P) t
               ==> (FINITE INTERSECTION_OF P) (s UNION t)) <=>
        (!s t. P s /\ P t ==> (FINITE INTERSECTION_OF P) (s UNION t))`,
  ONCE_REWRITE_TAC [FINITE_INTERSECTION_OF_COMPLEMENT] THEN
  REWRITE_TAC [SET_RULE
    hol!`UNIV DIFF (s UNION t) = (UNIV DIFF s) INTER (UNIV DIFF t)`] THEN
  REWRITE_TAC [MESON [COMPL_COMPL] hol!`(!s. P(UNIV DIFF s)) <=> (!s. P s)`] THEN
  REWRITE_TAC [FINITE_UNION_OF_INTER_EQ] THEN
  REWRITE_TAC [SET_RULE
   hol!`s INTER t = UNIV DIFF ((UNIV DIFF s) UNION (UNIV DIFF t))`] THEN
  REWRITE_TAC [MESON [COMPL_COMPL] hol!`(!s. P(UNIV DIFF s)) <=> (!s. P s)`] THEN
  REWRITE_TAC [COMPL_COMPL])

hol_thm FINITE_INTERSECTION_OF_UNION := prove
 (hol!`!P:(A->bool)->bool.
        (!s t. P s /\ P t ==> P(s UNION t))
        ==> (!s t. (FINITE INTERSECTION_OF P) s /\
                   (FINITE INTERSECTION_OF P) t
                   ==> (FINITE INTERSECTION_OF P) (s UNION t))`,
  REWRITE_TAC [FINITE_INTERSECTION_OF_UNION_EQ] THEN
  MESON_TAC [FINITE_INTERSECTION_OF_INC])

/-! ### Some additional properties of "set_of_list". -/

hol_thm CARD_SET_OF_LIST_LE := prove
 (hol!`!l:A list. CARD(set_of_list l) <= LENGTH l`,
  LIST_INDUCT_TAC THEN
  SIMP_TAC [LENGTH, set_of_list, CARD_CLAUSES, FINITE_SET_OF_LIST] THEN
  ASM_ARITH_TAC)

hol_thm HAS_SIZE_SET_OF_LIST := prove
 (hol!`!l. (set_of_list l) HAS_SIZE (LENGTH l) <=> PAIRWISE (\x y:A. ~(x = y)) l`,
  REWRITE_TAC [HAS_SIZE, FINITE_SET_OF_LIST] THEN LIST_INDUCT_TAC THEN
  ASM_SIMP_TAC [CARD_CLAUSES, LENGTH, set_of_list, PAIRWISE, ALL,
               FINITE_SET_OF_LIST, GSYM ALL_MEM, IN_SET_OF_LIST] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC [SUC_INJ] THEN
  ASM_SMT_TAC [CARD_SET_OF_LIST_LE, ARITH_RULE hol!`~(SUC n <= n)`])

/-! ### Classic result on function of finite set into itself. -/

hol_thm SURJECTIVE_IFF_INJECTIVE_GEN := prove
 (hol!`!s t f:A->B.
        FINITE s /\ FINITE t /\ (CARD s = CARD t) /\ (IMAGE f s) SUBSET t
        ==> ((!y. y IN t ==> ?x. x IN s /\ (f x = y)) <=>
             (!x y. x IN s /\ y IN s /\ (f x = f y) ==> (x = y)))`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN REPEAT STRIP_TAC THENL
   [ASM_CASES_TAC hol!`x:A = y` THEN ASM_REWRITE_TAC [] THEN
    SUBGOAL_THEN hol!`CARD s <= CARD (IMAGE (f:A->B) (s DELETE y))` MP_TAC THENL
     [ASM_REWRITE_TAC [] THEN MATCH_MP_TAC CARD_SUBSET THEN
      ASM_SIMP_TAC [FINITE_IMAGE, FINITE_DELETE] THEN
      REWRITE_TAC [SUBSET, IN_IMAGE, IN_DELETE] THEN ASM_MESON_TAC [],
      REWRITE_TAC [NOT_LE] THEN MATCH_MP_TAC LET_TRANS THEN
      EXISTS_TAC hol!`CARD(s DELETE (y:A))` THEN
      ASM_SIMP_TAC [CARD_IMAGE_LE, FINITE_DELETE] THEN
      ASM_SIMP_TAC [CARD_DELETE, ARITH_RULE hol!`x - 1 < x <=> ~(x = 0)`] THEN
      ASM_MESON_TAC [CARD_EQ_0, MEMBER_NOT_EMPTY]],
    SUBGOAL_THEN hol!`IMAGE (f:A->B) s = t` MP_TAC THENL
     [ALL_TAC, ASM_SMT_TAC [EXTENSION, IN_IMAGE]] THEN
    ASM_SMT_TAC [CARD_SUBSET_EQ, CARD_IMAGE_INJ]])

hol_thm SURJECTIVE_IFF_INJECTIVE := prove
 (hol!`!s f:A->A.
        FINITE s /\ (IMAGE f s) SUBSET s
        ==> ((!y. y IN s ==> ?x. x IN s /\ (f x = y)) <=>
             (!x y. x IN s /\ y IN s /\ (f x = f y) ==> (x = y)))`,
  SIMP_TAC [SURJECTIVE_IFF_INJECTIVE_GEN])

hol_thm IMAGE_IMP_INJECTIVE_GEN := prove
 (hol!`!s t f:A->B.
        FINITE s /\ (CARD s = CARD t) /\ (IMAGE f s = t)
        ==> !x y. x IN s /\ y IN s /\ (f x = f y) ==> (x = y)`,
  REPEAT GEN_TAC THEN DISCH_THEN (ASSUME_TAC ∘ GSYM) THEN
  MP_TAC (ISPECL [hol!`s:A->bool`, hol!`t:B->bool`, hol!`f:A->B`]
                SURJECTIVE_IFF_INJECTIVE_GEN) THEN
  ASM_SIMP_TAC [SUBSET_REFL, FINITE_IMAGE] THEN
  ASM_SMT_TAC [EXTENSION, IN_IMAGE])

hol_thm IMAGE_IMP_INJECTIVE := prove
 (hol!`!s f:A->A.
        FINITE s /\ IMAGE f s = s
        ==> !x y. x IN s /\ y IN s /\ f x = f y ==> x = y`,
  MESON_TAC [IMAGE_IMP_INJECTIVE_GEN])

hol_thm HAS_SIZE_IMAGE_INJ_RESTRICT := prove
 (hol!`!(f:A->B) s t P n.
      FINITE s /\ FINITE t /\ CARD s = CARD t /\
      IMAGE f s SUBSET t /\
      (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\
      {x | x IN s /\ P(f x)} HAS_SIZE n
      ==> {x | x IN t /\ P x} HAS_SIZE n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   hol!`{x | x IN t /\ P x} = IMAGE (f:A->B) {x | x IN s /\ P(f x)}`
  SUBST1_TAC THENL
   [MP_TAC (ISPECL [hol!`s:A->bool`, hol!`t:B->bool`, hol!`f:A->B`]
        SURJECTIVE_IFF_INJECTIVE_GEN) THEN
    ASM_REWRITE_TAC [] THEN ASM SET_TAC [],
    MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
    ASM_REWRITE_TAC [] THEN ASM SET_TAC []])

/-! ### Converse relation between cardinality and injection. -/

hol_thm CARD_LE_INJ := prove
 (hol!`!s t. FINITE s /\ FINITE t /\ CARD s <= CARD t
   ==> ?f:A->B. (IMAGE f s) SUBSET t /\
                !x y. x IN s /\ y IN s /\ (f x = f y) ==> (x = y)`,
  REWRITE_TAC [IMP_CONJ] THEN REWRITE_TAC [RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC [IMAGE_CLAUSES, EMPTY_SUBSET, NOT_IN_EMPTY] THEN
  SIMP_TAC [CARD_CLAUSES] THEN
  MAP_EVERY X_GEN_TAC [hol!`x:A`, hol!`s:A->bool`] THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC [CARD_CLAUSES, LE, NOT_SUC] THEN
  MAP_EVERY X_GEN_TAC [hol!`y:B`, hol!`t:B->bool`] THEN
  SIMP_TAC [CARD_CLAUSES] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC) THEN
  REWRITE_TAC [LE_SUC] THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC ∘ SPEC hol!`t:B->bool`) THEN ASM_REWRITE_TAC [] THEN
  DISCH_THEN (X_CHOOSE_THEN hol!`f:A->B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC hol!`\z:A. if z = x then (y:B) else f(z)` THEN
  REWRITE_TAC [IN_INSERT, SUBSET, IN_IMAGE] THEN
  ASM_SMT_TAC [SUBSET, IN_IMAGE])

/-! ### Occasionally handy rewrites. -/

hol_thm FORALL_IN_CLAUSES := prove
 (hol!`(!P. (!x:A. x IN {} ==> P x) <=> T) /\
   (!P a s. (!x:A. x IN (a INSERT s) ==> P x) <=> P a /\ (!x. x IN s ==> P x))`,
  REWRITE_TAC [IN_INSERT, NOT_IN_EMPTY] THEN MESON_TAC [])

hol_thm EXISTS_IN_CLAUSES := prove
 (hol!`(!P. (?x:A. x IN {} /\ P x) <=> F) /\
   (!P a s. (?x:A. x IN (a INSERT s) /\ P x) <=> P a \/ (?x. x IN s /\ P x))`,
  REWRITE_TAC [IN_INSERT, NOT_IN_EMPTY] THEN MESON_TAC [])

/-! ### Injectivity and surjectivity of image and preimage under a function. -/

hol_thm INJECTIVE_ON_IMAGE := prove
 (hol!`!f:A->B u.
    (!s t. s SUBSET u /\ t SUBSET u /\ IMAGE f s = IMAGE f t ==> s = t) <=>
    (!x y. x IN u /\ y IN u /\ f x = f y ==> x = y)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL [DISCH_TAC, SET_TAC []] THEN
  MAP_EVERY X_GEN_TAC [hol!`x:A`, hol!`y:A`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC ∘ SPECL [hol!`{x:A}`, hol!`{y:A}`]) THEN
  ASM_REWRITE_TAC [SING_SUBSET, IMAGE_CLAUSES] THEN SET_TAC [])

hol_thm INJECTIVE_IMAGE := prove
 (hol!`!f:A->B.
    (!s t. IMAGE f s = IMAGE f t ==> s = t) <=> (!x y. f x = f y ==> x = y)`,
  GEN_TAC THEN MP_TAC (ISPECL [hol!`f:A->B`, hol!`(:A)`] INJECTIVE_ON_IMAGE) THEN
  REWRITE_TAC [IN_UNIV, SUBSET_UNIV])

hol_thm SURJECTIVE_ON_IMAGE := prove
 (hol!`!f:A->B u v.
        (!t. t SUBSET v ==> ?s. s SUBSET u /\ IMAGE f s = t) <=>
        (!y. y IN v ==> ?x. x IN u /\ f x = y)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC hol!`y:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC ∘ SPEC hol!`{y:B}`) THEN ASM SET_TAC [],
    DISCH_TAC THEN X_GEN_TAC hol!`t:B->bool` THEN DISCH_TAC THEN
    EXISTS_TAC hol!`{x | x IN u /\ (f:A->B) x IN t}` THEN ASM SET_TAC []])

hol_thm SURJECTIVE_IMAGE := prove
 (hol!`!f:A->B. (!t. ?s. IMAGE f s = t) <=> (!y. ?x. f x = y)`,
  GEN_TAC THEN
  MP_TAC (ISPECL [hol!`f:A->B`, hol!`(:A)`, hol!`(:B)`] SURJECTIVE_ON_IMAGE) THEN
  REWRITE_TAC [IN_UNIV, SUBSET_UNIV])

hol_thm INJECTIVE_ON_PREIMAGE := prove
 (hol!`!f:A->B s u.
        (!t t'. t SUBSET u /\ t' SUBSET u /\
                {x | x IN s /\ f x IN t} = {x | x IN s /\ f x IN t'}
                ==> t = t') <=>
        u SUBSET IMAGE f s`,
  REPEAT GEN_TAC THEN EQ_TAC THEN DISCH_TAC THENL [ALL_TAC, ASM SET_TAC []] THEN
  REWRITE_TAC [SUBSET] THEN X_GEN_TAC hol!`y:B` THEN
  FIRST_X_ASSUM (MP_TAC ∘ SPECL [hol!`{y:B}`, hol!`{}:B->bool`]) THEN ASM SET_TAC [])

hol_thm SURJECTIVE_ON_PREIMAGE := prove
 (hol!`!f:A->B s u.
        (!k. k SUBSET s
             ==> ?t. t SUBSET u /\ {x | x IN s /\ f x IN t} = k) <=>
        IMAGE f s SUBSET u /\
        (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC [SUBSET, FORALL_IN_IMAGE] THEN X_GEN_TAC hol!`x:A` THEN
      DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC ∘ SPEC hol!`{x:A}`) THEN ASM SET_TAC [],
      MAP_EVERY X_GEN_TAC [hol!`x:A`, hol!`y:A`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM (MP_TAC ∘ SPEC hol!`{x:A}`) THEN ASM SET_TAC []],
    X_GEN_TAC hol!`k:A->bool` THEN STRIP_TAC THEN
    EXISTS_TAC hol!`IMAGE (f:A->B) k` THEN ASM SET_TAC []])

hol_thm INJECTIVE_PREIMAGE := prove
 (hol!`!f:A->B.
        (!t t'. {x | f x IN t} = {x | f x IN t'} ==> t = t') <=>
        IMAGE f UNIV = UNIV`,
  REPEAT GEN_TAC THEN
  MP_TAC (ISPECL [hol!`f:A->B`, hol!`(:A)`, hol!`(:B)`]
        INJECTIVE_ON_PREIMAGE) THEN
  REWRITE_TAC [IN_UNIV, SUBSET_UNIV] THEN SET_TAC [])

hol_thm SURJECTIVE_PREIMAGE := prove
 (hol!`!f:A->B. (!k. ?t. {x | f x IN t} = k) <=> (!x y. f x = f y ==> x = y)`,
  REPEAT GEN_TAC THEN
  MP_TAC (ISPECL [hol!`f:A->B`, hol!`(:A)`, hol!`(:B)`]
        SURJECTIVE_ON_PREIMAGE) THEN
  REWRITE_TAC [IN_UNIV, SUBSET_UNIV] THEN SET_TAC [])

/-! ### Existence of bijections between two finite sets of same size. -/

hol_thm CARD_EQ_BIJECTION := prove
 (hol!`!s t. FINITE s /\ FINITE t /\ CARD s = CARD t
   ==> ?f:A->B. (!x. x IN s ==> f(x) IN t) /\
                (!y. y IN t ==> ?x. x IN s /\ f x = y) /\
                !x y. x IN s /\ y IN s /\ (f x = f y) ==> (x = y)`,
  SMT_TAC [CARD_LE_INJ, IN_IMAGE, LE_REFL, SURJECTIVE_IFF_INJECTIVE_GEN])

hol_thm CARD_EQ_BIJECTIONS := prove
 (hol!`!s t. FINITE s /\ FINITE t /\ CARD s = CARD t
   ==> ?f:A->B g. (!x. x IN s ==> f(x) IN t /\ g(f x) = x) /\
                  (!y. y IN t ==> g(y) IN s /\ f(g y) = y)`,
  REPEAT GEN_TAC THEN DISCH_THEN (MP_TAC ∘ MATCH_MP CARD_EQ_BIJECTION) THEN
  MATCH_MP_TAC MONO_EXISTS THEN REWRITE_TAC [SURJECTIVE_ON_RIGHT_INVERSE] THEN
  GEN_TAC THEN REWRITE_TAC [LEFT_AND_EXISTS_THM, RIGHT_AND_EXISTS_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN MESON_TAC [])

hol_thm CARD_EQ_BIJECTIONS_SPECIAL := prove
 (hol!`!s t (a:A) (b:B).
         FINITE s /\ FINITE t /\ CARD s = CARD t /\ a IN s /\ b IN t
         ==> ?f g. f a = b /\ g b = a /\
                   (!x. x IN s ==> f x IN t /\ g (f x) = x) /\
                   (!y. y IN t ==> g y IN s /\ f (g y) = y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC (ISPECL [hol!`s DELETE (a:A)`, hol!`t DELETE (b:B)`]
        CARD_EQ_BIJECTIONS) THEN
  ASM_SIMP_TAC [FINITE_DELETE, CARD_DELETE, IN_DELETE, LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [hol!`f:A->B`, hol!`g:B->A`] THEN STRIP_TAC THEN
  EXISTS_TAC hol!`\x. if x = a then b else (f:A->B) x` THEN
  EXISTS_TAC hol!`\y. if y = b then a else (g:B->A) y` THEN
  ASM_SMT_TAC [])

hol_thm FINITE_FIBRES_BIJECTIONS := prove
 (hol!`!(s:K->bool) (t:L->bool) (p:K->C) (q:L->C).
        FINITE s /\ FINITE t /\
        (!z. CARD {x | x IN s /\ p x = z} = CARD {y | y IN t /\ q y = z})
        ==> ?f g. (!x. x IN s ==> f x IN t /\ g(f x) = x /\ q(f x) = p x) /\
                  (!y. y IN t ==> g y IN s /\ f(g y) = y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   hol!`!z. ?f g. (!x. x IN {x | x IN s /\ (p:K->C) x = z}
                   ==> (f:K->L) x IN {y | y IN t /\ (q:L->C) y = z} /\
                       (g:L->K)(f x) = x) /\
              (!y. y IN {y | y IN t /\ q y = z}
                   ==> g y IN {x | x IN s /\ p x = z} /\ f(g y) = y)`
  MP_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC CARD_EQ_BIJECTIONS THEN
    ASM_SIMP_TAC [FINITE_RESTRICT],
    REWRITE_TAC [SKOLEM_THM, IN_ELIM_THM] THEN
    DISCH_THEN (X_CHOOSE_THEN hol!`f:C->K->L` (X_CHOOSE_TAC hol!`g:C->L->K`)) THEN
    EXISTS_TAC hol!`\x. (f:C->K->L) ((p:K->C) x) x` THEN
    EXISTS_TAC hol!`\y. (g:C->L->K) ((q:L->C) y) y` THEN
    REWRITE_TAC [] THEN ASM_SMT_TAC []])

hol_thm BIJECTIONS_HAS_SIZE := prove
 (hol!`!s t f:A->B g.
        (!x. x IN s ==> f(x) IN t /\ g(f x) = x) /\
        (!y. y IN t ==> g(y) IN s /\ f(g y) = y) /\
        s HAS_SIZE n
        ==> t HAS_SIZE n`,
  REPEAT STRIP_TAC THEN SUBGOAL_THEN hol!`t = IMAGE (f:A->B) s` SUBST_ALL_TAC THENL
   [ASM SET_TAC [],
    MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN ASM_MESON_TAC []])

hol_thm BIJECTIONS_HAS_SIZE_EQ := prove
 (hol!`!s t f:A->B g.
        (!x. x IN s ==> f(x) IN t /\ g(f x) = x) /\
        (!y. y IN t ==> g(y) IN s /\ f(g y) = y)
        ==> !n. s HAS_SIZE n <=> t HAS_SIZE n`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN
  MATCH_MP_TAC (ONCE_REWRITE_RULE
  [TAUT hol!`a /\ b /\ c ==> d <=> a /\ b ==> c ==> d`] BIJECTIONS_HAS_SIZE) THENL
   [MAP_EVERY EXISTS_TAC [hol!`f:A->B`, hol!`g:B->A`],
    MAP_EVERY EXISTS_TAC [hol!`g:B->A`, hol!`f:A->B`]] THEN
  ASM_MESON_TAC [])

hol_thm BIJECTIONS_CARD_EQ := prove
 (hol!`!s t f:A->B g.
        (FINITE s \/ FINITE t) /\
        (!x. x IN s ==> f(x) IN t /\ g(f x) = x) /\
        (!y. y IN t ==> g(y) IN s /\ f(g y) = y)
        ==> CARD s = CARD t`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2
   MP_TAC (MP_TAC ∘ MATCH_MP BIJECTIONS_HAS_SIZE_EQ)) THEN
  MESON_TAC [HAS_SIZE])

/-! ### Transitive relation with finitely many predecessors is wellfounded. -/

hol_thm WF_FINITE := prove
 (hol!`!(<<). (!x. ~(x << x)) /\ (!x y z. x << y /\ y << z ==> x << z) /\
          (!x:A. FINITE {y | y << x})
          ==> WF(<<)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC [WF_DCHAIN] THEN
  DISCH_THEN (X_CHOOSE_THEN hol!`s:num->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN hol!`!m n. m < n ==> (s:num->A) n << s m` ASSUME_TAC THENL
   [MATCH_MP_TAC TRANSITIVE_STEPWISE_LT THEN ASM_MESON_TAC [], ALL_TAC] THEN
  MP_TAC (ISPEC hol!`s:num->A` INFINITE_IMAGE_INJ) THEN ANTS_TAC THENL
   [ASM_SMT_TAC [LT_CASES], ALL_TAC] THEN
  DISCH_THEN (MP_TAC ∘ SPEC hol!`(:num)`) THEN
  REWRITE_TAC [num_INFINITE] THEN REWRITE_TAC [INFINITE] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC hol!`s(0) INSERT {y:A | y << s(0)}` THEN
  ASM_REWRITE_TAC [FINITE_INSERT] THEN
  REWRITE_TAC [SUBSET, FORALL_IN_IMAGE, IN_UNIV, IN_INSERT] THEN
  INDUCT_TAC THEN REWRITE_TAC [IN_ELIM_THM] THEN ASM_MESON_TAC [LT_0])

hol_thm WF_PSUBSET := prove
 (hol!`!s:A->bool. FINITE s ==> WF (\t1 t2. t1 PSUBSET t2 /\ t2 SUBSET s)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC WF_FINITE THEN SIMP_TAC [CONJ_ASSOC] THEN
  CONJ_TAC THENL [SET_TAC [], X_GEN_TAC hol!`t:A->bool`] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC hol!`{t:A->bool | t SUBSET s}` THEN
  ASM_SIMP_TAC [FINITE_POWERSET] THEN SET_TAC [])

/-! ### Cardinal comparisons (more theory in Library/card.ml) -/

hol_thm le_c := new_definition
  hol!`s <=_c t <=>
   ?f:A->B. (!x. x IN s ==> f(x) IN t) /\
            (!x y. x IN s /\ y IN s /\ f(x) = f(y) ==> x = y)`

hol_thm lt_c := new_definition
  hol!`(s:A->bool) <_c (t:B->bool) <=> s <=_c t /\ ~(t <=_c s)`

hol_thm eq_c := new_definition
  hol!`(s:A->bool) =_c (t:B->bool) <=>
   ?f. (!x. x IN s ==> f(x) IN t) /\
       !y. y IN t ==> ?!x. x IN s /\ (f x = y)`

hol_thm ge_c := new_definition
 hol!`(s:A->bool) >=_c (t:B->bool) <=> t <=_c s`

hol_thm gt_c := new_definition
 hol!`(s:A->bool) >_c (t:B->bool) <=> t <_c s`

hol_thm LE_C := prove
 (hol!`!s t. s <=_c t <=> ?g:A->B. !x. x IN s ==> ?y. y IN t /\ g y = x`,
  REWRITE_TAC [le_c, INJECTIVE_ON_LEFT_INVERSE, SURJECTIVE_ON_RIGHT_INVERSE,
              RIGHT_IMP_EXISTS_THM, SKOLEM_THM, RIGHT_AND_EXISTS_THM] THEN
  MESON_TAC [])

hol_thm GE_C := prove
 (hol!`!s t. s >=_c t <=> ?f:A->B. !y. y IN t ==> ?x. x IN s /\ (y = f x)`,
  REWRITE_TAC [ge_c, LE_C] THEN MESON_TAC [])

hol_thm COUNTABLE := new_definition
  hol!`COUNTABLE (t:A->bool) <=> (:num) >=_c t`

/-! ### Supremum and infimum. -/

hol_thm sup := new_definition
  hol!`sup s = @a:real. (!x. x IN s ==> x <= a) /\
                    !b. (!x. x IN s ==> x <= b) ==> a <= b`

hol_thm SUP_EQ := prove
 (hol!`!s t. (!b. (!x. x IN s ==> x <= b) <=> (!x. x IN t ==> x <= b))
         ==> sup s = sup t`,
  SIMP_TAC [sup])

hol_thm SUP := prove
 (hol!`!s. ~(s = {}) /\ (?b. !x. x IN s ==> x <= b)
       ==> (!x. x IN s ==> x <= sup s) /\
           !b. (!x. x IN s ==> x <= b) ==> sup s <= b`,
  REWRITE_TAC [sup] THEN CONV_TAC (ONCE_DEPTH_CONV SELECT_CONV) THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_COMPLETE THEN
  ASM_MESON_TAC [MEMBER_NOT_EMPTY])

hol_thm SUP_FINITE_LEMMA := prove
 (hol!`!s. FINITE s /\ ~(s = {}) ==> ?b:real. b IN s /\ !x. x IN s ==> x <= b`,
  REWRITE_TAC [IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC [NOT_INSERT_EMPTY, IN_INSERT] THEN
  REWRITE_TAC [GSYM MEMBER_NOT_EMPTY] THEN
  SMT_TAC [REAL_LE_TOTAL, REAL_LE_TRANS])

hol_thm SUP_FINITE := prove
 (hol!`!s. FINITE s /\ ~(s = {}) ==> (sup s) IN s /\ !x. x IN s ==> x <= sup s`,
  SMT_TAC [REAL_LE_ANTISYM, SUP, SUP_FINITE_LEMMA])

hol_thm REAL_LE_SUP_FINITE := prove
 (hol!`!s a. FINITE s /\ ~(s = {}) ==> (a <= sup s <=> ?x. x IN s /\ a <= x)`,
  MESON_TAC [SUP_FINITE, REAL_LE_TRANS])

hol_thm REAL_SUP_LE_FINITE := prove
 (hol!`!s a. FINITE s /\ ~(s = {}) ==> (sup s <= a <=> !x. x IN s ==> x <= a)`,
  MESON_TAC [SUP_FINITE, REAL_LE_TRANS])

hol_thm REAL_LT_SUP_FINITE := prove
 (hol!`!s a. FINITE s /\ ~(s = {}) ==> (a < sup s <=> ?x. x IN s /\ a < x)`,
  MESON_TAC [SUP_FINITE, REAL_LTE_TRANS])

hol_thm REAL_SUP_LT_FINITE := prove
 (hol!`!s a. FINITE s /\ ~(s = {}) ==> (sup s < a <=> !x. x IN s ==> x < a)`,
  MESON_TAC [SUP_FINITE, REAL_LET_TRANS])

hol_thm REAL_SUP_UNIQUE := prove
 (hol!`!s b. (!x. x IN s ==> x <= b) /\
         (!b'. b' < b ==> ?x. x IN s /\ b' < x)
         ==> sup s = b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC [sup] THEN MATCH_MP_TAC SELECT_UNIQUE THEN
  ASM_MESON_TAC [REAL_NOT_LE, REAL_LE_ANTISYM])

hol_thm REAL_SUP_LE := prove
 (hol!`!b. ~(s = {}) /\ (!x. x IN s ==> x <= b) ==> sup s <= b`,
  MESON_TAC [SUP])

hol_thm REAL_SUP_LE_SUBSET := prove
 (hol!`!s t. ~(s = {}) /\ s SUBSET t /\ (?b. !x. x IN t ==> x <= b)
         ==> sup s <= sup t`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_SUP_LE THEN
  MP_TAC (SPEC hol!`t:real->bool` SUP) THEN ASM SET_TAC [])

hol_thm REAL_SUP_BOUNDS := prove
 (hol!`!s a b. ~(s = {}) /\ (!x. x IN s ==> a <= x /\ x <= b)
           ==> a <= sup s /\ sup s <= b`,
  SMT_TAC [SUP])

hol_thm REAL_ABS_SUP_LE := prove
 (hol!`!s a. ~(s = {}) /\ (!x. x IN s ==> abs(x) <= a) ==> abs(sup s) <= a`,
  REWRITE_TAC [GSYM REAL_BOUNDS_LE, REAL_SUP_BOUNDS])

hol_thm REAL_SUP_ASCLOSE := prove
 (hol!`!s l e. ~(s = {}) /\ (!x. x IN s ==> abs(x - l) <= e)
           ==> abs(sup s - l) <= e`,
  SIMP_TAC [REAL_ARITH hol!`abs(x - l):real <= e <=> l - e <= x /\ x <= l + e`] THEN
  REWRITE_TAC [REAL_SUP_BOUNDS])

hol_thm SUP_UNIQUE_FINITE := prove
 (hol!`!s. FINITE s /\ ~(s = {})
       ==> (sup s = a <=> a IN s /\ !y. y IN s ==> y <= a)`,
   ASM_SIMP_TAC [GSYM REAL_LE_ANTISYM, REAL_LE_SUP_FINITE, REAL_SUP_LE_FINITE,
               NOT_INSERT_EMPTY, FINITE_INSERT, FINITE_EMPTY] THEN
   MESON_TAC [REAL_LE_REFL, REAL_LE_TRANS, REAL_LE_ANTISYM])

hol_thm SUP_INSERT_FINITE := prove
 (hol!`!x s. FINITE s ==> sup(x INSERT s) = if s = {} then x else max x (sup s)`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC [SUP_UNIQUE_FINITE, FINITE_INSERT, FINITE_EMPTY,
               NOT_INSERT_EMPTY, FORALL_IN_INSERT, NOT_IN_EMPTY] THEN
  REWRITE_TAC [IN_SING, REAL_LE_REFL] THEN
  REWRITE_TAC [real_max] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC [SUP_FINITE, IN_INSERT, REAL_LE_REFL] THEN
  ASM_MESON_TAC [SUP_FINITE, REAL_LE_TOTAL, REAL_LE_TRANS])

hol_thm SUP_SING := prove
 (hol!`!a. sup {a} = a`,
  SIMP_TAC [SUP_INSERT_FINITE, FINITE_EMPTY])

hol_thm SUP_INSERT_INSERT := prove
 (hol!`!a b s. sup (b INSERT a INSERT s) = sup (max a b INSERT s)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SUP_EQ THEN
  X_GEN_TAC hol!`c:real` THEN REWRITE_TAC [FORALL_IN_INSERT] THEN
  ASM_CASES_TAC hol!`!x:real. x IN s ==> x <= c` THEN ASM_REWRITE_TAC [] THEN
  REAL_ARITH_TAC)

hol_thm REAL_LE_SUP := prove
 (hol!`!s a b y. y IN s /\ a <= y /\ (!x. x IN s ==> x <= b) ==> a <= sup s`,
  SMT_TAC [SUP])

hol_thm REAL_SUP_LE_EQ := prove
 (hol!`!s y. ~(s = {}) /\ (?b. !x. x IN s ==> x <= b)
         ==> (sup s <= y <=> !x. x IN s ==> x <= y)`,
  SMT_TAC [SUP])

hol_thm SUP_UNIQUE := prove
 (hol!`!s b. (!c. (!x. x IN s ==> x <= c) <=> b <= c) ==> sup s = b`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM SUP_SING] THEN
  MATCH_MP_TAC SUP_EQ THEN ASM SET_TAC [])

hol_thm SUP_UNION := prove
 (hol!`!s t. ~(s = {}) /\ ~(t = {}) /\
         (?b. !x. x IN s ==> x <= b) /\ (?c. !x. x IN t ==> x <= c)
         ==> sup(s UNION t) = max (sup s) (sup t)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUP_UNIQUE THEN
  REWRITE_TAC [FORALL_IN_UNION, REAL_MAX_LE] THEN
  ASM_SMT_TAC [SUP, REAL_LE_TRANS])

hol_thm ELEMENT_LE_SUP := prove
 (hol!`!s a. (?b. !x. x IN s ==> x <= b) /\ a IN s ==> a <= sup s`,
  MESON_TAC [REAL_LE_SUP, REAL_LE_REFL])

hol_thm SUP_APPROACH := prove
 (hol!`!s c. ~(s = {}) /\ (?b. !x. x IN s ==> x <= b) /\ c < sup s
         ==> ?x. x IN s /\ c < x`,
  INTRO_TAC "!s c; npty bound lt" THEN
  REFUTE_THEN (LABEL_TAC "hp" ∘
    REWRITE_RULE [NOT_EXISTS_THM, DE_MORGAN_THM, REAL_NOT_LT]) THEN
  REMOVE_THEN "lt" MP_TAC THEN REWRITE_TAC [REAL_NOT_LT] THEN
  HYP (MP_TAC ∘ MATCH_MP SUP ∘ (fun ths => do (← end_itlist CONJ ths))) "npty bound" [] THEN
  INTRO_TAC "_ sup" THEN REMOVE_THEN "sup" MATCH_MP_TAC THEN
  ASM_MESON_TAC [])

hol_thm REAL_MAX_SUP := prove
 (hol!`!x y. max x y = sup {x,y}`,
  SIMP_TAC [GSYM REAL_LE_ANTISYM, REAL_SUP_LE_FINITE, REAL_LE_SUP_FINITE,
           FINITE_RULES, NOT_INSERT_EMPTY, REAL_MAX_LE, REAL_LE_MAX] THEN
  REWRITE_TAC [IN_INSERT, NOT_IN_EMPTY] THEN MESON_TAC [REAL_LE_TOTAL])

hol_thm inf := new_definition
  hol!`inf s = @a:real. (!x. x IN s ==> a <= x) /\
                    !b. (!x. x IN s ==> b <= x) ==> b <= a`

hol_thm INF_EQ := prove
 (hol!`!s t. (!a. (!x. x IN s ==> a <= x) <=> (!x. x IN t ==> a <= x))
         ==> inf s = inf t`,
  SIMP_TAC [inf])

hol_thm INF := prove
 (hol!`!s. ~(s = {}) /\ (?b. !x. x IN s ==> b <= x)
       ==> (!x. x IN s ==> inf s <= x) /\
           !b. (!x. x IN s ==> b <= x) ==> b <= inf s`,
  GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC [inf] THEN
  CONV_TAC (ONCE_DEPTH_CONV SELECT_CONV) THEN
  ONCE_REWRITE_TAC [GSYM REAL_LE_NEG2] THEN
  EXISTS_TAC hol!`--(sup (IMAGE (--) s))` THEN
  MP_TAC (SPEC hol!`IMAGE (--) (s:real->bool)` SUP) THEN
  REWRITE_TAC [REAL_NEG_NEG] THEN
  ABBREV_TAC hol!`a = sup (IMAGE (--) s)` THEN
  REWRITE_TAC [GSYM MEMBER_NOT_EMPTY, IN_IMAGE] THEN
  ASM_MESON_TAC [REAL_NEG_NEG, MEMBER_NOT_EMPTY, REAL_LE_NEG2])

hol_thm INF_FINITE_LEMMA := prove
 (hol!`!s. FINITE s /\ ~(s = {}) ==> ?b:real. b IN s /\ !x. x IN s ==> b <= x`,
  REWRITE_TAC [IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC [NOT_INSERT_EMPTY, IN_INSERT] THEN
  REWRITE_TAC [GSYM MEMBER_NOT_EMPTY] THEN
  SMT_TAC [REAL_LE_TOTAL, REAL_LE_TRANS])

hol_thm INF_FINITE := prove
 (hol!`!s. FINITE s /\ ~(s = {}) ==> (inf s) IN s /\ !x. x IN s ==> inf s <= x`,
  SMT_TAC [INF, INF_FINITE_LEMMA, REAL_LE_ANTISYM])

hol_thm REAL_LE_INF_FINITE := prove
 (hol!`!s a. FINITE s /\ ~(s = {}) ==> (a <= inf s <=> !x. x IN s ==> a <= x)`,
  MESON_TAC [INF_FINITE, REAL_LE_TRANS])

hol_thm REAL_INF_LE_FINITE := prove
 (hol!`!s a. FINITE s /\ ~(s = {}) ==> (inf s <= a <=> ?x. x IN s /\ x <= a)`,
  MESON_TAC [INF_FINITE, REAL_LE_TRANS])

hol_thm REAL_LT_INF_FINITE := prove
 (hol!`!s a. FINITE s /\ ~(s = {}) ==> (a < inf s <=> !x. x IN s ==> a < x)`,
  MESON_TAC [INF_FINITE, REAL_LTE_TRANS])

hol_thm REAL_INF_LT_FINITE := prove
 (hol!`!s a. FINITE s /\ ~(s = {}) ==> (inf s < a <=> ?x. x IN s /\ x < a)`,
  MESON_TAC [INF_FINITE, REAL_LET_TRANS])

hol_thm REAL_INF_UNIQUE := prove
 (hol!`!s b. (!x. x IN s ==> b <= x) /\
         (!b'. b < b' ==> ?x. x IN s /\ x < b')
         ==> inf s = b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC [inf] THEN MATCH_MP_TAC SELECT_UNIQUE THEN
  ASM_MESON_TAC [REAL_NOT_LE, REAL_LE_ANTISYM])

hol_thm REAL_LE_INF := prove
 (hol!`!b. ~(s = {}) /\ (!x. x IN s ==> b <= x) ==> b <= inf s`,
  MESON_TAC [INF])

hol_thm REAL_LE_INF_SUBSET := prove
 (hol!`!s t. ~(t = {}) /\ t SUBSET s /\ (?b. !x. x IN s ==> b <= x)
         ==> inf s <= inf t`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_INF THEN
  MP_TAC (SPEC hol!`s:real->bool` INF) THEN ASM SET_TAC [])

hol_thm REAL_INF_BOUNDS := prove
 (hol!`!s a b. ~(s = {}) /\ (!x. x IN s ==> a <= x /\ x <= b)
           ==> a <= inf s /\ inf s <= b`,
  SMT_TAC [INF])

hol_thm REAL_ABS_INF_LE := prove
 (hol!`!s a. ~(s = {}) /\ (!x. x IN s ==> abs(x) <= a) ==> abs(inf s) <= a`,
  REWRITE_TAC [GSYM REAL_BOUNDS_LE, REAL_INF_BOUNDS])

hol_thm REAL_INF_ASCLOSE := prove
 (hol!`!s l e. ~(s = {}) /\ (!x. x IN s ==> abs(x - l) <= e)
           ==> abs(inf s - l) <= e`,
  SIMP_TAC [REAL_ARITH hol!`abs(x - l):real <= e <=> l - e <= x /\ x <= l + e`] THEN
  REWRITE_TAC [REAL_INF_BOUNDS])

hol_thm INF_UNIQUE_FINITE := prove
 (hol!`!s. FINITE s /\ ~(s = {})
       ==> (inf s = a <=> a IN s /\ !y. y IN s ==> a <= y)`,
   SMT_TAC [REAL_INF_LE_FINITE, REAL_LE_INF_FINITE])

hol_thm INF_INSERT_FINITE := prove
 (hol!`!x s. FINITE s ==> inf(x INSERT s) = if s = {} then x else min x (inf s)`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC [INF_UNIQUE_FINITE, FINITE_INSERT, FINITE_EMPTY,
               NOT_INSERT_EMPTY, FORALL_IN_INSERT, NOT_IN_EMPTY] THEN
  REWRITE_TAC [IN_SING, REAL_LE_REFL] THEN
  REWRITE_TAC [real_min] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC [INF_FINITE, IN_INSERT, REAL_LE_REFL] THEN
  ASM_MESON_TAC [INF_FINITE, REAL_LE_TOTAL, REAL_LE_TRANS])

hol_thm INF_SING := prove
 (hol!`!a. inf {a} = a`,
  SIMP_TAC [INF_INSERT_FINITE, FINITE_EMPTY])

hol_thm INF_INSERT_INSERT := prove
 (hol!`!a b s. inf (b INSERT a INSERT s) = inf (min a b INSERT s)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC INF_EQ THEN
  X_GEN_TAC hol!`c:real` THEN REWRITE_TAC [FORALL_IN_INSERT] THEN
  ASM_CASES_TAC hol!`!x:real. x IN s ==> c <= x` THEN ASM_REWRITE_TAC [] THEN
  REAL_ARITH_TAC)

hol_thm REAL_SUP_EQ_INF := prove
 (hol!`!s. ~(s = {}) /\ (?B. !x. x IN s ==> abs(x) <= B)
       ==> (sup s = inf s <=> ?a. s = {a})`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC hol!`sup s` THEN MATCH_MP_TAC
     (SET_RULE hol!`~(s = {}) /\ (!x. x IN s ==> x = a) ==> s = {a}`) THEN
    ASM_REWRITE_TAC [GSYM REAL_LE_ANTISYM] THEN
    ASM_MESON_TAC [SUP, REAL_ABS_BOUNDS, INF],
    STRIP_TAC THEN
    ASM_SIMP_TAC [SUP_INSERT_FINITE, INF_INSERT_FINITE, FINITE_EMPTY]])

hol_thm REAL_INF_LE := prove
 (hol!`!s a b y. y IN s /\ y <= b /\ (!x. x IN s ==> a <= x) ==> inf s <= b`,
  SMT_TAC [INF])

hol_thm REAL_LE_INF_EQ := prove
 (hol!`!s y. ~(s = {}) /\ (?b. !x. x IN s ==> b <= x)
         ==> (y <= inf s <=> !x. x IN s ==> y <= x)`,
  SMT_TAC [INF])

hol_thm INF_UNIQUE := prove
 (hol!`!s b. (!c. (!x. x IN s ==> c <= x) <=> c <= b) ==> inf s = b`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM INF_SING] THEN
  MATCH_MP_TAC INF_EQ THEN ASM SET_TAC [])

hol_thm INF_UNION := prove
 (hol!`!s t. ~(s = {}) /\ ~(t = {}) /\
         (?b. !x. x IN s ==> b <= x) /\ (?c. !x. x IN t ==> c <= x)
         ==> inf(s UNION t) = min (inf s) (inf t)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INF_UNIQUE THEN
  REWRITE_TAC [FORALL_IN_UNION, REAL_LE_MIN] THEN
  ASM_SMT_TAC [INF, REAL_LE_TRANS])

hol_thm INF_LE_ELEMENT := prove
 (hol!`!s a. (?b. !x. x IN s ==> b <= x) /\ a IN s ==> inf s <= a`,
  MESON_TAC [REAL_INF_LE, REAL_LE_REFL])

hol_thm INF_APPROACH := prove
 (hol!`!s c. ~(s = {}) /\ (?b. !x. x IN s ==> b <= x) /\ inf s < c
         ==> ?x. x IN s /\ x < c`,
  INTRO_TAC "!s c; npty bound lt" THEN
  REFUTE_THEN (LABEL_TAC "hp" ∘
    REWRITE_RULE [NOT_EXISTS_THM, DE_MORGAN_THM, REAL_NOT_LT]) THEN
  REMOVE_THEN "lt" MP_TAC THEN REWRITE_TAC [REAL_NOT_LT] THEN
  HYP (MP_TAC ∘ MATCH_MP INF ∘ (fun ths => do (← end_itlist CONJ ths))) "npty bound" [] THEN
  INTRO_TAC "_ inf" THEN REMOVE_THEN "inf" MATCH_MP_TAC THEN
  ASM_MESON_TAC [])

hol_thm REAL_MIN_INF := prove
 (hol!`!x y. min x y = inf {x,y}`,
  SIMP_TAC [GSYM REAL_LE_ANTISYM, REAL_INF_LE_FINITE, REAL_LE_INF_FINITE,
           FINITE_RULES, NOT_INSERT_EMPTY, REAL_MIN_LE, REAL_LE_MIN] THEN
  REWRITE_TAC [IN_INSERT, NOT_IN_EMPTY] THEN MESON_TAC [REAL_LE_TOTAL])

/-! ### Relational counterparts of sup and inf. -/

hol_step parse_as_infix ("has_inf", (12, "right"))
hol_step parse_as_infix ("has_sup", (12, "right"))

hol_thm has_inf := new_definition
  hol!`s has_inf b <=> (!c. (!x:real. x IN s ==> c <= x) <=> c <= b)`

hol_thm has_sup := new_definition
  hol!`s has_sup b <=> (!c. (!x:real. x IN s ==> x <= c) <=> b <= c)`

hol_thm HAS_INF_LBOUND := prove
 (hol!`!s b x. s has_inf b /\ x IN s ==> b <= x`,
  REPEAT GEN_TAC THEN REWRITE_TAC [has_inf] THEN MESON_TAC [REAL_LE_REFL])

hol_thm HAS_SUP_UBOUND := prove
 (hol!`!s b x. s has_sup b /\ x IN s ==> x <= b`,
  REPEAT GEN_TAC THEN REWRITE_TAC [has_sup] THEN MESON_TAC [REAL_LE_REFL])

hol_thm HAS_INF_INF := prove
 (hol!`!s l. s has_inf l <=>
         ~(s = {}) /\
         (?b. !x. x IN s ==> b <= x) /\
         inf s = l`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC [has_inf] THEN
  EQ_TAC THEN STRIP_TAC THENL
  [CONJ_TAC THENL
   [REFUTE_THEN SUBST_ALL_TAC THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC [NOT_IN_EMPTY, NOT_FORALL_THM] THEN
    EXISTS_TAC hol!`l + &1:real` THEN REAL_ARITH_TAC,
    ALL_TAC] THEN
   CONJ_TAC THENL
   [ASM_REWRITE_TAC [] THEN MESON_TAC [REAL_LE_REFL], ALL_TAC] THEN
   MATCH_MP_TAC INF_UNIQUE THEN ASM_REWRITE_TAC [],
   GEN_TAC THEN MP_TAC (SPEC hol!`s:real->bool` INF) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [], ALL_TAC] THEN
   POP_ASSUM SUBST_ALL_TAC THEN STRIP_TAC THEN EQ_TAC THEN
   ASM_REWRITE_TAC [] THEN REPEAT STRIP_TAC THEN
   TRANS_TAC REAL_LE_TRANS hol!`l:real` THEN ASM_SIMP_TAC []])

hol_thm HAS_SUP_SUP := prove
 (hol!`!s l. s has_sup l <=>
         ~(s = {}) /\
         (?b. !x. x IN s ==> x <= b) /\
         sup s = l`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC [has_sup] THEN
  EQ_TAC THEN STRIP_TAC THENL
  [CONJ_TAC THENL
   [REFUTE_THEN SUBST_ALL_TAC THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC [NOT_IN_EMPTY, NOT_FORALL_THM] THEN
    EXISTS_TAC hol!`l - &1:real` THEN REAL_ARITH_TAC,
    ALL_TAC] THEN
   CONJ_TAC THENL
   [ASM_REWRITE_TAC [] THEN MESON_TAC [REAL_LE_REFL], ALL_TAC] THEN
   MATCH_MP_TAC SUP_UNIQUE THEN ASM_REWRITE_TAC [],
   GEN_TAC THEN MP_TAC (SPEC hol!`s:real->bool` SUP) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [],
    ALL_TAC] THEN
   POP_ASSUM SUBST_ALL_TAC THEN STRIP_TAC THEN EQ_TAC THEN
   ASM_REWRITE_TAC [] THEN REPEAT STRIP_TAC THEN
   TRANS_TAC REAL_LE_TRANS hol!`l:real` THEN ASM_SIMP_TAC []])

hol_thm INF_EXISTS := prove
 (hol!`!s. (?l. s has_inf l) <=> ~(s = {}) /\ (?b. !x. x IN s ==> b <= x)`,
  MESON_TAC [HAS_INF_INF])

hol_thm SUP_EXISTS := prove
 (hol!`!s. (?l. s has_sup l) <=> ~(s = {}) /\ (?b. !x. x IN s ==> x <= b)`,
  MESON_TAC [HAS_SUP_SUP])

hol_thm HAS_INF_APPROACH := prove
 (hol!`!s l c. s has_inf l /\ l < c ==> ?x. x IN s /\ x < c`,
  REWRITE_TAC [HAS_INF_INF] THEN SMT_TAC [INF_APPROACH])

hol_thm HAS_SUP_APPROACH := prove
 (hol!`!s l c. s has_sup l /\ c < l ==> ?x. x IN s /\ c < x`,
  SMT_TAC [HAS_SUP_SUP, SUP_APPROACH])

hol_thm HAS_INF := prove
 (hol!`!s l. s has_inf l <=>
         ~(s = {}) /\
         (!x. x IN s ==> l <= x) /\
         (!c. l < c ==> ?x. x IN s /\ x < c)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
  [INTRO_TAC "hp" THEN CONJ_TAC THENL
   [HYP_TAC "hp" (REWRITE_RULE [HAS_INF_INF]) THEN ASM_REWRITE_TAC [],
    ALL_TAC] THEN
   CONJ_TAC THENL
   [ASM_MESON_TAC [HAS_INF_LBOUND], ASM_MESON_TAC [HAS_INF_APPROACH]],
   ALL_TAC] THEN
  INTRO_TAC "ne bound approach" THEN ASM_REWRITE_TAC [has_inf] THEN
  GEN_TAC THEN EQ_TAC THENL
  [INTRO_TAC "hp" THEN REWRITE_TAC [GSYM REAL_NOT_LT] THEN INTRO_TAC "lc" THEN
   REMOVE_THEN "approach" (MP_TAC ∘ SPEC hol!`(l + c) / &2`) THEN
   ANTS_TAC THENL [ASM_REAL_ARITH_TAC, INTRO_TAC "@x0. x0 +"] THEN
   USE_THEN "x0" (HYP_TAC "hp" ∘ C MATCH_MP) THEN ASM_REAL_ARITH_TAC,
   INTRO_TAC "hp; !x; x" THEN TRANS_TAC REAL_LE_TRANS hol!`l:real` THEN
   ASM_SIMP_TAC []])

hol_thm HAS_SUP := prove
 (hol!`!s l. s has_sup l <=>
         ~(s = {}) /\
         (!x. x IN s ==> x <= l) /\
         (!c. c < l ==> ?x. x IN s /\ c < x)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
  [INTRO_TAC "hp" THEN CONJ_TAC THENL
   [HYP_TAC "hp" (REWRITE_RULE [HAS_SUP_SUP]) THEN ASM_REWRITE_TAC [],
    ALL_TAC] THEN
   CONJ_TAC THENL
   [ASM_MESON_TAC [HAS_SUP_UBOUND], ASM_MESON_TAC [HAS_SUP_APPROACH]],
   ALL_TAC] THEN
  INTRO_TAC "ne bound approach" THEN ASM_REWRITE_TAC [has_sup] THEN
  GEN_TAC THEN EQ_TAC THENL
  [INTRO_TAC "hp" THEN REWRITE_TAC [GSYM REAL_NOT_LT] THEN INTRO_TAC "lc" THEN
   REMOVE_THEN "approach" (MP_TAC ∘ SPEC hol!`(l + c) / &2`) THEN
   ANTS_TAC THENL [ASM_REAL_ARITH_TAC, INTRO_TAC "@x0. x0 +"] THEN
   USE_THEN "x0" (HYP_TAC "hp" ∘ C MATCH_MP) THEN ASM_REAL_ARITH_TAC,
   INTRO_TAC "hp; !x; x" THEN TRANS_TAC REAL_LE_TRANS hol!`l:real` THEN
   ASM_SIMP_TAC []])

hol_thm HAS_INF_LE := prove
 (hol!`!s t l m. s has_inf l /\ t has_inf m /\
             (!y. y IN t ==> ?x. x IN s /\ x <= y)
             ==> l <= m`,
  SMT_TAC [HAS_INF, REAL_NOT_LE])

hol_thm HAS_SUP_LE := prove
 (hol!`!s t l m. s has_sup l /\ t has_sup m /\
             (!y. y IN t ==> ?x. x IN s /\ y <= x)
             ==> m <= l`,
  SMT_TAC [HAS_SUP, REAL_NOT_LE])

hol_load loadSetsSupMl

/-! ### Inductive and coinductive definition of sets, by reducing them to
inductive or coinductive relations. -/

namespace new_inductive_set

def const_of_var (v : Term) : HolM Term := mk_mconst (name_of v, type_of v)

/-- Apply a term to variables, as many as its type allows. -/
def comb_all (tm : Term) : HolM Term := do
  let rec f (n : Nat) (tm : Term) : List Ty → HolM Term
    | [] => return tm
    | ty :: tys => do
      let v := variant (variables tm) (.var s!"x{n}" ty)
      f (n + 1) (← mk_comb (tm, v)) tys
  f 0 tm (← splitlist dest_fun_ty (type_of tm)).1

def mk_eqin (tm : Term) : HolM Thm := do apply_conv (REWR_CONV (GSYM IN)) (comb_all tm)

def remove_in_conv (ptm : Term) : Conv := do
  let rconv ← REWR_CONV (SYM (mk_eqin ptm))
  return fun tm => do
    let htm := (strip_comb (← dest_binary "IN" tm).2).1
    if htm == ptm then rconv tm else failwith ""

def remove_in_transf (ptms : List Term) (tm : Term) : HolM Term := do
  let convs ← ptms.mapM fun ptm => remove_in_conv ptm
  rhs (concl (← apply_conv (ONCE_DEPTH_CONV (FIRST_CONV (convs.map pure))) (pure tm)))

def rule_head (tm : Term) : HolM Term := do
  let tm := (strip_forall tm).2
  let tm := (← splitlist (dest_binop (← hol!`(==>)`)) tm).2
  let tm := (← dest_binary "IN" tm).2
  return (strip_comb tm).1

def find_pvars (tm : Term) : HolM (List Term) := do
  return setify compare_term (← (← binops (← hol!`(/\)`) tm).mapM rule_head)

def new_set_definition (new_relation_definition : HolM Term → HolM (Thm × Thm × Thm))
    (tm : HolM Term) : HolM (Thm × Thm × Thm) := do
  let tm ← tm
  let pvars ← find_pvars tm
  let dtm ← remove_in_transf pvars tm
  let (th_rules, th_induct, th_cases) ← new_relation_definition dtm
  let eqs ← pvars.mapM fun v => do mk_eqin (← const_of_var v)
  let insert_in_rule (th : Thm) := REWRITE_RULE (eqs.map pure) th
  return (← insert_in_rule th_rules, ← insert_in_rule th_induct, ← insert_in_rule th_cases)

end new_inductive_set

/-- An inductive definition of sets: the rules are about `t IN S` instead of `S t`. -/
def new_inductive_set : HolM Term → HolM (Thm × Thm × Thm) :=
  new_inductive_set.new_set_definition new_inductive_definition

def new_coinductive_set : HolM Term → HolM (Thm × Thm × Thm) :=
  new_inductive_set.new_set_definition new_coinductive_definition

/-- Load everything up to `sets.ml`. -/
def loadSets : HolM Unit := do
  loadSetsProd
  loadSetsSupMl

end HOL
