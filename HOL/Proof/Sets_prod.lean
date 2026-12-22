import HOL.Proof.Sets_card
/-
The third part of `sets.ml` of HOL Light (John Harrison, University of Cambridge
Computer Laboratory; copyright University of Cambridge 1998, John Harrison 1998-2016, Marco Maggesi
2012-2017, Andrea Gabrielli 2012-2017; see its LICENSE):
Cartesian products, function spaces, powersets, infinite sets, sets given by lists, and disjoint
families of sets.
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq

/-! ### Actually introduce a Cartesian product operation. -/

hol_step parse_as_infix ("CROSS", (22, "right"))

hol_thm CROSS := new_definition
 hol!`(s:A->bool) CROSS (t:B->bool) = {x,y | x IN s /\ y IN t}`

hol_thm IN_CROSS := prove
 (hol!`!(x:A) (y:B) s t. (x,y) IN (s CROSS t) <=> x IN s /\ y IN t`,
  REWRITE_TAC [CROSS, IN_ELIM_PAIR_THM])

hol_thm IN_CROSS_FST_SND := prove
 (hol!`!(p:X#Y) s t. p IN s CROSS t <=> FST p IN s /\ SND p IN t`,
  REWRITE_TAC [FORALL_PAIR_THM, IN_CROSS, FST, SND])

hol_thm HAS_SIZE_CROSS := prove
 (hol!`!(s:A->bool) (t:B->bool) m n.
        s HAS_SIZE m /\ t HAS_SIZE n ==> (s CROSS t) HAS_SIZE (m * n)`,
  REWRITE_TAC [CROSS, HAS_SIZE_PRODUCT])

hol_thm FINITE_CROSS := prove
 (hol!`!(s:A->bool) (t:B->bool). FINITE s /\ FINITE t ==> FINITE(s CROSS t)`,
  SIMP_TAC [CROSS, FINITE_PRODUCT])

hol_thm CARD_CROSS := prove
 (hol!`!(s:A->bool) (t:B->bool). FINITE s /\ FINITE t ==> CARD(s CROSS t) = CARD s * CARD t`,
  SIMP_TAC [CROSS, CARD_PRODUCT])

hol_thm CROSS_EQ_EMPTY := prove
 (hol!`!(s:A->bool) (t:B->bool). s CROSS t = {} <=> s = {} \/ t = {}`,
  REWRITE_TAC [EXTENSION, FORALL_PAIR_THM, IN_CROSS, NOT_IN_EMPTY] THEN
  MESON_TAC [])

hol_thm CROSS_EMPTY := prove
 (hol!`(!s:A->bool. s CROSS {} = {}) /\ (!t:B->bool. {} CROSS t = {})`,
  REWRITE_TAC [CROSS_EQ_EMPTY])

hol_thm CROSS_SING := prove
 (hol!`!x:A y:B. {x} CROSS {y} = {(x,y)}`,
  REWRITE_TAC [EXTENSION, FORALL_PAIR_THM, IN_SING, IN_CROSS, PAIR_EQ])

hol_thm CROSS_UNIV := prove
 (hol!`(:A) CROSS (:B) = (:A#B)`,
  REWRITE_TAC [CROSS, EXTENSION, IN_ELIM_PAIR_THM, FORALL_PAIR_THM, IN_UNIV])

hol_thm FINITE_CROSS_EQ := prove
 (hol!`!s:A->bool t:B->bool.
        FINITE(s CROSS t) <=> s = {} \/ t = {} \/ FINITE s /\ FINITE t`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC hol!`s:A->bool = {}` THEN
  ASM_REWRITE_TAC [CROSS_EMPTY, FINITE_EMPTY] THEN
  ASM_CASES_TAC hol!`t:B->bool = {}` THEN
  ASM_REWRITE_TAC [CROSS_EMPTY, FINITE_EMPTY] THEN
  EQ_TAC THEN REWRITE_TAC [FINITE_CROSS] THEN REPEAT STRIP_TAC THENL
   [FIRST_ASSUM (MP_TAC ∘ MATCH_MP (ISPEC hol!`FST:A#B->A` FINITE_IMAGE)),
    FIRST_ASSUM (MP_TAC ∘ MATCH_MP (ISPEC hol!`SND:A#B->B` FINITE_IMAGE))] THEN
  MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] FINITE_SUBSET) THEN
  REWRITE_TAC [SUBSET, IN_IMAGE, EXISTS_PAIR_THM, IN_CROSS] THEN
  ASM SET_TAC [])

hol_thm INFINITE_CROSS_EQ := prove
 (hol!`!(s:A->bool) (t:B->bool).
        INFINITE(s CROSS t) <=>
        ~(s = {}) /\ INFINITE t \/ INFINITE s /\ ~(t = {})`,
  REWRITE_TAC [INFINITE, FINITE_CROSS_EQ] THEN MESON_TAC [FINITE_EMPTY])

hol_thm FINITE_CROSS_UNIV := prove
 (hol!`FINITE(:A#B) <=> FINITE(:A) /\ FINITE(:B)`,
  REWRITE_TAC [GSYM CROSS_UNIV, FINITE_CROSS_EQ, UNIV_NOT_EMPTY])

hol_thm INFINITE_CROSS_UNIV := prove
 (hol!`INFINITE(:A#B) <=> INFINITE(:A) \/ INFINITE(:B)`,
  REWRITE_TAC [GSYM CROSS_UNIV, INFINITE_CROSS_EQ, UNIV_NOT_EMPTY] THEN
  MESON_TAC [])

hol_thm FINITE_UNIV_PAIR := prove
 (hol!`FINITE(:A#A) <=> FINITE(:A)`,
  REWRITE_TAC [FINITE_CROSS_UNIV])

hol_thm INFINITE_UNIV_PAIR := prove
 (hol!`INFINITE(:A#A) <=> INFINITE(:A)`,
  REWRITE_TAC [INFINITE_CROSS_UNIV])

hol_thm FORALL_IN_CROSS := prove
 (hol!`!P s t. (!z:A#B. z IN s CROSS t ==> P z) <=>
           (!x y. x IN s /\ y IN t ==> P(x,y))`,
  REWRITE_TAC [FORALL_PAIR_THM, IN_CROSS])

hol_thm EXISTS_IN_CROSS := prove
 (hol!`!P s t. (?z:A#B. z IN s CROSS t /\ P z) <=>
           (?x y. x IN s /\ y IN t /\ P(x,y))`,
  REWRITE_TAC [EXISTS_PAIR_THM, GSYM CONJ_ASSOC, IN_CROSS])

hol_thm SUBSET_CROSS := prove
 (hol!`!(s:A->bool) (t:B->bool) s' t'.
        s CROSS t SUBSET s' CROSS t' <=>
        s = {} \/ t = {} \/ s SUBSET s' /\ t SUBSET t'`,
  SIMP_TAC [CROSS, EXTENSION, IN_ELIM_PAIR_THM, SUBSET,
   FORALL_PAIR_THM, IN_CROSS, NOT_IN_EMPTY] THEN MESON_TAC [])

hol_thm CROSS_MONO := prove
 (hol!`!(s:A->bool) (t:B->bool) s' t'. s SUBSET s' /\ t SUBSET t' ==> s CROSS t SUBSET s' CROSS t'`,
  SIMP_TAC [SUBSET_CROSS])

hol_thm CROSS_EQ := prove
 (hol!`!s s':A->bool t t':B->bool.
        s CROSS t = s' CROSS t' <=>
        (s = {} \/ t = {}) /\ (s' = {} \/ t' = {}) \/ s = s' /\ t = t'`,
  REWRITE_TAC [GSYM SUBSET_ANTISYM_EQ, SUBSET_CROSS] THEN SMT_TAC [])

hol_thm IMAGE_FST_CROSS := prove
 (hol!`!s:A->bool t:B->bool.
        IMAGE FST (s CROSS t) = if t = {} then {} else s`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC [CROSS_EMPTY, IMAGE_CLAUSES] THEN
  REWRITE_TAC [EXTENSION, IN_IMAGE] THEN ONCE_REWRITE_TAC [CONJ_SYM] THEN
  REWRITE_TAC [EXISTS_IN_CROSS, FST] THEN ASM SET_TAC [])

hol_thm IMAGE_SND_CROSS := prove
 (hol!`!s:A->bool t:B->bool.
        IMAGE SND (s CROSS t) = if s = {} then {} else t`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC [CROSS_EMPTY, IMAGE_CLAUSES] THEN
  REWRITE_TAC [EXTENSION, IN_IMAGE] THEN ONCE_REWRITE_TAC [CONJ_SYM] THEN
  REWRITE_TAC [EXISTS_IN_CROSS, SND] THEN ASM SET_TAC [])

hol_thm IMAGE_PAIRED_CROSS := prove
 (hol!`!(f:A->B) (g:C->D) s t.
         IMAGE (\(x,y). f x,g y) (s CROSS t) = (IMAGE f s) CROSS (IMAGE g t)`,
  REWRITE_TAC [EXTENSION, IN_IMAGE, EXISTS_PAIR_THM, IN_CROSS, FORALL_PAIR_THM,
              PAIR_EQ] THEN
  MESON_TAC [])

hol_thm CROSS_INTER := prove
 (hol!`(!(s:A->bool) (t:B->bool) u.
        s CROSS (t INTER u) = (s CROSS t) INTER (s CROSS u)) /\
   (!(s:A->bool) t (u:B->bool).
        (s INTER t) CROSS u = (s CROSS u) INTER (t CROSS u))`,
  REWRITE_TAC [EXTENSION, FORALL_PAIR_THM, IN_INTER, IN_CROSS] THEN
  REPEAT STRIP_TAC THEN CONV_TAC TAUT)

hol_thm CROSS_UNION := prove
 (hol!`(!(s:A->bool) (t:B->bool) u.
        s CROSS (t UNION u) = (s CROSS t) UNION (s CROSS u)) /\
   (!(s:A->bool) t (u:B->bool).
        (s UNION t) CROSS u = (s CROSS u) UNION (t CROSS u))`,
  REWRITE_TAC [EXTENSION, FORALL_PAIR_THM, IN_UNION, IN_CROSS] THEN
  REPEAT STRIP_TAC THEN CONV_TAC TAUT)

hol_thm CROSS_DIFF := prove
 (hol!`(!(s:A->bool) (t:B->bool) u.
        s CROSS (t DIFF u) = (s CROSS t) DIFF (s CROSS u)) /\
   (!(s:A->bool) t (u:B->bool).
        (s DIFF t) CROSS u = (s CROSS u) DIFF (t CROSS u))`,
  REWRITE_TAC [EXTENSION, FORALL_PAIR_THM, IN_DIFF, IN_CROSS] THEN
  REPEAT STRIP_TAC THEN CONV_TAC TAUT)

hol_thm INTER_CROSS := prove
 (hol!`!(s:A->bool) s' (t:B->bool) t'.
      (s CROSS t) INTER (s' CROSS t') = (s INTER s') CROSS (t INTER t')`,
  REWRITE_TAC [EXTENSION, IN_INTER, FORALL_PAIR_THM, IN_CROSS] THEN
  CONV_TAC TAUT)

hol_thm (CROSS_UNIONS_UNIONS, CROSS_UNIONS) := (CONJ_PAIR ∘ prove)
 (hol!`(!(f:(A->bool)->bool) (g:(B->bool)->bool).
        (UNIONS f) CROSS (UNIONS g) =
        UNIONS {s CROSS t | s IN f /\ t IN g}) /\
   (!(s:A->bool) (f:(A->bool)->bool).
        s CROSS (UNIONS f) = UNIONS {s CROSS t | t IN f}) /\
   (!(f:(A->bool)->bool) (t:B->bool).
        (UNIONS f) CROSS t = UNIONS {s CROSS t | s IN f})`,
  REWRITE_TAC [UNIONS_GSPEC, EXTENSION, FORALL_PAIR_THM, IN_ELIM_THM,
              IN_CROSS] THEN
  SET_TAC [])

hol_thm (CROSS_INTERS_INTERS, CROSS_INTERS) := (CONJ_PAIR ∘ prove)
 (hol!`(!(f:(A->bool)->bool) (g:(B->bool)->bool).
        (INTERS f) CROSS (INTERS g) =
        if f = {} then INTERS {UNIV CROSS t | t IN g}
        else if g = {} then INTERS {s CROSS UNIV | s IN f}
        else INTERS {s CROSS t | s IN f /\ t IN g}) /\
   (!(s:A->bool) (f:(A->bool)->bool).
        s CROSS (INTERS f) =
        if f = {} then s CROSS UNIV else INTERS {s CROSS t | t IN f}) /\
   (!(f:(A->bool)->bool) (t:B->bool).
        (INTERS f) CROSS t =
        if f = {} then UNIV CROSS t else INTERS {s CROSS t | s IN f})`,
  REPEAT STRIP_TAC THEN REPEAT (COND_CASES_TAC THEN REWRITE_TAC []) THEN
  ASM_REWRITE_TAC [INTERS_GSPEC, EXTENSION, FORALL_PAIR_THM, IN_ELIM_THM,
                  IN_CROSS, NOT_IN_EMPTY] THEN
  ASM SET_TAC [])

hol_thm DISJOINT_CROSS := prove
 (hol!`!s:A->bool t:B->bool s' t'.
        DISJOINT (s CROSS t) (s' CROSS t') <=>
        DISJOINT s s' \/ DISJOINT t t'`,
  REWRITE_TAC [DISJOINT, INTER_CROSS, CROSS_EQ_EMPTY])

/-! ### "Extensional" functions, mapping to a fixed value ARB outside the domain.
Even though these are still total, they're a conveniently better model
of the partial function space (e.g. the space has the right cardinality). -/

hol_thm ARB := new_definition
  hol!`ARB = (@x:A. F)`

hol_thm EXTENSIONAL := new_definition
  hol!`EXTENSIONAL s = {f:A->B | !x. ~(x IN s) ==> f x = ARB}`

hol_thm IN_EXTENSIONAL := prove
 (hol!`!s f:A->B. f IN EXTENSIONAL s <=> (!x. ~(x IN s) ==> f x = ARB)`,
  REWRITE_TAC [EXTENSIONAL, IN_ELIM_THM])

hol_thm IN_EXTENSIONAL_UNDEFINED := prove
 (hol!`!s f:A->B x. f IN EXTENSIONAL s /\ ~(x IN s) ==> f x = ARB`,
  SIMP_TAC [IN_EXTENSIONAL])

hol_thm EXTENSIONAL_EMPTY := prove
 (hol!`EXTENSIONAL {} = {\x:A. ARB:B}`,
  REWRITE_TAC [EXTENSION, IN_EXTENSIONAL, IN_SING, NOT_IN_EMPTY] THEN
  REWRITE_TAC [FUN_EQ_THM])

hol_thm EXTENSIONAL_UNIV := prove
 (hol!`!f:A->B. EXTENSIONAL (:A) f`,
  REWRITE_TAC [EXTENSIONAL, IN_UNIV, IN_ELIM_THM])

hol_thm EXTENSIONAL_EQ := prove
 (hol!`!s f g:A->B.
     f IN EXTENSIONAL s /\ g IN EXTENSIONAL s /\ (!x. x IN s ==> f x = g x)
     ==> f = g`,
  SMT_TAC [FUN_EQ_THM, IN_EXTENSIONAL_UNDEFINED])

/-! ### Restriction of a function to an EXTENSIONAL one on a subset. -/

hol_thm RESTRICTION := new_definition
  hol!`RESTRICTION s (f:A->B) x = if x IN s then f x else ARB`

hol_thm RESTRICTION_THM := prove
 (hol!`!s (f:A->B). RESTRICTION s f = \x. if x IN s then f x else ARB`,
  REWRITE_TAC [FUN_EQ_THM, RESTRICTION])

hol_thm RESTRICTION_DEFINED := prove
 (hol!`!s f:A->B x. x IN s ==> RESTRICTION s f x = f x`,
  SIMP_TAC [RESTRICTION])

hol_thm RESTRICTION_UNDEFINED := prove
 (hol!`!s f:A->B x. ~(x IN s) ==> RESTRICTION s f x = ARB`,
  SIMP_TAC [RESTRICTION])

hol_thm RESTRICTION_EQ := prove
 (hol!`!s f:A->B x y. x IN s /\ f x = y ==> RESTRICTION s f x = y`,
  SIMP_TAC [RESTRICTION_DEFINED])

hol_thm RESTRICTION_IN_EXTENSIONAL := prove
 (hol!`!s f:A->B. RESTRICTION s f IN EXTENSIONAL s`,
  SIMP_TAC [IN_EXTENSIONAL, RESTRICTION])

hol_thm RESTRICTION_EXTENSION := prove
 (hol!`!s f g:A->B. RESTRICTION s f = RESTRICTION s g <=>
                (!x. x IN s ==> f x = g x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC [RESTRICTION, FUN_EQ_THM] THEN MESON_TAC [])

hol_thm RESTRICTION_FIXPOINT := prove
 (hol!`!s f:A->B. RESTRICTION s f = f <=> f IN EXTENSIONAL s`,
  REWRITE_TAC [IN_EXTENSIONAL, FUN_EQ_THM, RESTRICTION] THEN MESON_TAC [])

hol_thm RESTRICTION_UNIV := prove
 (hol!`!f:A->B. RESTRICTION UNIV f = f`,
  REWRITE_TAC [FUN_EQ_THM, RESTRICTION, IN_UNIV])

hol_thm RESTRICTION_RESTRICTION := prove
 (hol!`!s t f:A->B.
        s SUBSET t ==> RESTRICTION s (RESTRICTION t f) = RESTRICTION s f`,
  REWRITE_TAC [FUN_EQ_THM, RESTRICTION] THEN SET_TAC [])

hol_thm RESTRICTION_IDEMP := prove
 (hol!`!s f:A->B. RESTRICTION s (RESTRICTION s f) = RESTRICTION s f`,
  REWRITE_TAC [RESTRICTION_FIXPOINT, RESTRICTION_IN_EXTENSIONAL])

hol_thm IMAGE_RESTRICTION := prove
 (hol!`!f:A->B s t. s SUBSET t ==> IMAGE (RESTRICTION t f) s = IMAGE f s`,
  REWRITE_TAC [EXTENSION, IN_IMAGE, RESTRICTION] THEN SET_TAC [])

hol_thm RESTRICTION_COMPOSE_RIGHT := prove
 (hol!`!f:A->B g:B->C s.
        RESTRICTION s (g o RESTRICTION s f) =
        RESTRICTION s (g o f)`,
  REWRITE_TAC [FUN_EQ_THM, o_DEF, RESTRICTION] THEN
  SIMP_TAC [SUBSET, FORALL_IN_IMAGE] THEN SET_TAC [])

hol_thm RESTRICTION_COMPOSE_LEFT := prove
 (hol!`!f:A->B g:B->C s t.
        IMAGE f s SUBSET t
        ==> RESTRICTION s (RESTRICTION t g o f) =
            RESTRICTION s (g o f)`,
  REWRITE_TAC [FUN_EQ_THM, o_DEF, RESTRICTION] THEN
  SIMP_TAC [SUBSET, FORALL_IN_IMAGE] THEN SET_TAC [])

hol_thm RESTRICTION_COMPOSE := prove
 (hol!`!f:A->B g:B->C s t.
        IMAGE f s SUBSET t
        ==> RESTRICTION s (RESTRICTION t g o RESTRICTION s f) =
            RESTRICTION s (g o f)`,
  SIMP_TAC [RESTRICTION_COMPOSE_LEFT, RESTRICTION_COMPOSE_RIGHT])

hol_thm RESTRICTION_UNIQUE := prove
 (hol!`!s (f:A->B) g.
        RESTRICTION s f = g <=> EXTENSIONAL s g /\ !x. x IN s ==> f x = g x`,
  REWRITE_TAC [FUN_EQ_THM, RESTRICTION, EXTENSIONAL, IN_ELIM_THM] THEN
  MESON_TAC [])

hol_thm RESTRICTION_UNIQUE_ALT := prove
 (hol!`!s (f:A->B) g.
        f = RESTRICTION s g <=> EXTENSIONAL s f /\ !x. x IN s ==> f x = g x`,
  REWRITE_TAC [FUN_EQ_THM, RESTRICTION, EXTENSIONAL, IN_ELIM_THM] THEN
  MESON_TAC [])

/-! ### General Cartesian product / dependent function space. -/

hol_thm cartesian_product := new_definition
 hol!`cartesian_product k s =
        {f:K->A | EXTENSIONAL k f /\ !i. i IN k ==> f i IN s i}`

hol_thm IN_CARTESIAN_PRODUCT := prove
 (hol!`!k s (x:K->A).
        x IN cartesian_product k s <=>
        EXTENSIONAL k x /\ (!i. i IN k ==> x i IN s i)`,
  REWRITE_TAC [cartesian_product, IN_ELIM_THM])

hol_thm CARTESIAN_PRODUCT := prove
 (hol!`!k s. cartesian_product k s =
         {f:K->A | !i. f i IN (if i IN k then s i else {ARB})}`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC [cartesian_product, IN_ELIM_THM, EXTENSIONAL] THEN
  MESON_TAC [IN_SING])

hol_thm RESTRICTION_IN_CARTESIAN_PRODUCT := prove
 (hol!`!k s (f:K->A).
        RESTRICTION k f IN cartesian_product k s <=>
        !i. i IN k ==> (f i) IN (s i)`,
  REWRITE_TAC [RESTRICTION, cartesian_product, EXTENSIONAL, IN_ELIM_THM] THEN
  SET_TAC [])

hol_thm CARTESIAN_PRODUCT_AS_RESTRICTIONS := prove
 (hol!`!k (s:K->A->bool).
      cartesian_product k s =
      {RESTRICTION k f |f| !i. i IN k ==> f i IN s i}`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC [GSYM SUBSET_ANTISYM_EQ, SUBSET, FORALL_IN_GSPEC] THEN
  REWRITE_TAC [RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
  X_GEN_TAC hol!`x:K->A` THEN
  REWRITE_TAC [cartesian_product, IN_ELIM_THM, EXTENSIONAL] THEN
  STRIP_TAC THEN EXISTS_TAC hol!`x:K->A` THEN
  ASM_REWRITE_TAC [FUN_EQ_THM, RESTRICTION] THEN ASM_MESON_TAC [])

hol_thm CARTESIAN_PRODUCT_EQ_EMPTY := prove
 (hol!`!k s:K->A->bool.
        cartesian_product k s = {} <=> ?i. i IN k /\ s i = {}`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  REWRITE_TAC [SET_RULE
   hol!`(?i. i IN k /\ s i = {}) <=> ~(!i. ?a. i IN k ==> a IN s i)`] THEN
  REWRITE_TAC [SKOLEM_THM, NOT_EXISTS_THM, cartesian_product] THEN
  REWRITE_TAC [IN_ELIM_THM, NOT_IN_EMPTY] THEN EQ_TAC THEN
  DISCH_TAC THEN X_GEN_TAC hol!`f:K->A` THEN
  FIRST_X_ASSUM (MP_TAC ∘ SPEC hol!`\i. if i IN k then (f:K->A) i else ARB`) THEN
  REWRITE_TAC [EXTENSIONAL, IN_ELIM_THM] THEN SIMP_TAC [])

hol_thm CARTESIAN_PRODUCT_EMPTY := prove
 (hol!`!(s:K->A->bool). cartesian_product {} s = {(\i. ARB)}`,
  REWRITE_TAC [CARTESIAN_PRODUCT, NOT_IN_EMPTY, EXTENSION] THEN
  REWRITE_TAC [IN_ELIM_THM, IN_SING] THEN REWRITE_TAC [FUN_EQ_THM])

hol_thm CARTESIAN_PRODUCT_EQ_MEMBERS := prove
 (hol!`!k s x y:K->A.
        x IN cartesian_product k s /\ y IN cartesian_product k s /\
        (!i. i IN k ==> x i = y i)
        ==> x = y`,
  REWRITE_TAC [cartesian_product, IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC hol!`k:K->bool` THEN ASM_REWRITE_TAC [IN])

hol_thm CARTESIAN_PRODUCT_EQ_MEMBERS_EQ := prove
 (hol!`!k s x y:K->A.
        x IN cartesian_product k s /\
        y IN cartesian_product k s
        ==> (x = y <=> !i. i IN k ==> x i = y i)`,
  SMT_TAC [CARTESIAN_PRODUCT_EQ_MEMBERS])

hol_thm SUBSET_CARTESIAN_PRODUCT := prove
 (hol!`!k s t:K->A->bool.
        cartesian_product k s SUBSET cartesian_product k t <=>
        cartesian_product k s = {} \/ !i. i IN k ==> s i SUBSET t i`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC hol!`cartesian_product k (s:K->A->bool) = {}` THEN
  ASM_REWRITE_TAC [EMPTY_SUBSET] THEN
  REWRITE_TAC [SUBSET, cartesian_product, IN_ELIM_THM] THEN
  EQ_TAC THENL [ALL_TAC, MESON_TAC []] THEN FIRST_X_ASSUM (MP_TAC ∘
    GEN_REWRITE_RULE RAND_CONV [CARTESIAN_PRODUCT_EQ_EMPTY]) THEN
  REWRITE_TAC [SET_RULE
   hol!`~(?i. i IN k /\ s i = {}) <=> (!i. ?a. i IN k ==> a IN s i)`] THEN
  REWRITE_TAC [SKOLEM_THM, LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC hol!`z:K->A` THEN DISCH_TAC THEN DISCH_TAC THEN
  X_GEN_TAC hol!`i:K` THEN DISCH_TAC THEN X_GEN_TAC hol!`x:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM (MP_TAC ∘ SPEC
   hol!`(\j. if j IN k then if j = i then x else z j else ARB):K->A`) THEN
  REWRITE_TAC [EXTENSIONAL, IN_ELIM_THM] THEN SIMP_TAC [] THEN
  ASM_MESON_TAC [])

hol_thm CARTESIAN_PRODUCT_EQ := prove
 (hol!`!k s t:K->A->bool.
        cartesian_product k s = cartesian_product k t <=>
        cartesian_product k s = {} /\ cartesian_product k t = {} \/
        !i. i IN k ==> s i = t i`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC hol!`!i. i IN k ==> (s:K->A->bool) i = t i` THEN
  ASM_REWRITE_TAC [] THENL
   [ASM_SIMP_TAC [cartesian_product, EXTENSION, IN_ELIM_THM],
    ASM_CASES_TAC hol!`cartesian_product k (t:K->A->bool) = {}` THEN
    ASM_REWRITE_TAC [] THEN
    ASM_CASES_TAC hol!`cartesian_product k (s:K->A->bool) = {}` THEN
    ASM_REWRITE_TAC [] THEN
    ASM_REWRITE_TAC [GSYM SUBSET_ANTISYM_EQ, SUBSET_CARTESIAN_PRODUCT] THEN
    ASM SET_TAC []])

hol_thm INTER_CARTESIAN_PRODUCT := prove
 (hol!`!k s t:K->A->bool.
        (cartesian_product k s) INTER (cartesian_product k t) =
        cartesian_product k (\i. s i INTER t i)`,
  REWRITE_TAC [EXTENSION, cartesian_product, IN_INTER, IN_ELIM_THM] THEN
  SET_TAC [])

hol_thm CARTESIAN_PRODUCT_UNIV := prove
 (hol!`cartesian_product (:K) (\i. (:A)) = (:K->A)`,
  REWRITE_TAC [EXTENSION, IN_UNIV, cartesian_product, IN_ELIM_THM] THEN
  REWRITE_TAC [EXTENSIONAL_UNIV])

hol_thm CARTESIAN_PRODUCT_SINGS := prove
 (hol!`!k x:K->A. EXTENSIONAL k x ==> cartesian_product k (\i. {x i}) = {x}`,
  REWRITE_TAC [cartesian_product, IN_SING] THEN
  REWRITE_TAC [EXTENSION, EXTENSIONAL, IN_ELIM_THM, IN_SING] THEN
  REWRITE_TAC [FUN_EQ_THM] THEN MESON_TAC [])

hol_thm CARTESIAN_PRODUCT_SINGS_GEN := prove
 (hol!`!k (x:K->A). cartesian_product k (\i. {x i}) = {RESTRICTION k x}`,
  REWRITE_TAC [cartesian_product, IN_SING] THEN
  REWRITE_TAC [EXTENSION, EXTENSIONAL, IN_ELIM_THM, IN_SING] THEN
  REWRITE_TAC [FUN_EQ_THM, RESTRICTION] THEN MESON_TAC [])

hol_thm IMAGE_PROJECTION_CARTESIAN_PRODUCT := prove
 (hol!`!k s:K->A->bool i.
        IMAGE (\x. x i) (cartesian_product k s) =
        if cartesian_product k s = {} then {}
        else if i IN k then s i else {ARB}`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC hol!`cartesian_product k (s:K->A->bool) = {}` THEN
  ASM_REWRITE_TAC [IMAGE_CLAUSES] THEN
  REWRITE_TAC [GSYM SUBSET_ANTISYM_EQ, SUBSET, FORALL_IN_IMAGE] THEN
  SIMP_TAC [CARTESIAN_PRODUCT, IN_ELIM_THM] THEN
  X_GEN_TAC hol!`x:A` THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC ∘
    GEN_REWRITE_RULE RAND_CONV [CARTESIAN_PRODUCT_EQ_EMPTY]) THEN
  REWRITE_TAC [SET_RULE
   hol!`~(?i. i IN k /\ s i = {}) <=> (!i. ?a. i IN k ==> a IN s i)`] THEN
  REWRITE_TAC [SKOLEM_THM, LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC hol!`z:K->A` THEN DISCH_TAC THEN
  REWRITE_TAC [IN_IMAGE, IN_ELIM_THM] THEN
  EXISTS_TAC
   hol!`\j. if j = i then x else if j IN k then (z:K->A) j else ARB` THEN
  ASM_REWRITE_TAC [] THEN ASM_SMT_TAC [IN_SING])

hol_thm FORALL_CARTESIAN_PRODUCT_ELEMENTS := prove
 (hol!`!P k s:K->A->bool.
        (!z i. z IN cartesian_product k s /\ i IN k ==> P i (z i)) <=>
        cartesian_product k s = {} \/
        (!i x. i IN k /\ x IN s i ==> P i x)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC hol!`cartesian_product k (s:K->A->bool) = {}` THEN
  ASM_REWRITE_TAC [NOT_IN_EMPTY] THEN
  REWRITE_TAC [cartesian_product, IN_ELIM_THM] THEN EQ_TAC THENL
   [DISCH_TAC, MESON_TAC []] THEN
  FIRST_ASSUM (MP_TAC ∘ GEN_REWRITE_RULE RAND_CONV
   [CARTESIAN_PRODUCT_EQ_EMPTY]) THEN
  REWRITE_TAC [SKOLEM_THM, LEFT_IMP_EXISTS_THM, SET_RULE
     hol!`~(?i. i IN k /\ s i = {}) <=> (!i. ?x. i IN k ==> x IN s i)`] THEN
  X_GEN_TAC hol!`z:K->A` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [hol!`i:K`, hol!`x:A`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC ∘ SPECL
   [hol!`\j. if j = i then x else if j IN k then (z:K->A) j else ARB`, hol!`i:K`]) THEN
  ASM_REWRITE_TAC [EXTENSIONAL, IN_ELIM_THM] THEN ASM_MESON_TAC [])

hol_thm FORALL_CARTESIAN_PRODUCT_ELEMENTS_EQ := prove
 (hol!`!P k (s:K->A->bool).
        ~(cartesian_product k s = {})
        ==> ((!i x. i IN k /\ x IN s i ==> P i x) <=>
             !z i. z IN cartesian_product k s /\ i IN k ==> P i (z i))`,
  SIMP_TAC [FORALL_CARTESIAN_PRODUCT_ELEMENTS])

hol_thm EXISTS_CARTESIAN_PRODUCT_ELEMENT := prove
 (hol!`!P k s:K->A->bool.
        (?z. z IN cartesian_product k s /\ (!i. i IN k ==> P i (z i))) <=>
        (!i. i IN k ==> ?x. x IN (s i) /\ P i x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC [CARTESIAN_PRODUCT_AS_RESTRICTIONS, EXISTS_IN_GSPEC] THEN
  SIMP_TAC [RESTRICTION] THEN MESON_TAC [])

/-! ### Product of a family of maps. -/

hol_thm product_map := new_definition
 hol!`product_map k (f:K->A->B) = \x. RESTRICTION k (\i. f i (x i))`

hol_thm PRODUCT_MAP_RESTRICTION := prove
 (hol!`!(f:K->A->B) k x.
        product_map k f (RESTRICTION k x) = RESTRICTION k (\i. f i (x i))`,
  SIMP_TAC [product_map, RESTRICTION, o_THM, FUN_EQ_THM])

hol_thm IMAGE_PRODUCT_MAP := prove
 (hol!`!(f:K->A->B) k s.
        IMAGE (product_map k f) (cartesian_product k s) =
        cartesian_product k (\i. IMAGE (f i) (s i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC [CARTESIAN_PRODUCT_AS_RESTRICTIONS] THEN
  ONCE_REWRITE_TAC [SIMPLE_IMAGE_GEN] THEN
  REWRITE_TAC [product_map, GSYM IMAGE_o, o_DEF] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC hol!`g:K->B` THEN
  REWRITE_TAC [IN_IMAGE, RESTRICTION, IN_ELIM_THM] THEN
  EQ_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC [RESTRICTION_EXTENSION] THEN
  ASM SET_TAC [])

/-! ### Disjoint union construction for a family of sets. -/

hol_thm disjoint_union := new_definition
 hol!`disjoint_union (k:K->bool) (s:K->A->bool) = { (i,x) | i IN k /\ x IN s i}`

hol_thm SUBSET_DISJOINT_UNION := prove
 (hol!`!k (s:K->A->bool) t.
        disjoint_union k s SUBSET disjoint_union k t <=>
        !i. i IN k ==> s i SUBSET t i`,
  REWRITE_TAC [SUBSET, disjoint_union, FORALL_IN_GSPEC] THEN
  REWRITE_TAC [IN_ELIM_PAIR_THM] THEN SET_TAC [])

hol_thm DISJOINT_UNION_EQ := prove
 (hol!`!k (s:K->A->bool) t.
        disjoint_union k s = disjoint_union k t <=>
        !i. i IN k ==> s i = t i`,
  REWRITE_TAC [GSYM SUBSET_ANTISYM_EQ, SUBSET_DISJOINT_UNION] THEN
  SET_TAC [])

hol_thm SUBSET_DISJOINT_UNION_EXISTS := prove
 (hol!`!k (s:K->A->bool) u.
        u SUBSET disjoint_union k s <=>
        ?t. u = disjoint_union k t /\ !i. i IN k ==> t i SUBSET s i`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC, MESON_TAC [SUBSET_DISJOINT_UNION]] THEN
  EXISTS_TAC hol!`\i. {x | (i,x) IN (u:K#A->bool)}` THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC [SUBSET, EXTENSION] THEN
  REWRITE_TAC [disjoint_union, FORALL_PAIR_THM, IN_ELIM_PAIR_THM] THEN
  SET_TAC [])

hol_thm INTER_DISJOINT_UNION := prove
 (hol!`!k s t:K->A->bool.
        (disjoint_union k s) INTER (disjoint_union k t) =
        disjoint_union k (\i. s i INTER t i)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC [EXTENSION, disjoint_union, IN_INTER, IN_ELIM_THM] THEN
  MESON_TAC [PAIR_EQ])

hol_thm UNION_DISJOINT_UNION := prove
 (hol!`!k s t:K->A->bool.
        (disjoint_union k s) UNION (disjoint_union k t) =
        disjoint_union k (\i. s i UNION t i)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC [EXTENSION, disjoint_union, IN_UNION, IN_ELIM_THM] THEN
  MESON_TAC [PAIR_EQ])

hol_thm DISJOINT_UNION_EQ_EMPTY := prove
 (hol!`!k s:K->A->bool.
        disjoint_union k s = {} <=> !i. i IN k ==> s i = {}`,
  REWRITE_TAC [EXTENSION, FORALL_PAIR_THM, disjoint_union, IN_ELIM_PAIR_THM,
              NOT_IN_EMPTY] THEN
  SET_TAC [])

hol_thm DISJOINT_DISJOINT_UNION := prove
 (hol!`!k s t:K->A->bool.
        DISJOINT (disjoint_union k s) (disjoint_union k t) =
        !i. i IN k ==> DISJOINT (s i) (t i)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC [DISJOINT, INTER_DISJOINT_UNION, DISJOINT_UNION_EQ_EMPTY])

/-! ### Cardinality of functions with bounded domain (support) and range. -/

hol_thm HAS_SIZE_FUNSPACE := prove
 (hol!`!d n t:B->bool m s:A->bool.
        s HAS_SIZE m /\ t HAS_SIZE n
        ==> {f | (!x. x IN s ==> f(x) IN t) /\ (!x. ~(x IN s) ==> (f x = d))}
            HAS_SIZE (n EXP m)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC [HAS_SIZE_CLAUSES] THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [NOT_IN_EMPTY, EXP] THEN
    CONV_TAC HAS_SIZE_CONV THEN EXISTS_TAC hol!`(\x. d):A->B` THEN
    REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_SING] THEN REWRITE_TAC [FUN_EQ_THM],
    REWRITE_TAC [LEFT_IMP_EXISTS_THM, LEFT_AND_EXISTS_THM]] THEN
  MAP_EVERY X_GEN_TAC [hol!`s0:A->bool`, hol!`a:A`, hol!`s:A->bool`] THEN
  STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC ∘ SPEC hol!`s:A->bool`) THEN
  ASM_REWRITE_TAC [] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   hol!`{f:A->B | (!x. x IN a INSERT s ==> f x IN t) /\
              (!x. ~(x IN a INSERT s) ==> (f x = d))} =
    IMAGE (\(b,g) x. if x = a then b else g(x))
          {b,g | b IN t /\
                 g IN {f | (!x. x IN s ==> f x IN t) /\
                           (!x. ~(x IN s) ==> (f x = d))}}`
  SUBST1_TAC THENL
   [REWRITE_TAC [EXTENSION, IN_IMAGE, FORALL_PAIR_THM, IN_ELIM_THM,
                EXISTS_PAIR_THM] THEN
    REWRITE_TAC [PAIR_EQ, CONJ_ASSOC, ONCE_REWRITE_RULE [CONJ_SYM]
     UNWIND_THM1] THEN
    X_GEN_TAC hol!`f:A->B` THEN REWRITE_TAC [IN_INSERT] THEN EQ_TAC THENL
     [STRIP_TAC THEN MAP_EVERY EXISTS_TAC
       [hol!`(f:A->B) a`, hol!`\x. if x IN s then (f:A->B) x else d`] THEN
      REWRITE_TAC [FUN_EQ_THM] THEN ASM_SMT_TAC [],
      DISCH_THEN (X_CHOOSE_THEN hol!`b:B` (X_CHOOSE_THEN hol!`g:A->B`
        STRIP_ASSUME_TAC)) THEN
      ASM_REWRITE_TAC [] THEN ASM_SMT_TAC []],
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN ASM_SIMP_TAC [EXP, HAS_SIZE_PRODUCT] THEN
  REWRITE_TAC [FORALL_PAIR_THM, IN_ELIM_THM, PAIR_EQ, CONJ_ASSOC] THEN
  REWRITE_TAC [ONCE_REWRITE_RULE [CONJ_SYM] UNWIND_THM1] THEN
  CONV_TAC (ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC [FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_X_ASSUM (MP_TAC ∘ SPEC hol!`a:A`) THEN REWRITE_TAC [],
    X_GEN_TAC hol!`x:A` THEN FIRST_X_ASSUM (MP_TAC ∘ SPEC hol!`x:A`) THEN
    ASM_SMT_TAC []])

hol_thm CARD_FUNSPACE := prove
 (hol!`!s t. FINITE s /\ FINITE t
         ==> (CARD {f:A->B | (!x. x IN s ==> f(x) IN t) /\
                             (!x. ~(x IN s) ==> (f x = d))} =
             (CARD t) EXP (CARD s))`,
  MESON_TAC [HAS_SIZE_FUNSPACE, HAS_SIZE])

hol_thm FINITE_FUNSPACE := prove
 (hol!`!s t. FINITE s /\ FINITE t
         ==> FINITE {f:A->B | (!x. x IN s ==> f(x) IN t) /\
                              (!x. ~(x IN s) ==> (f x = d))}`,
  MESON_TAC [HAS_SIZE_FUNSPACE, HAS_SIZE])

hol_thm HAS_SIZE_FUNSPACE_UNIV := prove
 (hol!`!m n. (:A) HAS_SIZE m /\ (:B) HAS_SIZE n ==> (:A->B) HAS_SIZE (n EXP m)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (MP_TAC ∘ MATCH_MP HAS_SIZE_FUNSPACE) THEN
  REWRITE_TAC [IN_UNIV, UNIV_GSPEC])

hol_thm CARD_FUNSPACE_UNIV := prove
 (hol!`FINITE(:A) /\ FINITE(:B) ==> CARD(:A->B) = CARD(:B) EXP CARD(:A)`,
  SMT_TAC [HAS_SIZE, HAS_SIZE_FUNSPACE_UNIV])

hol_thm FINITE_FUNSPACE_UNIV := prove
 (hol!`FINITE(:A) /\ FINITE(:B) ==> FINITE(:A->B)`,
  MESON_TAC [HAS_SIZE_FUNSPACE_UNIV, HAS_SIZE])

/-! ### Cardinality of type bool. -/

hol_thm HAS_SIZE_BOOL := prove
 (hol!`(:bool) HAS_SIZE 2`,
  SUBGOAL_THEN hol!`(:bool) = {F,T}` SUBST1_TAC THENL
   [REWRITE_TAC [EXTENSION, IN_UNIV, IN_INSERT] THEN CONV_TAC TAUT,
    SIMP_TAC [HAS_SIZE, CARD_CLAUSES, FINITE_INSERT, FINITE_EMPTY, ARITH,
             IN_SING, NOT_IN_EMPTY]])

hol_thm CARD_BOOL := prove
 (hol!`CARD(:bool) = 2`,
  MESON_TAC [HAS_SIZE_BOOL, HAS_SIZE])

hol_thm FINITE_BOOL := prove
 (hol!`FINITE(:bool)`,
  MESON_TAC [HAS_SIZE_BOOL, HAS_SIZE])

/-! ### Hence cardinality of powerset. -/

hol_thm HAS_SIZE_POWERSET := prove
 (hol!`!(s:A->bool) n. s HAS_SIZE n ==> {t | t SUBSET s} HAS_SIZE (2 EXP n)`,
  REPEAT STRIP_TAC THEN SUBGOAL_THEN
   hol!`{t | t SUBSET s} =
    {f | (!x:A. x IN s ==> f(x) IN UNIV) /\ (!x. ~(x IN s) ==> (f x = F))}`
  SUBST1_TAC THENL
   [REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_UNIV, SUBSET, IN, CONTRAPOS_THM],
    MATCH_MP_TAC HAS_SIZE_FUNSPACE THEN ASM_REWRITE_TAC [] THEN
    CONV_TAC HAS_SIZE_CONV THEN MAP_EVERY EXISTS_TAC [hol!`T`, hol!`F`] THEN
    REWRITE_TAC [EXTENSION, IN_UNIV, IN_INSERT, NOT_IN_EMPTY] THEN
    CONV_TAC TAUT])

hol_thm CARD_POWERSET := prove
 (hol!`!s:A->bool. FINITE s ==> (CARD {t | t SUBSET s} = 2 EXP (CARD s))`,
  MESON_TAC [HAS_SIZE_POWERSET, HAS_SIZE])

hol_thm FINITE_POWERSET := prove
 (hol!`!s:A->bool. FINITE s ==> FINITE {t | t SUBSET s}`,
  MESON_TAC [HAS_SIZE_POWERSET, HAS_SIZE])

hol_thm FINITE_POWERSET_EQ := prove
 (hol!`!s:A->bool. FINITE {t | t SUBSET s} <=> FINITE s`,
  GEN_TAC THEN EQ_TAC THEN REWRITE_TAC [FINITE_POWERSET] THEN DISCH_TAC THEN
  SUBGOAL_THEN hol!`FINITE(IMAGE (\x:A. {x}) s)` MP_TAC THENL
   [FIRST_X_ASSUM (MATCH_MP_TAC ∘ MATCH_MP (REWRITE_RULE [IMP_CONJ]
        FINITE_SUBSET)) THEN
    SIMP_TAC [SUBSET, FORALL_IN_IMAGE, IN_ELIM_THM, IN_SING],
    MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC FINITE_IMAGE_INJ_EQ THEN
    SET_TAC []])

hol_thm FINITE_RESTRICTED_SUBSETS := prove
 (hol!`!P s:A->bool. FINITE s ==> FINITE {t | t SUBSET s /\ P t}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC hol!`{t:A->bool | t SUBSET s}` THEN
  ASM_SIMP_TAC [FINITE_POWERSET] THEN SET_TAC [])

hol_thm FINITE_UNIONS := prove
 (hol!`!s:(A->bool)->bool.
        FINITE(UNIONS s) <=> FINITE s /\ (!t. t IN s ==> FINITE t)`,
  GEN_TAC THEN ASM_CASES_TAC hol!`FINITE(s:(A->bool)->bool)` THEN
  ASM_SIMP_TAC [FINITE_FINITE_UNIONS] THEN
  DISCH_THEN (MP_TAC ∘ MATCH_MP FINITE_POWERSET) THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC [CONTRAPOS_THM] THEN
  MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] FINITE_SUBSET) THEN SET_TAC [])

hol_thm FINITE_CARD_LE_UNIONS := prove
 (hol!`!s (t:A->B->bool) m n.
        (!x. x IN s ==> FINITE(t x) /\ CARD(t x) <= n) /\
        FINITE s /\ CARD s <= m
        ==> FINITE(UNIONS {t x | x IN s}) /\
            CARD(UNIONS {t x | x IN s}) <= m * n`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC [FINITE_UNIONS, FORALL_IN_GSPEC, FINITE_IMAGE, SIMPLE_IMAGE] THEN
  TRANS_TAC LE_TRANS hol!`CARD(s:A->bool) * n` THEN
  ASM_REWRITE_TAC [GSYM SIMPLE_IMAGE, LE_MULT_RCANCEL] THEN
  MATCH_MP_TAC CARD_UNIONS_LE THEN ASM_REWRITE_TAC [HAS_SIZE])

hol_thm POWERSET_CLAUSES := prove
 (hol!`{s:A->bool | s SUBSET {}} = {{}} /\
   (!a:A t. {s | s SUBSET (a INSERT t)} =
            {s | s SUBSET t} UNION IMAGE (\s. a INSERT s) {s | s SUBSET t})`,
  REWRITE_TAC [SUBSET_INSERT_DELETE, SUBSET_EMPTY, SING_GSPEC] THEN
  MAP_EVERY X_GEN_TAC [hol!`a:A`, hol!`t:A->bool`] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN REWRITE_TAC [UNION_SUBSET] THEN
  ONCE_REWRITE_TAC [SUBSET] THEN
  REWRITE_TAC [FORALL_IN_IMAGE, FORALL_IN_GSPEC] THEN
  REWRITE_TAC [IN_ELIM_THM, IN_UNION, IN_IMAGE] THEN
  CONJ_TAC THENL [ALL_TAC, SET_TAC []] THEN
  X_GEN_TAC hol!`s:A->bool` THEN
  ASM_CASES_TAC hol!`(a:A) IN s` THENL [ALL_TAC, ASM SET_TAC []] THEN
  STRIP_TAC THEN DISJ2_TAC THEN EXISTS_TAC hol!`s DELETE (a:A)` THEN
  ASM SET_TAC [])

hol_thm FINITE_IMAGE_INFINITE := prove
 (hol!`!f:A->B s.
        INFINITE s /\ FINITE(IMAGE f s)
        ==> ?a. a IN s /\ INFINITE {x | x IN s /\ f x = f a}`,
  REPEAT GEN_TAC THEN REWRITE_TAC [IMP_CONJ_ALT] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC [NOT_EXISTS_THM, INFINITE, TAUT hol!`~(p /\ q) <=> p ==> ~q`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN hol!`s = UNIONS {{x | x IN s /\ (f:A->B) x = y} |y| y IN IMAGE f s}`
  SUBST1_TAC THENL [REWRITE_TAC [UNIONS_GSPEC] THEN SET_TAC [], ALL_TAC] THEN
  ASM_SIMP_TAC [FINITE_UNIONS, SIMPLE_IMAGE, FINITE_IMAGE, FORALL_IN_IMAGE])

hol_thm FINITE_RESTRICTED_POWERSET := prove
 (hol!`!(s:A->bool) n.
        FINITE {t | t SUBSET s /\ t HAS_SIZE n} <=>
        FINITE s \/ n = 0`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC hol!`n = 0` THEN ASM_REWRITE_TAC [] THENL
   [REWRITE_TAC [HAS_SIZE_0, SET_RULE hol!`t SUBSET s /\ t = {} <=> t = {}`] THEN
    REWRITE_TAC [SING_GSPEC, FINITE_SING],
    ASM_CASES_TAC hol!`FINITE(s:A->bool)` THEN ASM_REWRITE_TAC [] THENL
     [ONCE_REWRITE_TAC [SET_RULE
       hol!`{x | P x /\ Q x} = {x | x IN {y | P y} /\ Q x}`] THEN
      ASM_SIMP_TAC [FINITE_RESTRICT, FINITE_POWERSET],
      DISCH_TAC THEN SUBGOAL_THEN hol!`FINITE(s:A->bool)`
      MP_TAC THENL [ALL_TAC, ASM_REWRITE_TAC []] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC hol!`UNIONS {t:A->bool | t SUBSET s /\ t HAS_SIZE n}` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC [FINITE_UNIONS, FORALL_IN_GSPEC] THEN SIMP_TAC [HAS_SIZE],
        GEN_REWRITE_TAC I [SUBSET] THEN X_GEN_TAC hol!`x:A` THEN DISCH_TAC THEN
        REWRITE_TAC [UNIONS_GSPEC, IN_ELIM_THM] THEN
        ONCE_REWRITE_TAC [SET_RULE hol!`P /\ x IN t <=> {x} SUBSET t /\ P`] THEN
        MATCH_MP_TAC CHOOSE_SUBSET_BETWEEN THEN
        ASM_REWRITE_TAC [SING_SUBSET, FINITE_SING, CARD_SING] THEN
        ASM_SIMP_TAC [LE_1]]]])

hol_thm FINITE_RESTRICTED_FUNSPACE := prove
 (hol!`!s:A->bool t:B->bool k.
        FINITE s /\ FINITE t
        ==> FINITE {f | IMAGE f s SUBSET t /\ {x | ~(f x = k x)} SUBSET s}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   hol!`IMAGE (\u:(A#B)->bool x. if ?y. (x,y) IN u then @y. (x,y) IN u else k x)
          {u | u SUBSET (s CROSS t)}` THEN
  ASM_SIMP_TAC [FINITE_POWERSET, FINITE_CROSS, FINITE_IMAGE] THEN
  GEN_REWRITE_TAC I [SUBSET] THEN REWRITE_TAC [FORALL_IN_GSPEC] THEN
  X_GEN_TAC hol!`f:A->B` THEN STRIP_TAC THEN
  REWRITE_TAC [IN_IMAGE, IN_ELIM_THM] THEN
  EXISTS_TAC hol!`IMAGE (\x. x,(f:A->B) x) {x | ~(f x = k x)}` THEN
  ASM_SIMP_TAC [FINITE_IMAGE] THEN CONJ_TAC THENL
   [ALL_TAC,
    REWRITE_TAC [SUBSET, FORALL_IN_IMAGE, IN_ELIM_THM, IN_CROSS] THEN
    ASM SET_TAC []] THEN
  REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC hol!`x:A` THEN
  REWRITE_TAC [IN_IMAGE, IN_ELIM_THM, PAIR_EQ] THEN
  REWRITE_TAC [GSYM CONJ_ASSOC, UNWIND_THM1, UNWIND_THM2] THEN
  ASM_CASES_TAC hol!`(f:A->B) x = k x` THEN ASM_REWRITE_TAC [])

hol_thm FINITE_CARTESIAN_PRODUCT_FINITE := prove
 (hol!`!(k:K->bool) (s:K->A->bool).
        FINITE k /\ (!i. i IN k ==> FINITE(s i))
        ==> FINITE(cartesian_product k s)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC hol!`{f:K->A | (!i. i IN k ==> f i IN UNIONS(IMAGE s k)) /\
                        (!i. ~(i IN k) ==> f i = ARB)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_FUNSPACE THEN
    ASM_SIMP_TAC [FINITE_UNIONS, FINITE_IMAGE, FORALL_IN_IMAGE],
    REWRITE_TAC [SUBSET, IN_CARTESIAN_PRODUCT, IN_ELIM_THM, IN_UNIONS,
                EXISTS_IN_IMAGE, EXTENSIONAL, IN_ELIM_THM] THEN
    MESON_TAC []])

/-! ### Set of numbers is infinite. -/

hol_thm NUMSEG_CLAUSES_LT := prove
 (hol!`{i | i < 0} = {} /\
   (!k. {i | i < SUC k} = k INSERT {i | i < k})`,
  REWRITE_TAC [LT] THEN SET_TAC [])

hol_thm HAS_SIZE_NUMSEG_LT := prove
 (hol!`!n. {m | m < n} HAS_SIZE n`,
  REWRITE_TAC [HAS_SIZE] THEN INDUCT_TAC THEN
  ASM_SIMP_TAC [NUMSEG_CLAUSES_LT, FINITE_EMPTY, CARD_CLAUSES, FINITE_INSERT,
               IN_ELIM_THM, LT_REFL])

hol_thm CARD_NUMSEG_LT := prove
 (hol!`!n. CARD {m | m < n} = n`,
  REWRITE_TAC [REWRITE_RULE [HAS_SIZE] HAS_SIZE_NUMSEG_LT])

hol_thm FINITE_NUMSEG_LT := prove
 (hol!`!n:num. FINITE {m | m < n}`,
  REWRITE_TAC [REWRITE_RULE [HAS_SIZE] HAS_SIZE_NUMSEG_LT])

hol_thm NUMSEG_CLAUSES_LE := prove
 (hol!`{i | i <= 0} = {0} /\
   (!k. {i | i <= SUC k} = SUC k INSERT {i | i <= k})`,
  REWRITE_TAC [LE] THEN SET_TAC [])

hol_thm HAS_SIZE_NUMSEG_LE := prove
 (hol!`!n. {m | m <= n} HAS_SIZE (n + 1)`,
  REWRITE_TAC [GSYM LT_SUC_LE, HAS_SIZE_NUMSEG_LT, ADD1])

hol_thm FINITE_NUMSEG_LE := prove
 (hol!`!n. FINITE {m | m <= n}`,
  REWRITE_TAC [REWRITE_RULE [HAS_SIZE] HAS_SIZE_NUMSEG_LE])

hol_thm CARD_NUMSEG_LE := prove
 (hol!`!n. CARD {m | m <= n} = n + 1`,
  REWRITE_TAC [REWRITE_RULE [HAS_SIZE] HAS_SIZE_NUMSEG_LE])

hol_thm num_FINITE := prove
 (hol!`!s:num->bool. FINITE s <=> ?a. !x. x IN s ==> x <= a`,
  GEN_TAC THEN EQ_TAC THENL
   [SPEC_TAC (hol!`s:num->bool`, hol!`s:num->bool`) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    REWRITE_TAC [IN_INSERT, NOT_IN_EMPTY] THEN SMT_TAC [LE_CASES, LE_TRANS],
    DISCH_THEN (X_CHOOSE_TAC hol!`n:num`) THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC hol!`{m:num | m <= n}` THEN REWRITE_TAC [FINITE_NUMSEG_LE] THEN
    ASM_SIMP_TAC [SUBSET, IN_ELIM_THM]])

hol_thm num_FINITE_AVOID := prove
 (hol!`!s:num->bool. FINITE(s) ==> ?a. ~(a IN s)`,
  MESON_TAC [num_FINITE, LT, NOT_LT])

hol_thm num_INFINITE_EQ := prove
 (hol!`!s:num->bool. INFINITE s <=> !N. ?n. N <= n /\ n IN s`,
  GEN_TAC THEN REWRITE_TAC [INFINITE, num_FINITE] THEN
  MESON_TAC [NOT_LE, LT_IMP_LE, LE_SUC_LT])

hol_thm num_INFINITE := prove
 (hol!`INFINITE(:num)`,
  REWRITE_TAC [INFINITE] THEN MESON_TAC [num_FINITE_AVOID, IN_UNIV])

/-! ### Set of strings is infinite. -/

hol_thm string_INFINITE := prove
 (hol!`INFINITE(:string)`,
  MP_TAC num_INFINITE THEN REWRITE_TAC [INFINITE, CONTRAPOS_THM] THEN
  DISCH_THEN (MP_TAC ∘ ISPEC hol!`LENGTH:string->num` ∘ MATCH_MP FINITE_IMAGE) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC [EXTENSION, IN_UNIV, IN_IMAGE] THEN MESON_TAC [LENGTH_REPLICATE])

/-! ### Non-trivial intervals of reals are infinite. -/

hol_thm FINITE_REAL_INTERVAL := prove
 (hol!`(!a. ~FINITE {x:real | a < x}) /\
   (!a. ~FINITE {x:real | a <= x}) /\
   (!b. ~FINITE {x:real | x < b}) /\
   (!b. ~FINITE {x:real | x <= b}) /\
   (!a b. FINITE {x:real | a < x /\ x < b} <=> b <= a) /\
   (!a b. FINITE {x:real | a <= x /\ x < b} <=> b <= a) /\
   (!a b. FINITE {x:real | a < x /\ x <= b} <=> b <= a) /\
   (!a b. FINITE {x:real | a <= x /\ x <= b} <=> b <= a)`,
  SUBGOAL_THEN hol!`!a b. FINITE {x:real | a < x /\ x < b} <=> b <= a`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC [GSYM REAL_NOT_LT] THEN
    ASM_CASES_TAC hol!`a:real < b` THEN
    ASM_SIMP_TAC [REAL_ARITH hol!`~(a:real < b) ==> ~(a < x /\ x < b)`] THEN
    REWRITE_TAC [EMPTY_GSPEC, FINITE_EMPTY] THEN
    DISCH_THEN (MP_TAC ∘ MATCH_MP (REWRITE_RULE [IMP_CONJ] FINITE_SUBSET)) THEN
    DISCH_THEN (MP_TAC ∘ SPEC hol!`IMAGE (\n. a + (b - a) / (&n + &2)) (:num)`) THEN
    REWRITE_TAC [SUBSET, FORALL_IN_IMAGE, IN_UNIV, IN_ELIM_THM] THEN
    SIMP_TAC [REAL_LT_ADDR, REAL_ARITH hol!`a + x / y < b <=> x / y < b - a`] THEN
    ASM_SIMP_TAC [REAL_LT_DIV, REAL_SUB_LT, REAL_LT_LDIV_EQ, NOT_IMP,
                 REAL_ARITH hol!`&0:real < &n + &2`] THEN
    REWRITE_TAC [REAL_ARITH hol!`x:real < x * (n + &2) <=> &0 < x * (n + &1)`] THEN
    ASM_SIMP_TAC [REAL_SUB_LT, REAL_LT_MUL, REAL_ARITH hol!`&0:real < &n + &1`] THEN
    MP_TAC num_INFINITE THEN REWRITE_TAC [INFINITE] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC FINITE_IMAGE_INJ_EQ THEN
    ASM_SIMP_TAC [REAL_OF_NUM_EQ, REAL_FIELD
     hol!`a < b ==> (a + (b - a) / (&n + &2) = a + (b - a) / (&m + &2) <=>
                 &n:real = &m)`],
    ALL_TAC] THEN
  ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [DISCH_THEN (MP_TAC ∘ SPEC hol!`{x:real | a < x /\ x < a + &1}` ∘
        MATCH_MP (REWRITE_RULE [IMP_CONJ] FINITE_SUBSET)) THEN
    ASM_REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN REAL_ARITH_TAC,
    DISCH_THEN (MP_TAC ∘ SPEC hol!`{x:real | a < x /\ x < a + &1}` ∘
        MATCH_MP (REWRITE_RULE [IMP_CONJ] FINITE_SUBSET)) THEN
    ASM_REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN REAL_ARITH_TAC,
    DISCH_THEN (MP_TAC ∘ SPEC hol!`{x:real | b - &1 < x /\ x < b}` ∘
        MATCH_MP (REWRITE_RULE [IMP_CONJ] FINITE_SUBSET)) THEN
    ASM_REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN REAL_ARITH_TAC,
    DISCH_THEN (MP_TAC ∘ SPEC hol!`{x:real | b - &1 < x /\ x < b}` ∘
        MATCH_MP (REWRITE_RULE [IMP_CONJ] FINITE_SUBSET)) THEN
    ASM_REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN REAL_ARITH_TAC,
    REWRITE_TAC [REAL_ARITH
     hol!`a:real <= x /\ x < b <=> (a < x /\ x < b) \/ ~(b <= a) /\ x = a`],
    REWRITE_TAC [REAL_ARITH
     hol!`a:real < x /\ x <= b <=> (a < x /\ x < b) \/ ~(b <= a) /\ x = b`],
    ASM_CASES_TAC hol!`b:real = a` THEN
    ASM_SIMP_TAC [REAL_LE_ANTISYM, REAL_LE_REFL, SING_GSPEC, FINITE_SING] THEN
    ASM_SIMP_TAC [REAL_ARITH
     hol!`~(b:real = a) ==>
        (a <= x /\ x <= b <=> (a < x /\ x < b) \/ ~(b <= a) /\ x = a \/
        ~(b <= a) /\ x = b)`]] THEN
  ASM_REWRITE_TAC [FINITE_UNION, SET_RULE
   hol!`{x | p x \/ q x} = {x | p x} UNION {x | q x}`] THEN
  ASM_CASES_TAC hol!`b:real <= a` THEN
  ASM_REWRITE_TAC [EMPTY_GSPEC, FINITE_EMPTY])

hol_thm real_INFINITE := prove
 (hol!`INFINITE(:real)`,
  REWRITE_TAC [INFINITE] THEN
  DISCH_THEN (MP_TAC ∘ SPEC hol!`{x:real | &0 <= x}` ∘
        MATCH_MP (REWRITE_RULE [IMP_CONJ] FINITE_SUBSET)) THEN
  REWRITE_TAC [FINITE_REAL_INTERVAL, SUBSET_UNIV])

/-! ### Indexing of finite sets and enumeration of subsets of N in order. -/

hol_thm HAS_SIZE_INDEX := prove
 (hol!`!s n. s HAS_SIZE n
         ==> ?f:num->A. (!m. m < n ==> f(m) IN s) /\
                        (!x. x IN s ==> ?!m. m < n /\ (f m = x))`,
  ONCE_REWRITE_TAC [SWAP_FORALL_THM] THEN INDUCT_TAC THEN
  SIMP_TAC [HAS_SIZE_0, HAS_SIZE_SUC, LT, NOT_IN_EMPTY] THEN
  X_GEN_TAC hol!`s:A->bool` THEN REWRITE_TAC [EXTENSION, NOT_IN_EMPTY] THEN
  REWRITE_TAC [NOT_FORALL_THM] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC hol!`a:A`) (MP_TAC ∘ SPEC hol!`a:A`)) THEN
  ASM_REWRITE_TAC [] THEN DISCH_TAC THEN
  FIRST_X_ASSUM (MP_TAC ∘ SPEC hol!`s DELETE (a:A)`) THEN ASM_REWRITE_TAC [] THEN
  DISCH_THEN (X_CHOOSE_THEN hol!`f:num->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC hol!`\m:num. if m < n then f(m) else a:A` THEN CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC [] THEN COND_CASES_TAC THEN
    ASM_MESON_TAC [IN_DELETE], ALL_TAC] THEN
  X_GEN_TAC hol!`x:A` THEN DISCH_TAC THEN ASM_REWRITE_TAC [] THEN
  FIRST_X_ASSUM (MP_TAC ∘ SPEC hol!`x:A`) THEN
  ASM_REWRITE_TAC [IN_DELETE] THEN
  CONV_TAC (ONCE_DEPTH_CONV COND_ELIM_CONV) THEN
  ASM_CASES_TAC hol!`a:A = x` THEN ASM_SIMP_TAC [] THEN
  ASM_SMT_TAC [LT_REFL, IN_DELETE])

hol_thm INFINITE_ENUMERATE := prove
 (hol!`!s:num->bool.
       INFINITE s
       ==> ?r:num->num. (!m n. m < n ==> r(m) < r(n)) /\
                        IMAGE r (:num) = s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN hol!`!n:num. ?x. n <= x /\ x IN s` MP_TAC THENL
   [ASM_MESON_TAC [INFINITE, num_FINITE, LT_IMP_LE, NOT_LE],
    GEN_REWRITE_TAC (LAND_CONV ∘ BINDER_CONV) [num_WOP]] THEN
  REWRITE_TAC [SKOLEM_THM, LEFT_IMP_EXISTS_THM, FORALL_AND_THM] THEN
  REWRITE_TAC [TAUT hol!`p ==> ~(q /\ r) <=> q /\ p ==> ~r`] THEN
  X_GEN_TAC hol!`next:num->num` THEN STRIP_TAC THEN
  (MP_TAC ∘ prove_recursive_functions_exist num_RECURSION)
   hol!`(f(0) = next 0) /\ (!n. f(SUC n) = next(f n + 1))` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC hol!`r:num->num` THEN STRIP_TAC THEN
  MATCH_MP_TAC (TAUT hol!`p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC [LT] THEN
    ASM_MESON_TAC [ARITH_RULE hol!`m <= n /\ n + 1 <= p ==> m < p`, LE_LT],
    DISCH_TAC] THEN
  ASM_REWRITE_TAC [GSYM SUBSET_ANTISYM_EQ, FORALL_IN_IMAGE, SUBSET] THEN
  REWRITE_TAC [IN_IMAGE, IN_UNIV] THEN CONJ_TAC THENL
   [INDUCT_TAC THEN ASM_MESON_TAC [], ALL_TAC] THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC hol!`n:num` THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC hol!`?m:num. m < n /\ m IN s` THENL
   [MP_TAC (SPEC hol!`\m:num. m < n /\ m IN s` num_MAX) THEN
    ASM_REWRITE_TAC [] THEN MATCH_MP_TAC (TAUT
     hol!`p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL [MESON_TAC [LT_IMP_LE], ALL_TAC] THEN
    DISCH_THEN (X_CHOOSE_THEN hol!`p:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN hol!`?q. p = (r:num->num) q` (CHOOSE_THEN SUBST_ALL_TAC) THENL
     [ASM_MESON_TAC [], EXISTS_TAC hol!`SUC q`] THEN
    ASM_REWRITE_TAC [GSYM LE_ANTISYM, GSYM NOT_LT] THEN
    ASM_MESON_TAC [NOT_LE, ARITH_RULE hol!`r < p <=> r + 1 <= p`],
    EXISTS_TAC hol!`0` THEN ASM_REWRITE_TAC [GSYM LE_ANTISYM, GSYM NOT_LT] THEN
    ASM_MESON_TAC [LE_0]])

hol_thm INFINITE_ENUMERATE_EQ := prove
 (hol!`!s:num->bool.
     INFINITE s <=> ?r. (!m n:num. m < n ==> r m < r n) /\ IMAGE r (:num) = s`,
  GEN_TAC THEN EQ_TAC THEN REWRITE_TAC [INFINITE_ENUMERATE] THEN
  DISCH_THEN (X_CHOOSE_THEN hol!`r:num->num` (STRIP_ASSUME_TAC ∘ GSYM)) THEN
  ASM_REWRITE_TAC [] THEN MATCH_MP_TAC INFINITE_IMAGE THEN
  REWRITE_TAC [num_INFINITE, IN_UNIV] THEN
  MATCH_MP_TAC WLOG_LT THEN ASM_MESON_TAC [LT_REFL])

hol_thm INFINITE_ENUMERATE_SUBSET := prove
 (hol!`!s. INFINITE s <=>
       ?f:num->A. (!x. f x IN s) /\ (!x y. f x = f y ==> x = y)`,
  GEN_TAC THEN EQ_TAC THEN STRIP_TAC THENL
   [SUBGOAL_THEN hol!`?f:num->A. !n. f n IN s /\ !m. m < n ==> ~(f m = f n)`
    MP_TAC THENL
     [MATCH_MP_TAC (MATCH_MP WF_REC_EXISTS WF_num) THEN SIMP_TAC [] THEN
      MAP_EVERY X_GEN_TAC [hol!`f:num->A`, hol!`n:num`] THEN STRIP_TAC THEN
      FIRST_ASSUM (MP_TAC ∘ SPEC hol!`IMAGE (f:num->A) {m | m < n}` ∘
        MATCH_MP (REWRITE_RULE [IMP_CONJ] INFINITE_DIFF_FINITE)) THEN
      SIMP_TAC [FINITE_IMAGE, FINITE_NUMSEG_LT] THEN
      DISCH_THEN (MP_TAC ∘ MATCH_MP INFINITE_NONEMPTY) THEN SET_TAC [],
      MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC [] THEN MATCH_MP_TAC WLOG_LT THEN ASM SET_TAC []],
     MATCH_MP_TAC INFINITE_SUPERSET THEN
     EXISTS_TAC hol!`IMAGE (f:num->A) (:num)` THEN
     ASM_REWRITE_TAC [SUBSET, FORALL_IN_IMAGE] THEN
     ASM_MESON_TAC [INFINITE_IMAGE_INJ, num_INFINITE]])

/-! ### A weakly increasing chain of sets with k strict steps contains a strict
chain of length k with the same values; hence a bound for the length of a
pair of weakly increasing chains, one of which increases strictly at each
step. -/

hol_thm WEAK_CHAIN_STRICT_SUBCHAIN := prove
 (hol!`!(c:num->A->bool) m.
        (!i. i < m ==> c i SUBSET c(SUC i))
        ==> ?d. d 0 = c 0 /\
                d(CARD {i | i < m /\ ~(c i = c(SUC i))}) = c m /\
                (!i. i <= CARD {i | i < m /\ ~(c i = c(SUC i))}
                     ==> ?j. j <= m /\ d i = c j) /\
                (!i. i < CARD {i | i < m /\ ~(c i = c(SUC i))}
                     ==> d i PSUBSET d(SUC i))`,
  GEN_TAC THEN INDUCT_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC hol!`c:num->A->bool` THEN
    REWRITE_TAC [LT, EMPTY_GSPEC, CARD_CLAUSES, LE] THEN MESON_TAC [],
    ALL_TAC] THEN
  DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC ∘ fun th => do let th ← th; check (is_imp ∘ concl) th) THEN
  ANTS_TAC THENL
   [X_GEN_TAC hol!`i:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_ARITH_TAC,
    ALL_TAC] THEN
  ABBREV_TAC hol!`k = CARD {i | i < m /\ ~((c:num->A->bool) i = c(SUC i))}` THEN
  DISCH_THEN (X_CHOOSE_THEN hol!`d:num->A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN hol!`FINITE {i | i < m /\ ~((c:num->A->bool) i = c(SUC i))}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC hol!`{i:num | i < m}` THEN
    REWRITE_TAC [FINITE_NUMSEG_LT] THEN SET_TAC [],
    ALL_TAC] THEN
  ASM_CASES_TAC hol!`(c:num->A->bool) m = c(SUC m)` THENL
   [SUBGOAL_THEN
     hol!`{i | i < SUC m /\ ~((c:num->A->bool) i = c(SUC i))} =
      {i | i < m /\ ~(c i = c(SUC i))}`
    SUBST1_TAC THENL
     [REWRITE_TAC [EXTENSION, IN_ELIM_THM, LT] THEN ASM_SMT_TAC [],
      ASM_REWRITE_TAC []] THEN
    EXISTS_TAC hol!`d:num->A->bool` THEN ASM_REWRITE_TAC [] THEN
    UNDISCH_TAC
     hol!`!i. i <= k
          ==> ?j. j <= m /\ (d:num->A->bool) i = (c:num->A->bool) j` THEN
    MESON_TAC [ARITH_RULE hol!`j <= m ==> j <= SUC m`],
    ALL_TAC] THEN
  SUBGOAL_THEN
   hol!`{i | i < SUC m /\ ~((c:num->A->bool) i = c(SUC i))} =
    m INSERT {i | i < m /\ ~(c i = c(SUC i))}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC [IN_ELIM_THM, IN_INSERT, LT] THEN
    X_GEN_TAC hol!`i:num` THEN ASM_CASES_TAC hol!`i:num = m` THEN ASM_REWRITE_TAC [],
    ALL_TAC] THEN
  ASM_SIMP_TAC [CARD_CLAUSES, IN_ELIM_THM, LT_REFL] THEN
  EXISTS_TAC
   hol!`\i. if i <= k then (d:num->A->bool) i else c(SUC m)` THEN
  REWRITE_TAC [LE_0, ARITH_RULE hol!`~(SUC k <= k)`] THEN ASM_REWRITE_TAC [] THEN
  CONJ_TAC THENL
   [X_GEN_TAC hol!`i:num` THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [UNDISCH_TAC
       hol!`!i. i <= k
            ==> ?j. j <= m /\ (d:num->A->bool) i = (c:num->A->bool) j` THEN
      DISCH_THEN (MP_TAC ∘ SPEC hol!`i:num`) THEN ASM_REWRITE_TAC [] THEN
      MESON_TAC [ARITH_RULE hol!`j <= m ==> j <= SUC m`],
      EXISTS_TAC hol!`SUC m` THEN REWRITE_TAC [LE_REFL]],
    X_GEN_TAC hol!`i:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC hol!`SUC i <= k` THEN ASM_REWRITE_TAC [] THENL
     [SUBGOAL_THEN hol!`i:num <= k` (fun th => REWRITE_TAC [th]) THENL
       [ASM_ARITH_TAC, FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC],
      ALL_TAC] THEN
    SUBGOAL_THEN hol!`i:num = k` SUBST1_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN
    ASM_REWRITE_TAC [LE_REFL, PSUBSET] THEN
    UNDISCH_TAC hol!`!i. i < SUC m ==> (c:num->A->bool) i SUBSET c(SUC i)` THEN
    DISCH_THEN (MP_TAC ∘ SPEC hol!`m:num`) THEN
    REWRITE_TAC [ARITH_RULE hol!`m < SUC m`]])

hol_thm WEAK_CHAIN_STRICT_STEPS_BOUND := prove
 (hol!`!P (c:num->A->bool) m N.
        (!d n. (!i. i <= n ==> P(d i)) /\
               (!i. i < n ==> d i PSUBSET d(SUC i))
               ==> n <= N) /\
        (!i. i <= m ==> P(c i)) /\ (!i. i < m ==> c i SUBSET c(SUC i))
        ==> CARD {i | i < m /\ ~(c i = c(SUC i))} <= N`,
  REPEAT STRIP_TAC THEN
  MP_TAC (ISPECL [hol!`c:num->A->bool`, hol!`m:num`] WEAK_CHAIN_STRICT_SUBCHAIN) THEN
  ASM_REWRITE_TAC [] THEN
  DISCH_THEN (X_CHOOSE_THEN hol!`d:num->A->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC hol!`d:num->A->bool` THEN
  ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [])

hol_thm WEAK_CHAIN_PAIR_BOUND := prove
 (hol!`!P Q (a:num->A->bool) (b:num->B->bool) n M N.
        (!d m. (!i. i <= m ==> P(d i)) /\
               (!i. i < m ==> d i PSUBSET d(SUC i))
               ==> m <= M) /\
        (!d m. (!i. i <= m ==> Q(d i)) /\
               (!i. i < m ==> d i PSUBSET d(SUC i))
               ==> m <= N) /\
        (!i. i <= n ==> P(a i) /\ Q(b i)) /\
        (!i. i < n ==> a i SUBSET a(SUC i) /\ b i SUBSET b(SUC i)) /\
        (!i. i < n ==> ~(a i = a(SUC i)) \/ ~(b i = b(SUC i)))
        ==> n <= M + N`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC hol!`CARD {i | i < n /\ ~((a:num->A->bool) i = a(SUC i))} +
              CARD {i | i < n /\ ~((b:num->B->bool) i = b(SUC i))}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC hol!`CARD({i | i < n /\ ~((a:num->A->bool) i = a(SUC i))} UNION
                     {i | i < n /\ ~((b:num->B->bool) i = b(SUC i))})` THEN
    CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM CARD_NUMSEG_LT] THEN
      MATCH_MP_TAC CARD_SUBSET THEN CONJ_TAC THENL
       [REWRITE_TAC [SUBSET, IN_UNION, IN_ELIM_THM] THEN
        X_GEN_TAC hol!`j:num` THEN DISCH_TAC THEN
        FIRST_X_ASSUM (MP_TAC ∘ SPEC hol!`j:num`) THEN ASM_REWRITE_TAC [],
        MATCH_MP_TAC FINITE_UNION_IMP THEN CONJ_TAC THEN
        MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC hol!`{i:num | i < n}` THEN
        REWRITE_TAC [FINITE_NUMSEG_LT] THEN SET_TAC []],
      MATCH_MP_TAC CARD_UNION_LE THEN CONJ_TAC THEN
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC hol!`{i:num | i < n}` THEN
      REWRITE_TAC [FINITE_NUMSEG_LT] THEN SET_TAC []],
    MATCH_MP_TAC LE_ADD2 THEN CONJ_TAC THEN
    MATCH_MP_TAC WEAK_CHAIN_STRICT_STEPS_BOUND THENL
     [EXISTS_TAC hol!`P:(A->bool)->bool`, EXISTS_TAC hol!`Q:(B->bool)->bool`] THEN
    (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC, ASM_SIMP_TAC []])])

/-! ### Mapping between finite sets and lists. -/

hol_thm set_of_list := new_recursive_definition list_RECURSION
  hol!`(set_of_list ([]:A list) = {}) /\
   (set_of_list (CONS (h:A) t) = h INSERT (set_of_list t))`

hol_thm list_of_set := new_definition
  hol!`list_of_set s = @l:A list. set_of_list l = s /\ LENGTH l = CARD s`

hol_thm LIST_OF_SET_PROPERTIES := prove
 (hol!`!s:A->bool. FINITE(s)
               ==> (set_of_list(list_of_set s) = s) /\
                   (LENGTH(list_of_set s) = CARD s)`,
  REWRITE_TAC [list_of_set] THEN
  CONV_TAC (BINDER_CONV (RAND_CONV SELECT_CONV)) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN REPEAT STRIP_TAC THENL
   [EXISTS_TAC hol!`[]:A list` THEN REWRITE_TAC [CARD_CLAUSES, LENGTH, set_of_list],
    EXISTS_TAC hol!`CONS (x:A) l` THEN ASM_REWRITE_TAC [LENGTH] THEN
    ASM_REWRITE_TAC [set_of_list] THEN
    FIRST_ASSUM (fun th => REWRITE_TAC
     [MATCH_MP (CONJUNCT2 CARD_CLAUSES) th]) THEN
    ASM_REWRITE_TAC []])

hol_thm SET_OF_LIST_OF_SET := prove
 (hol!`!s:A->bool. FINITE(s) ==> (set_of_list(list_of_set s) = s)`,
  MESON_TAC [LIST_OF_SET_PROPERTIES])

hol_thm LENGTH_LIST_OF_SET := prove
 (hol!`!s:A->bool. FINITE(s) ==> (LENGTH(list_of_set s) = CARD s)`,
  MESON_TAC [LIST_OF_SET_PROPERTIES])

hol_thm MEM_LIST_OF_SET := prove
 (hol!`!s:A->bool. FINITE(s) ==> !x. MEM x (list_of_set s) <=> x IN s`,
  GEN_TAC THEN DISCH_THEN (MP_TAC ∘ MATCH_MP SET_OF_LIST_OF_SET) THEN
  DISCH_THEN (fun th => GEN_REWRITE_TAC (BINDER_CONV ∘ funpow 2 RAND_CONV)
    [GSYM th]) THEN
  SPEC_TAC (hol!`list_of_set(s:A->bool)`, hol!`l:A list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC [MEM, set_of_list, NOT_IN_EMPTY] THEN
  ASM_REWRITE_TAC [IN_INSERT])

hol_thm FINITE_SET_OF_LIST := prove
 (hol!`!l:A list. FINITE(set_of_list l)`,
  LIST_INDUCT_TAC THEN ASM_SIMP_TAC [set_of_list, FINITE_RULES])

hol_thm FINITE_PROPER_PREFIXES := prove
 (hol!`!l:A list. FINITE {p | ?a q. l = APPEND p (CONS a q)}`,
  LIST_INDUCT_TAC THENL
   [MATCH_MP_TAC (MESON [FINITE_EMPTY] hol!`s = {} ==> FINITE(s:A list->bool)`) THEN
    REWRITE_TAC [EXTENSION, NOT_IN_EMPTY, IN_ELIM_THM] THEN
    MESON_TAC [APPEND_EQ_NIL, NOT_CONS_NIL],
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     hol!`[]:A list INSERT IMAGE (CONS (h:A)) {p | ?a q. t = APPEND p (CONS a q)}`
    THEN ASM_SIMP_TAC [FINITE_INSERT, FINITE_IMAGE] THEN
    REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_INSERT, IN_IMAGE] THEN
    X_GEN_TAC hol!`p:A list` THEN
    STRUCT_CASES_TAC (ISPEC hol!`p:A list` list_CASES) THEN
    REWRITE_TAC [APPEND, CONS_11, NOT_CONS_NIL] THEN MESON_TAC []])

hol_thm IN_SET_OF_LIST := prove
 (hol!`!x l:A list. x IN (set_of_list l) <=> MEM x l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC [IN_INSERT, NOT_IN_EMPTY, MEM, set_of_list] THEN
  ASM_MESON_TAC [])

hol_thm SET_OF_LIST_APPEND := prove
 (hol!`!l1 l2:A list.
        set_of_list(APPEND l1 l2) = set_of_list(l1) UNION set_of_list(l2)`,
  REWRITE_TAC [EXTENSION, IN_SET_OF_LIST, IN_UNION, MEM_APPEND])

hol_thm SET_OF_LIST_MAP := prove
 (hol!`!(f:A->B) l. set_of_list(MAP f l) = IMAGE f (set_of_list l)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC [set_of_list, MAP, IMAGE_CLAUSES])

hol_thm SET_OF_LIST_EQ_EMPTY := prove
 (hol!`!l:A list. set_of_list l = {} <=> l = []`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC [set_of_list, NOT_CONS_NIL, NOT_INSERT_EMPTY])

hol_thm LIST_OF_SET_EMPTY := prove
 (hol!`list_of_set {}:A list = []`,
  REWRITE_TAC [GSYM LENGTH_EQ_NIL] THEN
  SIMP_TAC [LENGTH_LIST_OF_SET, FINITE_EMPTY, CARD_CLAUSES])

hol_thm LIST_OF_SET_SING := prove
 (hol!`!a:A. list_of_set {a} = [a]`,
  GEN_TAC THEN REWRITE_TAC [list_of_set] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC [NOT_CONS_NIL] THEN
  SIMP_TAC [LENGTH, CARD_CLAUSES, FINITE_EMPTY, NOT_IN_EMPTY, NOT_SUC] THEN
  GEN_TAC THEN LIST_INDUCT_TAC THEN DISCH_THEN (K ALL_TAC) THEN
  SIMP_TAC [LENGTH, set_of_list, CONS_11, SUC_INJ, NOT_CONS_NIL, NOT_SUC] THEN
  SET_TAC [])

/-! ### Mappings from finite set enumerations to lists (no "setification"). -/

def dest_setenum (tm : Term) : HolM (List Term) := do
  match ← splitlist (dest_binary "INSERT") tm with
  | (l, .const "EMPTY" _) => return l
  | _ => failwith "dest_setenum: not a finite set enumeration"

def is_setenum : Term → Bool
  | .comb (.comb (.const "INSERT" _) _) t => is_setenum t
  | .const "EMPTY" _ => true
  | _ => false

def mk_setenum : List Term × Ty → HolM Term
  | (l, ty) => do
    let insert_tm ← mk_const ("INSERT", [(ty, aty)])
    let nil_tm ← mk_const ("EMPTY", [(ty, aty)])
    itlistM (mk_binop insert_tm) l nil_tm

def mk_fset (l : List Term) : HolM Term := do mk_setenum (l, type_of (← hd l))

/-! ### Pairwise property over sets and lists. -/

hol_thm pairwise := new_definition
  hol!`pairwise r (s:A->bool) <=> !x y. x IN s /\ y IN s /\ ~(x = y) ==> r x y`

hol_thm PAIRWISE_EMPTY := prove
 (hol!`!r:A->A->bool. pairwise r {} <=> T`,
  REWRITE_TAC [pairwise, NOT_IN_EMPTY] THEN MESON_TAC [])

hol_thm PAIRWISE_SING := prove
 (hol!`!r x:A. pairwise r {x} <=> T`,
  REWRITE_TAC [pairwise, IN_SING] THEN MESON_TAC [])

hol_thm PAIRWISE_IMP := prove
 (hol!`!P Q s:A->bool.
        pairwise P s /\
        (!x y. x IN s /\ y IN s /\ P x y /\ ~(x = y) ==> Q x y)
        ==> pairwise Q s`,
  REWRITE_TAC [pairwise] THEN SET_TAC [])

hol_thm PAIRWISE_MONO := prove
 (hol!`!(r:A->A->bool) s t. pairwise r s /\ t SUBSET s ==> pairwise r t`,
  REWRITE_TAC [pairwise] THEN SET_TAC [])

hol_thm PAIRWISE_AND := prove
 (hol!`!R R' s. pairwise R s /\ pairwise R' s <=>
            pairwise (\x y:A. R x y /\ R' x y) s`,
  REWRITE_TAC [pairwise] THEN SET_TAC [])

hol_thm PAIRWISE_INSERT := prove
 (hol!`!r x s.
        pairwise r (x INSERT s) <=>
        (!y:A. y IN s /\ ~(y = x) ==> r x y /\ r y x) /\
        pairwise r s`,
  REWRITE_TAC [pairwise, IN_INSERT] THEN MESON_TAC [])

hol_thm PAIRWISE_INSERT_SYMMETRIC := prove
 (hol!`!r (x:A) s.
        (!y. y IN s ==> (r x y <=> r y x))
        ==> (pairwise r (x INSERT s) <=>
             (!y. y IN s /\ ~(y = x) ==> r x y) /\ pairwise r s)`,
  REWRITE_TAC [PAIRWISE_INSERT] THEN MESON_TAC [])

hol_thm PAIRWISE_IMAGE := prove
 (hol!`!r (f:A->B).
        pairwise r (IMAGE f s) <=>
        pairwise (\x y. ~(f x = f y) ==> r (f x) (f y)) s`,
  REWRITE_TAC [pairwise, IN_IMAGE] THEN MESON_TAC [])

hol_thm PAIRWISE_UNION := prove
 (hol!`!R s t. pairwise R (s UNION t) <=>
           pairwise R s /\ pairwise R t /\
           (!x y:A. x IN s DIFF t /\ y IN t DIFF s ==> R x y /\ R y x)`,
  REWRITE_TAC [pairwise] THEN SET_TAC [])

hol_thm PAIRWISE_CHAIN_UNIONS := prove
 (hol!`!R:A->A->bool c.
        (!s. s IN c ==> pairwise R s) /\
        (!s t. s IN c /\ t IN c ==> s SUBSET t \/ t SUBSET s)
        ==> pairwise R (UNIONS c)`,
  REWRITE_TAC [pairwise] THEN SET_TAC [])

hol_thm DIFF_UNIONS_PAIRWISE_DISJOINT := prove
 (hol!`!s t:(A->bool)->bool.
        pairwise DISJOINT s /\ t SUBSET s
        ==> UNIONS s DIFF UNIONS t = UNIONS(s DIFF t)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC (SET_RULE hol!`t UNION u = s /\ DISJOINT t u ==> s DIFF t = u`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC [GSYM UNIONS_UNION] THEN AP_TERM_TAC THEN ASM SET_TAC [],
    REWRITE_TAC [DISJOINT, INTER_UNIONS, EMPTY_UNIONS, FORALL_IN_GSPEC] THEN
    FIRST_X_ASSUM (MP_TAC ∘ GEN_REWRITE_RULE I [pairwise]) THEN
    REWRITE_TAC [DISJOINT, IN_DIFF] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REPEAT (CONJ_TAC THENL [ASM SET_TAC [], ALL_TAC]) THEN ASM_MESON_TAC []])

hol_thm INTER_UNIONS_PAIRWISE_DISJOINT := prove
 (hol!`!s t:(A->bool)->bool.
        pairwise DISJOINT (s UNION t)
        ==> UNIONS s INTER UNIONS t = UNIONS(s INTER t)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC [INTER_UNIONS, SIMPLE_IMAGE, UNIONS_IMAGE] THEN
  GEN_REWRITE_TAC RAND_CONV [EXTENSION] THEN
  REWRITE_TAC [pairwise, IN_UNIONS, IN_INTER, IN_ELIM_THM, IN_UNION] THEN
  DISCH_TAC THEN X_GEN_TAC hol!`z:A` THEN REWRITE_TAC [RIGHT_AND_EXISTS_THM] THEN
  EQ_TAC THENL [REWRITE_TAC [LEFT_IMP_EXISTS_THM], MESON_TAC []] THEN
  MAP_EVERY X_GEN_TAC [hol!`u:A->bool`, hol!`v:A->bool`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC ∘ SPECL [hol!`u:A->bool`, hol!`v:A->bool`]) THEN
  ASM_CASES_TAC hol!`u:A->bool = v` THEN ASM_REWRITE_TAC [] THENL
   [ASM_MESON_TAC [], ASM SET_TAC []])

hol_thm PSUBSET_UNIONS_PAIRWISE_DISJOINT := prove
 (hol!`!u v:(A->bool)->bool.
        pairwise DISJOINT v /\ u PSUBSET (v DELETE {})
        ==> UNIONS u PSUBSET UNIONS v`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC (SET_RULE hol!`u SUBSET v /\ ~(v DIFF u = {}) ==> u PSUBSET v`) THEN
  CONJ_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN
  (return fun gl => do
    (← MP_TAC (apply_conv (PART_MATCH (fun t => do lhand (← rand t)) DIFF_UNIONS_PAIRWISE_DISJOINT)
      (do lhand (← rand gl.2)))) gl) THEN
  ANTS_TAC THENL [ASM SET_TAC [], DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC [EMPTY_UNIONS] THEN
  FIRST_ASSUM (MP_TAC ∘ CONJUNCT2 ∘ GEN_REWRITE_RULE I [PSUBSET_ALT]) THEN
  REWRITE_TAC [IN_DELETE, IN_DIFF] THEN MESON_TAC [])

hol_load loadSetsProdMl

/-- Load everything up to the third part of `sets.ml`. -/
def loadSetsProd : HolM Unit := do
  loadSetsCard
  loadSetsProdMl

end HOL
