import HOL.Proof.Sets
/-
The second part of `sets.ml` of HOL Light (John Harrison, University of Cambridge
Computer Laboratory; copyright University of Cambridge 1998, John Harrison 1998-2016, Marco Maggesi
2012-2017, Andrea Gabrielli 2012-2017; see its LICENSE):
induction and recursion on finite sets, injective and surjective functions, cardinality, and the
conversion `HAS_SIZE_CONV`.
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq

/-! ### Stronger form of induction is sometimes handy. -/

hol_thm FINITE_INDUCT_STRONG := prove
 (hol!`!P:(A->bool)->bool.
        P {} /\ (!x s. P s /\ ~(x IN s) /\ FINITE s ==> P(x INSERT s))
        ==> !s. FINITE s ==> P s`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN hol!`!s:A->bool. FINITE s ==> FINITE s /\ P s` MP_TAC THENL
   [ALL_TAC, MESON_TAC []] THEN
  MATCH_MP_TAC FINITE_INDUCT THEN ASM_SIMP_TAC [FINITE_RULES] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_CASES_TAC hol!`x:A IN s` THENL
   [SUBGOAL_THEN hol!`x:A INSERT s = s` (fun th => ASM_REWRITE_TAC [th]) THEN
    UNDISCH_TAC hol!`x:A IN s` THEN SET_TAC [],
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []])

/-! ### Useful general properties of functions. -/

hol_thm INJECTIVE_ON_ALT := prove
 (hol!`!P f:A->B.
        (!x y. P x /\ P y /\ f x = f y ==> x = y) <=>
        (!x y. P x /\ P y ==> (f x = f y <=> x = y))`,
  MESON_TAC [])

hol_thm INJECTIVE_ALT := prove
 (hol!`!f:A->B. (!x y. f x = f y ==> x = y) <=> (!x y. f x = f y <=> x = y)`,
  MESON_TAC [])

hol_thm SURJECTIVE_ON_RIGHT_INVERSE := prove
 (hol!`!(f:A->B) t.
        (!y. y IN t ==> ?x. x IN s /\ (f(x) = y)) <=>
        (?g. !y. y IN t ==> g(y) IN s /\ (f(g(y)) = y))`,
  REWRITE_TAC [RIGHT_IMP_EXISTS_THM, SKOLEM_THM])

hol_thm INJECTIVE_ON_LEFT_INVERSE.lemma := MESON []
   hol!`(!x. x IN s ==> (g(f(x)) = x)) <=>
    (!y x. x IN s /\ (y = (f:A->B) x) ==> (g y = x))`

hol_thm INJECTIVE_ON_LEFT_INVERSE := prove
 (hol!`!(f:A->B) s. (!x y. x IN s /\ y IN s /\ (f x = f y) ==> (x = y)) <=>
         (?g. !x. x IN s ==> (g(f(x)) = x))`,
  REWRITE_TAC [INJECTIVE_ON_LEFT_INVERSE.lemma, GSYM SKOLEM_THM] THEN MESON_TAC [])

hol_thm INJECTIVE_ON_COMMUTING_SQUARE := prove
 (hol!`!(f:A->B) (g:C->D) (p:A->C) (q:B->D) s t s'.
        (!x. x IN s ==> f x IN s') /\
        (!x y. x IN s' /\ y IN s' /\ q x = q y ==> x = y) /\
        (!x y. x IN s /\ y IN s /\ p x = p y ==> x = y) /\
        IMAGE p s = t /\
        (!x. x IN s ==> q(f x) = g(p x))
        ==> ((!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) <=>
             (!x y. x IN t /\ y IN t /\ g x = g y ==> x = y))`,
  REPEAT STRIP_TAC THEN EXPAND_TAC "t" THEN
  REWRITE_TAC [IMP_CONJ, RIGHT_FORALL_IMP_THM, FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC [])

hol_thm BIJECTIVE_ON_LEFT_RIGHT_INVERSE := prove
 (hol!`!(f:A->B) s t.
        (!x. x IN s ==> f(x) IN t)
        ==> ((!x y. x IN s /\ y IN s /\ f(x) = f(y) ==> x = y) /\
             (!y. y IN t ==> ?x. x IN s /\ f x = y) <=>
            ?g. (!y. y IN t ==> g(y) IN s) /\
                (!y. y IN t ==> (f(g(y)) = y)) /\
                (!x. x IN s ==> (g(f(x)) = x)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC [INJECTIVE_ON_LEFT_INVERSE, SURJECTIVE_ON_RIGHT_INVERSE] THEN
  REWRITE_TAC [RIGHT_AND_EXISTS_THM] THEN AP_TERM_TAC THEN ABS_TAC THEN
  EQ_TAC THEN ASM_MESON_TAC [])

hol_thm SURJECTIVE_RIGHT_INVERSE := prove
 (hol!`!f:A->B. (!y. ?x. f(x) = y) <=> (?g. !y. f(g(y)) = y)`,
  SMT_TAC [])

hol_thm INJECTIVE_LEFT_INVERSE.th := REWRITE_RULE [IN_UNIV]
   (ISPECL [hol!`f:A->B`, hol!`UNIV:A->bool`] INJECTIVE_ON_LEFT_INVERSE)

hol_thm INJECTIVE_LEFT_INVERSE := prove
 (hol!`!f:A->B. (!x y. f x = f y ==> x = y) <=> (?g. !x. g(f(x)) = x)`,
  REWRITE_TAC [INJECTIVE_LEFT_INVERSE.th])

hol_thm BIJECTIVE_LEFT_RIGHT_INVERSE := prove
 (hol!`!f:A->B.
       (!x y. f(x) = f(y) ==> x = y) /\ (!y. ?x. f x = y) <=>
       ?g. (!y. f(g(y)) = y) /\ (!x. g(f(x)) = x)`,
  GEN_TAC THEN
  MP_TAC (ISPECL [hol!`f:A->B`, hol!`(:A)`, hol!`(:B)`] BIJECTIVE_ON_LEFT_RIGHT_INVERSE) THEN
  REWRITE_TAC [IN_UNIV])

hol_thm FUNCTION_FACTORS_LEFT_GEN := prove
 (hol!`!P (f:A->B) (g:A->C).
        (!x y. P x /\ P y /\ g x = g y ==> f x = f y) <=>
        (?h. !x. P x ==> f(x) = h(g x))`,
  ONCE_REWRITE_TAC [MESON []
   hol!`(!x. P x ==> f(x) = g(k x)) <=> (!y x. P x /\ y = k x ==> f x = g y)`] THEN
  REWRITE_TAC [GSYM SKOLEM_THM] THEN MESON_TAC [])

hol_thm FUNCTION_FACTORS_LEFT := prove
 (hol!`!(f:A->B) (g:A->C). (!x y. g x = g y ==> f x = f y) <=> ?h. f = h o g`,
  REWRITE_TAC [FUN_EQ_THM, o_THM,
   GSYM (REWRITE_RULE [] (ISPEC hol!`\x. T` FUNCTION_FACTORS_LEFT_GEN))])

hol_thm FUNCTION_FACTORS_RIGHT_GEN := prove
 (hol!`!P (f:A->C) (g:B->C).
        (!x. P x ==> ?y. g(y) = f(x)) <=>
        (?h. !x. P x ==> f(x) = g(h x))`,
  REWRITE_TAC [GSYM SKOLEM_THM] THEN MESON_TAC [])

hol_thm FUNCTION_FACTORS_RIGHT := prove
 (hol!`!(f:A->C) (g:B->C). (!x. ?y. g(y) = f(x)) <=> ?h. f = g o h`,
  REWRITE_TAC [FUN_EQ_THM, o_THM, GSYM SKOLEM_THM] THEN MESON_TAC [])

hol_thm SURJECTIVE_FORALL_THM := prove
 (hol!`!f:A->B. (!y. ?x. f x = y) <=> (!P. (!x. P(f x)) <=> (!y. P y))`,
  GEN_TAC THEN EQ_TAC THENL [MESON_TAC [], ALL_TAC] THEN
  DISCH_THEN (fun th => ONCE_REWRITE_TAC [GSYM th]) THEN MESON_TAC [])

hol_thm SURJECTIVE_EXISTS_THM := prove
 (hol!`!f:A->B. (!y. ?x. f x = y) <=> (!P. (?x. P(f x)) <=> (?y. P y))`,
  GEN_TAC THEN EQ_TAC THENL [MESON_TAC [], ALL_TAC] THEN
  DISCH_THEN (MP_TAC ∘ SPEC hol!`\y:B. !x:A. ~(f x = y)`) THEN MESON_TAC [])

hol_thm SURJECTIVE_IMAGE_THM := prove
 (hol!`!f:A->B. (!y. ?x. f x = y) <=> (!P. IMAGE f {x | P(f x)} = {x | P x})`,
  GEN_TAC THEN REWRITE_TAC [EXTENSION, IN_IMAGE, IN_ELIM_THM] THEN
  EQ_TAC THENL [ALL_TAC, DISCH_THEN (MP_TAC ∘ SPEC hol!`\y:B. T`)] THEN
  MESON_TAC [])

hol_thm IMAGE_INJECTIVE_IMAGE_OF_SUBSET := prove
 (hol!`!f:A->B s.
     ?t. t SUBSET s /\
         IMAGE f s = IMAGE f t /\
         (!x y. x IN t /\ y IN t /\ f x = f y ==> x = y)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   hol!`?g. !y. y IN IMAGE (f:A->B) s ==> g(y) IN s /\ f(g(y)) = y`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC [GSYM SURJECTIVE_ON_RIGHT_INVERSE] THEN SET_TAC [],
    EXISTS_TAC hol!`IMAGE (g:B->A) (IMAGE (f:A->B) s)` THEN ASM SET_TAC []])

/-! ### Basic combining theorems for finite sets. -/

hol_thm FINITE_EMPTY := prove
 (hol!`FINITE ({}:A->bool)`,
  REWRITE_TAC [FINITE_RULES])

hol_thm FINITE_SUBSET := prove
 (hol!`!(s:A->bool) t. FINITE t /\ s SUBSET t ==> FINITE s`,
  ONCE_REWRITE_TAC [SWAP_FORALL_THM] THEN
  REWRITE_TAC [IMP_CONJ] THEN REWRITE_TAC [RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT THEN CONJ_TAC THENL
   [MESON_TAC [SUBSET_EMPTY, FINITE_RULES], ALL_TAC] THEN
  X_GEN_TAC hol!`x:A` THEN X_GEN_TAC hol!`u:A->bool` THEN DISCH_TAC THEN
  X_GEN_TAC hol!`t:A->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN hol!`FINITE((x:A) INSERT (t DELETE x))` ASSUME_TAC THENL
   [MATCH_MP_TAC (CONJUNCT2 FINITE_RULES) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC hol!`t SUBSET (x:A INSERT u)` THEN SET_TAC [],
    ASM_CASES_TAC hol!`x:A IN t` THENL
     [SUBGOAL_THEN hol!`x:A INSERT (t DELETE x) = t` SUBST_ALL_TAC THENL
       [UNDISCH_TAC hol!`x:A IN t` THEN SET_TAC [], ASM_REWRITE_TAC []],
      FIRST_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC hol!`t SUBSET x:A INSERT u` THEN
      UNDISCH_TAC hol!`~(x:A IN t)` THEN SET_TAC []]])

hol_thm FINITE_RESTRICT := prove
 (hol!`!s:A->bool P. FINITE s ==> FINITE {x | x IN s /\ P x}`,
  MESON_TAC [SUBSET_RESTRICT, FINITE_SUBSET])

hol_thm FINITE_UNION_IMP := prove
 (hol!`!(s:A->bool) t. FINITE s /\ FINITE t ==> FINITE (s UNION t)`,
  REWRITE_TAC [IMP_CONJ] THEN REWRITE_TAC [RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT THEN REWRITE_TAC [UNION_EMPTY] THEN
  SUBGOAL_THEN hol!`!x s t. (x:A INSERT s) UNION t = x INSERT (s UNION t)`
  (fun th => REWRITE_TAC [th]) THENL
   [SET_TAC [],
    MESON_TAC [FINITE_RULES]])

hol_thm FINITE_UNION := prove
 (hol!`!(s:A->bool) t. FINITE(s UNION t) <=> FINITE(s) /\ FINITE(t)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC hol!`(s:A->bool) UNION t` THEN ASM_REWRITE_TAC [] THEN SET_TAC [],
    MATCH_ACCEPT_TAC FINITE_UNION_IMP])

hol_thm FINITE_INTER := prove
 (hol!`!(s:A->bool) t. FINITE s \/ FINITE t ==> FINITE (s INTER t)`,
  MESON_TAC [INTER_SUBSET, FINITE_SUBSET])

hol_thm FINITE_INSERT := prove
 (hol!`!(s:A->bool) x. FINITE (x INSERT s) <=> FINITE s`,
  REPEAT GEN_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC hol!`x:A INSERT s` THEN ASM_REWRITE_TAC [] THEN SET_TAC [],
    MATCH_MP_TAC (CONJUNCT2 FINITE_RULES) THEN
    ASM_REWRITE_TAC []])

hol_thm FINITE_SING := prove
 (hol!`!a:A. FINITE {a}`,
  REWRITE_TAC [FINITE_INSERT, FINITE_RULES])

hol_thm FINITE_DELETE_IMP := prove
 (hol!`!(s:A->bool) x. FINITE s ==> FINITE (s DELETE x)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  ASM_REWRITE_TAC [] THEN ASM SET_TAC [])

hol_thm FINITE_DELETE := prove
 (hol!`!(s:A->bool) x. FINITE (s DELETE x) <=> FINITE s`,
  REPEAT GEN_TAC THEN EQ_TAC THEN REWRITE_TAC [FINITE_DELETE_IMP] THEN
  ASM_CASES_TAC hol!`x:A IN s` THENL
   [SUBGOAL_THEN hol!`s = x INSERT (s DELETE x:A)`
    (fun th => GEN_REWRITE_TAC (RAND_CONV ∘ RAND_CONV) [th]) THEN
    REWRITE_TAC [FINITE_INSERT] THEN POP_ASSUM MP_TAC THEN SET_TAC [],
    SUBGOAL_THEN hol!`s DELETE x:A = s` (fun th => REWRITE_TAC [th]) THEN
    POP_ASSUM MP_TAC THEN SET_TAC []])

hol_thm FINITE_FINITE_UNIONS := prove
 (hol!`!s:(A->bool)->bool.
        FINITE(s) ==> (FINITE(UNIONS s) <=> (!t. t IN s ==> FINITE(t)))`,
  MATCH_MP_TAC FINITE_INDUCT THEN
  REWRITE_TAC [IN_INSERT, NOT_IN_EMPTY, UNIONS_0, UNIONS_INSERT] THEN
  REWRITE_TAC [FINITE_UNION, FINITE_RULES] THEN MESON_TAC [])

hol_thm FINITE_IMAGE_EXPAND := prove
 (hol!`!(f:A->B) s. FINITE s ==> FINITE {y | ?x. x IN s /\ (y = f x)}`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT THEN
  REWRITE_TAC [NOT_IN_EMPTY, REWRITE_RULE [] EMPTY_GSPEC, FINITE_RULES] THEN
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN hol!`{y | ?z. z IN (x INSERT s) /\ (y = (f:A->B) z)} =
                {y | ?z. z IN s /\ (y = f z)} UNION {(f x)}`
  (fun th => REWRITE_TAC [th]) THENL
   [REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_INSERT, IN_UNION, NOT_IN_EMPTY] THEN
    MESON_TAC [],
    REWRITE_TAC [FINITE_UNION, FINITE_INSERT, FINITE_RULES]])

hol_thm FINITE_IMAGE := prove
 (hol!`!(f:A->B) s. FINITE s ==> FINITE (IMAGE f s)`,
  REWRITE_TAC [IMAGE, FINITE_IMAGE_EXPAND])

hol_thm FINITE_IMAGE_INJ_GENERAL := prove
 (hol!`!(f:A->B) A s.
        (!x y. x IN s /\ y IN s /\ f(x) = f(y) ==> x = y) /\
        FINITE A
        ==> FINITE {x | x IN s /\ f(x) IN A}`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC ∘ GEN_REWRITE_RULE I [INJECTIVE_ON_LEFT_INVERSE]) THEN
  DISCH_THEN (X_CHOOSE_TAC hol!`g:B->A`) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC hol!`IMAGE (g:B->A) A` THEN
  ASM_SIMP_TAC [FINITE_IMAGE] THEN ASM SET_TAC [])

hol_thm FINITE_FINITE_PREIMAGE_GENERAL := prove
 (hol!`!f:A->B s t.
        FINITE t /\
        (!y. y IN t ==> FINITE {x | x IN s /\ f(x) = y})
        ==> FINITE {x | x IN s /\ f(x) IN t}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   hol!`{x | x IN s /\ (f:A->B)(x) IN t} =
    UNIONS (IMAGE (\a. {x | x IN s /\ f x = a}) t)`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC [IN_ELIM_THM, IN_UNIONS] THEN
    REWRITE_TAC [EXISTS_IN_IMAGE] THEN SET_TAC [],
    ASM_SIMP_TAC [FINITE_FINITE_UNIONS, FINITE_IMAGE, FORALL_IN_IMAGE]])

hol_thm FINITE_FINITE_PREIMAGE := prove
 (hol!`!f:A->B t.
        FINITE t /\
        (!y. y IN t ==> FINITE {x | f(x) = y})
        ==> FINITE {x | f(x) IN t}`,
  REPEAT GEN_TAC THEN MP_TAC
   (ISPECL [hol!`f:A->B`, hol!`(:A)`, hol!`t:B->bool`] FINITE_FINITE_PREIMAGE_GENERAL) THEN
  REWRITE_TAC [IN_UNIV])

hol_thm FINITE_IMAGE_INJ_EQ := prove
 (hol!`!(f:A->B) s.
        (!x y. x IN s /\ y IN s /\ f(x) = f(y) ==> x = y)
        ==> (FINITE(IMAGE f s) <=> FINITE s)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN ASM_SIMP_TAC [FINITE_IMAGE] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC [IMP_IMP] THEN
  DISCH_THEN (MP_TAC ∘ MATCH_MP FINITE_IMAGE_INJ_GENERAL) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN SET_TAC [])

hol_thm FINITE_IMAGE_INJ := prove
 (hol!`!(f:A->B) A.
        (!x y. f(x) = f(y) ==> x = y) /\ FINITE A
        ==> FINITE {x | f(x) IN A}`,
  REPEAT GEN_TAC THEN
  MP_TAC (SPECL [hol!`f:A->B`, hol!`A:B->bool`, hol!`UNIV:A->bool`]
    FINITE_IMAGE_INJ_GENERAL) THEN REWRITE_TAC [IN_UNIV])

hol_thm FINITE_IMAGE_GEN := prove
 (hol!`!(f:A->B) (g:A->C) s t.
        IMAGE f s SUBSET t /\ FINITE t /\
        (!x y. x IN s /\ y IN s /\ f x = f y ==> g x = g y)
        ==> FINITE(IMAGE g s)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC ∘ GEN_REWRITE_RULE I [FUNCTION_FACTORS_LEFT_GEN]) THEN
  DISCH_THEN (X_CHOOSE_TAC hol!`h:B->C`) THEN
  SUBGOAL_THEN hol!`IMAGE g s = IMAGE (h:B->C) (IMAGE (f:A->B) s)` SUBST1_TAC THENL
   [ASM SET_TAC [], ASM_MESON_TAC [FINITE_IMAGE, FINITE_SUBSET]])

hol_thm INFINITE_IMAGE := prove
 (hol!`!f:A->B s.
        INFINITE s /\ (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
        ==> INFINITE (IMAGE f s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC [IMP_CONJ_ALT, INJECTIVE_ON_LEFT_INVERSE] THEN
  DISCH_THEN (X_CHOOSE_TAC hol!`g:B->A`) THEN
  REWRITE_TAC [INFINITE, CONTRAPOS_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN hol!`s = IMAGE (g:B->A) (IMAGE f s)` SUBST1_TAC THENL
   [ASM SET_TAC [], MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC []])

hol_thm INFINITE_IMAGE_INJ := prove
 (hol!`!f:A->B. (!x y. (f x = f y) ==> (x = y))
            ==> !s. INFINITE s ==> INFINITE(IMAGE f s)`,
  MESON_TAC [INFINITE_IMAGE])

hol_thm INFINITE_NONEMPTY := prove
 (hol!`!s:A->bool. INFINITE(s) ==> ~(s = EMPTY)`,
  MESON_TAC [INFINITE, FINITE_RULES])

hol_thm INFINITE_DIFF_FINITE := prove
 (hol!`!s:A->bool t. INFINITE(s) /\ FINITE(t) ==> INFINITE(s DIFF t)`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC (TAUT hol!`(b /\ ~c ==> ~a) ==> a /\ b ==> c`) THEN
  REWRITE_TAC [INFINITE] THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC hol!`(t:A->bool) UNION (s DIFF t)` THEN
  ASM_REWRITE_TAC [FINITE_UNION] THEN SET_TAC [])

hol_thm SUBSET_IMAGE_INJ := prove
 (hol!`!f:A->B s t.
        s SUBSET (IMAGE f t) <=>
        ?u. u SUBSET t /\
            (!x y. x IN u /\ y IN u ==> (f x = f y <=> x = y)) /\
            s = IMAGE f u`,
  REPEAT GEN_TAC THEN EQ_TAC THENL [ALL_TAC, MESON_TAC [IMAGE_SUBSET]] THEN
  DISCH_TAC THEN FIRST_ASSUM (MP_TAC ∘ MATCH_MP (SET_RULE
   hol!`s SUBSET IMAGE f t ==> !x. x IN s ==> ?y. y IN t /\ f y = x`)) THEN
  REWRITE_TAC [SURJECTIVE_ON_RIGHT_INVERSE] THEN
  DISCH_THEN (X_CHOOSE_TAC hol!`g:B->A`) THEN
  EXISTS_TAC hol!`IMAGE (g:B->A) s` THEN ASM SET_TAC [])

hol_thm SUBSET_IMAGE := prove
 (hol!`!f:A->B s t. s SUBSET (IMAGE f t) <=> ?u. u SUBSET t /\ (s = IMAGE f u)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL [ALL_TAC, MESON_TAC [IMAGE_SUBSET]] THEN
  REWRITE_TAC [SUBSET_IMAGE_INJ] THEN MATCH_MP_TAC MONO_EXISTS THEN SET_TAC [])

hol_thm EXISTS_SUBSET_IMAGE := prove
 (hol!`!P (f:A->B) s.
    (?t. t SUBSET IMAGE f s /\ P t) <=> (?t. t SUBSET s /\ P (IMAGE f t))`,
  REWRITE_TAC [SUBSET_IMAGE] THEN MESON_TAC [])

hol_thm FORALL_SUBSET_IMAGE := prove
 (hol!`!P (f:A->B) s.
        (!t. t SUBSET IMAGE f s ==> P t) <=>
        (!t. t SUBSET s ==> P(IMAGE f t))`,
  REWRITE_TAC [SUBSET_IMAGE] THEN MESON_TAC [])

hol_thm EXISTS_SUBSET_IMAGE_INJ := prove
 (hol!`!P (f:A->B) s.
    (?t. t SUBSET IMAGE f s /\ P t) <=>
    (?t. t SUBSET s /\
         (!x y. x IN t /\ y IN t ==> (f x = f y <=> x = y)) /\
         P (IMAGE f t))`,
  REWRITE_TAC [SUBSET_IMAGE_INJ] THEN SMT_TAC [])

hol_thm FORALL_SUBSET_IMAGE_INJ := prove
 (hol!`!P (f:A->B) s.
        (!t. t SUBSET IMAGE f s ==> P t) <=>
        (!t. t SUBSET s /\
             (!x y. x IN t /\ y IN t ==> (f x = f y <=> x = y))
             ==> P(IMAGE f t))`,
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC [MESON [] hol!`(!t. p t) <=> ~(?t. ~p t)`] THEN
  REWRITE_TAC [NOT_IMP, EXISTS_SUBSET_IMAGE_INJ, GSYM CONJ_ASSOC])

hol_thm EXISTS_FINITE_SUBSET_IMAGE_INJ := prove
 (hol!`!P (f:A->B) s.
    (?t. FINITE t /\ t SUBSET IMAGE f s /\ P t) <=>
    (?t. FINITE t /\ t SUBSET s /\
         (!x y. x IN t /\ y IN t ==> (f x = f y <=> x = y)) /\
         P (IMAGE f t))`,
  ONCE_REWRITE_TAC [TAUT hol!`p /\ q /\ r <=> q /\ p /\ r`] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC [EXISTS_SUBSET_IMAGE_INJ] THEN
  AP_TERM_TAC THEN ABS_TAC THEN SMT_TAC [FINITE_IMAGE_INJ_EQ])

hol_thm FORALL_FINITE_SUBSET_IMAGE_INJ := prove
 (hol!`!P (f:A->B) s.
        (!t. FINITE t /\ t SUBSET IMAGE f s ==> P t) <=>
        (!t. FINITE t /\ t SUBSET s /\
             (!x y. x IN t /\ y IN t ==> (f x = f y <=> x = y))
             ==> P(IMAGE f t))`,
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC [MESON [] hol!`(!t. p t) <=> ~(?t. ~p t)`] THEN
  REWRITE_TAC [NOT_IMP, EXISTS_FINITE_SUBSET_IMAGE_INJ, GSYM CONJ_ASSOC])

hol_thm EXISTS_FINITE_SUBSET_IMAGE := prove
 (hol!`!P (f:A->B) s.
    (?t. FINITE t /\ t SUBSET IMAGE f s /\ P t) <=>
    (?t. FINITE t /\ t SUBSET s /\ P (IMAGE f t))`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC [EXISTS_FINITE_SUBSET_IMAGE_INJ] THEN MESON_TAC [],
    MESON_TAC [FINITE_IMAGE, IMAGE_SUBSET]])

hol_thm FORALL_FINITE_SUBSET_IMAGE := prove
 (hol!`!P (f:A->B) s.
        (!t. FINITE t /\ t SUBSET IMAGE f s ==> P t) <=>
        (!t. FINITE t /\ t SUBSET s ==> P(IMAGE f t))`,
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC [MESON [] hol!`(!x. P x) <=> ~(?x. ~P x)`] THEN
  REWRITE_TAC [NOT_IMP, GSYM CONJ_ASSOC, EXISTS_FINITE_SUBSET_IMAGE])

hol_thm FINITE_SUBSET_IMAGE := prove
 (hol!`!f:A->B s t.
        FINITE(t) /\ t SUBSET (IMAGE f s) <=>
        ?s'. FINITE s' /\ s' SUBSET s /\ (t = IMAGE f s')`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [ALL_TAC, ASM_MESON_TAC [FINITE_IMAGE, IMAGE_SUBSET]] THEN
  SPEC_TAC (hol!`t:B->bool`, hol!`t:B->bool`) THEN
  REWRITE_TAC [FORALL_FINITE_SUBSET_IMAGE] THEN MESON_TAC [])

hol_thm FINITE_SUBSET_IMAGE_IMP := prove
 (hol!`!f:A->B s t.
        FINITE(t) /\ t SUBSET (IMAGE f s)
        ==> ?s'. FINITE s' /\ s' SUBSET s /\ t SUBSET (IMAGE f s')`,
  MESON_TAC [SUBSET_REFL, FINITE_SUBSET_IMAGE])

hol_thm FINITE_IMAGE_EQ := prove
 (hol!`!(f:A->B) s. FINITE(IMAGE f s) <=>
                ?t. FINITE t /\ t SUBSET s /\ IMAGE f s = IMAGE f t`,
  MESON_TAC [FINITE_SUBSET_IMAGE, FINITE_IMAGE, SUBSET_REFL])

hol_thm FINITE_IMAGE_EQ_INJ := prove
 (hol!`!(f:A->B) s. FINITE(IMAGE f s) <=>
                ?t. FINITE t /\ t SUBSET s /\ IMAGE f s = IMAGE f t /\
                    (!x y. x IN t /\ y IN t ==> (f x = f y <=> x = y))`,
  REPEAT GEN_TAC THEN EQ_TAC THENL [ALL_TAC, MESON_TAC [FINITE_IMAGE]] THEN
  DISCH_TAC THEN
  MP_TAC (ISPECL [hol!`f:A->B`, hol!`IMAGE (f:A->B) s`, hol!`s:A->bool`]
        SUBSET_IMAGE_INJ) THEN
  REWRITE_TAC [SUBSET_REFL] THEN MATCH_MP_TAC MONO_EXISTS THEN
  ASM_SMT_TAC [FINITE_IMAGE_INJ_EQ])

hol_thm FINITE_DIFF := prove
 (hol!`!s t:A->bool. FINITE s ==> FINITE(s DIFF t)`,
  MESON_TAC [FINITE_SUBSET, SUBSET_DIFF])

hol_thm INFINITE_SUPERSET := prove
 (hol!`!s t:A->bool. INFINITE s /\ s SUBSET t ==> INFINITE t`,
  REWRITE_TAC [INFINITE] THEN MESON_TAC [FINITE_SUBSET])

hol_thm FINITE_TRANSITIVITY_CHAIN := prove
 (hol!`!R s:A->bool.
        FINITE s /\
        (!x. ~(R x x)) /\
        (!x y z. R x y /\ R y z ==> R x z) /\
        (!x. x IN s ==> ?y. y IN s /\ R x y)
        ==> s = {}`,
  GEN_TAC THEN ONCE_REWRITE_TAC [IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN REWRITE_TAC [NOT_IN_EMPTY] THEN
  SMT_TAC [])

hol_thm UNIONS_MAXIMAL_SETS := prove
 (hol!`!f. FINITE f
       ==> UNIONS {t:A->bool | t IN f /\ !u. u IN f ==> ~(t PSUBSET u)} =
           UNIONS f`,
  SIMP_TAC [GSYM SUBSET_ANTISYM_EQ, SUBSET_UNIONS, SUBSET_RESTRICT] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC UNIONS_MONO THEN
  X_GEN_TAC hol!`s:A->bool` THEN DISCH_TAC THEN REWRITE_TAC [EXISTS_IN_GSPEC] THEN
  GEN_REWRITE_TAC I [TAUT hol!`p <=> ~ ~ p`] THEN DISCH_TAC THEN
  MP_TAC (ISPECL [hol!`\t u:A->bool. s SUBSET t /\ t PSUBSET u`,
    hol!`{t:A->bool | t IN f /\ s SUBSET t}`] FINITE_TRANSITIVITY_CHAIN) THEN
  ASM_SIMP_TAC [NOT_IMP, FINITE_RESTRICT, FORALL_IN_GSPEC, EXISTS_IN_GSPEC] THEN
  REPEAT CONJ_TAC THENL [SET_TAC [], SET_TAC [], ALL_TAC, ASM SET_TAC []] THEN
  ASM_MESON_TAC [PSUBSET_TRANS, SUBSET_PSUBSET_TRANS, PSUBSET])

hol_thm FINITE_SUBSET_UNIONS := prove
 (hol!`!f s:A->bool.
        FINITE s /\ s SUBSET UNIONS f
        ==> ?f'. FINITE f' /\ f' SUBSET f /\ s SUBSET UNIONS f'`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC ∘ GEN_REWRITE_RULE I [SUBSET]) THEN
  GEN_REWRITE_TAC (LAND_CONV ∘ TOP_DEPTH_CONV)
   [IN_UNIONS, RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC [SKOLEM_THM, LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC hol!`u:A->A->bool` THEN DISCH_TAC THEN
  EXISTS_TAC hol!`IMAGE (u:A->A->bool) s` THEN
  ASM_SIMP_TAC [FINITE_IMAGE, UNIONS_IMAGE] THEN ASM SET_TAC [])

hol_thm UNIONS_IN_CHAIN := prove
 (hol!`!f:(A->bool)->bool.
        FINITE f /\ ~(f = {}) /\
        (!s t. s IN f /\ t IN f ==> s SUBSET t \/ t SUBSET s)
        ==> UNIONS f IN f`,
  REWRITE_TAC [IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT THEN
  REWRITE_TAC [RIGHT_FORALL_IMP_THM, FORALL_IN_INSERT, UNIONS_INSERT] THEN
  REWRITE_TAC [FORALL_AND_THM, TAUT hol!`p ==> q /\ r <=> (p ==> q) /\ (p ==> r)`,
              NOT_INSERT_EMPTY] THEN
  MAP_EVERY X_GEN_TAC [hol!`s:A->bool`, hol!`f:(A->bool)->bool`] THEN
  ASM_CASES_TAC hol!`f:(A->bool)->bool = {}` THEN
  ASM_REWRITE_TAC [UNIONS_0, IN_INSERT, UNION_EMPTY] THEN
  DISCH_THEN (fun th => STRIP_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC [] THEN MATCH_MP_TAC (MESON []
   hol!`s UNION t = s \/ s UNION t = t
    ==> t IN f ==> s UNION t = s \/ s UNION t IN f`) THEN
  ASM SET_TAC [])

hol_thm INTERS_IN_CHAIN := prove
 (hol!`!f:(A->bool)->bool.
        FINITE f /\ ~(f = {}) /\
        (!s t. s IN f /\ t IN f ==> s SUBSET t \/ t SUBSET s)
        ==> INTERS f IN f`,
  REWRITE_TAC [IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT THEN
  REWRITE_TAC [RIGHT_FORALL_IMP_THM, FORALL_IN_INSERT, INTERS_INSERT] THEN
  REWRITE_TAC [FORALL_AND_THM, TAUT hol!`p ==> q /\ r <=> (p ==> q) /\ (p ==> r)`,
              NOT_INSERT_EMPTY] THEN
  MAP_EVERY X_GEN_TAC [hol!`s:A->bool`, hol!`f:(A->bool)->bool`] THEN
  ASM_CASES_TAC hol!`f:(A->bool)->bool = {}` THEN
  ASM_REWRITE_TAC [INTERS_0, IN_INSERT, INTER_UNIV] THEN
  DISCH_THEN (fun th => STRIP_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC [] THEN MATCH_MP_TAC (MESON []
   hol!`s INTER t = s \/ s INTER t = t
    ==> t IN f ==> s INTER t = s \/ s INTER t IN f`) THEN
  ASM SET_TAC [])

hol_thm FINITE_SUBSET_UNIONS_DIRECTED_EQ := prove
 (hol!`!f s:A->bool.
        ~(f = {}) /\
        (!t u. t IN f /\ u IN f
               ==> ?v. v IN f /\ t SUBSET v /\ u SUBSET v) /\
        FINITE s
        ==> (s SUBSET UNIONS f <=> ?t. t IN f /\ s SUBSET t)`,
  REWRITE_TAC [IMP_CONJ, RIGHT_FORALL_IMP_THM] THEN
  GEN_TAC THEN REPEAT DISCH_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC [INSERT_SUBSET] THEN ASM SET_TAC [])

hol_thm FINITE_SUBSET_UNIONS_CHAIN_EQ := prove
 (hol!`!f s:A->bool.
        ~(f = {}) /\
        (!t u. t IN f /\ u IN f ==> t SUBSET u \/ u SUBSET t) /\
        FINITE s
        ==> (s SUBSET UNIONS f <=> ?t. t IN f /\ s SUBSET t)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET_UNIONS_DIRECTED_EQ THEN
  ASM_MESON_TAC [SUBSET_REFL])

hol_thm FINITE_SUBSET_UNIONS_CHAIN := prove
 (hol!`!f s:A->bool.
        FINITE s /\ s SUBSET UNIONS f /\ ~(f = {}) /\
        (!t u. t IN f /\ u IN f ==> t SUBSET u \/ u SUBSET t)
        ==> ?t. t IN f /\ s SUBSET t`,
  SMT_TAC [FINITE_SUBSET_UNIONS_CHAIN_EQ])

/-! ### Recursion over finite sets; based on Ching-Tsun's code (archive 713). -/

hol_thm FINREC := new_recursive_definition num_RECURSION
  hol!`(FINREC (f:A->B->B) b s a 0 <=> (s = {}) /\ (a = b)) /\
   (FINREC (f:A->B->B) b s a (SUC n) <=>
                ?x c. x IN s /\
                      FINREC f b (s DELETE x) c n  /\
                      (a = f x c))`

hol_thm FINREC_1_LEMMA := prove
 (hol!`!(f:A->B->B) b s a. FINREC f b s a (SUC 0) <=> ?x. s = {x} /\ a = f x b`,
  REWRITE_TAC [FINREC] THEN
  REPEAT GEN_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN SET_TAC [])

hol_thm FINREC_SUC_LEMMA.lem := prove (hol!`s DELETE (x:A) DELETE y = s DELETE y DELETE x`,SET_TAC [])

hol_thm FINREC_SUC_LEMMA := prove
 (hol!`!(f:A->B->B) b.
         (!x y s. ~(x = y) ==> (f x (f y s) = f y (f x s)))
         ==> !n s z.
                FINREC f b s z (SUC n)
                ==> !x. x IN s ==> ?w. FINREC f b (s DELETE x) w n /\
                                       (z = f x w)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC [FINREC_1_LEMMA] THEN REWRITE_TAC [FINREC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC [IN_INSERT, NOT_IN_EMPTY] THEN
    DISCH_THEN SUBST1_TAC THEN EXISTS_TAC hol!`b:B` THEN
    ASM_REWRITE_TAC [] THEN SET_TAC [],
    REPEAT GEN_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [FINREC] THEN
    DISCH_THEN (X_CHOOSE_THEN hol!`y:A` MP_TAC) THEN
    DISCH_THEN (X_CHOOSE_THEN hol!`c:B` STRIP_ASSUME_TAC) THEN
    X_GEN_TAC hol!`x:A` THEN DISCH_TAC THEN
    ASM_CASES_TAC hol!`x:A = y` THEN ASM_REWRITE_TAC [] THENL
     [EXISTS_TAC hol!`c:B` THEN ASM_REWRITE_TAC [],
      UNDISCH_TAC hol!`FINREC (f:A->B->B) b (s DELETE y) c (SUC n)` THEN
      DISCH_THEN (ANTE_RES_THEN (MP_TAC ∘ SPEC hol!`x:A`)) THEN
      ASM_REWRITE_TAC [IN_DELETE] THEN
      DISCH_THEN (X_CHOOSE_THEN hol!`v:B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC hol!`(f:A->B->B) y v` THEN ASM_REWRITE_TAC [FINREC] THEN
      CONJ_TAC THENL
       [MAP_EVERY EXISTS_TAC [hol!`y:A`, hol!`v:B`] THEN
        ONCE_REWRITE_TAC [FINREC_SUC_LEMMA.lem] THEN ASM_REWRITE_TAC [IN_DELETE],
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []]]])

hol_thm FINREC_UNIQUE_LEMMA := prove
 (hol!`!(f:A->B->B) b.
         (!x y s. ~(x = y) ==> (f x (f y s) = f y (f x s)))
         ==> !n1 n2 s a1 a2.
                FINREC f b s a1 n1 /\ FINREC f b s a2 n2
                ==> (a1 = a2) /\ (n1 = n2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  INDUCT_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC [FINREC] THEN MESON_TAC [NOT_IN_EMPTY],
    REWRITE_TAC [FINREC] THEN MESON_TAC [NOT_IN_EMPTY],
    REWRITE_TAC [FINREC] THEN MESON_TAC [NOT_IN_EMPTY],
    IMP_RES_THEN ASSUME_TAC FINREC_SUC_LEMMA THEN REPEAT GEN_TAC THEN
    DISCH_THEN (fun th => MP_TAC (CONJUNCT1 th) THEN MP_TAC th) THEN
    DISCH_THEN (CONJUNCTS_THEN (ANTE_RES_THEN ASSUME_TAC)) THEN
    REWRITE_TAC [FINREC] THEN STRIP_TAC THEN ASM_SMT_TAC []])

hol_thm FINREC_EXISTS_LEMMA.lem := prove (hol!`~(x IN s ) ==> ((x:A INSERT s) DELETE x = s)`,SET_TAC [])

hol_thm FINREC_EXISTS_LEMMA := prove
 (hol!`!(f:A->B->B) b s. FINITE s ==> ?a n. FINREC f b s a n`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REPEAT STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC [hol!`b:B`, hol!`0`] THEN REWRITE_TAC [FINREC],
    MAP_EVERY EXISTS_TAC [hol!`(f:A->B->B) x a`, hol!`SUC n`] THEN
    REWRITE_TAC [FINREC] THEN MAP_EVERY EXISTS_TAC [hol!`x:A`, hol!`a:B`] THEN
    FIRST_ASSUM (fun th => ASM_REWRITE_TAC [MATCH_MP FINREC_EXISTS_LEMMA.lem th, IN_INSERT])])

hol_thm FINREC_FUN_LEMMA := prove
 (hol!`!P (R:A->B->C->bool).
       (!s. P s ==> ?a n. R s a n) /\
       (!n1 n2 s a1 a2. R s a1 n1 /\ R s a2 n2 ==> (a1 = a2) /\ (n1 = n2))
       ==> ?f. !s a. P s ==> ((?n. R s a n) <=> (f s = a))`,
  SMT_TAC [])

hol_thm FINREC_FUN := prove
 (hol!`!(f:A->B->B) b.
        (!x y s. ~(x = y) ==> (f x (f y s) = f y (f x s)))
        ==> ?g. (g {} = b) /\
                !s x. FINITE s /\ x IN s
                      ==> (g s = f x (g (s DELETE x)))`,
  REPEAT STRIP_TAC THEN IMP_RES_THEN MP_TAC FINREC_UNIQUE_LEMMA THEN
  DISCH_THEN (MP_TAC ∘ SPEC hol!`b:B`) THEN DISCH_THEN
   (MP_TAC ∘ CONJ (SPECL [hol!`f:A->B->B`, hol!`b:B`] FINREC_EXISTS_LEMMA)) THEN
  DISCH_THEN (MP_TAC ∘ MATCH_MP FINREC_FUN_LEMMA) THEN
  DISCH_THEN (X_CHOOSE_TAC hol!`g:(A->bool)->B`) THEN
  EXISTS_TAC hol!`g:(A->bool)->B` THEN CONJ_TAC THENL
   [SUBGOAL_THEN hol!`FINITE(EMPTY:A->bool)`
    (ANTE_RES_THEN (fun th => GEN_REWRITE_TAC I [GSYM th])) THENL
     [REWRITE_TAC [FINITE_RULES],
      EXISTS_TAC hol!`0` THEN REWRITE_TAC [FINREC]],
    REPEAT STRIP_TAC THEN
    ANTE_RES_THEN MP_TAC (ASSUME hol!`FINITE(s:A->bool)`) THEN
    DISCH_THEN (ASSUME_TAC ∘ GSYM) THEN ASM_REWRITE_TAC [] THEN
    FIRST_ASSUM (MP_TAC ∘ SPEC hol!`(g:(A->bool)->B) s`) THEN
    REWRITE_TAC [] THEN REWRITE_TAC [LEFT_IMP_EXISTS_THM] THEN
    INDUCT_TAC THENL
     [ASM_REWRITE_TAC [FINREC] THEN DISCH_TAC THEN UNDISCH_TAC hol!`x:A IN s` THEN
      ASM_REWRITE_TAC [NOT_IN_EMPTY],
      IMP_RES_THEN ASSUME_TAC FINREC_SUC_LEMMA THEN
      DISCH_THEN (ANTE_RES_THEN (MP_TAC ∘ SPEC hol!`x:A`)) THEN
      ASM_REWRITE_TAC [] THEN
      DISCH_THEN (X_CHOOSE_THEN hol!`w:B` (CONJUNCTS_THEN ASSUME_TAC)) THEN
      SUBGOAL_THEN hol!`(g (s DELETE x:A) = w:B)` SUBST1_TAC THENL
       [SUBGOAL_THEN hol!`FINITE(s DELETE x:A)` MP_TAC THENL
         [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC hol!`s:A->bool` THEN
          ASM_REWRITE_TAC [] THEN SET_TAC [],
          DISCH_THEN (ANTE_RES_THEN (MP_TAC ∘ GSYM)) THEN
          DISCH_THEN (fun th => REWRITE_TAC [th]) THEN
          EXISTS_TAC hol!`n:num` THEN ASM_REWRITE_TAC []],
        ASM_REWRITE_TAC []]]])

hol_thm SET_RECURSION_LEMMA := prove
 (hol!`!(f:A->B->B) b.
        (!x y s. ~(x = y) ==> (f x (f y s) = f y (f x s)))
        ==> ?g. (g {} = b) /\
                !x s. FINITE s
                      ==> (g (x INSERT s) =
                                if x IN s then g s else f x (g s))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (MP_TAC ∘ SPEC hol!`b:B` ∘ MATCH_MP FINREC_FUN) THEN
  DISCH_THEN (X_CHOOSE_THEN hol!`g:(A->bool)->B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC hol!`g:(A->bool)->B` THEN ASM_REWRITE_TAC [] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC [] THEN
  DISCH_TAC THENL
   [AP_TERM_TAC THEN REWRITE_TAC [GSYM ABSORPTION] THEN ASM_REWRITE_TAC [],
    SUBGOAL_THEN hol!`FINITE(x:A INSERT s) /\ x IN (x INSERT s)` MP_TAC THENL
     [REWRITE_TAC [IN_INSERT] THEN ASM_MESON_TAC [FINITE_RULES],
      DISCH_THEN (ANTE_RES_THEN SUBST1_TAC) THEN
      REPEAT AP_TERM_TAC THEN UNDISCH_TAC hol!`~(x:A IN s)` THEN SET_TAC []]])

hol_thm ITSET := new_definition
  hol!`ITSET (f:A->B->B) s b =
        (@g. (g {} = b) /\
             !x s. FINITE s
                   ==> (g (x INSERT s) = if x IN s then g s else f x (g s)))
        s`

hol_thm FINITE_RECURSION := prove
 (hol!`!(f:A->B->B) b.
        (!x y s. ~(x = y) ==> (f x (f y s) = f y (f x s)))
        ==> (ITSET f {} b = b) /\
            !x s. FINITE s
                  ==> (ITSET f (x INSERT s) b =
                       if x IN s then ITSET f s b
                                 else f x (ITSET f s b))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [ITSET] THEN
  CONV_TAC SELECT_CONV THEN MATCH_MP_TAC SET_RECURSION_LEMMA THEN
  ASM_REWRITE_TAC [])

hol_thm FINITE_RECURSION_DELETE := prove
 (hol!`!(f:A->B->B) b.
        (!x y s. ~(x = y) ==> (f x (f y s) = f y (f x s)))
        ==> (ITSET f {} b = b) /\
            !x s. FINITE s
                  ==> (ITSET f s b =
                       if x IN s then f x (ITSET f (s DELETE x) b)
                                 else ITSET f (s DELETE x) b)`,
  REPEAT GEN_TAC THEN DISCH_THEN (MP_TAC ∘ MATCH_MP FINITE_RECURSION) THEN
  DISCH_THEN (STRIP_ASSUME_TAC ∘ SPEC hol!`b:B`) THEN ASM_REWRITE_TAC [] THEN
  REPEAT GEN_TAC THEN ASM_CASES_TAC hol!`x:A IN s` THEN ASM_REWRITE_TAC [] THENL
   [DISCH_THEN (MP_TAC ∘ MATCH_MP FINITE_DELETE_IMP) THEN
    DISCH_THEN (ANTE_RES_THEN MP_TAC ∘ SPEC hol!`x:A`) THEN
    DISCH_THEN (MP_TAC ∘ SPEC hol!`x:A`) THEN
    REWRITE_TAC [IN_DELETE] THEN DISCH_THEN (SUBST1_TAC ∘ SYM) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN UNDISCH_TAC hol!`x:A IN s` THEN SET_TAC [],
    DISCH_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    UNDISCH_TAC hol!`~(x:A IN s)` THEN SET_TAC []])

hol_thm ITSET_EQ := prove
 (hol!`!s (f:A->B->B) g b.
        FINITE(s) /\ (!x. x IN s ==> (f x = g x)) /\
        (!x y s. ~(x = y) ==> (f x (f y s) = f y (f x s))) /\
        (!x y s. ~(x = y) ==> (g x (g y s) = g y (g x s)))
        ==> (ITSET f s b = ITSET g s b)`,
  ONCE_REWRITE_TAC [IMP_CONJ] THEN
  REWRITE_TAC [RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC [FINITE_RECURSION, NOT_IN_EMPTY, IN_INSERT] THEN
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
  FIRST_ASSUM (MATCH_MP_TAC ∘ REWRITE_RULE [RIGHT_IMP_FORALL_THM]) THEN
  ASM_MESON_TAC [])

/-! ### Cardinality. -/

hol_thm CARD := new_definition
 hol!`CARD (s:A->bool) = ITSET (\x n. SUC n) s 0`

hol_thm CARD_CLAUSES := prove
 (hol!`(CARD ({}:A->bool) = 0) /\
   (!(x:A) s. FINITE s ==>
                 (CARD (x INSERT s) =
                      if x IN s then CARD s else SUC(CARD s)))`,
  MP_TAC (ISPECL [hol!`\(x:A) n. SUC n`, hol!`0`] FINITE_RECURSION) THEN
  REWRITE_TAC [CARD])

hol_thm CARD_UNION := prove
 (hol!`!(s:A->bool) t. FINITE(s) /\ FINITE(t) /\ (s INTER t = EMPTY)
         ==> (CARD (s UNION t) = CARD s + CARD t)`,
  REWRITE_TAC [TAUT hol!`a /\ b /\ c ==> d <=> a ==> b /\ c ==> d`] THEN
  REWRITE_TAC [RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC [UNION_EMPTY, CARD_CLAUSES, INTER_EMPTY, ADD_CLAUSES] THEN
  X_GEN_TAC hol!`x:A` THEN X_GEN_TAC hol!`s:A->bool` THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN hol!`(x:A INSERT s) UNION t = x INSERT (s UNION t)`
  SUBST1_TAC THENL [SET_TAC [], ALL_TAC] THEN
  SUBGOAL_THEN hol!`FINITE ((s:A->bool) UNION t) /\ FINITE s`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC [] THEN MATCH_MP_TAC FINITE_UNION_IMP THEN
    ASM_REWRITE_TAC [], ALL_TAC] THEN
  MP_TAC (ISPECL [hol!`x:A`, hol!`s:A->bool`] (CONJUNCT2 CARD_CLAUSES)) THEN
  MP_TAC (ISPECL [hol!`x:A`, hol!`s:A->bool UNION t`] (CONJUNCT2 CARD_CLAUSES)) THEN
  ASM_REWRITE_TAC [] THEN DISCH_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC [] THEN
  SUBGOAL_THEN hol!`~(x:A IN (s UNION t))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC [IN_UNION] THEN
    UNDISCH_TAC hol!`(x:A INSERT s) INTER t = EMPTY` THEN
    REWRITE_TAC [EXTENSION, IN_INSERT, IN_INTER, NOT_IN_EMPTY] THEN
    MESON_TAC [],
    ASM_REWRITE_TAC [SUC_INJ, ADD_CLAUSES] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN
    UNDISCH_TAC hol!`x:A INSERT s INTER t = EMPTY` THEN SET_TAC []])

hol_thm CARD_DELETE := prove
 (hol!`!x:A s. FINITE(s)
           ==> (CARD(s DELETE x) = if x IN s then CARD(s) - 1 else CARD(s))`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
   [SUBGOAL_THEN hol!`s = x:A INSERT (s DELETE x)`
     (fun th => GEN_REWRITE_TAC (RAND_CONV ∘ ONCE_DEPTH_CONV) [th])
    THENL [UNDISCH_TAC hol!`x:A IN s` THEN SET_TAC [], ALL_TAC] THEN
    ASM_SIMP_TAC [CARD_CLAUSES, FINITE_DELETE, IN_DELETE, SUC_SUB1],
    AP_TERM_TAC THEN UNDISCH_TAC hol!`~(x:A IN s)` THEN SET_TAC []])

hol_thm CARD_UNION_EQ := prove
 (hol!`!s t u:A->bool.
        FINITE u /\ s INTER t = {} /\ s UNION t = u
        ==> (CARD s + CARD t = CARD u)`,
  MESON_TAC [CARD_UNION, FINITE_SUBSET, SUBSET_UNION])

hol_thm CARD_DIFF := prove
 (hol!`!s t:A->bool. FINITE s /\ t SUBSET s ==> CARD(s DIFF t) = CARD s - CARD t`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC (ARITH_RULE hol!`a + b:num = c ==> a = c - b`) THEN
  MATCH_MP_TAC CARD_UNION_EQ THEN ASM_SIMP_TAC [] THEN ASM SET_TAC [])

hol_thm CARD_EQ_0 := prove
 (hol!`!s:A->bool. FINITE s ==> ((CARD s = 0) <=> (s = {}))`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC [CARD_CLAUSES, NOT_INSERT_EMPTY, NOT_SUC])

hol_thm CARD_SING := prove
 (hol!`!a:A. CARD {a} = 1`,
  SIMP_TAC [CARD_CLAUSES, FINITE_INSERT, FINITE_EMPTY, NOT_IN_EMPTY, ARITH])

hol_thm CARD_LE_2 := prove
 (hol!`!a (b:A). CARD{a,b} <= 2`,
  SMT_TAC [CARD_CLAUSES, FINITE_EMPTY, FINITE_INSERT])

hol_thm CARD_LE_3 := prove
 (hol!`!a b (c:A). CARD{a,b,c} <= 3`,
  SMT_TAC [CARD_CLAUSES, FINITE_EMPTY, FINITE_INSERT])

hol_thm CARD_LE_4 := prove
 (hol!`!a b c (d:A). CARD{a,b,c,d} <= 4`,
  SMT_TAC [CARD_CLAUSES, FINITE_EMPTY, FINITE_INSERT])

/-! ### A stronger still form of induction where we get to choose the element. -/

hol_thm FINITE_INDUCT_DELETE := prove
 (hol!`!P. P {} /\
       (!s. FINITE s /\ ~(s = {}) ==> ?x. x IN s /\ (P(s DELETE x) ==> P s))
       ==> !s:A->bool. FINITE s ==> P s`,
  GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN WF_INDUCT_TAC hol!`CARD(s:A->bool)` THEN
  ASM_CASES_TAC hol!`s:A->bool = {}` THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN
  UNDISCH_TAC
   hol!`!s. FINITE s /\ ~(s = {}) ==> ?x:A. x IN s /\ (P(s DELETE x) ==> P s)` THEN
  DISCH_THEN (MP_TAC ∘ SPEC hol!`s:A->bool`) THEN ASM_REWRITE_TAC [] THEN
  DISCH_THEN (X_CHOOSE_THEN hol!`x:A` (CONJUNCTS_THEN2 ASSUME_TAC MATCH_MP_TAC)) THEN
  FIRST_X_ASSUM (MP_TAC ∘ SPEC hol!`s DELETE (x:A)`) THEN
  ASM_SIMP_TAC [FINITE_DELETE, CARD_DELETE, CARD_EQ_0,
               ARITH_RULE hol!`n - 1 < n <=> ~(n = 0)`])

/-! ### Relational form is often more useful. -/

hol_thm HAS_SIZE := new_definition
  hol!`(s:A->bool) HAS_SIZE n <=> FINITE s /\ CARD s = n`

hol_thm HAS_SIZE_CARD := prove
 (hol!`!(s:A->bool) n. s HAS_SIZE n ==> CARD s = n`,
  SIMP_TAC [HAS_SIZE])

hol_thm HAS_SIZE_0 := prove
 (hol!`!(s:A->bool). s HAS_SIZE 0 <=> (s = {})`,
  REPEAT GEN_TAC THEN REWRITE_TAC [HAS_SIZE] THEN
  EQ_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC [FINITE_RULES, CARD_CLAUSES] THEN
  FIRST_ASSUM (MP_TAC ∘ CONJUNCT2) THEN
  FIRST_ASSUM (MP_TAC ∘ CONJUNCT1) THEN
  SPEC_TAC (hol!`s:A->bool`, hol!`s:A->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC [NOT_INSERT_EMPTY] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (fun th => REWRITE_TAC [MATCH_MP (CONJUNCT2 CARD_CLAUSES) th]) THEN
  ASM_REWRITE_TAC [NOT_SUC])

hol_thm HAS_SIZE_SUC := prove
 (hol!`!(s:A->bool) n. s HAS_SIZE (SUC n) <=>
                   ~(s = {}) /\ !a. a IN s ==> (s DELETE a) HAS_SIZE n`,
  REPEAT GEN_TAC THEN REWRITE_TAC [HAS_SIZE] THEN
  ASM_CASES_TAC hol!`s:A->bool = {}` THEN
  ASM_REWRITE_TAC [CARD_CLAUSES, FINITE_RULES, NOT_IN_EMPTY, NOT_SUC] THEN
  REWRITE_TAC [FINITE_DELETE] THEN
  ASM_CASES_TAC hol!`FINITE(s:A->bool)` THEN
  ASM_REWRITE_TAC [NOT_FORALL_THM, MEMBER_NOT_EMPTY] THEN
  EQ_TAC THEN REPEAT STRIP_TAC THENL
   [MP_TAC (ISPECL [hol!`a:A`, hol!`s DELETE a:A`] (CONJUNCT2 CARD_CLAUSES)) THEN
    ASM_REWRITE_TAC [FINITE_DELETE, IN_DELETE] THEN
    SUBGOAL_THEN hol!`a INSERT (s DELETE a:A) = s` SUBST1_TAC THENL
     [UNDISCH_TAC hol!`a:A IN s` THEN SET_TAC [],
      ASM_REWRITE_TAC [SUC_INJ] THEN MESON_TAC []],
    FIRST_ASSUM (MP_TAC ∘ GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
    DISCH_THEN (X_CHOOSE_TAC hol!`a:A`) THEN
    MP_TAC (ISPECL [hol!`a:A`, hol!`s DELETE a:A`] (CONJUNCT2 CARD_CLAUSES)) THEN
    ASM_REWRITE_TAC [FINITE_DELETE, IN_DELETE] THEN
    SUBGOAL_THEN hol!`a INSERT (s DELETE a:A) = s` SUBST1_TAC THENL
     [UNDISCH_TAC hol!`a:A IN s` THEN SET_TAC [],
      ASM_MESON_TAC []]])

hol_thm HAS_SIZE_UNION := prove
 (hol!`!(s:A->bool) t m n.
        s HAS_SIZE m /\ t HAS_SIZE n /\ DISJOINT s t
        ==> (s UNION t) HAS_SIZE (m + n)`,
  SIMP_TAC [HAS_SIZE, FINITE_UNION, DISJOINT, CARD_UNION])

hol_thm HAS_SIZE_DIFF := prove
 (hol!`!(s:A->bool) t m n.
        s HAS_SIZE m /\ t HAS_SIZE n /\ t SUBSET s
        ==> (s DIFF t) HAS_SIZE (m - n)`,
  SIMP_TAC [HAS_SIZE, FINITE_DIFF, CARD_DIFF])

hol_thm HAS_SIZE_UNIONS := prove
 (hol!`!s t:A->B->bool m n.
        s HAS_SIZE m /\
        (!x. x IN s ==> t(x) HAS_SIZE n) /\
        (!x y. x IN s /\ y IN s /\ ~(x = y) ==> DISJOINT (t x) (t y))
        ==> UNIONS {t(x) | x IN s} HAS_SIZE (m * n)`,
  GEN_REWRITE_TAC (funpow 4 BINDER_CONV ∘ funpow 2 LAND_CONV) [HAS_SIZE] THEN
  REWRITE_TAC [GSYM CONJ_ASSOC] THEN
  ONCE_REWRITE_TAC [IMP_CONJ] THEN REWRITE_TAC [RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC [CARD_CLAUSES] THEN
    DISCH_THEN (CONJUNCTS_THEN2 (SUBST1_TAC ∘ SYM) (K ALL_TAC)) THEN
    REWRITE_TAC [MULT_CLAUSES, HAS_SIZE_0, EMPTY_UNIONS] THEN
    REWRITE_TAC [IN_ELIM_THM, NOT_IN_EMPTY],
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [hol!`x:A`, hol!`s:A->bool`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [hol!`t:A->B->bool`, hol!`m:num`, hol!`n:num`] THEN
  ASM_SIMP_TAC [CARD_CLAUSES] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (SUBST1_TAC ∘ SYM) STRIP_ASSUME_TAC) THEN
  REWRITE_TAC [SET_RULE
   hol!`UNIONS {t y | y IN x INSERT s} = t x UNION UNIONS {t y | y IN s}`] THEN
  REWRITE_TAC [ARITH_RULE hol!`SUC a * b = b + a * b`] THEN
  MATCH_MP_TAC HAS_SIZE_UNION THEN ASM_SIMP_TAC [IN_INSERT] THEN
  REWRITE_TAC [SET_RULE
   hol!`DISJOINT a (UNIONS s) <=> !x. x IN s ==> DISJOINT a x`] THEN
  ASM_SIMP_TAC [IN_ELIM_THM, LEFT_IMP_EXISTS_THM] THEN
  ASM_SMT_TAC [IN_INSERT])

hol_thm FINITE_HAS_SIZE := prove
 (hol!`!s:A->bool. FINITE s <=> s HAS_SIZE CARD s`,
  REWRITE_TAC [HAS_SIZE])

/-! ### This is often more useful as a rewrite. -/

hol_thm HAS_SIZE_CLAUSES.lemma := SET_RULE hol!`a IN s ==> (s = a INSERT (s DELETE a))`

hol_thm HAS_SIZE_CLAUSES := prove
 (hol!`(s HAS_SIZE 0 <=> s = {}) /\
   (s HAS_SIZE (SUC n) <=>
        ?(a:A) t. t HAS_SIZE n /\ ~(a IN t) /\ (s = a INSERT t))`,
  REWRITE_TAC [HAS_SIZE_0] THEN REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REWRITE_TAC [HAS_SIZE_SUC, GSYM MEMBER_NOT_EMPTY] THEN
    MESON_TAC [HAS_SIZE_CLAUSES.lemma, IN_DELETE],
    SIMP_TAC [LEFT_IMP_EXISTS_THM, HAS_SIZE, CARD_CLAUSES, FINITE_INSERT]])

/-! ### Produce an explicit expansion for "s HAS_SIZE n" for numeral n. -/

hol_thm HAS_SIZE_CONV.pth := prove
 (hol!`(~((a:A) IN {}) /\ P <=> P) /\
     (~(a IN {b}) /\ P <=> ~(a = b) /\ P) /\
     (~(a IN (b INSERT cs)) /\ P <=> ~(a = b) /\ ~(a IN cs) /\ P)`,
  SET_TAC [])

hol_thm HAS_SIZE_CONV.qth := prove
 (hol!`((?s. s HAS_SIZE 0 /\ P s) <=> P {}) /\
     ((?s. s HAS_SIZE (SUC n) /\ P s) <=>
      (?(a:A) s. s HAS_SIZE n /\ ~(a IN s) /\ P(a INSERT s)))`,
  REWRITE_TAC [HAS_SIZE_CLAUSES] THEN MESON_TAC [])

hol_step do
  freeze_net "HAS_SIZE_CONV.qconv_0" [CONJUNCT1 HAS_SIZE_CONV.qth]
  freeze_net "HAS_SIZE_CONV.qconv_1" [CONJUNCT2 HAS_SIZE_CONV.qth]
  freeze_net "HAS_SIZE_CONV.rconv_0" [CONJUNCT1 HAS_SIZE_CONV.pth]
  freeze_net "HAS_SIZE_CONV.rconv_1" [CONJUNCT2 HAS_SIZE_CONV.pth]
  freeze_net "HAS_SIZE_CONV.0" [CONJUNCT1 HAS_SIZE_CLAUSES]
  freeze_net "HAS_SIZE_CONV.1" [CONJUNCT2 HAS_SIZE_CLAUSES]

namespace HAS_SIZE_CONV

private def conv (name : String) : Conv := FROZEN_REWRITE_CONV ("HAS_SIZE_CONV." ++ name) I

partial def EXISTS_HAS_SIZE_AND_CONV : TermConv := fun tm => do
  (← conv "qconv_0" ORELSEC
    (BINDER_CONV (LAND_CONV (RAND_CONV num_CONV)) THENC
     conv "qconv_1" THENC
     BINDER_CONV EXISTS_HAS_SIZE_AND_CONV)) tm

partial def NOT_IN_INSERT_CONV : TermConv := fun tm => do
  (← (conv "rconv_0" THENC NOT_IN_INSERT_CONV) ORELSEC
    (conv "rconv_1" THENC RAND_CONV NOT_IN_INSERT_CONV) ORELSEC
    ALL_CONV) tm

end HAS_SIZE_CONV

open HAS_SIZE_CONV in
def HAS_SIZE_CONV : TermConv := fun tm => do
  let th ← (← conv "0" ORELSEC
    (RAND_CONV num_CONV THENC conv "1" THENC BINDER_CONV EXISTS_HAS_SIZE_AND_CONV)) tm
  let tm' ← rand (concl th)
  let (evs, _) := strip_exists tm'
  if evs.isEmpty then return th else
  let th' ← (← funpow evs.length BINDER_CONV NOT_IN_INSERT_CONV) tm'
  TRANS th th'

/-! ### Various useful lemmas about cardinalities of unions etc. -/

hol_thm CARD_SUBSET_EQ := prove
 (hol!`!(a:A->bool) b. FINITE b /\ a SUBSET b /\ (CARD a = CARD b) ==> (a = b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [hol!`a:A->bool`, hol!`b DIFF (a:A->bool)`] CARD_UNION) THEN
  SUBGOAL_THEN hol!`FINITE(a:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC [FINITE_SUBSET], ALL_TAC] THEN
  SUBGOAL_THEN hol!`FINITE(b:A->bool DIFF a)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC hol!`b:A->bool` THEN
    ASM_REWRITE_TAC [] THEN SET_TAC [], ALL_TAC] THEN
  SUBGOAL_THEN hol!`a:A->bool INTER (b DIFF a) = EMPTY` ASSUME_TAC THENL
   [SET_TAC [], ALL_TAC] THEN
  ASM_REWRITE_TAC [] THEN
  SUBGOAL_THEN hol!`a UNION (b:A->bool DIFF a) = b` ASSUME_TAC THENL
   [UNDISCH_TAC hol!`a:A->bool SUBSET b` THEN SET_TAC [], ALL_TAC] THEN
  ASM_REWRITE_TAC [] THEN
  REWRITE_TAC [ARITH_RULE hol!`(a = a + b) <=> (b = 0)`] THEN DISCH_TAC THEN
  SUBGOAL_THEN hol!`b:A->bool DIFF a = EMPTY` MP_TAC THENL
   [REWRITE_TAC [GSYM HAS_SIZE_0] THEN
    ASM_REWRITE_TAC [HAS_SIZE],
    UNDISCH_TAC hol!`a:A->bool SUBSET b` THEN SET_TAC []])

hol_thm CARD_SUBSET := prove
 (hol!`!(a:A->bool) b. a SUBSET b /\ FINITE(b) ==> CARD(a) <= CARD(b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN hol!`b:A->bool = a UNION (b DIFF a)` SUBST1_TAC THENL
   [UNDISCH_TAC hol!`a:A->bool SUBSET b` THEN SET_TAC [], ALL_TAC] THEN
  SUBGOAL_THEN
   hol!`CARD (a UNION b DIFF a) = CARD(a:A->bool) + CARD(b DIFF a)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CARD_UNION THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC hol!`b:A->bool` THEN
      ASM_REWRITE_TAC [],
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC hol!`b:A->bool` THEN
      ASM_REWRITE_TAC [] THEN SET_TAC [],
      SET_TAC []],
    ARITH_TAC])

hol_thm CARD_SUBSET_LE := prove
 (hol!`!(a:A->bool) b. FINITE b /\ a SUBSET b /\ CARD b <= CARD a ==> a = b`,
  MESON_TAC [CARD_SUBSET, CARD_SUBSET_EQ, LE_ANTISYM])

hol_thm SUBSET_CARD_EQ := prove
 (hol!`!s t:A->bool. FINITE t /\ s SUBSET t ==> (CARD s = CARD t <=> s = t)`,
  MESON_TAC [CARD_SUBSET_EQ, LE_ANTISYM, CARD_SUBSET])

hol_thm FINITE_CARD_LE_SUBSET := prove
 (hol!`!s (t:A->bool) n.
        s SUBSET t /\ FINITE t /\ CARD t <= n
        ==> FINITE s /\ CARD s <= n`,
  MESON_TAC [FINITE_SUBSET, CARD_SUBSET, LE_TRANS])

hol_thm CARD_PSUBSET := prove
 (hol!`!(a:A->bool) b. a PSUBSET b /\ FINITE(b) ==> CARD(a) < CARD(b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC [SET_RULE
   hol!`a PSUBSET b <=> ?x. x IN b /\ ~(x IN a) /\ a SUBSET (b DELETE x)` ] THEN
  DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN (X_CHOOSE_THEN hol!`x:A` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC hol!`CARD(b DELETE (x:A))` THEN
  ASM_SIMP_TAC [CARD_SUBSET, FINITE_DELETE] THEN
  ASM_SIMP_TAC [CARD_DELETE, ARITH_RULE hol!`n - 1 < n <=> ~(n = 0)`] THEN
  ASM_MESON_TAC [CARD_EQ_0, MEMBER_NOT_EMPTY])

hol_thm CARD_PSUBSET_IMP := prove
 (hol!`!a b:A->bool. a SUBSET b /\ ~(CARD a = CARD b) ==> a PSUBSET b`,
  REWRITE_TAC [PSUBSET] THEN MESON_TAC [])

hol_thm CARD_PSUBSET_EQ := prove
 (hol!`!a b:A->bool. FINITE b /\ a SUBSET b ==> (a PSUBSET b <=> CARD a < CARD b)`,
  MESON_TAC [CARD_PSUBSET_IMP, CARD_PSUBSET, LT_REFL])

hol_thm CARD_UNION_LE := prove
 (hol!`!s t:A->bool.
        FINITE s /\ FINITE t ==> CARD(s UNION t) <= CARD(s) + CARD(t)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC hol!`CARD(s:A->bool) + CARD(t DIFF s)` THEN
  ASM_SIMP_TAC [LE_ADD_LCANCEL, CARD_SUBSET, SUBSET_DIFF, FINITE_DIFF] THEN
  MATCH_MP_TAC EQ_IMP_LE THEN
  ONCE_REWRITE_TAC [SET_RULE hol!`s UNION t = s UNION (t DIFF s)`] THEN
  MATCH_MP_TAC CARD_UNION THEN ASM_SIMP_TAC [FINITE_DIFF] THEN SET_TAC [])

hol_thm FINITE_CARD_LE_UNION := prove
 (hol!`!s (t:A->bool) m n.
        (FINITE s /\ CARD s <= m) /\
        (FINITE t /\ CARD t <= n)
        ==> FINITE(s UNION t) /\ CARD(s UNION t) <= m + n`,
  MESON_TAC [FINITE_UNION, CARD_UNION_LE, LE_ADD2, LE_TRANS])

hol_thm CARD_UNIONS_LE := prove
 (hol!`!s t:A->B->bool m n.
        s HAS_SIZE m /\ (!x. x IN s ==> FINITE(t x) /\ CARD(t x) <= n)
        ==> CARD(UNIONS {t(x) | x IN s}) <= m * n`,
  GEN_REWRITE_TAC (funpow 4 BINDER_CONV ∘ funpow 2 LAND_CONV) [HAS_SIZE] THEN
  REWRITE_TAC [GSYM CONJ_ASSOC] THEN
  ONCE_REWRITE_TAC [IMP_CONJ] THEN REWRITE_TAC [RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THEN
  REWRITE_TAC [SET_RULE hol!`UNIONS {t x | x IN {}} = {}`, CARD_CLAUSES, LE_0] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  ASM_SIMP_TAC [CARD_CLAUSES, FINITE_RULES] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (SUBST_ALL_TAC ∘ SYM) ASSUME_TAC) THEN
  REWRITE_TAC [SET_RULE
   hol!`UNIONS {t x | x IN a INSERT s} = t(a) UNION UNIONS {t x | x IN s}`] THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC
   hol!`CARD((t:A->B->bool) x) + CARD(UNIONS {(t:A->B->bool) y | y IN s})` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_UNION_LE THEN ASM_SIMP_TAC [IN_INSERT] THEN
    REWRITE_TAC [SET_RULE hol!`{t x | x IN s} = IMAGE t s`] THEN
    ASM_SIMP_TAC [FINITE_FINITE_UNIONS, FINITE_IMAGE, FORALL_IN_IMAGE,
                 IN_INSERT],
    MATCH_MP_TAC (ARITH_RULE hol!`a <= n /\ b <= x * n ==> a + b <= SUC x * n`) THEN
    ASM_SIMP_TAC [IN_INSERT]])

hol_thm CARD_UNION_GEN := prove
 (hol!`!s t:A->bool.
        FINITE s /\ FINITE t
        ==> CARD(s UNION t) = (CARD(s) + CARD(t)) - CARD(s INTER t)`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC [SET_RULE hol!`s UNION t = s UNION (t DIFF s)`] THEN
  ASM_SIMP_TAC [ARITH_RULE hol!`x:num <= y ==> (a + y) - x = a + (y - x)`,
               CARD_SUBSET, INTER_SUBSET, GSYM CARD_DIFF] THEN
  REWRITE_TAC [SET_RULE hol!`t DIFF (s INTER t) = t DIFF s`] THEN
  MATCH_MP_TAC CARD_UNION THEN ASM_SIMP_TAC [FINITE_DIFF] THEN SET_TAC [])

hol_thm CARD_UNION_OVERLAP_EQ := prove
 (hol!`!s t:A->bool.
        FINITE s /\ FINITE t
        ==> (CARD(s UNION t) = CARD s + CARD t <=> s INTER t = {})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC [CARD_UNION_GEN] THEN
  REWRITE_TAC [ARITH_RULE hol!`a - b = a <=> b = 0 \/ a = 0`] THEN
  ASM_SIMP_TAC [ADD_EQ_0, CARD_EQ_0, FINITE_INTER] THEN SET_TAC [])

hol_thm CARD_UNION_OVERLAP := prove
 (hol!`!s t:A->bool.
        FINITE s /\ FINITE t /\ CARD(s UNION t) < CARD(s) + CARD(t)
        ==> ~(s INTER t = {})`,
  SIMP_TAC [GSYM CARD_UNION_OVERLAP_EQ] THEN ARITH_TAC)

/-! ### Cardinality of image under maps, injective or general. -/

hol_thm CARD_IMAGE_INJ := prove
 (hol!`!(f:A->B) s. (!x y. x IN s /\ y IN s /\ (f(x) = f(y)) ==> (x = y)) /\
                FINITE s ==> (CARD (IMAGE f s) = CARD s)`,
  GEN_TAC THEN
  REWRITE_TAC [TAUT hol!`a /\ b ==> c <=> b ==> a ==> c`] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC [NOT_IN_EMPTY, IMAGE_CLAUSES] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC [CARD_CLAUSES, FINITE_IMAGE, IN_IMAGE] THEN
  COND_CASES_TAC THEN ASM_MESON_TAC [IN_INSERT])

hol_thm HAS_SIZE_IMAGE_INJ := prove
 (hol!`!(f:A->B) s n.
        (!x y. x IN s /\ y IN s /\ (f(x) = f(y)) ==> (x = y)) /\ s HAS_SIZE n
        ==> (IMAGE f s) HAS_SIZE n`,
  SIMP_TAC [HAS_SIZE, FINITE_IMAGE] THEN SMT_TAC [CARD_IMAGE_INJ])

hol_thm CARD_IMAGE_LE := prove
 (hol!`!(f:A->B) s. FINITE s ==> CARD(IMAGE f s) <= CARD s`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC [IMAGE_CLAUSES, CARD_CLAUSES, FINITE_IMAGE, LE_REFL] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  DISCH_THEN (MP_TAC ∘ CONJUNCT1) THEN ARITH_TAC)

hol_thm FINITE_CARD_LE_IMAGE := prove
 (hol!`!(f:A->B) s n.
        FINITE s /\ CARD s <= n ==> FINITE(IMAGE f s) /\ CARD(IMAGE f s) <= n`,
  MESON_TAC [CARD_IMAGE_LE, LE_TRANS, FINITE_IMAGE])

hol_thm CARD_IMAGE_INJ_EQ := prove
 (hol!`!f:A->B s t.
        FINITE s /\
        (!x. x IN s ==> f(x) IN t) /\
        (!y. y IN t ==> ?!x. x IN s /\ f(x) = y)
        ==> CARD t = CARD s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN hol!`t = IMAGE (f:A->B) s` SUBST1_TAC THENL
   [REWRITE_TAC [EXTENSION, IN_IMAGE] THEN ASM_MESON_TAC [],
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_MESON_TAC []])

hol_thm CARD_SUBSET_IMAGE := prove
 (hol!`!(f:A->B) s t. FINITE t /\ s SUBSET IMAGE f t ==> CARD s <= CARD t`,
  MESON_TAC [LE_TRANS, FINITE_IMAGE, CARD_IMAGE_LE, CARD_SUBSET])

hol_thm HAS_SIZE_IMAGE_INJ_EQ := prove
 (hol!`!(f:A->B) s n.
        (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
        ==> ((IMAGE f s) HAS_SIZE n <=> s HAS_SIZE n)`,
  SMT_TAC [CARD_IMAGE_INJ, FINITE_IMAGE_INJ_EQ, HAS_SIZE])

hol_thm CARD_IMAGE_EQ_INJ := prove
 (hol!`!f:A->B s.
        FINITE s
        ==> (CARD(IMAGE f s) = CARD s <=>
             !x y. x IN s /\ y IN s /\ f x = f y ==> x = y)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC, ASM_SMT_TAC [CARD_IMAGE_INJ]] THEN
  MAP_EVERY X_GEN_TAC [hol!`x:A`, hol!`y:A`] THEN STRIP_TAC THEN
  ASM_CASES_TAC hol!`x:A = y` THEN ASM_REWRITE_TAC [] THEN
  UNDISCH_TAC hol!`CARD(IMAGE (f:A->B) s) = CARD s` THEN
  SUBGOAL_THEN hol!`IMAGE  (f:A->B) s = IMAGE f (s DELETE y)` SUBST1_TAC THENL
   [ASM SET_TAC [], REWRITE_TAC []] THEN
  MATCH_MP_TAC (ARITH_RULE hol!`!n. m <= n /\ n < p ==> ~(m:num = p)`) THEN
  EXISTS_TAC hol!`CARD(s DELETE (y:A))` THEN
  ASM_SIMP_TAC [CARD_IMAGE_LE, FINITE_DELETE] THEN
  ASM_SIMP_TAC [CARD_DELETE, CARD_EQ_0,
               ARITH_RULE hol!`n - 1 < n <=> ~(n = 0)`] THEN
  ASM SET_TAC [])

hol_thm EXISTS_SMALL_SUBSET_IMAGE_INJ := prove
 (hol!`!P (f:A->B) s n.
    (?t. FINITE t /\ CARD t < n /\ t SUBSET IMAGE f s /\ P t) <=>
    (?t. FINITE t /\ CARD t < n /\ t SUBSET s /\
         (!x y. x IN t /\ y IN t ==> (f x = f y <=> x = y)) /\
         P (IMAGE f t))`,
  ONCE_REWRITE_TAC [TAUT hol!`p /\ q /\ r /\ s <=> r /\ s /\ p /\ q`] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC [EXISTS_SUBSET_IMAGE_INJ] THEN
  REWRITE_TAC [CONJ_ASSOC] THEN AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC (TAUT
   hol!`(p ==> (q <=> s)) /\ (p /\ s ==> (r <=> t))
    ==> ((p /\ q) /\ r <=> (p /\ s) /\ t)`) THEN
  SMT_TAC [CARD_IMAGE_INJ, FINITE_IMAGE_INJ_EQ])

hol_thm FORALL_SMALL_SUBSET_IMAGE_INJ := prove
 (hol!`!P (f:A->B) s n.
    (!t. FINITE t /\ CARD t < n /\ t SUBSET IMAGE f s ==> P t) <=>
    (!t. FINITE t /\ CARD t < n /\ t SUBSET s /\
         (!x y. x IN t /\ y IN t ==> (f x = f y <=> x = y))
         ==> P (IMAGE f t))`,
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC [MESON [] hol!`(!t. p t) <=> ~(?t. ~p t)`] THEN
  REWRITE_TAC [NOT_IMP, EXISTS_SMALL_SUBSET_IMAGE_INJ, GSYM CONJ_ASSOC])

hol_thm EXISTS_SMALL_SUBSET_IMAGE := prove
 (hol!`!P (f:A->B) s n.
    (?t. FINITE t /\ CARD t < n /\ t SUBSET IMAGE f s /\ P t) <=>
    (?t. FINITE t /\ CARD t < n /\ t SUBSET s /\
         P (IMAGE f t))`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC [EXISTS_SMALL_SUBSET_IMAGE_INJ] THEN MESON_TAC [],
    MESON_TAC [FINITE_IMAGE, CARD_IMAGE_LE, LET_TRANS, IMAGE_SUBSET]])

hol_thm FORALL_SMALL_SUBSET_IMAGE := prove
 (hol!`!P (f:A->B) s n.
    (!t. FINITE t /\ CARD t < n /\ t SUBSET IMAGE f s ==> P t) <=>
    (!t. FINITE t /\ CARD t < n /\ t SUBSET s ==> P (IMAGE f t))`,
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC [MESON [] hol!`(!t. p t) <=> ~(?t. ~p t)`] THEN
  REWRITE_TAC [NOT_IMP, EXISTS_SMALL_SUBSET_IMAGE, GSYM CONJ_ASSOC])

hol_thm CARD_IMAGE_LE2 := prove
 (hol!`!(f:A->B) (g:A->C) s.
        FINITE s /\
        (!x y. x IN s /\ y IN s /\ g x = g y ==> f x = f y)
        ==> CARD(IMAGE f s) <= CARD(IMAGE g s)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM (X_CHOOSE_TAC hol!`h:C->B` ∘
    GEN_REWRITE_RULE I [FUNCTION_FACTORS_LEFT_GEN]) THEN
  TRANS_TAC LE_TRANS hol!`CARD(IMAGE ((h:C->B) o (g:A->C)) s)` THEN
  ASM_SIMP_TAC [IMAGE_o, CARD_IMAGE_LE, FINITE_IMAGE] THEN
  MATCH_MP_TAC EQ_IMP_LE THEN AP_TERM_TAC THEN ASM SET_TAC [])

hol_thm CARD_IMAGE_LT2 := prove
 (hol!`!(f:A->B) (g:A->C) s.
        FINITE s /\
        (!x y. x IN s /\ y IN s /\ g x = g y ==> f x = f y) /\
        ~(!x y. x IN s /\ y IN s /\ f x = f y ==> g x = g y)
        ==> CARD(IMAGE f s) < CARD(IMAGE g s)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM (X_CHOOSE_TAC hol!`h:C->B` ∘
    GEN_REWRITE_RULE I [FUNCTION_FACTORS_LEFT_GEN]) THEN
  SUBGOAL_THEN hol!`IMAGE f s = IMAGE (h:C->B) (IMAGE (g:A->C) s)` SUBST1_TAC THENL
   [ASM SET_TAC [], ALL_TAC] THEN
  ASM_SIMP_TAC [LT_LE, CARD_IMAGE_LE, FINITE_IMAGE, CARD_IMAGE_EQ_INJ] THEN
  ASM SET_TAC [])

/-! ### Choosing a smaller subset of a given size. -/

hol_thm CHOOSE_SUBSET_STRONG := prove
 (hol!`!n s:A->bool.
        (FINITE s ==> n <= CARD s) ==> ?t. t SUBSET s /\ t HAS_SIZE n`,
  INDUCT_TAC THEN REWRITE_TAC [HAS_SIZE_0, HAS_SIZE_SUC] THENL
   [MESON_TAC [EMPTY_SUBSET], ALL_TAC] THEN
  MATCH_MP_TAC SET_PROVE_CASES THEN
  REWRITE_TAC [FINITE_EMPTY, CARD_CLAUSES, ARITH_RULE hol!`~(SUC n <= 0)`] THEN
  MAP_EVERY X_GEN_TAC [hol!`a:A`, hol!`s:A->bool`] THEN DISCH_TAC THEN
  ASM_SIMP_TAC [CARD_CLAUSES, FINITE_INSERT, LE_SUC] THEN DISCH_TAC THEN
  FIRST_X_ASSUM (MP_TAC ∘ SPEC hol!`s:A->bool`) THEN ASM_REWRITE_TAC [] THEN
  DISCH_THEN (X_CHOOSE_THEN hol!`t:A->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC hol!`(a:A) INSERT t` THEN
  REPEAT (CONJ_TAC THENL [ASM SET_TAC [], ALL_TAC]) THEN
  RULE_ASSUM_TAC (REWRITE_RULE [HAS_SIZE]) THEN
  ASM_SIMP_TAC [HAS_SIZE, CARD_DELETE, FINITE_INSERT, FINITE_DELETE,
               CARD_CLAUSES] THEN
  GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC [SUC_SUB1] THEN
  ASM SET_TAC [])

hol_thm CHOOSE_SUBSET_EQ := prove
 (hol!`!n s:A->bool.
     (FINITE s ==> n <= CARD s) <=> (?t. t SUBSET s /\ t HAS_SIZE n)`,
  SMT_TAC [CARD_SUBSET, CHOOSE_SUBSET_STRONG, HAS_SIZE])

hol_thm CHOOSE_SUBSET := prove
 (hol!`!s:A->bool. FINITE s ==> !n. n <= CARD s ==> ?t. t SUBSET s /\ t HAS_SIZE n`,
  MESON_TAC [CHOOSE_SUBSET_STRONG])

hol_thm CHOOSE_SUBSET_BETWEEN := prove
 (hol!`!n s u:A->bool.
        s SUBSET u /\ FINITE s /\ CARD s <= n /\ (FINITE u ==> n <= CARD u)
        ==> ?t. s SUBSET t /\ t SUBSET u /\ t HAS_SIZE n`,
  REPEAT STRIP_TAC THEN
  MP_TAC (ISPECL [hol!`n - CARD(s:A->bool)`, hol!`u DIFF s:A->bool`]
        CHOOSE_SUBSET_STRONG) THEN
  ANTS_TAC THENL
   [ASM_CASES_TAC hol!`FINITE(u:A->bool)` THEN
    ASM_SIMP_TAC [CARD_DIFF, ARITH_RULE hol!`n:num <= m ==> n - x <= m - x`] THEN
    MATCH_MP_TAC (TAUT hol!`~p ==> p ==> q`) THEN
    ASM_MESON_TAC [FINITE_UNION, FINITE_SUBSET, SET_RULE
     hol!`u SUBSET (u DIFF s) UNION s`],
    DISCH_THEN (X_CHOOSE_THEN hol!`t:A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC hol!`s UNION t:A->bool` THEN
    REPEAT (CONJ_TAC THENL [ASM SET_TAC [], ALL_TAC]) THEN
    SUBGOAL_THEN hol!`n:num = CARD(s) + (n - CARD(s:A->bool))` SUBST1_TAC THENL
     [ASM_ARITH_TAC,
      MATCH_MP_TAC HAS_SIZE_UNION] THEN
      ASM_REWRITE_TAC [] THEN ASM_REWRITE_TAC [HAS_SIZE] THEN ASM SET_TAC []])

hol_thm CARD_LE_UNIONS_CHAIN := prove
 (hol!`!(f:(A->bool)->bool) n.
        (!t u. t IN f /\ u IN f ==> t SUBSET u \/ u SUBSET t) /\
        (!t. t IN f ==> FINITE t /\ CARD t <= n)
        ==> FINITE(UNIONS f) /\ CARD(UNIONS f) <= n`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC hol!`f:(A->bool)->bool = {}` THEN
  ASM_REWRITE_TAC [UNIONS_0, FINITE_EMPTY, CARD_CLAUSES, LE_0] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC [NOT_FORALL_THM, NOT_IMP, TAUT hol!`~(p /\ q) <=> p ==> ~q`] THEN
  REWRITE_TAC [ARITH_RULE hol!`~(x <= n) <=> SUC n <= x`] THEN
  REWRITE_TAC [CHOOSE_SUBSET_EQ] THEN REWRITE_TAC [RIGHT_AND_EXISTS_THM] THEN
  ONCE_REWRITE_TAC [SWAP_EXISTS_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC hol!`s:A->bool` THEN
  REWRITE_TAC [HAS_SIZE] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN
  MATCH_MP_TAC FINITE_SUBSET_UNIONS_CHAIN THEN
  ASM_REWRITE_TAC [])

hol_thm CARD_LE_1 := prove
 (hol!`!s:A->bool. FINITE s /\ CARD s <= 1 <=> ?a. s SUBSET {a}`,
  GEN_TAC THEN REWRITE_TAC [ARITH_RULE hol!`c <= 1 <=> c = 0 \/ c = 1`] THEN
  REWRITE_TAC [LEFT_OR_DISTRIB, GSYM HAS_SIZE] THEN
  CONV_TAC (ONCE_DEPTH_CONV HAS_SIZE_CONV) THEN SET_TAC [])

/-! ### Lemmas about the parity of the set of fixed points of an involution. -/

hol_thm INVOLUTION_EVEN_NOFIXPOINTS := prove
 (hol!`!f (s:A->bool).
        FINITE s /\ (!x. x IN s ==> f x IN s /\ ~(f x = x) /\ f(f x) = x)
        ==> EVEN(CARD s)`,
  REPEAT GEN_TAC THEN ABBREV_TAC hol!`n = CARD(s:A->bool)` THEN
  POP_ASSUM MP_TAC THEN
  REWRITE_TAC [TAUT hol!`p ==> q /\ r ==> s <=> (q /\ p) /\ r ==> s`] THEN
  MAP_EVERY (fun t => SPEC_TAC (t,t)) [hol!`s:A->bool`, hol!`n:num`] THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC hol!`n:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC hol!`n = 0` THEN ASM_REWRITE_TAC [ARITH] THEN
  MATCH_MP_TAC SET_PROVE_CASES THEN ASM_REWRITE_TAC [CARD_CLAUSES] THEN
  MAP_EVERY X_GEN_TAC [hol!`a:A`, hol!`s:A->bool`] THEN
  SIMP_TAC [FINITE_INSERT, IMP_CONJ, CARD_CLAUSES, FORALL_IN_INSERT] THEN
  REWRITE_TAC [IN_INSERT] THEN ASM_CASES_TAC hol!`f(a:A) = a` THEN
  ASM_REWRITE_TAC [] THEN ASM_CASES_TAC hol!`n = 1` THEN
  ASM_SIMP_TAC [ARITH_RULE hol!`SUC n = 1 <=> n = 0`, CARD_EQ_0, NOT_IN_EMPTY] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC ∘ SPEC hol!`n - 2`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN
  DISCH_THEN (MP_TAC ∘ SPEC hol!`s DELETE (f:A->A) a`) THEN
  ASM_SIMP_TAC [FINITE_DELETE, CARD_DELETE, EVEN_SUB, ARITH] THEN
  ASM_REWRITE_TAC [ARITH_RULE hol!`n <= 2 <=> n = 0 \/ n = 1 \/ n = 2`] THEN
  ASM_CASES_TAC hol!`n = 2` THEN ASM_REWRITE_TAC [ARITH] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [ASM_ARITH_TAC, ASM_SMT_TAC []])

hol_thm INVOLUTION_EVEN_FIXPOINTS := prove
 (hol!`!f (s:A->bool).
        FINITE s /\ (!x. x IN s ==> f x IN s /\ f(f x) = x)
        ==> (EVEN(CARD {x | x IN s /\ f x = x}) <=> EVEN(CARD s))`,
  REPEAT STRIP_TAC THEN TRANS_TAC EQ_TRANS
  hol!`EVEN(CARD({x:A | x IN s /\ f x = x} UNION {x | x IN s /\ ~(f x = x)}))` THEN
  CONJ_TAC THENL [ALL_TAC, AP_TERM_TAC THEN AP_TERM_TAC THEN SET_TAC []] THEN
  ASM_SIMP_TAC [EVEN_ADD, CARD_UNION, FINITE_RESTRICT, SET_RULE
   hol!`{x | x IN s /\ P x} INTER {x | x IN s /\ ~P x} = {}`] THEN
  REWRITE_TAC [TAUT hol!`(p <=> (p <=> q)) <=> q`] THEN
  MATCH_MP_TAC INVOLUTION_EVEN_NOFIXPOINTS THEN
  EXISTS_TAC hol!`f:A->A` THEN ASM_SIMP_TAC [FINITE_RESTRICT] THEN
  ASM SET_TAC [])

/-! ### Cardinality of product. -/

hol_thm HAS_SIZE_PRODUCT_DEPENDENT := prove
 (hol!`!s m t n.
         s HAS_SIZE m /\ (!x. x IN s ==> t(x) HAS_SIZE n)
         ==> {(x:A,y:B) | x IN s /\ y IN t(x)} HAS_SIZE (m * n)`,
  GEN_REWRITE_TAC (funpow 4 BINDER_CONV ∘ funpow 2 LAND_CONV) [HAS_SIZE] THEN
  REWRITE_TAC [IMP_CONJ, RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC [CARD_CLAUSES, NOT_IN_EMPTY, IN_INSERT] THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_THEN (SUBST1_TAC ∘ SYM) THEN
    REWRITE_TAC [MULT_CLAUSES, HAS_SIZE_0] THEN SET_TAC [],
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [hol!`x:A`, hol!`s:A->bool`] THEN STRIP_TAC THEN
  X_GEN_TAC hol!`m:num` THEN DISCH_THEN (ASSUME_TAC ∘ SYM) THEN
  MAP_EVERY X_GEN_TAC [hol!`t:A->B->bool`, hol!`n:num`] THEN
  REWRITE_TAC [TAUT hol!`a \/ b ==> c <=> (a ==> c) /\ (b ==> c)`] THEN
  SIMP_TAC [FORALL_AND_THM, LEFT_FORALL_IMP_THM, EXISTS_REFL] THEN
  STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC ∘ SPEC hol!`CARD(s:A->bool)`) THEN
  ASM_REWRITE_TAC [MULT_CLAUSES] THEN DISCH_TAC THEN
  REWRITE_TAC [SET_RULE
    hol!`{(x,y) | (x = a \/ x IN s) /\ y IN t(x)} =
     {(x,y) | x IN s /\ y IN t(x)} UNION
     IMAGE (\y. (a,y)) (t a)`] THEN
  MATCH_MP_TAC HAS_SIZE_UNION THEN
  ASM_SIMP_TAC [HAS_SIZE_IMAGE_INJ, PAIR_EQ] THEN
  REWRITE_TAC [DISJOINT, IN_IMAGE, IN_ELIM_THM, IN_INTER, EXTENSION,
              NOT_IN_EMPTY, EXISTS_PAIR_THM, PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN ASM_SMT_TAC [PAIR_EQ])

hol_thm FINITE_PRODUCT_DEPENDENT := prove
 (hol!`!f:A->B->C s t.
        FINITE s /\ (!x. x IN s ==> FINITE(t x))
        ==> FINITE {f x y | x IN s /\ y IN (t x)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC hol!`IMAGE (\(x,y). (f:A->B->C) x y) {x,y | x IN s /\ y IN t x}` THEN
  REWRITE_TAC [SUBSET, IN_IMAGE, EXISTS_PAIR_THM, IN_ELIM_PAIR_THM] THEN
  REWRITE_TAC [FORALL_IN_GSPEC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC FINITE_IMAGE, MESON_TAC []] THEN
  MAP_EVERY UNDISCH_TAC
   [hol!`!x:A. x IN s ==> FINITE(t x :B->bool)`, hol!`FINITE(s:A->bool)`] THEN
  MAP_EVERY (fun t => SPEC_TAC (t,t)) [hol!`t:A->B->bool`, hol!`s:A->bool`] THEN
  REWRITE_TAC [RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [GEN_TAC THEN SUBGOAL_THEN hol!`{(x:A,y:B) | x IN {} /\ y IN (t x)} = {}`
     (fun th => REWRITE_TAC [th, FINITE_RULES]) THEN
    REWRITE_TAC [EXTENSION, IN_ELIM_THM, NOT_IN_EMPTY],
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [hol!`a:A`, hol!`s:A->bool`] THEN STRIP_TAC THEN
  X_GEN_TAC hol!`t:A->B->bool` THEN
  SUBGOAL_THEN
   hol!`{(x:A,y:B) | x IN (a INSERT s) /\ y IN (t x)} =
    IMAGE (\y. a,y) (t a) UNION {(x,y) | x IN s /\ y IN (t x)}`
   (fun th => ASM_SIMP_TAC [IN_INSERT, FINITE_IMAGE, FINITE_UNION, th]) THEN
  REWRITE_TAC [EXTENSION, IN_IMAGE, IN_ELIM_THM, IN_INSERT, IN_UNION] THEN
  MESON_TAC [])

hol_thm FINITE_PRODUCT := prove
 (hol!`!s t. FINITE s /\ FINITE t ==> FINITE {(x:A,y:B) | x IN s /\ y IN t}`,
  SIMP_TAC [FINITE_PRODUCT_DEPENDENT])

hol_thm CARD_PRODUCT := prove
 (hol!`!s t. FINITE s /\ FINITE t
         ==> (CARD {(x:A,y:B) | x IN s /\ y IN t} = CARD s * CARD t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [hol!`s:A->bool`, hol!`CARD(s:A->bool)`, hol!`\x:A. t:B->bool`,
                  hol!`CARD(t:B->bool)`] HAS_SIZE_PRODUCT_DEPENDENT) THEN
  ASM_SIMP_TAC [HAS_SIZE])

hol_thm HAS_SIZE_PRODUCT := prove
 (hol!`!s m t n. s HAS_SIZE m /\ t HAS_SIZE n
             ==> {(x:A,y:B) | x IN s /\ y IN t} HAS_SIZE (m * n)`,
  SIMP_TAC [HAS_SIZE, CARD_PRODUCT, FINITE_PRODUCT])

hol_load loadSetsCardMl

/-- Load everything up to the second part of `sets.ml`. -/
def loadSetsCard : HolM Unit := do
  loadSetsBasic
  loadSetsCardMl

end HOL
