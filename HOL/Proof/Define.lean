import HOL.Proof.Cart
/-
The file `define.ml` of HOL Light (John Harrison; copyright John Harrison 1998-2007; see its LICENSE):
general recursive definitions, with `define`, which guesses a wellfounded relation, and
`prove_general_recursive_function_exists` etc., by which one can give it.

All theorems of upstream's file are in this file, in its order, with its statements and proofs.
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq

/-! ### Constant supporting casewise definitions. -/

hol_thm CASEWISE_DEF := new_recursive_definition list_RECURSION
 hol!`(CASEWISE [] f x = @y. T) /\
  (CASEWISE (CONS h t) f x =
        if ?y. FST h y = x then SND h f (@y. FST h y = x)
        else CASEWISE t f x)`

hol_thm CASEWISE := prove
 (hol!`(CASEWISE [] f x = @y. T) /\
   (CASEWISE (CONS (s,t) clauses) f x =
        if ?y. s y = x then t f (@y. s y = x) else CASEWISE clauses f x)`,
  REWRITE_TAC [CASEWISE_DEF])

/-! ### Conditions for all the clauses in a casewise definition to hold. -/

hol_thm CASEWISE_CASES := prove
 (hol!`!clauses c x.
    (?s t a. MEM (s,t) clauses /\ (s a = x) /\
             (CASEWISE clauses c x = t c a)) \/
    ~(?s t a. MEM (s,t) clauses /\ (s a = x)) /\
    (CASEWISE clauses c x = @y. T)`,
  MATCH_MP_TAC list_INDUCT THEN
  REWRITE_TAC [MEM, CASEWISE, FORALL_PAIR_THM, PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SMT_TAC [])

hol_thm CASEWISE_WORKS := prove
 (hol!`!clauses c:C.
     (!s t s' t' x y. MEM (s,t) clauses /\ MEM (s',t') clauses /\ (s x = s' y)
                      ==> (t c x = t' c y))
     ==> ALL (\(s:P->A,t). !x. CASEWISE clauses c (s x) :B = t c x) clauses`,
  REWRITE_TAC [GSYM ALL_MEM, FORALL_PAIR_THM] THEN
  SMT_TAC [CASEWISE_CASES])

/-! ### Various notions of admissibility, with tail recursion and preconditions. -/

hol_thm admissible := new_definition
 hol!`admissible(<<) p s t <=>
        !f g a. p f a /\ p g a /\ (!z. z << s(a) ==> (f z = g z))
                ==> (t f a = t g a)`

hol_thm tailadmissible := new_definition
 hol!`tailadmissible(<<) p s t <=>
        ?P G H. (!f a y. P f a /\ y << G f a ==> y << s a) /\
                (!f g a. (!z. z << s(a) ==> (f z = g z))
                         ==> (P f a = P g a) /\
                             (G f a = G g a) /\ (H f a = H g a)) /\
                (!f a:P. p f a ==> (t (f:A->B) a =
                                    if P f a then f(G f a) else H f a))`

hol_thm superadmissible := new_definition
 hol!`superadmissible(<<) p s t <=>
        admissible(<<) (\f a. T) s p ==> tailadmissible(<<) p s t`

/-! ### A lemma. -/

hol_thm MATCH_SEQPATTERN := prove
 (hol!`_MATCH x (_SEQPATTERN r s) =
   if ?y. r x y then _MATCH x r else _MATCH x s`,
  REWRITE_TAC [_MATCH, _SEQPATTERN] THEN MESON_TAC [])

/-! ### Admissibility combinators. -/

hol_thm ADMISSIBLE_CONST := prove
 (hol!`!p s c. admissible(<<) p s (\f. c)`,
  REWRITE_TAC [admissible])

hol_thm ADMISSIBLE_BASE := prove
 (hol!`!(<<) p s t.
        (!f a. p f a ==> t a << s a)
        ==> admissible((<<):A->A->bool) p s (\f:A->B x:P. f(t x))`,
  REWRITE_TAC [admissible] THEN MESON_TAC [])

hol_thm ADMISSIBLE_COMB := prove
 (hol!`!(<<) p s:P->A g:(A->B)->P->C->D y:(A->B)->P->C.
        admissible(<<) p s g /\ admissible(<<) p s y
        ==> admissible(<<) p s (\f x. (g f x) (y f x))`,
  SMT_TAC [admissible])

hol_thm ADMISSIBLE_RAND := prove
 (hol!`!(<<) p s:P->A g:P->C->D y:(A->B)->P->C.
        admissible(<<) p s y
        ==> admissible(<<) p s (\f x. (g x) (y f x))`,
  SMT_TAC [admissible])

hol_thm ADMISSIBLE_LAMBDA := prove
 (hol!`!(<<) p s:P->A t:(A->B)->C->P->bool.
     admissible(<<) (\f (u,x). p f x) (\(u,x). s x) (\f (u,x). t f u x)
     ==> admissible(<<) p s (\f x. \u. t f u x)`,
  REWRITE_TAC [admissible, FUN_EQ_THM, FORALL_PAIR_THM] THEN MESON_TAC [])

hol_thm ADMISSIBLE_NEST := prove
 (hol!`!(<<) p s t.
        admissible(<<) p s t /\
        (!f a. p f a ==> t f a << s a)
        ==> admissible((<<):A->A->bool) p s (\f:A->B x:P. f(t f x))`,
  REWRITE_TAC [admissible] THEN MESON_TAC [])

hol_thm ADMISSIBLE_COND := prove
 (hol!`!(<<) p P s h k.
        admissible(<<) p s P /\
        admissible(<<) (\f x. p f x /\ P f x) s h /\
        admissible(<<) (\f x. p f x /\ ~P f x) s k
        ==> admissible(<<) p s (\f x:P. if P f x then h f x else k f x)`,
  SMT_TAC [admissible])

hol_thm ADMISSIBLE_MATCH := prove
 (hol!`!(<<) p s e c.
        admissible(<<) p s e /\ admissible(<<) p s (\f x. c f x (e f x))
        ==> admissible(<<) p s (\f x:P. _MATCH (e f x) (c f x))`,
  REWRITE_TAC [admissible, _MATCH] THEN
  REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_SMT_TAC [])

hol_thm ADMISSIBLE_SEQPATTERN := prove
 (hol!`!(<<) p s c1 c2 e.
        admissible(<<) p s (\f x:P. ?y. c1 f x (e f x) y) /\
        admissible(<<) (\f x. p f x /\ ?y. c1 f x (e f x) y) s
                       (\f x. c1 f x (e f x)) /\
        admissible(<<) (\f x. p f x /\ ~(?y. c1 f x (e f x) y)) s
                       (\f x. c2 f x (e f x))
        ==> admissible(<<) p s (\f x. _SEQPATTERN (c1 f x) (c2 f x) (e f x))`,
  REWRITE_TAC [_SEQPATTERN, admissible] THEN SMT_TAC [])

hol_thm ADMISSIBLE_UNGUARDED_PATTERN := prove
 (hol!`!(<<) p s pat e t y.
      admissible (<<) p s pat /\
      admissible (<<) p s e /\
      admissible (<<) (\f x. p f x /\ pat f x = e f x) s t /\
      admissible (<<) (\f x. p f x /\ pat f x = e f x) s y
        ==> admissible(<<) p s
             (\f x:P. _UNGUARDED_PATTERN (GEQ (pat f x) (e f x))
                                         (GEQ (t f x) (y f x)))`,
  SMT_TAC [GEQ_DEF, _UNGUARDED_PATTERN, admissible])

hol_thm ADMISSIBLE_GUARDED_PATTERN := prove
 (hol!`!(<<) p s pat q e t y.
      admissible (<<) p s pat /\
      admissible (<<) p s e /\
      admissible (<<) (\f x. p f x /\ pat f x = e f x /\ q f x) s t /\
      admissible (<<) (\f x. p f x /\ pat f x = e f x) s q /\
      admissible (<<) (\f x. p f x /\ pat f x = e f x /\ q f x) s y
        ==> admissible(<<) p s
             (\f x:P. _GUARDED_PATTERN (GEQ (pat f x) (e f x))
                                       (q f x)
                                       (GEQ (t f x) (y f x)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC [admissible, FORALL_PAIR_THM, _GUARDED_PATTERN] THEN
  REWRITE_TAC [GEQ_DEF] THEN REPEAT STRIP_TAC THEN
  REPEAT (MATCH_MP_TAC (TAUT hol!`(a <=> a') /\ (a /\ a' ==> (b <=> b'))
                            ==> (a /\ b <=> a' /\ b')`) THEN
         REPEAT STRIP_TAC) THEN
  TRY (MATCH_MP_TAC (MESON [] hol!`x = x' /\ y = y' ==> (x = y <=> x' = y')`)) THEN
  ASM_SMT_TAC [])

hol_thm ADMISSIBLE_NSUM := prove
 (hol!`!(<<) p:(B->C)->P->bool s:P->A h a b.
        admissible(<<) (\f (k,x). a(x) <= k /\ k <= b(x) /\ p f x)
                       (\(k,x). s x) (\f (k,x). h f x k)
   ==> admissible(<<) p s (\f x. nsum(a(x)..b(x)) (h f x))`,
  REWRITE_TAC [admissible, FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NSUM_EQ_NUMSEG THEN ASM_SMT_TAC [])

hol_thm ADMISSIBLE_SUM := prove
 (hol!`!(<<) p:(B->C)->P->bool s:P->A h a b.
        admissible(<<) (\f (k,x). a(x) <= k /\ k <= b(x) /\ p f x)
                       (\(k,x). s x) (\f (k,x). h f x k)
   ==> admissible(<<) p s (\f x. sum(a(x)..b(x)) (h f x))`,
  REWRITE_TAC [admissible, FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SUM_EQ_NUMSEG THEN ASM_SMT_TAC [])

hol_thm ADMISSIBLE_MAP := prove
 (hol!`!(<<) p s h l.
        admissible(<<) p s l /\
        admissible (<<) (\f (y,x). p f x /\ MEM y (l f x))
                        (\(y,x). s x) (\f (y,x). h f x y)
   ==> admissible (<<) p s (\f:A->B x:P. MAP (h f x) (l f x))`,
  REWRITE_TAC [admissible, FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC (MESON [] hol!`x = y /\ MAP f x = MAP g x ==> MAP f x = MAP g y`) THEN
  CONJ_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN
  MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC [GSYM ALL_MEM] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC [FORALL_PAIR_THM] THEN ASM_MESON_TAC [])

hol_thm ADMISSIBLE_MATCH_SEQPATTERN := prove
 (hol!`!(<<) p s c1 c2 e.
        admissible(<<) p s (\f x. ?y. c1 f x (e f x) y) /\
        admissible(<<) (\f x. p f x /\ ?y. c1 f x (e f x) y) s
                       (\f x. _MATCH (e f x) (c1 f x)) /\
        admissible(<<) (\f x. p f x /\ ~(?y. c1 f x (e f x) y)) s
                       (\f x. _MATCH (e f x) (c2 f x))
        ==> admissible(<<) p s
              (\f x:P. _MATCH (e f x) (_SEQPATTERN (c1 f x) (c2 f x)))`,
  REWRITE_TAC [MATCH_SEQPATTERN, ADMISSIBLE_COND])

/-! ### Superadmissible generalizations where applicable.

Note that we can't take the "higher type" route in the simple theorem
ADMISSIBLE_MATCH because that isn't a context where tail recursion makes
sense. Instead, we use specific theorems for the two _MATCH instances.
Note that also, because of some delicacy over assessing welldefinedness
of patterns, a special well-formedness hypothesis crops up here. (We need
to separate it from the function f or we lose the "tail" optimization.) -/

hol_thm ADMISSIBLE_IMP_SUPERADMISSIBLE := prove
 (hol!`!(<<) p s t:(A->B)->P->B.
      admissible(<<) p s t ==> superadmissible(<<) p s t`,
  REWRITE_TAC [admissible, superadmissible, tailadmissible] THEN
  REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [hol!`\f:A->B x:P. F`,
    hol!`\f:A->B. (anything:P->A)`,
    hol!`\f:A->B a:P. if p f a then t f a :B else fixed`] THEN
  ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [])

hol_thm SUPERADMISSIBLE_CONST := prove
 (hol!`!p s c. superadmissible(<<) p s (\f. c)`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC ADMISSIBLE_IMP_SUPERADMISSIBLE THEN
  REWRITE_TAC [ADMISSIBLE_CONST])

hol_thm SUPERADMISSIBLE_TAIL := prove
 (hol!`!(<<) p s t:(A->B)->P->A.
      admissible(<<) p s t /\
      (!f a. p f a ==> !y. y << t f a ==> y << s a)
      ==> superadmissible(<<) p s (\f x. f(t f x))`,
  REWRITE_TAC [admissible, superadmissible, tailadmissible] THEN
  REPEAT STRIP_TAC THEN MAP_EVERY EXISTS_TAC
   [hol!`\f:A->B x:P. T`,
    hol!`\f:A->B a:P. if p f a then t f a :A else s a`,
    hol!`\f:A->B. anything:P->B`] THEN
  ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [])

hol_thm SUPERADMISSIBLE_COND := prove
 (hol!`!(<<) p P s h k:(A->B)->P->B.
        admissible(<<) p s P /\
        superadmissible(<<) (\f x. p f x /\ P f x) s h /\
        superadmissible(<<) (\f x. p f x /\ ~P f x) s k
        ==> superadmissible(<<) p s (\f x. if P f x then h f x else k f x)`,
  REWRITE_TAC [superadmissible, admissible] THEN REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN (fun th => DISCH_TAC THEN CONJUNCTS_THEN MP_TAC th) THEN
  ANTS_TAC THENL [ASM_SMT_TAC [], ALL_TAC] THEN
  DISCH_THEN (fun th => ANTS_TAC THENL [ASM_SMT_TAC [], MP_TAC th]) THEN
  REWRITE_TAC [tailadmissible] THEN
  REWRITE_TAC [LEFT_IMP_EXISTS_THM, RIGHT_IMP_FORALL_THM] THEN
  MAP_EVERY X_GEN_TAC
   [hol!`P1:(A->B)->P->bool`, hol!`G1:(A->B)->P->A`, hol!`H1:(A->B)->P->B`,
    hol!`P2:(A->B)->P->bool`, hol!`G2:(A->B)->P->A`, hol!`H2:(A->B)->P->B`] THEN
  REWRITE_TAC [TAUT hol!`(a1 /\ b1 /\ c1 ==> a2 /\ b2 /\ c2 ==> x) <=>
                    (a1 /\ a2) /\ (b1 /\ b2) /\ (c1 /\ c2) ==> x`] THEN
  DISCH_THEN (fun th =>
   MAP_EVERY EXISTS_TAC
   [hol!`\f:A->B a:P. if p f a then if P f a then P2 f a else P1 f a else F`,
   hol!`\f:A->B a:P. if p f a then if P f a then G2 f a else G1 f a else z:A`,
   hol!`\f:A->B a:P. if p f a then if P f a then H2 f a else H1 f a else w:B`] THEN
   MP_TAC th) THEN
  REWRITE_TAC [] THEN REPEAT (MATCH_MP_TAC MONO_AND THEN CONJ_TAC) THENL
   [ASM_MESON_TAC [],
    POP_ASSUM_LIST (fun ths => MP_TAC (do (← end_itlist CONJ ths))),
    ALL_TAC] THEN
  REWRITE_TAC [IMP_IMP, AND_FORALL_THM] THEN
  REPEAT (MATCH_MP_TAC MONO_FORALL THEN GEN_TAC) THEN
  DISCH_THEN (fun th => DISCH_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC [] THEN ASM_SMT_TAC [])

hol_thm SUPERADMISSIBLE_MATCH_SEQPATTERN := prove
 (hol!`!(<<) p s c1 c2 e.
        admissible(<<) p s (\f x. ?y. c1 f x (e f x) y) /\
        superadmissible(<<) (\f x. p f x /\ ?y. c1 f x (e f x) y) s
                            (\f x. _MATCH (e f x) (c1 f x)) /\
        superadmissible(<<) (\f x. p f x /\ ~(?y. c1 f x (e f x) y)) s
                            (\f x. _MATCH (e f x) (c2 f x))
        ==> superadmissible(<<) p s
              (\f x:P. _MATCH (e f x) (_SEQPATTERN (c1 f x) (c2 f x)))`,
  REWRITE_TAC [MATCH_SEQPATTERN, SUPERADMISSIBLE_COND])

hol_thm SUPERADMISSIBLE_MATCH_UNGUARDED_PATTERN := prove
 (hol!`!(<<) p s e:P->D pat:Q->D arg.
      (!f a t u. p f a /\ pat t = e a /\ pat u = e a ==> arg a t = arg a u) /\
      (!f a t. p f a /\ pat t = e a ==> !y. y << arg a t ==> y << s a)
      ==> superadmissible(<<) p s
           (\f:A->B x. _MATCH (e x)
                    (\u v. ?t. _UNGUARDED_PATTERN (GEQ (pat t) u)
                                                  (GEQ (f(arg x t)) v)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC [superadmissible] THEN DISCH_TAC THEN
  REWRITE_TAC [_UNGUARDED_PATTERN, GEQ_DEF, _MATCH] THEN
  REWRITE_TAC [tailadmissible] THEN
  SUBGOAL_THEN
   hol!`!f:A->B x:P.
     p f x ==> ((?!v. ?t:Q. pat t:D = e x /\ f(arg x t) = v) <=>
                ?t. pat t = e x)`
   (fun th => SIMP_TAC [th]) THENL [ASM_MESON_TAC [], ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [hol!`\(f:A->B) x:P. p f x /\ ?t:Q. pat t:D = e x`,
    hol!`\f:A->B x:P. arg x (@t. (pat:Q->D) t = e x):A`,
    hol!`\(f:A->B) x:P. (@z:B. F)`] THEN
  RULE_ASSUM_TAC (REWRITE_RULE [admissible]) THEN SIMP_TAC [] THEN
  ASM_MESON_TAC [])

hol_thm SUPERADMISSIBLE_MATCH_GUARDED_PATTERN := prove
 (hol!`!(<<) p s e:P->D pat:Q->D q arg.
      (!f a t u. p f a /\ pat t = e a /\ q a t /\ pat u = e a /\ q a u
                 ==> arg a t = arg a u) /\
      (!f a t. p f a /\ q a t /\ pat t = e a ==> !y. y << arg a t ==> y << s a)
      ==> superadmissible(<<) p s
           (\f:A->B x. _MATCH (e x)
                    (\u v. ?t. _GUARDED_PATTERN (GEQ (pat t) u)
                                                (q x t)
                                                (GEQ (f(arg x t)) v)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC [superadmissible] THEN DISCH_TAC THEN
  REWRITE_TAC [_GUARDED_PATTERN, GEQ_DEF, _MATCH] THEN
  REWRITE_TAC [tailadmissible] THEN
  SUBGOAL_THEN
   hol!`!f:A->B x:P.
     p f x ==> ((?!v. ?t:Q. pat t:D = e x /\ q x t /\ f(arg x t) = v) <=>
                ?t. pat t = e x /\ q x t)`
   (fun th => SIMP_TAC [th]) THENL [ASM_SMT_TAC [], ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [hol!`\(f:A->B) x:P. p f x /\ ?t:Q. pat t:D = e x /\ q x t`,
    hol!`\f:A->B x:P. arg x (@t. (pat:Q->D) t = e x /\ q x t):A`,
    hol!`\(f:A->B) x:P. (@z:B. F)`] THEN
  RULE_ASSUM_TAC (REWRITE_RULE [admissible]) THEN SIMP_TAC [] THEN
  ASM_MESON_TAC [])

/-! ### Combine general WF/tail recursion theorem with casewise definitions. -/

hol_thm WF_REC_TAIL_GENERAL' := prove
 (hol!`!P G H H'.
         WF (<<) /\
         (!f g x. (!z. z << x ==> (f z = g z))
                  ==> (P f x <=> P g x) /\
                      (G f x = G g x) /\ (H' f x = H' g x)) /\
         (!f x y. P f x /\ y << G f x ==> y << x) /\
         (!f x. H f x = if P f x then f(G f x) else H' f x)
         ==> ?f. !x. f x = H f x`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THEN
  MATCH_MP_TAC WF_REC_TAIL_GENERAL THEN ASM_SMT_TAC [])

hol_thm WF_REC_CASES := prove
 (hol!`!(<<) clauses.
        WF((<<):A->A->bool) /\
        ALL (\(s,t). ?P G H.
                     (!f a y. P f a /\ y << G f a ==> y << s a) /\
                     (!f g a. (!z. z << s(a) ==> (f z = g z))
                              ==> (P f a = P g a) /\
                                  (G f a = G g a) /\ (H f a = H g a)) /\
                     (!f a:P. t f a = if P f a then f(G f a) else H f a))
            clauses
        ==> ?f:A->B. !x. f x = CASEWISE clauses f x`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC WF_REC_TAIL_GENERAL' THEN
  FIRST_X_ASSUM (fun th => MP_TAC (do check (is_binary "ALL" ∘ concl) (← th))) THEN
  SPEC_TAC (hol!`clauses:((P->A)#((A->B)->P->B))list`,
           hol!`clauses:((P->A)#((A->B)->P->B))list`) THEN
  ASM_REWRITE_TAC [] THEN POP_ASSUM (K ALL_TAC) THEN
  MATCH_MP_TAC list_INDUCT THEN
  REWRITE_TAC [ALL, CASEWISE, FORALL_PAIR_THM] THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [hol!`\f:A->B x:A. F`, hol!`\f:A->B. anything:A->A`, hol!`\f:A->B x:A. @y:B. T`] THEN
    REWRITE_TAC [],
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
    [hol!`s:P->A`, hol!`t:(A->B)->P->B`, hol!`clauses:((P->A)#((A->B)->P->B))list`] THEN
  DISCH_THEN (fun th => DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
                       MP_TAC th) THEN
  ASM_REWRITE_TAC [] THEN POP_ASSUM_LIST (K ALL_TAC) THEN
  REWRITE_TAC [LEFT_IMP_EXISTS_THM] THEN REWRITE_TAC [RIGHT_IMP_FORALL_THM] THEN
  MAP_EVERY X_GEN_TAC
   [hol!`P1:(A->B)->A->bool`, hol!`G1:(A->B)->A->A`, hol!`H1:(A->B)->A->B`,
    hol!`P2:(A->B)->P->bool`, hol!`G2:(A->B)->P->A`, hol!`H2:(A->B)->P->B`] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THEN
  EXISTS_TAC
   hol!`\f:A->B x:A. if ?y:P. s y = x then P2 f (@y. s y = x) else P1 f x:bool` THEN
  EXISTS_TAC hol!`\f:A->B x:A.
     if ?y:P. s y = x then G2 f (@y. s y = x) else G1 f x:A` THEN
  EXISTS_TAC hol!`\f:A->B x:A. if ?y:P. s y = x
                           then H2 f (@y. s y = x) else H1 f x:B` THEN
  ASM_SMT_TAC [])

hol_thm WF_REC_CASES' := prove
 (hol!`!(<<) clauses.
        WF((<<):A->A->bool) /\
        ALL (\(s,t). tailadmissible(<<) (\f a. T) s t) clauses
        ==> ?f:A->B. !x. f x = CASEWISE clauses f x`,
  REWRITE_TAC [WF_REC_CASES, tailadmissible])

hol_thm RECURSION_CASEWISE := prove
 (hol!`!clauses.
   (?(<<). WF(<<) /\
           ALL (\(s:P->A,t). tailadmissible(<<) (\f a. T) s t) clauses) /\
   (!s t s' t' f x y. MEM (s,t) clauses /\ MEM (s',t') clauses
                      ==> (s x = s' y) ==> (t f x = t' f y))
   ==> ?f:A->B. ALL (\(s,t). !x. f (s x) = t f x) clauses`,
  REPEAT GEN_TAC THEN REWRITE_TAC [IMP_IMP, CONJ_ASSOC] THEN
  DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN (CHOOSE_THEN (MP_TAC ∘ MATCH_MP WF_REC_CASES')) THEN
  MATCH_MP_TAC MONO_EXISTS THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC [] THEN ASM_SMT_TAC [CASEWISE_WORKS])

hol_thm RECURSION_CASEWISE_PAIRWISE.lemma := prove
   (hol!`!P. (!x y. P x y ==> P y x)
         ==> !l. (!x y. MEM x l /\ MEM y l ==> P x y) <=>
                 ALL (\x. P x x) l /\ PAIRWISE P l`,
    REWRITE_TAC [IMP_CONJ, RIGHT_FORALL_IMP_THM, GSYM ALL_MEM] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN LIST_INDUCT_TAC THEN
    REWRITE_TAC [PAIRWISE, MEM, GSYM ALL_MEM] THEN ASM_SMT_TAC [])

hol_thm RECURSION_CASEWISE_PAIRWISE.paired_lambda := prove
   (hol!`(\x. P x) = (\(a,b). P (a,b))`,
    REWRITE_TAC [FUN_EQ_THM, FORALL_PAIR_THM])

hol_thm RECURSION_CASEWISE_PAIRWISE := prove
 (hol!`!clauses.
        (?(<<). WF (<<) /\
                ALL (\(s,t). tailadmissible(<<) (\f a. T) s t) clauses) /\
        ALL (\(s,t). !f x y. (s x = s y) ==> (t f x = t f y)) clauses /\
        PAIRWISE (\(s,t) (s',t'). !f x y. (s x = s' y) ==> (t f x = t' f y))
                 clauses
        ==> (?f. ALL (\(s,t). !x. f (s x) = t f x) clauses)`,
  do
  let pth ← REWRITE_RULE [FORALL_PAIR_THM, RECURSION_CASEWISE_PAIRWISE.paired_lambda] (ISPEC
    hol!`\(s,t) (s',t'). !c x:A y:A. (s x = s' y) ==> (t c x = t' c y)` RECURSION_CASEWISE_PAIRWISE.lemma)
  let cth := prove (lhand (concl pth), MESON_TAC [])
  REWRITE_TAC [GSYM (MATCH_MP pth cth), RIGHT_IMP_FORALL_THM] THEN
  REWRITE_TAC [RECURSION_CASEWISE])

hol_thm SUPERADMISSIBLE_T := prove
 (hol!`superadmissible(<<) (\f x. T) s t <=> tailadmissible(<<) (\f x. T) s t`,
  REWRITE_TAC [superadmissible, admissible])

hol_thm RECURSION_SUPERADMISSIBLE := REWRITE_RULE [GSYM SUPERADMISSIBLE_T]
        RECURSION_CASEWISE_PAIRWISE


/-! ### The main suite of functions for justifying recursion.

Upstream these functions are local to one phrase; here they are in the namespace `RecDef`. -/

namespace RecDef

/-! ### Make some basic simplification of conjunction of welldefinedness clauses. -/

/-- Turn around the left hand side of an equivalence. -/
def LSYM (th : HolM Thm) : HolM Thm :=
  GEN_ALL (CONV_RULE (LAND_CONV (ONCE_DEPTH_CONV SYM_CONV)) (SPEC_ALL th))

hol_thm SIMPLIFY_WELLDEFINEDNESS_CONV.evensimps := prove
     (hol!`((2 * m + 2 = 2 * n + 1) <=> F) /\
       ((2 * m + 1 = 2 * n + 2) <=> F) /\
       ((2 * m = 2 * n + 1) <=> F) /\
       ((2 * m + 1 = 2 * n) <=> F) /\
       ((2 * m = SUC(2 * n)) <=> F) /\
       ((SUC(2 * m) = 2 * n) <=> F)`,
      REWRITE_TAC [] THEN REPEAT CONJ_TAC THEN
      DISCH_THEN (MP_TAC ∘ AP_TERM hol!`EVEN`) THEN
      REWRITE_TAC [EVEN_MULT, EVEN_ADD, ARITH, EVEN])

hol_step do
  let ths ← runAll [EQ_ADD_RCANCEL, EQ_ADD_LCANCEL,
      EQ_ADD_RCANCEL_0, EQ_ADD_LCANCEL_0,
      LSYM EQ_ADD_RCANCEL_0, LSYM EQ_ADD_LCANCEL_0,
      EQ_MULT_RCANCEL, EQ_MULT_LCANCEL,
      EQT_INTRO (SPEC_ALL EQ_REFL),
      ADD_EQ_0, LSYM ADD_EQ_0,
      MULT_EQ_0, LSYM MULT_EQ_0,
      MULT_EQ_1, LSYM MULT_EQ_1,
      ARITH_RULE hol!`(m + n = 1) <=> (m = 1) /\ (n = 0) \/ (m = 0) /\ (n = 1)`,
      ARITH_RULE hol!`(1 = m + n) <=> (m = 1) /\ (n = 0) \/ (m = 0) /\ (n = 1)`,
      SIMPLIFY_WELLDEFINEDNESS_CONV.evensimps, ARITH_EQ]
  save_table "RecDef.allsimps" (← itlistM (fun th l => mk_rewrites false th l) ths []).toArray

hol_thms [SIMPLIFY_WELLDEFINEDNESS_CONV.simp1, SIMPLIFY_WELLDEFINEDNESS_CONV.simp2, SIMPLIFY_WELLDEFINEDNESS_CONV.simp3] := CONJUNCTS
      (TAUT
       hol!`((a <=> F) /\ (b <=> b) ==> ((a ==> b) <=> T)) /\
        ((a <=> a') /\ (a' ==> (b <=> T)) ==> ((a ==> b) <=> T)) /\
        ((a <=> a') /\ (a' ==> (b <=> b')) ==> ((a ==> b) <=> (a' ==> b')))`)
hol_thm SIMPLIFY_WELLDEFINEDNESS_CONV.eq_refl := EQT_INTRO (SPEC_ALL EQ_REFL)

def SIMPLIFY_WELLDEFINEDNESS_CONV [BasicConvs] : TermConv := fun tm => do
  let net ← itlistM (fun th net => net_of_thm false th net) (← thm_table "RecDef.allsimps").toList
    (← basic_rectype_net)
  let RECTYPE_ARITH_EQ_CONV ←
    TOP_SWEEP_CONV (REWRITES_CONV net) THENC
    GEN_REWRITE_CONV DEPTH_CONV [AND_CLAUSES, OR_CLAUSES]
  let SIMPLIFY_CASE_DISTINCTNESS_CLAUSE : TermConv := fun tm => do
    let (avs, bod) := strip_forall tm
    let (ant, cons) ← dest_imp bod
    let ath ← RECTYPE_ARITH_EQ_CONV ant
    let atm ← rand (concl ath)
    let bth ← CONJ ath
      (if atm matches .const "F" _ then REFL cons
       else DISCH atm (apply_conv (PURE_REWRITE_CONV [SIMPLIFY_WELLDEFINEDNESS_CONV.eq_refl, ASSUME atm]) cons))
    let cth ← MATCH_MP SIMPLIFY_WELLDEFINEDNESS_CONV.simp1 bth <|> MATCH_MP SIMPLIFY_WELLDEFINEDNESS_CONV.simp2 bth <|> MATCH_MP SIMPLIFY_WELLDEFINEDNESS_CONV.simp3 bth
    itlistM (fun v th => MK_FORALL v th) avs cth
  apply_conv (DEPTH_BINOP_CONV hol!`(/\)` SIMPLIFY_CASE_DISTINCTNESS_CLAUSE THENC
    GEN_REWRITE_CONV DEPTH_CONV [FORALL_SIMP, AND_CLAUSES]) tm

/-! ### Simplify an existential question about a pattern. -/

hol_thm EXISTS_PAT_CONV.pth := prove
     (hol!`((?y. _UNGUARDED_PATTERN (GEQ s t) (GEQ z y)) <=> s = t) /\
       ((?y. _GUARDED_PATTERN (GEQ s t) g (GEQ z y)) <=> g /\ s = t)`,
      REWRITE_TAC [_UNGUARDED_PATTERN, _GUARDED_PATTERN, GEQ_DEF] THEN
      MESON_TAC [])

partial def EXISTS_PAT_CONV : TermConv := fun tm => do
  if !is_exists tm then failwith "EXISTS_PAT_CONV" else
  go (← GEN_REWRITE_CONV I [EXISTS_PAT_CONV.pth]) (← GEN_REWRITE_CONV I [SWAP_EXISTS_THM]) tm
where
  go (basecnv pushcnv : TermConv) : TermConv := fun tm =>
    apply_conv ((pushcnv THENC BINDER_CONV (go basecnv pushcnv)) ORELSEC basecnv) tm

/-! ### Hack a proforma to introduce new pairing or pattern variables. -/

hol_thm HACK_PROFORMA.elemma0 := prove
     (hol!`((!z. GEQ (f z) (g z)) <=> (!x y. GEQ (f(x,y)) (g(x,y)))) /\
       ((\p. P p) = (\(x,y). P(x,y)))`,
      REWRITE_TAC [FUN_EQ_THM, FORALL_PAIR_THM])

hol_thm HACK_PROFORMA.elemma1 := prove
     (hol!`(!P. (!t:A->B->C#D->E. P t) <=> (!t. P (\a b (c,d). t a b d c))) /\
       (!P. (!t:B->C#D->E. P t) <=> (!t. P (\b (c,d). t b d c))) /\
       (!P. (!t:C#D->E. P t) <=> (!t. P (\(c,d). t d c)))`,
      REPEAT STRIP_TAC THEN EQ_TAC THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC [] THENL
       [FIRST_X_ASSUM (MP_TAC ∘ SPEC hol!`\a b d c. (t:A->B->C#D->E) a b (c,d)`),
        FIRST_X_ASSUM (MP_TAC ∘ SPEC hol!`\b d c. (t:B->C#D->E) b (c,d)`),
        FIRST_X_ASSUM (MP_TAC ∘ SPEC hol!`\d c. (t:C#D->E) (c,d)`)] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      REWRITE_TAC [FUN_EQ_THM, FORALL_PAIR_THM])

/-- The type `:P1#...#Pn` of type variables with the prefix `p`. -/
def tupleType (p : String) (n : Nat) : HolM Ty :=
  end_itlistM (fun s t => mk_type ("prod", [s, t])) ((List.range n).map fun i => mk_vartype s!"{p}{i+1}")

/-- Name the bound variables of the types `P1`, ..., `Pn` `x1`, ..., `xn`, for the prefixes `p` and `x`. -/
def renameConv (p x : String) (n : Nat) : Conv := do
  let conv (i : Nat) : Conv := do
    let name := s!"{x}{i}"
    let cnv ← ALPHA_CONV (mk_var (name, mk_vartype s!"{p}{i}"))
    return fun tm => do
      if is_abs tm && name_of (← bndvar tm) != name then cnv tm else failwith "conv"
  REDEPTH_CONV (FIRST_CONV ((List.range n).map fun i => conv (i + 1)))

/-- Replace a variable of the type `:P` by `n` of them. -/
def HACK_PROFORMA [BasicConvs] (n : Nat) (th : HolM Thm) : HolM Thm := do
  if n ≤ 1 then th else
  let th1 := INST_TYPE [(tupleType "_P" n, hol!`:P`)] th
  let th2 := REWRITE_RULE [FORALL_PAIR_THM] th1
  let th3 := REWRITE_RULE [HACK_PROFORMA.elemma0, HACK_PROFORMA.elemma1] th2
  CONV_RULE (renameConv "_P" "x" n) th3

/-- Replace a variable of the type `:Q`, of a pattern, by `n` of them. -/
def EACK_PROFORMA [BasicConvs] (n : Nat) (th : HolM Thm) : HolM Thm := do
  if n ≤ 1 then th else
  let th1 := INST_TYPE [(tupleType "_Q" n, hol!`:Q`)] th
  let th2 := REWRITE_RULE [EXISTS_PAIR_THM] th1
  let th3 := REWRITE_RULE [HACK_PROFORMA.elemma1] th2
  let th4 := REWRITE_RULE [FORALL_PAIR_THM] th3
  CONV_RULE (renameConv "_Q" "t" n) th4

/-! ### Hack and apply. -/

def APPLY_PROFORMA_TAC [BasicConvs] (th : HolM Thm) : Tactic := return fun gl => do
  let vs := (← dest_gabs (← body (← rand gl.2))).1
  let n := 1 + (← splitlist dest_pair vs).1.length
  (← MATCH_MP_TAC (HACK_PROFORMA n th) THEN BETA_TAC) gl

def is_pattern (p : String) (n : Nat) (tm : Term) : HolM Bool := do
  (do let (f, args) := strip_comb (strip_exists (← body (← body tm))).2
      return is_const f && name_of f == p && args.length == n) <|> return false

hol_thm SIMPLIFY_MATCH_WELLDEFINED_TAC.pth0 := MESON []
     hol!`(a /\ x = k ==> x = y ==> d) ==> (a /\ x = k /\ y = k ==> d)`
hol_thm SIMPLIFY_MATCH_WELLDEFINED_TAC.pth1 := MESON []
     hol!`(a /\ b /\ c /\ x = k ==> x = y ==> d)
      ==> (a /\ x = k /\ b /\ y = k /\ c ==> d)`

def SIMPLIFY_MATCH_WELLDEFINED_TAC [BasicConvs] : Tactic :=
    REPEAT GEN_TAC THEN
    (MATCH_MP_TAC SIMPLIFY_MATCH_WELLDEFINED_TAC.pth1 ORELSE
     MATCH_MP_TAC SIMPLIFY_MATCH_WELLDEFINED_TAC.pth0) THEN
    CONV_TAC (RAND_CONV SIMPLIFY_WELLDEFINEDNESS_CONV) THEN
    PURE_REWRITE_TAC
      [AND_CLAUSES, IMP_CLAUSES, OR_CLAUSES, EQ_CLAUSES, NOT_CLAUSES]

def headonly (f : Term) : Term → Bool
  | .comb s t => headonly f s && headonly f t && t != f
  | .abs _ _ t => headonly f t
  | _ => true

def MAIN_ADMISS_TAC [BasicConvs] : Tactic := return fun gl => do
  let (had, args) := strip_comb gl.2
  if !is_const had then failwith "ADMISS_TAC" else
  let (f, fbod) ← dest_abs (← last args)
  let (_, bod) ← dest_gabs fbod
  let (hop, args) := strip_comb bod
  let hop := name_of hop
  let run (tac : Tactic) : HolM Goalstate := do (← tac) gl
  let apply (th : HolM Thm) := run (APPLY_PROFORMA_TAC th)
  let seqpattern (tm : Term) : Bool := name_of (strip_comb tm).1 == "_SEQPATTERN"
  -- is the body an application of the function to be defined?
  let call : HolM Bool := if is_comb bod then return (← rator bod) == f else return false
  match name_of had, hop with
  | "superadmissible", "COND" => apply SUPERADMISSIBLE_COND
  | "superadmissible", _ =>
    if hop == "_MATCH" then
      let pat ← last args
      if seqpattern pat then
        return ← run (APPLY_PROFORMA_TAC SUPERADMISSIBLE_MATCH_SEQPATTERN THEN
          CONV_TAC (ONCE_DEPTH_CONV EXISTS_PAT_CONV))
      let clause (th : HolM Thm) : HolM Goalstate := do
        let n := (strip_exists (← body (← body pat))).1.length
        run (APPLY_PROFORMA_TAC (EACK_PROFORMA n th) THEN CONJ_TAC THENL
          [SIMPLIFY_MATCH_WELLDEFINED_TAC, ALL_TAC])
      if ← is_pattern "_UNGUARDED_PATTERN" 2 pat then
        return ← clause SUPERADMISSIBLE_MATCH_UNGUARDED_PATTERN
      if ← is_pattern "_GUARDED_PATTERN" 3 pat then
        return ← clause SUPERADMISSIBLE_MATCH_GUARDED_PATTERN
    if ← call then apply SUPERADMISSIBLE_TAIL else failwith "MAIN_ADMISS_TAC"
  | "admissible", "sum" => apply ADMISSIBLE_SUM
  | "admissible", "nsum" => apply ADMISSIBLE_NSUM
  | "admissible", "MAP" => apply ADMISSIBLE_MAP
  | "admissible", "_MATCH" =>
    if seqpattern (← last args) then
      run (APPLY_PROFORMA_TAC ADMISSIBLE_MATCH_SEQPATTERN THEN
        CONV_TAC (ONCE_DEPTH_CONV EXISTS_PAT_CONV))
    else apply ADMISSIBLE_MATCH
  | "admissible", "_UNGUARDED_PATTERN" => apply ADMISSIBLE_UNGUARDED_PATTERN
  | "admissible", "_GUARDED_PATTERN" => apply ADMISSIBLE_GUARDED_PATTERN
  | "admissible", _ =>
    if is_abs bod then apply ADMISSIBLE_LAMBDA
    else if ← call then
      if free_in f (← rand bod) then apply ADMISSIBLE_NEST else apply ADMISSIBLE_BASE
    else if is_comb bod && headonly f bod then apply ADMISSIBLE_COMB
    else failwith "MAIN_ADMISS_TAC"
  | _, _ => failwith "MAIN_ADMISS_TAC"

def ADMISS_TAC [BasicConvs] : Tactic :=
    CONJ_TAC ORELSE
    MATCH_ACCEPT_TAC ADMISSIBLE_CONST ORELSE
    MATCH_ACCEPT_TAC SUPERADMISSIBLE_CONST ORELSE
    MAIN_ADMISS_TAC ORELSE
    MATCH_MP_TAC ADMISSIBLE_IMP_SUPERADMISSIBLE

/-! ### Instantiate the casewise recursion theorem for existential claim.

Also make a first attempt to simplify the distinctness clause. This may
yield a theorem with just the wellfoundedness `?(<<)` assumption, or it
may be that and an additional distinctness one. -/

hol_thm (EXPAND_PAIRED_ALL_CONV.pth0, EXPAND_PAIRED_ALL_CONV.pth1) := (CONJ_PAIR ∘ prove)
       (hol!`(ALL (\(s,t). P s t) [a,b] <=> P a b) /\
         (ALL (\(s,t). P s t) (CONS (a,b) l) <=>
          P a b /\ ALL (\(s,t). P s t) l)`,
        REWRITE_TAC [ALL])

/-- Expand `ALL` of a list of pairs. -/
partial def EXPAND_PAIRED_ALL_CONV : Conv := do
  loop (← REWR_CONV EXPAND_PAIRED_ALL_CONV.pth0) (← REWR_CONV EXPAND_PAIRED_ALL_CONV.pth1)
where
  loop (conv0 conv1 : TermConv) : TermConv := fun tm =>
    conv0 tm <|> CONV_RULE (RAND_CONV (RAND_CONV (loop conv0 conv1))) (conv1 tm)

def LAMBDA_PAIR_CONV (parms : List Term) : TermConv := fun tm => do
  let rewr1 := GEN_REWRITE_RULE I [GSYM FORALL_PAIR_THM]
  let rewr2 := GEN_REWRITE_CONV I [FUN_EQ_THM]
  let parm ← end_itlistM (fun a b => mk_pair (a, b)) parms
  let (x, bod) ← dest_abs tm
  let tm' ← mk_gabs (parm, ← vsubst [(parm, x)] bod)
  let th1 := BETA_CONV (← mk_comb (tm, parm))
  let th2 := GEN_BETA_CONV (← mk_comb (tm', parm))
  let th3 := TRANS th1 (SYM th2)
  let th4 ← itlistM (fun v th => rewr1 (GEN v th)) (← butlast parms) (← GEN (← last parms) th3)
  EQ_MP (SYM (apply_conv rewr2 (mk_eq (tm, tm')))) th4

/-- For `(x,y,z)` and `[x; y; z]`: `⊢ !P. (!x y z. P (x,y,z)) = (!p. P p)`, turned around. -/
def FORALL_PAIR_CONV (parm : Term) (parms : List Term) : HolM Thm := do
  let p := mk_var ("P", mk_fun_ty (type_of parm) bool_ty)
  let tm ← list_mk_forall (parms, ← mk_comb (p, parm))
  GEN p (SYM (depair parms tm))
where
  depair : List Term → TermConv
    | [], _ => failwith "Match_failure"
    | [_], t => REFL t
    | _ :: vs, t => GEN_REWRITE_RULE RAND_CONV [GSYM FORALL_PAIR_THM]
        (apply_conv (BINDER_CONV (depair vs)) t)

def ELIM_LISTOPS_CONV : Conv :=
      PURE_REWRITE_CONV [PAIRWISE, ALL, GSYM CONJ_ASSOC, AND_CLAUSES] THENC
      TOP_DEPTH_CONV GEN_BETA_CONV

/-- From the existence of a function of tuples to that of the function in `tm`. -/
def tuple_function_existence (tm : Term) : HolM Thm := do
  let (f, def_) ← dest_exists tm
  let (domtys0, ranty0) ← splitlist dest_fun_ty (type_of f)
  let nargs := (← (conjuncts (strip_forall def_).2).mapM fun t =>
    return (strip_comb (← lhs (strip_forall t).2)).2.length).foldr max 0
  let (domtys, midtys) ← chop_list nargs domtys0
  let ranty := itlist mk_fun_ty midtys ranty0
  if domtys.length ≤ 1 then ASSUME tm else
  let dty ← end_itlistM (fun ty1 ty2 => mk_type ("prod", [ty1, ty2])) domtys
  let f' := variant (frees tm) (mk_var ((← dest_var f).1, mk_fun_ty dty ranty))
  let gvs := genvars [tm, f'] domtys
  let f'' ← list_mk_abs (gvs, ← mk_comb (f', ← end_itlistM (fun a b => mk_pair (a, b)) gvs))
  let def' ← subst [(f'', f)] def_
  let th1 ← EXISTS (pure tm, pure f'') (ASSUME def')
  let bth ← BETAS_CONV (← list_mk_comb (f'', gvs))
  let th2 := apply_conv (GEN_REWRITE_CONV TOP_DEPTH_CONV [bth]) (← hd (hyp th1))
  SIMPLE_CHOOSE f' (PROVE_HYP (UNDISCH (EQ_IMP_RULE_snd th2)) th1)

/-- The equations of a definition: their left hand sides' lists of arguments and right hand sides,
and the variables in the arguments; `avoid` is used for a new variable if there is none. -/
def clausesOf (bod : Term) (avoid : List Term) : HolM (List (List Term) × List Term × List Term) := do
  let eqs ← (conjuncts bod).mapM fun t => dest_eq (strip_forall t).2
  let arglists := eqs.map fun (l, _) => (strip_comb l).2
  let parms0 := freesl (unions arglists)
  let parms := if parms0.isEmpty then [mk_genvar (genvar_index avoid, aty)] else parms0
  return (arglists, eqs.map (·.2), parms)

def pinstantiate_casewise_recursion [BasicConvs] (def_ : Term) : HolM Thm := do
  apply_conv (PART_MATCH pure EXISTS_REFL) def_ <|> do
  let (f, bod) ← dest_exists def_
  let cjs := conjuncts bod
  let (arglists, rights, parms) ← clausesOf bod [def_]
  let tuple := end_itlistM fun a b => mk_pair (a, b)
  let parm ← tuple parms
  let ss ← arglists.mapM fun a => do mk_gabs (parm, ← tuple a)
  let ts ← rights.mapM fun a => do mk_abs (f, ← mk_gabs (parm, a))
  let clauses ← mk_flist (← map2M (fun a b => mk_pair (a, b)) ss ts)
  let pth := ISPEC clauses RECURSION_SUPERADMISSIBLE
  let FIDDLE_CONV (conv : Conv) : Conv :=
    LAND_CONV <| LAND_CONV <| BINDER_CONV <| RAND_CONV <| LAND_CONV <|
      GABS_CONV <| RATOR_CONV <| LAND_CONV <| ABS_CONV conv
  let th0 ← UNDISCH (CONV_RULE (FIDDLE_CONV (LAMBDA_PAIR_CONV parms)) pth)
  let th1 := EQ_MP (apply_conv (GEN_ALPHA_CONV f) (concl th0)) th0
  let rewr_forall_th ← REWR_CONV (FORALL_PAIR_CONV parm parms)
  let th2 ← CONV_RULE (BINDER_CONV
                (LAND_CONV (GABS_CONV rewr_forall_th) THENC
                 EXPAND_PAIRED_ALL_CONV)) th1
  let (_, bod2) ← dest_exists (concl th2)
  let ths3 ← (← CONJUNCTS (ASSUME bod2)).mapM fun th =>
    CONV_RULE (COMB2_CONV (RAND_CONV (RAND_CONV GEN_BETA_CONV))
      (RATOR_CONV BETA_CONV THENC GEN_BETA_CONV)) (SPEC_ALL th)
  let ths4 ← map2M (fun th t => do
    let (avs, tbod) := strip_forall t
    itlistM (fun v th => GEN v th) avs (← apply_conv (PART_MATCH pure (pure th)) tbod)) ths3 cjs
  let th5 := SIMPLE_EXISTS f (← end_itlistM (fun a b => CONJ a b) ths4)
  let th6 ← PROVE_HYP th2 (SIMPLE_CHOOSE f th5)
  -- The inner quantifier of "!x y. ..." is split into variables named
  -- apart from parms, as the kernel would rename them when x is split:
  -- with the names of parms, splitting x renames every one of them, and
  -- the kernel substitutes twice at each renamed binder, which takes
  -- time exponential in the number of parms.
  let rewr_forall_apart : TermConv := fun tm => do
    let parms' := variants (parms ++ frees tm) parms
    let parm' ← tuple parms'
    apply_conv (BINDER_CONV (REWR_CONV (FORALL_PAIR_CONV parm' parms'))) tm
  let split := BINDER_CONV (rewr_forall_apart THENC rewr_forall_th)
  let th7 := apply_conv
    (RAND_CONV (COMB2_CONV
        (RAND_CONV (LAND_CONV (GABS_CONV split)))
        (LAND_CONV (GABS_CONV (GABS_CONV split)))) THENC
     ELIM_LISTOPS_CONV) (← hd (hyp th6))
  let th8 ← PROVE_HYP (UNDISCH (EQ_IMP_RULE_snd th7)) th6
  let (wfasm, cdasm) ← dest_conj (← hd (hyp th8))
  let th9 := PROVE_HYP (CONJ (ASSUME wfasm) (ASSUME cdasm)) th8
  let th10 := SIMPLIFY_WELLDEFINEDNESS_CONV cdasm
  let th11 := PROVE_HYP (UNDISCH (EQ_IMP_RULE_snd th10)) th9
  PROVE_HYP TRUTH th11

end RecDef

/-- From `?f. clauses`, prove it from the hypotheses that there is a wellfounded relation with which the
recursive calls are admissible, and that the clauses agree where they overlap. -/
def instantiate_casewise_recursion [BasicConvs] (etm : HolM Term) : HolM Thm := do
  let eth ← RecDef.tuple_function_existence (← etm)
  let dtm ← hd (hyp eth)
  let dth := RecDef.pinstantiate_casewise_recursion dtm
  PROVE_HYP dth eth

/-! ### Justify existence assertion and try to simplify/remove side-conditions. -/

namespace RecDef

/-- Split the condition of admissibility into conditions on the recursive calls. -/
def SIMP_ADMISS_TAC [BasicConvs] (parms : List Term) (ord : Term) : Tactic :=
  REWRITE_TAC [LET_DEF, LET_END_DEF] THEN
  REPEAT ADMISS_TAC THEN
  TRY (return fun gl => do
    let v := (← dest_forall gl.2).1
    (← X_GEN_TAC v THEN
       MAP_EVERY (fun v : Term => TRY (GEN_REWRITE_TAC I [FORALL_PAIR_THM]) THEN X_GEN_TAC v) parms THEN
       CONV_TAC (TOP_DEPTH_CONV GEN_BETA_CONV) THEN
       MAP_EVERY (fun v : Term => SPEC_TAC (pure v, pure v)) (parms.reverse ++ [v])) gl) THEN
  PURE_REWRITE_TAC [FORALL_SIMP] THEN
  (return fun gl => do
    (← MAP_EVERY (fun t : Term => SPEC_TAC (pure t, pure t)) (subtract (frees gl.2) [ord])) gl) THEN
  (return fun gl => do (← ACCEPT_TAC (ASSUME gl.2)) gl)

def break_down_admissibility [BasicConvs] (th1 : Thm) : HolM Thm := do
  if (hyp th1).isEmpty then return th1
  let def_ := concl th1
  let (_, bod) ← dest_exists def_
  let (_, _, parms) ← clausesOf bod (def_ :: hyp th1)
  let wfasm ← find is_exists (hyp th1)
  let (ord, bod) ← dest_exists wfasm
  let th2 ← TAC_PROOF (([], bod), SIMP_ADMISS_TAC parms ord)
  let th3 ← SIMPLE_EXISTS ord th2
  let allasms := hyp th3
  let wfasm ← lhand (concl th2)
  let th4 := ASSUME (list_mk_conj (wfasm :: subtract allasms [wfasm]))
  let th5 := SIMPLE_CHOOSE ord (itlistM (fun a th => PROVE_HYP a th) (← CONJUNCTS th4) th3)
  PROVE_HYP th5 th1

end RecDef

/-- The same with the condition on the relation split up. -/
def pure_prove_recursive_function_exists [BasicConvs] (dtm : HolM Term) : HolM Thm := do
  let dtm ← dtm
  let th ← RecDef.break_down_admissibility (← instantiate_casewise_recursion dtm)
  if concl th == dtm then return th
  else failwith "prove_general_recursive_function_exists: sanity"

/-! ### Same, but attempt to prove the wellfoundedness hyp by good guesses. -/

namespace RecDef

/-- The depth of the elements of an inductive type, as a recursive function. -/
def prove_depth_measure_exists (tyname : String) : HolM Thm := do
  let (_, _, sth) ← assoc tyname (← get).inductive_type_store
  let (ty, zty) ← dest_fun_ty (type_of (← dest_exists (strip_forall (concl sth)).2).1)
  let rth ← INST_TYPE [(hol!`:num`, zty)] sth
  let (_, bod) := strip_forall (concl rth)
  let (_, cbod) ← dest_exists bod
  let plus ← hol!`(+):num->num->num`
  let process_clause (k : Nat) (t : Term) : HolM Term := do
    let (avs, eq) := strip_forall t
    let (l, _) ← dest_eq eq
    let (fn, cargs) ← dest_comb l
    let (_, args) := strip_comb cargs
    let bargs := args.filter fun t => type_of t == ty
    let r' ← list_mk_binop plus ((← mk_small_numeral k) :: (← bargs.mapM fun b => mk_comb (fn, b)))
    list_mk_forall (avs, ← mk_eq (l, r'))
  let cjs := conjuncts cbod
  let def_ ← map2M process_clause ((List.range cjs.length).map (· + 1)) cjs
  prove_recursive_functions_exist sth (list_mk_conj def_)

def INDUCTIVE_MEASURE_THEN [BasicConvs] (tac : Tactic) : Tactic := return fun gl => do
  let (ev, _) ← dest_exists gl.2
  let ty := (← dest_type (← dest_fun_ty (type_of ev)).1).1
  let th ← prove_depth_measure_exists ty
  let (ev', _) ← dest_exists (concl th)
  let th' := INST_TYPE (← type_match (type_of ev') (type_of ev) []) th
  (← MP_TAC th' THEN MATCH_MP_TAC MONO_EXISTS THEN
    GEN_TAC THEN DISCH_THEN (fun th => REWRITE_TAC [th]) THEN tac) gl

def CONSTANT_MEASURE_THEN (tac : Tactic) : Tactic := return fun gl => do
  let (ev, _) ← dest_exists gl.2
  let ty := (← dest_fun_ty (type_of ev)).1
  (← EXISTS_TAC (mk_abs (mk_genvar (genvar_index [gl.2], ty), ← hol!`1`)) THEN tac) gl

def GUESS_MEASURE_THEN [BasicConvs] (tac : Tactic) : Tactic :=
  (EXISTS_TAC hol!`\n. n + 1` THEN tac) ORELSE
  (INDUCTIVE_MEASURE_THEN tac) ORELSE
  CONSTANT_MEASURE_THEN tac

hol_thm GUESS_WF_THEN.pth_lexleft := prove
     (hol!`(?r. WF(r) /\
            ?s. WF(s) /\
                P(\(x1,y1) (x2,y2). r x1 x2 \/ (x1 = x2) /\ s y1 y2))
       ==> ?t:A#B->A#B->bool. WF(t) /\ P t`,
      REPEAT STRIP_TAC THEN EXISTS_TAC
       hol!`\(x1:A,y1:B) (x2:A,y2:B). r x1 x2 \/ (x1 = x2) /\ s y1 y2` THEN
      ASM_SIMP_TAC [WF_LEX])

hol_thm GUESS_WF_THEN.pth_lexright := prove
     (hol!`(?r. WF(r) /\
            ?s. WF(s) /\
                P(\(x1,y1) (x2,y2). r y1 y2 \/ (y1 = y2) /\ s x1 x2))
       ==> ?t:A#B->A#B->bool. WF(t) /\ P t`,
      REPEAT STRIP_TAC THEN
      EXISTS_TAC hol!`\u:A#B v:A#B.
                    (\(x1:B,y1:A) (x2:B,y2:A). r x1 x2 \/ (x1 = x2) /\ s y1 y2)
                     ((\(a,b). b,a) u) ((\(a,b). b,a) v)` THEN
      ASM_SIMP_TAC [WF_LEX, ETA_AX,
       ISPECL [hol!`R:A#B->A#B->bool`, hol!`\(b:B,a:A). a,b`] WF_MEASURE_GEN] THEN
      FIRST_X_ASSUM (fun th => MP_TAC th THEN
                              MATCH_MP_TAC EQ_IMP THEN
                              AP_TERM_TAC) THEN
      REWRITE_TAC [FUN_EQ_THM, FORALL_PAIR_THM])

hol_thm GUESS_WF_THEN.pth_measure := prove
     (hol!`(?m:A->num. P(MEASURE m)) ==> ?r:A->A->bool. WF(r) /\ P r`,
      MESON_TAC [WF_MEASURE])

partial def GUESS_WF_THEN [BasicConvs] (tac : Tactic) : Tactic := return fun gl => do
  (← (MATCH_MP_TAC GUESS_WF_THEN.pth_lexleft THEN GUESS_WF_THEN (GUESS_WF_THEN tac)) ORELSE
     (MATCH_MP_TAC GUESS_WF_THEN.pth_lexright THEN GUESS_WF_THEN (GUESS_WF_THEN tac)) ORELSE
     (MATCH_MP_TAC GUESS_WF_THEN.pth_measure THEN
      REWRITE_TAC [MEASURE, MEASURE_LE] THEN
      REWRITE_TAC [FORALL_PAIR_THM] THEN
      GUESS_MEASURE_THEN tac)) gl

def PRE_GUESS_TAC [BasicConvs] : Tactic :=
      CONV_TAC (BINDER_CONV (DEPTH_BINOP_CONV hol!`(/\)`
       (TRY_CONV SIMPLIFY_WELLDEFINEDNESS_CONV THENC
        TRY_CONV FORALL_UNWIND_CONV)))

-- Upstream prepares this rewriting once, with the basic rewrites of this moment.
hol_step freeze_rewrite_net "GUESS_ORDERING_TAC" [FORALL_PAIR_THM] (rep := true)

/-- Look for a wellfounded relation: the empty one, or lexicographic combinations of measures. -/
def GUESS_ORDERING_TAC [BasicConvs] : Tactic :=
  (return fun gl => do
    let ty := (← dest_fun_ty (type_of (← dest_exists gl.2).1)).1
    (← EXISTS_TAC (inst [(ty, aty)] (← hol!`\x:A y:A. F`)) THEN
       REWRITE_TAC [WF_FALSE] THEN NO_TAC) gl) ORELSE
  GUESS_WF_THEN
   (CONV_TAC (TOP_DEPTH_CONV (FROZEN_CONV "GUESS_ORDERING_TAC")) THEN ARITH_TAC)

end RecDef

/-- Prove `?f. clauses`, if possible without hypotheses. -/
def prove_general_recursive_function_exists [BasicConvs] (etm : HolM Term) : HolM Thm := do
  let th ← pure_prove_recursive_function_exists etm
  (do let wtm ← find is_exists (hyp th)
      let wth := prove (wtm, RecDef.PRE_GUESS_TAC THEN RecDef.GUESS_ORDERING_TAC)
      PROVE_HYP wth th) <|> return th

/-! ### Simple "define" function. -/

namespace define

/-- For clauses `tm` that define `f`: `f` and the theorem `clauses ⊢ tm`, where the variables on each left
hand side are quantified in the hypothesis. -/
def close_definition_clauses (tm : Term) : HolM (Term × Thm) := do
  let (avs, bod) := strip_forall tm
  let cjs := conjuncts bod
  let fs ← (cjs.mapM fun t => return (strip_comb (← lhs (strip_forall t).2)).1)
    <|> failwith "close_definition_clauses: non-equation"
  if (setify compare_term fs).length ≠ 1 then
    failwith "close_definition_clauses: defining multiple functions" else
  let f ← hd fs
  if mem f avs then failwith "close_definition_clauses: fn quantified" else
  let do_clause (t : Term) : HolM Thm := do
    let (lvs, bod) := strip_forall t
    let fvs := subtract (frees (← lhs bod)) (f :: lvs)
    SPECL fvs (ASSUME (list_mk_forall (fvs, t)))
  let ths ← cjs.mapM do_clause
  let ajs ← ths.mapM fun th => hd (hyp th)
  let th ← ASSUME (list_mk_conj ajs)
  let th' ← itlistM (fun a th => PROVE_HYP a th) (← CONJUNCTS th) (← end_itlistM (fun a b => CONJ a b) ths)
  return (f, ← itlistM (fun v th => GEN v th) avs th')

/-- If `t` is a benign redefinition of some constant, the left hand side(s) of
`t` is some constant.
If the constant has a polymorphic type, other occurrences of the constant
in the definition (`t`) may have different types.
However, when the constant was being defined, it could not have been
a constant but a variable with the same name; and the typing rule of variables
did not allow different occurrences of one to have different types.
This discrepancy between the typing rules of variables and constants makes the benign
redefinition check hard.
`type_instantiate_defining_const` addresses this problem by making every
occurrence of the defining constant have the same type. -/
def type_instantiate_defining_const (t : Term) : HolM Term := do
  let fs ← (conjuncts t).mapM fun t => return (strip_comb (← lhs (strip_forall t).2)).1
  let f ← hd fs -- arbitrarily choose one of the left hands
  if !is_const f then failwith "not a constant" else
  let fname := name_of f
  let f_occurs := find_terms (fun t' => is_const t' && name_of t' == fname && t' != f) t
  itlistM (fun f' t_updated => do instantiate (← term_match [] f' f) t_updated) f_occurs t

end define

/-- Define a function by recursive clauses, with any pattern of recursion that is seen to be
wellfounded, or by tail recursion. -/
def define [BasicConvs] (tm : HolM Term) : HolM Thm := do
  let tm ← tm
  let benign : HolM Thm := do
    let tm' ← define.type_instantiate_defining_const (strip_forall tm).2
    let (th, th') ← tryfind (fun th => return (th, ← apply_conv (PART_MATCH pure (pure th)) tm'))
      (← get).the_pair_definitions
    discard <| apply_conv (PART_MATCH pure th') (concl th)
    warn true "Benign redefinition"
    return th'
  tryCatch benign fun _ => do
    let (f, th) ← define.close_definition_clauses tm
    if !is_var f then
      -- otherwise `mk_exists` will fail
      failwith s!"define: '{← string_of_term f}' is already defined"
    let etm ← mk_exists (f, ← hd (hyp th))
    let th1 ← prove_general_recursive_function_exists etm
    let (name, ty) ← dest_var f
    let th2 ← new_specification [name] th1
    let g ← mk_mconst (name, ty)
    let th3 ← PROVE_HYP th2 (INST [(g, f)] th)
    modify fun st => { st with the_pair_definitions := th3 :: st.the_pair_definitions }
    return th3

hol_load loadDefineMl

/-- From `hol_lib.ml`: fail if there are axioms besides `INFINITY_AX`, `SELECT_AX` and `ETA_AX`. -/
def check_axioms : HolM Unit := do
  let basic := (← [INFINITY_AX, SELECT_AX, ETA_AX].mapM id).map concl
  let l := (← axioms).filter fun th => !(hyp th).isEmpty || !basic.contains (concl th)
  unless l.isEmpty do
    failwith s!"check_axioms: [{", ".intercalate (← l.mapM string_of_thm)}]"

/-- Load everything up to `define.ml`, the last file of the core of HOL Light. -/
def loadDefine : HolM Unit := do
  loadCart
  loadDefineMl

end HOL
