import HOL.Proof.Ind_types
/-
Theory of lists, plus characters and strings as lists of characters: `lists.ml` of HOL Light
(John Harrison, University of Cambridge Computer Laboratory; copyright University of Cambridge
1998, John Harrison 1998-2007, Marco Maggesi 2014; see its LICENSE).

All theorems of upstream's file are here, with its statements and proofs.  The syntax of lists,
characters and strings, `[1; 2]` and `"abc"`, is part of the parser and the printer.
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq

/-! ### Standard tactic for list induction using MATCH_MP_TAC list_INDUCT -/

hol_thm LIST_INDUCT_TAC.list_INDUCT := prove
 (hol!`!P:(A)list->bool. P [] /\ (!h t. P t ==> P (CONS h t)) ==> !l. P l`,
  MATCH_ACCEPT_TAC HOL.list_INDUCT)

def LIST_INDUCT_TAC : Tactic :=
  MATCH_MP_TAC LIST_INDUCT_TAC.list_INDUCT THEN
  CONJ_TAC THENL [ALL_TAC, GEN_TAC THEN GEN_TAC THEN DISCH_TAC]

/-! ### Basic definitions. -/

hol_thm HD := new_recursive_definition list_RECURSION
  hol!`HD(CONS (h:A) t) = h`

hol_thm TL := new_recursive_definition list_RECURSION
  hol!`TL(CONS (h:A) t) = t`

hol_thm APPEND := new_recursive_definition list_RECURSION
  hol!`(!l:(A)list. APPEND [] l = l) /\
   (!h t l. APPEND (CONS h t) l = CONS h (APPEND t l))`

hol_thm REVERSE := new_recursive_definition list_RECURSION
  hol!`(REVERSE [] = []) /\
   (REVERSE (CONS (x:A) l) = APPEND (REVERSE l) [x])`

hol_thm LENGTH := new_recursive_definition list_RECURSION
  hol!`(LENGTH [] = 0) /\
   (!h:A. !t. LENGTH (CONS h t) = SUC (LENGTH t))`

hol_thm MAP := new_recursive_definition list_RECURSION
  hol!`(!f:A->B. MAP f NIL = NIL) /\
   (!f h t. MAP f (CONS h t) = CONS (f h) (MAP f t))`

hol_thm LAST := new_recursive_definition list_RECURSION
  hol!`LAST (CONS (h:A) t) = if t = [] then h else LAST t`

hol_thm BUTLAST := new_recursive_definition list_RECURSION
 hol!`(BUTLAST [] = []) /\
  (BUTLAST (CONS (h:A) t) = if t = [] then [] else CONS h (BUTLAST t))`

hol_thm REPLICATE := new_recursive_definition num_RECURSION
  hol!`(REPLICATE 0 (x:A) = []) /\
   (REPLICATE (SUC n) x = CONS x (REPLICATE n x))`

hol_thm NULL := new_recursive_definition list_RECURSION
  hol!`(NULL [] = T) /\
   (NULL (CONS (h:A) t) = F)`

hol_thm ALL := new_recursive_definition list_RECURSION
  hol!`(ALL P [] = T) /\
   (ALL P (CONS (h:A) t) <=> P h /\ ALL P t)`

hol_thm EX := new_recursive_definition list_RECURSION
  hol!`(EX P [] = F) /\
   (EX P (CONS (h:A) t) <=> P h \/ EX P t)`

hol_thm ITLIST := new_recursive_definition list_RECURSION
  hol!`(ITLIST (f:A->B->B) [] b = b) /\
   (ITLIST f (CONS h t) b = f h (ITLIST f t b))`

hol_thm MEM := new_recursive_definition list_RECURSION
  hol!`(MEM (x:A) [] <=> F) /\
   (MEM x (CONS h t) <=> (x = h) \/ MEM x t)`

hol_thm ALL2_DEF := new_recursive_definition list_RECURSION
  hol!`(ALL2 (P:A->B->bool) [] l2 <=> (l2 = [])) /\
   (ALL2 P (CONS h1 t1) l2 <=>
        if l2 = [] then F
        else P h1 (HD l2) /\ ALL2 P t1 (TL l2))`

hol_thm ALL2 := prove
 (hol!`(ALL2 (P:A->B->bool) [] [] <=> T) /\
   (ALL2 P (CONS h1 t1) [] <=> F) /\
   (ALL2 P [] (CONS h2 t2) <=> F) /\
   (ALL2 P (CONS h1 t1) (CONS h2 t2) <=> P h1 h2 /\ ALL2 P t1 t2)`,
  REWRITE_TAC [distinctness "list", ALL2_DEF, HD, TL])

hol_thm MAP2_DEF := new_recursive_definition list_RECURSION
  hol!`(MAP2 (f:A->B->C) [] l = []) /\
   (MAP2 f (CONS h1 t1) l = CONS (f h1 (HD l)) (MAP2 f t1 (TL l)))`

hol_thm MAP2 := prove
 (hol!`(MAP2 (f:A->B->C) [] [] = []) /\
   (MAP2 f (CONS h1 t1) (CONS h2 t2) = CONS (f h1 h2) (MAP2 f t1 t2))`,
  REWRITE_TAC [MAP2_DEF, HD, TL])

hol_thm EL := new_recursive_definition num_RECURSION
  hol!`(EL 0 l :A = HD l) /\
   (EL (SUC n) l = EL n (TL l))`

hol_thm FILTER := new_recursive_definition list_RECURSION
  hol!`(FILTER (P:A->bool) [] = []) /\
   (FILTER P (CONS h t) = if P h then CONS h (FILTER P t) else FILTER P t)`

hol_thm ASSOC := new_recursive_definition list_RECURSION
  hol!`ASSOC a (CONS (h:A#B) t) = if FST h = a then SND h else ASSOC a t`

hol_thm ITLIST2_DEF := new_recursive_definition list_RECURSION
  hol!`(ITLIST2 (f:A->B->C->C) [] l2 b = b) /\
   (ITLIST2 f (CONS h1 t1) l2 b = f h1 (HD l2) (ITLIST2 f t1 (TL l2) b))`

hol_thm ITLIST2 := prove
 (hol!`(ITLIST2 (f:A->B->C->C) [] [] b = b) /\
   (ITLIST2 f (CONS h1 t1) (CONS h2 t2) b = f h1 h2 (ITLIST2 f t1 t2 b))`,
  REWRITE_TAC [ITLIST2_DEF, HD, TL])

hol_thm ZIP_DEF := new_recursive_definition list_RECURSION
  hol!`(ZIP [] l2 :(A#B)list = []) /\
   (ZIP (CONS h1 t1) l2:(A#B)list = CONS (h1,HD l2) (ZIP t1 (TL l2)))`

hol_thm ZIP := prove
 (hol!`(ZIP [] [] :(A#B)list = []) /\
   (ZIP (CONS h1 t1) (CONS h2 t2) :(A#B)list = CONS (h1,h2) (ZIP t1 t2))`,
  REWRITE_TAC [ZIP_DEF, HD, TL])

hol_thm ALLPAIRS := new_recursive_definition list_RECURSION
  hol!`(ALLPAIRS (f:A->B->bool) [] l <=> T) /\
   (ALLPAIRS f (CONS h t) l <=> ALL (f h) l /\ ALLPAIRS f t l)`

hol_thm PAIRWISE := new_recursive_definition list_RECURSION
  hol!`(PAIRWISE (r:A->A->bool) [] <=> T) /\
   (PAIRWISE (r:A->A->bool) (CONS h t) <=> ALL (r h) t /\ PAIRWISE r t)`

hol_thm list_of_seq := new_recursive_definition num_RECURSION
 hol!`list_of_seq (s:num->A) 0 = [] /\
  list_of_seq s (SUC n) = APPEND (list_of_seq s n) [s n]`

/-! ### Various trivial theorems. -/

hol_thm NOT_CONS_NIL := prove
 (hol!`!(h:A) t. ~(CONS h t = [])`,
  REWRITE_TAC [distinctness "list"])

hol_thm LAST_CLAUSES := prove
 (hol!`(LAST [h:A] = h) /\
   (LAST (CONS h (CONS k t)) = LAST (CONS k t))`,
  REWRITE_TAC [LAST, NOT_CONS_NIL])

hol_thm APPEND_NIL := prove
 (hol!`!l:A list. APPEND l [] = l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC [APPEND])

hol_thm APPEND_ASSOC := prove
 (hol!`!(l:A list) m n. APPEND l (APPEND m n) = APPEND (APPEND l m) n`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC [APPEND])

hol_thm REVERSE_APPEND := prove
 (hol!`!(l:A list) m. REVERSE (APPEND l m) = APPEND (REVERSE m) (REVERSE l)`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC [APPEND, REVERSE, APPEND_NIL, APPEND_ASSOC])

hol_thm REVERSE_REVERSE := prove
 (hol!`!l:A list. REVERSE(REVERSE l) = l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC [REVERSE, REVERSE_APPEND, APPEND])

hol_thm REVERSE_EQ_EMPTY := prove
 (hol!`!l:A list. REVERSE l = [] <=> l = []`,
  MESON_TAC [REVERSE_REVERSE, REVERSE])

hol_thm CONS_11 := prove
 (hol!`!(h1:A) h2 t1 t2. (CONS h1 t1 = CONS h2 t2) <=> (h1 = h2) /\ (t1 = t2)`,
  REWRITE_TAC [injectivity "list"])

hol_thm list_CASES := prove
 (hol!`!l:(A)list. (l = []) \/ ?h t. l = CONS h t`,
  LIST_INDUCT_TAC THEN REWRITE_TAC [CONS_11, NOT_CONS_NIL] THEN
  MESON_TAC [])

hol_thm LIST_EQ := prove
 (hol!`!l1 l2:A list.
        l1 = l2 <=>
        LENGTH l1 = LENGTH l2 /\ !n. n < LENGTH l2 ==> EL n l1 = EL n l2`,
  REPEAT LIST_INDUCT_TAC THEN
  REWRITE_TAC [NOT_CONS_NIL, CONS_11, LENGTH, CONJUNCT1 LT, NOT_SUC] THEN
  ASM_REWRITE_TAC [SUC_INJ] THEN
  GEN_REWRITE_TAC (RAND_CONV ∘ RAND_CONV)
   [MESON [num_CASES] hol!`(!n. P n) <=> P 0 /\ (!n. P(SUC n))`] THEN
  REWRITE_TAC [EL, HD, TL, LT_0, LT_SUC, CONJ_ACI])

hol_thm LENGTH_APPEND := prove
 (hol!`!(l:A list) m. LENGTH(APPEND l m) = LENGTH l + LENGTH m`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC [APPEND, LENGTH, ADD_CLAUSES])

hol_thm MAP_APPEND := prove
 (hol!`!f:A->B. !l1 l2. MAP f (APPEND l1 l2) = APPEND (MAP f l1) (MAP f l2)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC [MAP, APPEND])

hol_thm LENGTH_MAP := prove
 (hol!`!l. !f:A->B. LENGTH (MAP f l) = LENGTH l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC [MAP, LENGTH])

hol_thm LENGTH_EQ_NIL := prove
 (hol!`!l:A list. (LENGTH l = 0) <=> (l = [])`,
  LIST_INDUCT_TAC THEN REWRITE_TAC [LENGTH, NOT_CONS_NIL, NOT_SUC])

hol_thm LENGTH_EQ_CONS := prove
 (hol!`!(l:A list) n. LENGTH l = SUC n <=> ?h t. (l = CONS h t) /\ (LENGTH t = n)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC [LENGTH, NOT_SUC, NOT_CONS_NIL] THEN
  ASM_REWRITE_TAC [SUC_INJ, CONS_11] THEN MESON_TAC [])

hol_thm LENGTH_REVERSE := prove
 (hol!`!l:A list. LENGTH(REVERSE l) = LENGTH l`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC [REVERSE, LENGTH_APPEND, LENGTH] THEN
  REWRITE_TAC [ADD_CLAUSES, MULT_CLAUSES])

hol_thm MAP_o := prove
 (hol!`!f:A->B. !g:B->C. !l. MAP (g o f) l = MAP g (MAP f l)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC [MAP, o_THM])

hol_thm MAP_EQ := prove
 (hol!`!(f:A->B) g l. ALL (\x. f x = g x) l ==> (MAP f l = MAP g l)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC [MAP, ALL] THEN ASM_MESON_TAC [])

hol_thm ALL_IMP := prove
 (hol!`!P Q l:A list. (!x. MEM x l /\ P x ==> Q x) /\ ALL P l ==> ALL Q l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC [MEM, ALL] THEN ASM_MESON_TAC [])

hol_thm NOT_EX := prove
 (hol!`!P l:A list. ~(EX P l) <=> ALL (\x. ~(P x)) l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC [EX, ALL, DE_MORGAN_THM])

hol_thm NOT_ALL := prove
 (hol!`!P l:A list. ~(ALL P l) <=> EX (\x. ~(P x)) l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC [EX, ALL, DE_MORGAN_THM])

hol_thm ALL_MAP := prove
 (hol!`!P (f:A->B) l. ALL P (MAP f l) <=> ALL (P o f) l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC [ALL, MAP, o_THM])

hol_thm ALL_EQ := prove
 (hol!`!l:A list.
        ALL R l /\ (!x. R x ==> (P x <=> Q x)) ==> (ALL P l <=> ALL Q l)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC [ALL] THEN
  STRIP_TAC THEN BINOP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC [])

hol_thm ALL_T := prove
 (hol!`!l:A list. ALL (\x. T) l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC [ALL])

hol_thm MAP_EQ_ALL2 := prove
 (hol!`!(f:A->B) l m. ALL2 (\x y. f x = f y) l m ==> MAP f l = MAP f m`,
  GEN_TAC THEN
  REPEAT LIST_INDUCT_TAC THEN ASM_REWRITE_TAC [MAP, ALL2, CONS_11] THEN
  ASM_MESON_TAC [])

hol_thm ALL2_MAP := prove
 (hol!`!P (f:A->B) l. ALL2 P (MAP f l) l <=> ALL (\a. P (f a) a) l`,
  GEN_TAC THEN GEN_TAC THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC [ALL2, MAP, ALL])

hol_thm MAP_EQ_DEGEN := prove
 (hol!`!l (f:A->A). ALL (\x. f(x) = x) l ==> (MAP f l = l)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC [ALL, MAP, CONS_11] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THEN
  FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [])

hol_thm ALL2_AND_RIGHT := prove
 (hol!`!l m P Q. ALL2 (\(x:A) (y:B). P x /\ Q x y) l m <=> ALL P l /\ ALL2 Q l m`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC [ALL, ALL2] THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC [ALL, ALL2] THEN
  REWRITE_TAC [CONJ_ACI])

hol_thm ITLIST_APPEND := prove
 (hol!`!(f:A->B->B) a l1 l2.
        ITLIST f (APPEND l1 l2) a = ITLIST f l1 (ITLIST f l2 a)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC [ITLIST, APPEND])

hol_thm ITLIST_EXTRA := prove
 (hol!`!(f:A->B->B) l. ITLIST f (APPEND l [a]) b = ITLIST f l (f a b)`,
  REWRITE_TAC [ITLIST_APPEND, ITLIST])

hol_thm ALL_MP := prove
 (hol!`!P Q (l:A list). ALL (\x. P x ==> Q x) l /\ ALL P l ==> ALL Q l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC [ALL] THEN ASM_MESON_TAC [])

hol_thm AND_ALL := prove
 (hol!`!l:A list. ALL P l /\ ALL Q l <=> ALL (\x. P x /\ Q x) l`,
  CONV_TAC (ONCE_DEPTH_CONV SYM_CONV) THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC [ALL, CONJ_ACI])

hol_thm EX_IMP := prove
 (hol!`!P Q (l:A list). (!x. MEM x l /\ P x ==> Q x) /\ EX P l ==> EX Q l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC [MEM, EX] THEN ASM_MESON_TAC [])

hol_thm ALL_MEM := prove
 (hol!`!P (l:A list). (!x. MEM x l ==> P x) <=> ALL P l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC [ALL, MEM] THEN
  ASM_MESON_TAC [])

hol_thm LENGTH_REPLICATE := prove
 (hol!`!n x:A. LENGTH(REPLICATE n x) = n`,
  INDUCT_TAC THEN ASM_REWRITE_TAC [LENGTH, REPLICATE])

hol_thm MEM_REPLICATE := prove
 (hol!`!n x y:A. MEM x (REPLICATE n y) <=> x = y /\ ~(n = 0)`,
  INDUCT_TAC THEN ASM_REWRITE_TAC [MEM, REPLICATE, NOT_SUC] THEN
  MESON_TAC [])

hol_thm EX_MAP := prove
 (hol!`!P (f:A->B) l. EX P (MAP f l) <=> EX (P o f) l`,
  GEN_TAC THEN GEN_TAC THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC [MAP, EX, o_THM])

hol_thm EXISTS_EX := prove
 (hol!`!(P:A->B->bool) l. (?x. EX (P x) l) <=> EX (\s. ?x. P x s) l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC [EX] THEN
  ASM_MESON_TAC [])

hol_thm FORALL_ALL := prove
 (hol!`!(P:A->B->bool) l. (!x. ALL (P x) l) <=> ALL (\s. !x. P x s) l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC [ALL] THEN
  ASM_MESON_TAC [])

hol_thm MEM_APPEND := prove
 (hol!`!(x:A) l1 l2. MEM x (APPEND l1 l2) <=> MEM x l1 \/ MEM x l2`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC [MEM, APPEND, DISJ_ACI])

hol_thm MEM_MAP := prove
 (hol!`!(f:A->B) y l. MEM y (MAP f l) <=> ?x. MEM x l /\ (y = f x)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC [MEM, MAP] THEN MESON_TAC [])

hol_thm FILTER_APPEND := prove
 (hol!`!(P:A->bool) l1 l2.
        FILTER P (APPEND l1 l2) = APPEND (FILTER P l1) (FILTER P l2)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC [FILTER, APPEND] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC [APPEND])

hol_thm FILTER_MAP := prove
 (hol!`!P (f:A->B) l. FILTER P (MAP f l) = MAP f (FILTER (P o f) l)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC [MAP, FILTER, o_THM] THEN COND_CASES_TAC THEN
  REWRITE_TAC [MAP])

hol_thm MEM_FILTER := prove
 (hol!`!P l (x:A). MEM x (FILTER P l) <=> P x /\ MEM x l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC [MEM, FILTER] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC [MEM] THEN
  ASM_MESON_TAC [])

hol_thm LENGTH_FILTER := prove
 (hol!`!P l:A list. LENGTH(FILTER P l) <= LENGTH l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC [FILTER, LE_REFL] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC [LENGTH, LE_SUC] THEN
  ASM_MESON_TAC [LE_TRANS, LE])

hol_thm EX_MEM := prove
 (hol!`!P (l:A list). (?x. P x /\ MEM x l) <=> EX P l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC [EX, MEM] THEN
  ASM_MESON_TAC [])

hol_thm MAP_FST_ZIP := prove
 (hol!`!(l1:A list) (l2:B list).
    LENGTH l1 = LENGTH l2 ==> MAP FST (ZIP l1 l2) = l1`,
  LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN
  ASM_SIMP_TAC [LENGTH, SUC_INJ, MAP, FST, ZIP, NOT_SUC])

hol_thm MAP_SND_ZIP := prove
 (hol!`!(l1:A list) (l2:B list).
    LENGTH l1 = LENGTH l2 ==> MAP SND (ZIP l1 l2) = l2`,
  LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN
  ASM_SIMP_TAC [LENGTH, SUC_INJ, MAP, FST, ZIP, NOT_SUC])

hol_thm LENGTH_ZIP := prove
 (hol!`!(l1:A list) (l2:B list).
    LENGTH l1 = LENGTH l2 ==> LENGTH(ZIP l1 l2) = LENGTH l2`,
  REPEAT (LIST_INDUCT_TAC ORELSE GEN_TAC) THEN
  ASM_SIMP_TAC [LENGTH, NOT_SUC, ZIP, SUC_INJ])

hol_thm MEM_ASSOC := prove
 (hol!`!(l:(A#B)list) x. MEM (x,ASSOC x l) l <=> MEM x (MAP FST l)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC [MEM, MAP, ASSOC] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC [] THEN
  ASM_MESON_TAC [PAIR, FST])

hol_thm ALL_APPEND := prove
 (hol!`!P l1 l2:A list. ALL P (APPEND l1 l2) <=> ALL P l1 /\ ALL P l2`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC [ALL, APPEND, GSYM CONJ_ASSOC])

hol_thm MEM_EL := prove
 (hol!`!(l:A list) n. n < LENGTH l ==> MEM (EL n l) l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC [MEM, CONJUNCT1 LT, LENGTH] THEN
  INDUCT_TAC THEN ASM_SIMP_TAC [EL, HD, LT_SUC, TL])

hol_thm MEM_EXISTS_EL := prove
 (hol!`!(l:A list) x. MEM x l <=> ?i. i < LENGTH l /\ x = EL i l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC [LENGTH, EL, MEM, CONJUNCT1 LT] THEN
  GEN_TAC THEN GEN_REWRITE_TAC RAND_CONV
   [MESON [num_CASES] hol!`(?i. P i) <=> P 0 \/ (?i. P(SUC i))`] THEN
  REWRITE_TAC [LT_SUC, LT_0, EL, HD, TL])

hol_thm ALL_EL := prove
 (hol!`!P (l:A list). (!i. i < LENGTH l ==> P (EL i l)) <=> ALL P l`,
  REWRITE_TAC [GSYM ALL_MEM, MEM_EXISTS_EL] THEN MESON_TAC [])

hol_thm ALL2_MAP2 := prove
 (hol!`!(f:A->B) (g:C->D) l m.
        ALL2 P (MAP f l) (MAP g m) = ALL2 (\x y. P (f x) (g y)) l m`,
  GEN_TAC THEN GEN_TAC THEN
  LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC [ALL2, MAP])

hol_thm AND_ALL2 := prove
 (hol!`!(P:A->B->bool) Q l m.
        ALL2 P l m /\ ALL2 Q l m <=> ALL2 (\x y. P x y /\ Q x y) l m`,
  GEN_TAC THEN GEN_TAC THEN CONV_TAC (ONCE_DEPTH_CONV SYM_CONV) THEN
  LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC [ALL2] THEN
  REWRITE_TAC [CONJ_ACI])

hol_thm ALLPAIRS_SYM := prove
 (hol!`!(P:A->B->bool) l m. ALLPAIRS P l m <=> ALLPAIRS (\x y. P y x) m l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC [ALLPAIRS] THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC [ALLPAIRS, ALL] THEN
  ASM_SMT_TAC [])

hol_thm ALLPAIRS_MEM := prove
 (hol!`!(P:A->B->bool) l m.
        (!x y. MEM x l /\ MEM y m ==> P x y) <=> ALLPAIRS P l m`,
  GEN_TAC THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC [ALLPAIRS, GSYM ALL_MEM, MEM] THEN
  ASM_MESON_TAC [])

hol_thm ALLPAIRS_MAP := prove
 (hol!`!P (f:A->B) (g:C->D) l m.
        ALLPAIRS P (MAP f l) (MAP g m) <=>
        ALLPAIRS (\x y. P (f x) (g y)) l m`,
  REWRITE_TAC [GSYM ALLPAIRS_MEM, MEM_MAP] THEN MESON_TAC [])

hol_thm ALLPAIRS_EQ := prove
 (hol!`!l m. !P Q. ALL P (l:A list) /\ ALL Q (m:B list) /\
               (!p q. P p /\ Q q ==> (R p q <=> R' p q))
               ==> (ALLPAIRS R l m <=> ALLPAIRS R' l m)`,
  REWRITE_TAC [GSYM ALLPAIRS_MEM, GSYM ALL_MEM] THEN MESON_TAC [])

hol_thm ALL2_ALL := prove
 (hol!`!P (l:A list). ALL2 P l l <=> ALL (\x. P x x) l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC [ALL2, ALL])

hol_thm APPEND_EQ_NIL := prove
 (hol!`!l m:A list. (APPEND l m = []) <=> (l = []) /\ (m = [])`,
  REWRITE_TAC [GSYM LENGTH_EQ_NIL, LENGTH_APPEND, ADD_EQ_0])

hol_thm APPEND_LCANCEL := prove
 (hol!`!l1 l2 l3:A list. APPEND l1 l2 = APPEND l1 l3 <=> l2 = l3`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC [APPEND, CONS_11])

hol_thm APPEND_RCANCEL := prove
 (hol!`!l1 l2 l3:A list. APPEND l1 l3 = APPEND l2 l3 <=> l1 = l2`,
  SMT_TAC [APPEND_LCANCEL, REVERSE_APPEND, REVERSE_REVERSE])

hol_thm LENGTH_MAP2 := prove
 (hol!`!(f:A->B->C) l m. LENGTH l = LENGTH m ==> LENGTH(MAP2 f l m) = LENGTH m`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN
  ASM_SIMP_TAC [LENGTH, NOT_CONS_NIL, NOT_SUC, MAP2, SUC_INJ])

hol_thm EL_MAP2 := prove
 (hol!`!(f:A->B->C) l m k.
        k < LENGTH l /\ k < LENGTH m
        ==> EL k (MAP2 f l m) = f (EL k l) (EL k m)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN
  ASM_SIMP_TAC [LENGTH, CONJUNCT1 LT] THEN
  INDUCT_TAC THEN ASM_SIMP_TAC [LENGTH, MAP2, EL, HD, TL, LT_SUC])

hol_thm MAP_EQ_NIL := prove
 (hol!`!(f:A->B) l. MAP f l = [] <=> l = []`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC [MAP, NOT_CONS_NIL])

hol_thm INJECTIVE_MAP := prove
 (hol!`!f:A->B. (!l m. MAP f l = MAP f m ==> l = m) <=>
            (!x y. f x = f y ==> x = y)`,
  GEN_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MAP_EVERY X_GEN_TAC [hol!`x:A`, hol!`y:A`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC ∘ SPECL [hol!`[x:A]`, hol!`[y:A]`]) THEN
    ASM_REWRITE_TAC [MAP, CONS_11],
    REPEAT LIST_INDUCT_TAC THEN ASM_SIMP_TAC [MAP, NOT_CONS_NIL, CONS_11] THEN
    ASM_MESON_TAC []])

hol_thm SURJECTIVE_MAP := prove
 (hol!`!f:A->B. (!m. ?l. MAP f l = m) <=> (!y. ?x. f x = y)`,
  GEN_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [X_GEN_TAC hol!`y:B` THEN FIRST_X_ASSUM (MP_TAC ∘ SPEC hol!`[y:B]`) THEN
    REWRITE_TAC [LEFT_IMP_EXISTS_THM] THEN
    LIST_INDUCT_TAC THEN REWRITE_TAC [MAP, CONS_11, NOT_CONS_NIL, MAP_EQ_NIL],
    MATCH_MP_TAC list_INDUCT] THEN
  ASM_MESON_TAC [MAP])

hol_thm MAP_ID := prove
 (hol!`!l. MAP (\x:A. x) l = l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC [MAP])

hol_thm MAP_I := prove
 (hol!`MAP (I:A->A) = I`,
  REWRITE_TAC [FUN_EQ_THM, I_DEF, MAP_ID])

hol_thm BUTLAST_CLAUSES := prove
 (hol!`BUTLAST([]:A list) = [] /\
   (!a:A. BUTLAST [a] = []) /\
   (!(a:A) h t. BUTLAST(CONS a (CONS h t)) = CONS a (BUTLAST(CONS h t)))`,
  REWRITE_TAC [BUTLAST, NOT_CONS_NIL])

hol_thm BUTLAST_APPEND := prove
 (hol!`!l m:A list. BUTLAST(APPEND l m) =
                if m = [] then BUTLAST l else APPEND l (BUTLAST m)`,
  SIMP_TAC [COND_RAND, APPEND_NIL, MESON []
   hol!`(if p then T else q) <=> ~p ==> q`] THEN
  LIST_INDUCT_TAC THEN ASM_SIMP_TAC [APPEND, BUTLAST, APPEND_EQ_NIL])

hol_thm APPEND_BUTLAST_LAST := prove
 (hol!`!l:A list. ~(l = []) ==> APPEND (BUTLAST l) [LAST l] = l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC [LAST, BUTLAST, NOT_CONS_NIL] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC [APPEND])

hol_thm LIST_SNOC_EXISTS := prove
 (hol!`!l:A list.
        ~(l = []) ==> ?l0 x. l = APPEND l0 [x] /\ LENGTH l = SUC(LENGTH l0)`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [hol!`BUTLAST(l:A list)`, hol!`LAST(l:A list)`] THEN
  FIRST_ASSUM (ASSUME_TAC ∘ MATCH_MP APPEND_BUTLAST_LAST) THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN
  FIRST_ASSUM (fun th => GEN_REWRITE_TAC (LAND_CONV ∘ RAND_CONV) [SYM th]) THEN
  REWRITE_TAC [LENGTH_APPEND, LENGTH, ADD_CLAUSES])

hol_thm LAST_APPEND := prove
 (hol!`!p q:A list. LAST(APPEND p q) = if q = [] then LAST p else LAST q`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC [APPEND, LAST, APPEND_EQ_NIL] THEN
  MESON_TAC [])

hol_thm LENGTH_TL := prove
 (hol!`!l:A list. ~(l = []) ==> LENGTH(TL l) = LENGTH l - 1`,
  LIST_INDUCT_TAC THEN REWRITE_TAC [LENGTH, TL, ARITH, SUC_SUB1])

hol_thm LAST_REVERSE := prove
 (hol!`!l:A list. ~(l = []) ==> LAST(REVERSE l) = HD l`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC [HD, REVERSE, LAST, LAST_APPEND, NOT_CONS_NIL])

hol_thm HD_REVERSE := prove
 (hol!`!l:A list. ~(l = []) ==> HD(REVERSE l) = LAST l`,
  MESON_TAC [LAST_REVERSE, REVERSE_REVERSE, REVERSE_EQ_EMPTY])

hol_thm EL_APPEND := prove
 (hol!`!k l m:A list.
        EL k (APPEND l m) = if k < LENGTH l then EL k l
                            else EL (k - LENGTH l) m`,
  INDUCT_TAC THEN REWRITE_TAC [EL] THEN
  LIST_INDUCT_TAC THEN
  REWRITE_TAC [HD, APPEND, LENGTH, SUB_0, EL, LT_0, CONJUNCT1 LT] THEN
  ASM_REWRITE_TAC [TL, LT_SUC, SUB_SUC])

hol_thm EL_TL := prove
 (hol!`!n. EL n (TL l):A = EL (n + 1) l`,
  REWRITE_TAC [GSYM ADD1, EL])

hol_thm EL_CONS := prove
 (hol!`!n (h:A) t. EL n (CONS h t) = if n = 0 then h else EL (n - 1) t`,
  INDUCT_TAC THEN REWRITE_TAC [EL, HD, TL, NOT_SUC, SUC_SUB1])

hol_thm LAST_EL := prove
 (hol!`!l:A list. ~(l = []) ==> LAST l = EL (LENGTH l - 1) l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC [LAST, LENGTH, SUC_SUB1] THEN
  DISCH_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC [LENGTH, EL, HD, EL_CONS, LENGTH_EQ_NIL])

hol_thm HD_APPEND := prove
 (hol!`!l m:A list. HD(APPEND l m) = if l = [] then HD m else HD l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC [HD, APPEND, NOT_CONS_NIL])

hol_thm CONS_HD_TL := prove
 (hol!`!l:A list. ~(l = []) ==> l = CONS (HD l) (TL l)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC [NOT_CONS_NIL, HD, TL])

hol_thm EL_MAP := prove
 (hol!`!(f:A->B) n l. n < LENGTH l ==> EL n (MAP f l) = f(EL n l)`,
  GEN_TAC THEN INDUCT_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC [LENGTH, CONJUNCT1 LT, LT_0, EL, HD, TL, MAP, LT_SUC])

hol_thm MAP_REVERSE := prove
 (hol!`!(f:A->B) l. REVERSE(MAP f l) = MAP f (REVERSE l)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC [MAP, REVERSE, MAP_APPEND])

hol_thm ALL_FILTER := prove
 (hol!`!P Q l:A list. ALL P (FILTER Q l) <=> ALL (\x. Q x ==> P x) l`,
  GEN_TAC THEN GEN_TAC THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC [ALL, FILTER] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC [ALL])

hol_thm APPEND_SING := prove
 (hol!`!(h:A) t. APPEND [h] t = CONS h t`,
  REWRITE_TAC [APPEND])

hol_thm MEM_APPEND_DECOMPOSE_LEFT := prove
 (hol!`!x:A l. MEM x l <=> ?l1 l2. ~(MEM x l1) /\ l = APPEND l1 (CONS x l2)`,
  REWRITE_TAC [TAUT hol!`(p <=> q) <=> (p ==> q) /\ (q ==> p)`] THEN
  SIMP_TAC [LEFT_IMP_EXISTS_THM, MEM_APPEND, MEM] THEN X_GEN_TAC hol!`x:A` THEN
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC [MEM] THEN
  MAP_EVERY X_GEN_TAC [hol!`y:A`, hol!`l:A list`] THEN
  ASM_CASES_TAC hol!`x:A = y` THEN ASM_MESON_TAC [MEM, APPEND])

hol_thm MEM_APPEND_DECOMPOSE := prove
 (hol!`!x:A l. MEM x l <=> ?l1 l2. l = APPEND l1 (CONS x l2)`,
  SMT_TAC [MEM_APPEND, MEM_APPEND_DECOMPOSE_LEFT])

hol_thm PAIRWISE_APPEND := prove
 (hol!`!R:A->A->bool l m.
        PAIRWISE R (APPEND l m) <=>
        PAIRWISE R l /\ PAIRWISE R m /\ (!x y. MEM x l /\ MEM y m ==> R x y)`,
  GEN_TAC THEN MATCH_MP_TAC list_INDUCT THEN
  REWRITE_TAC [APPEND, PAIRWISE, MEM, ALL_APPEND, GSYM ALL_MEM] THEN
  SMT_TAC [])

hol_thm PAIRWISE_MAP := prove
 (hol!`!R f:A->B l.
        PAIRWISE R (MAP f l) <=> PAIRWISE (\x y. R (f x) (f y)) l`,
  GEN_TAC THEN GEN_TAC THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC [PAIRWISE, MAP, ALL_MAP, o_DEF])

hol_thm PAIRWISE_IMPLIES := prove
 (hol!`!R:A->A->bool R' l.
        PAIRWISE R l /\ (!x y. MEM x l /\ MEM y l /\ R x y ==> R' x y)
        ==> PAIRWISE R' l`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC list_INDUCT THEN
  REWRITE_TAC [PAIRWISE, GSYM ALL_MEM, MEM] THEN MESON_TAC [])

hol_thm PAIRWISE_TRANSITIVE := prove
 (hol!`!R x y:A l.
      (!x y z. R x y /\ R y z ==> R x z)
      ==> (PAIRWISE R (CONS x (CONS y l)) <=> R x y /\ PAIRWISE R (CONS y l))`,
  SMT_TAC [ALL, ALL_IMP, PAIRWISE])

hol_thm LENGTH_LIST_OF_SEQ := prove
 (hol!`!s:num->A n. LENGTH(list_of_seq s n) = n`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC [list_of_seq, LENGTH, LENGTH_APPEND, ADD_CLAUSES])

hol_thm EL_LIST_OF_SEQ := prove
 (hol!`!s:num->A m n. m < n ==> EL m (list_of_seq s n) = s m`,
  GEN_TAC THEN ONCE_REWRITE_TAC [SWAP_FORALL_THM] THEN
  INDUCT_TAC THEN
  REWRITE_TAC [list_of_seq, LT, EL_APPEND, LENGTH_LIST_OF_SEQ] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC [SUB_REFL, EL, HD, LT_REFL])

hol_thm LIST_OF_SEQ_EQ_NIL := prove
 (hol!`!s:num->A n. list_of_seq s n = [] <=> n = 0`,
  REWRITE_TAC [GSYM LENGTH_EQ_NIL, LENGTH_LIST_OF_SEQ, LENGTH])

hol_thm LIST_OF_SEQ_EQ_SELF := prove
 (hol!`!l:A list. list_of_seq (\i. EL i l) (LENGTH l) = l`,
  SIMP_TAC [LIST_EQ, LENGTH_LIST_OF_SEQ, EL_LIST_OF_SEQ])

hol_thm LENGTH_EQ_LIST_OF_SEQ := prove
 (hol!`!(l:A list) n. LENGTH l = n <=> l = list_of_seq (\i. EL i l) n`,
  MESON_TAC [LIST_OF_SEQ_EQ_SELF, LENGTH_LIST_OF_SEQ])

hol_thm MAP_LIST_OF_SEQ := prove
 (hol!`!f (g:A->B) n. MAP g (list_of_seq f n) = list_of_seq (g o f) n`,
  GEN_TAC THEN GEN_TAC THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC [MAP, list_of_seq, MAP_APPEND, o_THM])

hol_thm LIST_OF_SEQ := prove
 (hol!`(!(f:num->A). list_of_seq f 0 = []) /\
   (!(f:num->A) n.
        list_of_seq f (SUC n) = CONS (f 0) (list_of_seq (f o SUC) n))`,
  REWRITE_TAC [CONJUNCT1 list_of_seq] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC [LIST_EQ, LENGTH_LIST_OF_SEQ, LENGTH, EL_CONS] THEN
  INDUCT_TAC THEN ASM_SIMP_TAC [NOT_SUC, EL_LIST_OF_SEQ] THEN
  ASM_SIMP_TAC [LT_SUC, SUC_SUB1, EL_LIST_OF_SEQ, o_THM])

/-! ### Syntax. -/

def mk_cons (h t : HolM Term) : HolM Term := do
  let h ← h
  let t ← t
  withFailure "mk_cons" do
    mk_comb (← mk_comb (← mk_const ("CONS", [(type_of h, aty)]), h), t)

/-- The list with these elements, which have the given type. -/
def mk_list : List Term × Ty → HolM Term
  | (tms, ty) => withFailure "mk_list" do
    let nil ← mk_const ("NIL", [(ty, aty)])
    if tms.isEmpty then return nil else
    let cons ← mk_const ("CONS", [(ty, aty)])
    itlistM (fun h t => do mk_comb (← mk_comb (cons, h), t)) tms nil

def mk_flist (tms : List Term) : HolM Term :=
  withFailure "mk_flist" do mk_list (tms, type_of (← hd tms))

/-! ### Extra monotonicity theorems for inductive definitions. -/

hol_thm MONO_ALL := prove
 (hol!`(!x:A. P x ==> Q x) ==> ALL P l ==> ALL Q l`,
  DISCH_TAC THEN SPEC_TAC (hol!`l:A list`, hol!`l:A list`) THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC [ALL] THEN ASM_MESON_TAC [])

hol_thm MONO_ALL2 := prove
 (hol!`(!x y. (P:A->B->bool) x y ==> Q x y) ==> ALL2 P l l' ==> ALL2 Q l l'`,
  DISCH_TAC THEN
  SPEC_TAC (hol!`l':B list`, hol!`l':B list`) THEN SPEC_TAC (hol!`l:A list`, hol!`l:A list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC [ALL2_DEF] THEN
  GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC [] THEN ASM_MESON_TAC [])

-- monotonicity_theorems := [MONO_ALL; MONO_ALL2] @ !monotonicity_theorems
hol_step do
  add_monotonicity_theorem MONO_ALL2
  add_monotonicity_theorem MONO_ALL

/-! ### Apply a conversion down a list. -/

partial def LIST_CONV (conv : Conv) : Conv := do
  let conv ← conv
  let rec go (tm : Term) : HolM Thm := do
    match tm with
    | .comb (.comb (.const "CONS" _) _) _ =>
      (← COMB2_CONV (RAND_CONV conv) (pure go)) tm
    | _ =>
      if (← dest_const tm).1 == "NIL" then REFL tm else failwith "LIST_CONV"
  return go

/-! ### Some relatively efficient and tail-recursive (though very long and explicit) evaluation
conversions for a subset of the list operations.

At each step a lemma is instantiated with the rest of the list.  As its type is not checked
again (see `WTerm.lean`), the time is linear in the length of the list, as upstream. -/

namespace ListConv
variable {T : Theory}

def numTy : Ty := .app "num" []
def listTy (ty : Ty) : Ty := .app "list" [ty]

/-- The type of the elements of a list -/
def elemType (ty : Ty) : HolM Ty := do hd (← dest_type ty).2

/-- The lemmas in the table `name`, for lists with elements of the type `ty` -/
def lemmas (name : String) (ty : Ty) : HolM (Array Thm) := do
  (← thm_table name).mapM fun (th : Thm) => INST_TYPE [(ty, aty)] th

/-- `rand (concl th)` -/
def randc (th : Thm) : HolM (WTerm T) := do (← WTerm.concl T th).rand

/-- `dest_cons` -/
def destCons (tm : WTerm T) : HolM (WTerm T × WTerm T) :=
  if is_cons tm.tm then tm.args2 else failwith "dest_binary"

end ListConv
open ListConv

hol_step do
  let pthc ← prove
   (hol!`LENGTH(t:A list) = LENGTH t + 0 /\
     LENGTH([]:A list) + n = n /\
     LENGTH(CONS (h:A) t) + n = LENGTH t + SUC n`,
    REWRITE_TAC [LENGTH, ADD_CLAUSES])
  save_table "LENGTH_CONV" (← CONJUNCTS pthc).toArray

def LENGTH_CONV : TermConv := fun tm => do
  match tm with
  | .comb (.const "LENGTH" _) ltm =>
    unless is_list ltm do failwith "LENGTH_CONV"
    let ty ← elemType (type_of ltm)
    let pths ← lemmas "LENGTH_CONV" ty
    let T := (← get).theory
    let h_tm := ("h", ty)
    let n_tm := ("n", numTy)
    let t_tm := ("t", listTy ty)
    let rec conv (fuel : Nat) (th : Thm) : HolM Thm := do
      let (altm, ntm) ← (← randc (T := T) th).destComb
      let ltm ← (← altm.rand).rand
      match fuel with
      | fuel+1 =>
        let (htm, ttm) ← destCons ltm
        let th1 ← WTerm.INST [(htm, h_tm), (ttm, t_tm), (ntm, n_tm)] pths[2]!
        let (ftm, stm) ← (← randc (T := T) th1).destComb
        let th2 ← TRANS th1 (ftm.AP_TERM (← NUM_SUC_CONV stm.tm))
        conv fuel (← TRANS th th2)
      | 0 => TRANS th (WTerm.INST [(ntm, n_tm)] pths[1]!)
    withFailure "LENGTH_CONV" do
      conv (← dest_list ltm).length (← WTerm.INST [(← WTerm.check T ltm, t_tm)] pths[0]!)
  | _ => failwith "LENGTH_CONV"

hol_step do
  let pthc ← prove
   (hol!`EL 0 (CONS (h:A) t) = h /\
     (n = SUC m ==> EL n (CONS h t) = EL m t)`,
    SIMP_TAC [EL, HD, TL])
  save_table "EL_CONV" (← (← CONJUNCTS pthc).mapM fun th => UNDISCH_ALL th).toArray

partial def EL_CONV : TermConv := fun tm => do
  match tm with
  | .comb (.comb (.const "EL" _) _) ltm =>
    unless is_list ltm do failwith "EL_CONV"
    let ty ← elemType (type_of ltm)
    let pths ← lemmas "EL_CONV" ty
    let T := (← get).theory
    let h_tm := ("h", ty)
    let m_tm := ("m", numTy)
    let n_tm := ("n", numTy)
    let t_tm := ("t", listTy ty)
    let rec conv (th : Thm) : HolM Thm := do
      let (entm, ltm) ← (← randc (T := T) th).destComb
      let (htm, ttm) ← destCons ltm
      let ntm ← entm.rand
      let n ← dest_numeral ntm.tm
      if n = 0 then
        TRANS th (WTerm.INST [(htm, h_tm), (ttm, t_tm)] pths[0]!)
      else
        let th1 ← num_CONV ntm.tm
        let th2 ← WTerm.INST [(ntm, n_tm), (← (← randc (T := T) th1).rand, m_tm),
          (htm, h_tm), (ttm, t_tm)] pths[1]!
        conv (← TRANS th (PROVE_HYP th1 th2))
    withFailure "EL_CONV" do conv (← REFL tm)
  | _ => failwith "EL_CONV"

hol_step do
  let pthc ← prove
   (hol!`l:A list = APPEND l [] /\
     APPEND (REVERSE []) l:A list = l /\
     APPEND (REVERSE (CONS h t)) l = APPEND (REVERSE t) (CONS h l)`,
    SIMP_TAC [APPEND, APPEND_NIL, REVERSE, GSYM APPEND_ASSOC])
  save_table "REVERSE_CONV" (← CONJUNCTS pthc).toArray

partial def REVERSE_CONV : TermConv := fun tm => do
  match tm with
  | .comb (.const "REVERSE" _) ltm =>
    let ty ← elemType (type_of ltm)
    let pths ← lemmas "REVERSE_CONV" ty
    let T := (← get).theory
    let h_tm := ("h", ty)
    let l_tm := ("l", listTy ty)
    let t_tm := ("t", listTy ty)
    let rec conv (th : Thm) : HolM Thm := do
      let (ahtm, ltm) ← (← randc (T := T) th).destComb
      let httm ← (← ahtm.rand).rand
      if is_cons httm.tm then
        let (htm, ttm) ← destCons httm
        conv (← TRANS th (WTerm.INST [(htm, h_tm), (ltm, l_tm), (ttm, t_tm)] pths[2]!))
      else
        TRANS th (WTerm.INST [(ltm, l_tm)] pths[1]!)
    withFailure "REVERSE_CONV" do
      conv (← WTerm.INST [(← WTerm.check T tm, l_tm)] pths[0]!)
  | _ => failwith "REVERSE_CONV"

hol_step do
  let pthc ← prove
   (hol!`l:A list = APPEND l [] /\
     APPEND (list_of_seq f 0) l:A list = l /\
     (n = SUC m
      ==> APPEND (list_of_seq f n) l =
          APPEND (list_of_seq f m) (CONS (f m) l))`,
    SIMP_TAC [APPEND, APPEND_NIL, list_of_seq, GSYM APPEND_ASSOC])
  save_table "LIST_OF_SEQ_CONV" (← (← CONJUNCTS pthc).mapM fun th => UNDISCH_ALL th).toArray

partial def LIST_OF_SEQ_CONV : TermConv := fun tm => do
  match tm with
  | .comb (.comb (.const "list_of_seq" _) ftm) _ =>
    let ty := (← dest_fun_ty (type_of ftm)).2
    let pths ← lemmas "LIST_OF_SEQ_CONV" ty
    let bflag := is_abs ftm
    let T := (← get).theory
    let f_tm := ("f", numTy.fn ty)
    let l_tm := ("l", listTy ty)
    let m_tm := ("m", numTy)
    let n_tm := ("n", numTy)
    let rec conv (th : Thm) : HolM Thm := do
      let (nftm, ltm) ← (← randc (T := T) th).destComb
      let (lftm, ntm) ← (← nftm.rand).destComb
      let ftm ← lftm.rand
      let n ← dest_numeral ntm.tm
      if n = 0 then
        TRANS th (WTerm.INST [(ftm, f_tm), (ltm, l_tm)] pths[1]!)
      else
        let th1 ← num_CONV ntm.tm
        let th2 ← WTerm.INST [(ntm, n_tm), (← (← randc (T := T) th1).rand, m_tm),
          (ftm, f_tm), (ltm, l_tm)] pths[2]!
        let th3 ← TRANS th (PROVE_HYP th1 th2)
        if !bflag then conv th3 else
        let (jtm, ctxtm) ← (← randc (T := T) th3).destComb
        let (cttm, xtm) ← ctxtm.destComb
        let (ctm, ttm) ← cttm.destComb
        conv (← TRANS th3 (← jtm.AP_TERM
          (← WTerm.AP_THM (← ctm.AP_TERM (← BETA_CONV ttm.tm)) xtm)))
    withFailure "LIST_OF_SEQ_CONV" do
      conv (← WTerm.INST [(← WTerm.check T tm, l_tm)] pths[0]!)
  | _ => failwith "LIST_OF_SEQ_CONV"

/-! ### Type of characters, like the HOL88 "ascii" type, with syntax constructors and equality
conversions for chars and strings.

A character of OCaml is a byte, here a `Char` below 256, and a string stands for the bytes of its
UTF-8 encoding, as in quotations. -/

hol_thm (char_INDUCT, char_RECURSION) := define_type
 "char = ASCII bool bool bool bool bool bool bool bool"

hol_step do new_type_abbrev ("string", ← hol!`:char list`)

namespace CharString

def bool_of_term : Term → HolM Bool
  | .const "T" _ => return true
  | .const "F" _ => return false
  | _ => failwith "bool_of_term"

def code_of_term (t : Term) : HolM Nat := do
  match strip_comb t with
  | (.const "ASCII" _, tms) =>
    if tms.length != 8 then failwith "code_of_term" else
    return itlist (fun b f => if b then 1 + 2 * f else 2 * f) (← tms.reverse.mapM bool_of_term) 0
  | _ => failwith "code_of_term"

def charTy : Ty := .app "char" []

def mk_code (c : Nat) : Term :=
  let asciiTy := (List.range 8).foldr (fun _ ty => Ty.bool.fn ty) charTy
  (List.range 8).foldr (fun i t => .comb t (.const (if c.testBit i then "T" else "F") .bool))
    (.const "ASCII" asciiTy)

end CharString
open CharString

/-- The character for a term `ASCII b7 ... b0` -/
def dest_char (tm : Term) : HolM Char := return Char.ofNat (← code_of_term tm)

def mk_char (c : Char) : HolM Term :=
  if c.toNat < 256 then return mk_code c.toNat else failwith "mk_char"

/-- The string for a list of characters, with escapes as in OCaml's `String.escaped` -/
def dest_string (tm : Term) : HolM String := withFailure "dest_string" do
  let tms ← dest_list tm
  if (← dest_type (← elemType (type_of tm))).1 != "char" then fail
  return Printer.escaped (← tms.mapM code_of_term)

/-- The list of characters for a string, in which nothing is an escape -/
def mk_string (s : String) : HolM Term :=
  mk_list (s.toUTF8.toList.map fun b => mk_code b.toNat, charTy)

namespace CharString

def bvar (s : String) (i : Nat) : String × Ty := (s ++ toString i, .bool)
def avars := (List.range 7).map (bvar "a")
def bvars := (List.range 7).map fun i => bvar "b" (i + 1)
def cvars := (List.range 7).map fun i => bvar "c" (i + 1)

/-! The table "CHAR_EQ_CONV" has the 8 theorems of upstream's `ASCII_NEQS_FT` and then those of
`ASCII_NEQS_TF`. -/
hol_step do
  let ASCII_NEQS_FT ← (← (CONJUNCTS ∘ prove)
     (hol!`~(ASCII F b1 b2 b3 b4 b5 b6 b7 = ASCII T c1 c2 c3 c4 c5 c6 c7) /\
       ~(ASCII a0 F b2 b3 b4 b5 b6 b7 = ASCII a0 T c2 c3 c4 c5 c6 c7) /\
       ~(ASCII a0 a1 F b3 b4 b5 b6 b7 = ASCII a0 a1 T c3 c4 c5 c6 c7) /\
       ~(ASCII a0 a1 a2 F b4 b5 b6 b7 = ASCII a0 a1 a2 T c4 c5 c6 c7) /\
       ~(ASCII a0 a1 a2 a3 F b5 b6 b7 = ASCII a0 a1 a2 a3 T c5 c6 c7) /\
       ~(ASCII a0 a1 a2 a3 a4 F b6 b7 = ASCII a0 a1 a2 a3 a4 T c6 c7) /\
       ~(ASCII a0 a1 a2 a3 a4 a5 F b7 = ASCII a0 a1 a2 a3 a4 a5 T c7) /\
       ~(ASCII a0 a1 a2 a3 a4 a5 a6 F = ASCII a0 a1 a2 a3 a4 a5 a6 T)`,
      REWRITE_TAC [injectivity "char"])).mapM fun th => EQF_INTRO th
  let ilist : TmInst := (bvars.zip cvars ++ cvars.zip bvars).map fun (b, c) => (mk_var b, mk_var c)
  let ASCII_NEQS_TF ← ASCII_NEQS_FT.mapM fun th =>
    EQF_INTRO (INST ilist (GSYM (EQF_ELIM th)))
  save_table "CHAR_EQ_CONV" (ASCII_NEQS_FT ++ ASCII_NEQS_TF).toArray

/-- The position of the first difference, the arguments before it, the value of the second
argument there, and the arguments after it -/
def findneq {T : Theory} : Nat → List (WTerm T) → List (WTerm T) → List (WTerm T) →
    HolM (Nat × List (WTerm T) × Bool × List (WTerm T) × List (WTerm T))
  | n, pre, b1 :: a, b2 :: b => do
    if b1.tm == b2.tm then findneq (n + 1) (b1 :: pre) a b
    else return (n, pre.reverse, ← bool_of_term b2.tm, a, b)
  | _, _, _, _ => fail

/-- The arguments of `strip_comb` -/
partial def args {T : Theory} (tm : WTerm T) (acc : List (WTerm T) := []) : HolM (List (WTerm T)) :=
  if is_comb tm.tm then do
    let (s, t) ← tm.destComb
    args s (t :: acc)
  else return acc

/-- `|- (c1 = c2) <=> F` for different characters -/
def CHAR_DISTINCTNESS {T : Theory} (c1 c2 : WTerm T) : HolM Thm := do
  let (n, p, b, s1, s2) ← findneq 0 [] (← args c1) (← args c2)
  let pth := (← thm_table "CHAR_EQ_CONV")[if b then n else n + 8]!
  WTerm.INST ((← zip p (avars.take n)) ++ (← zip s1 (bvars.drop n)) ++ (← zip s2 (cvars.drop n))) pth

hol_step do
  let (CONS_EQ_THM, CONS_NEQ_THM) ← (CONJ_PAIR ∘ prove)
     (hol!`(CONS x xs:string = CONS x ys <=> xs = ys) /\
       ((x = y <=> F) ==> (CONS x xs:string = CONS y ys <=> F))`,
      REWRITE_TAC [CONS_11] THEN MESON_TAC [])
  let (NIL_NEQ_CONS, CONS_NEQ_NIL) ← (CONJ_PAIR ∘ prove)
     (hol!`(NIL:string = CONS x xs <=> F) /\
       (CONS x xs:string = NIL <=> F)`,
      REWRITE_TAC [NOT_CONS_NIL])
  let NIL_EQ_THM ← EQT_INTRO (REFL hol!`[]:string`)
  save_table "STRING_EQ_CONV" #[NIL_EQ_THM, CONS_EQ_THM, CONS_NEQ_THM, NIL_NEQ_CONS, CONS_NEQ_NIL]

/-- `rand (rator s),rand s` -/
def parts {T : Theory} (s : WTerm T) : HolM (WTerm T × WTerm T) :=
  withFailure "rand: Not a combination" s.args2

/-- `|- (s1 = s2) <=> b` for strings, which may end with a term that is the same in both -/
partial def STRING_DISTINCTNESS {T : Theory} (s1 s2 : WTerm T) : HolM Thm := do
  let ths ← thm_table "STRING_EQ_CONV"
  let niltm : Term := .const "NIL" (listTy charTy)
  let xtm := ("x", charTy)
  let ytm := ("y", charTy)
  let xstm := ("xs", listTy charTy)
  let ystm := ("ys", listTy charTy)
  let rec go (s1 s2 : WTerm T) : HolM Thm := do
    if s1.tm == niltm then
      if s2.tm == niltm then return ths[0]! else
      let (c2, s2) ← parts s2
      WTerm.INST [(c2, xtm), (s2, xstm)] ths[3]!
    else
      let (c1, s1) ← parts s1
      if s2.tm == niltm then WTerm.INST [(c1, xtm), (s1, xstm)] ths[4]! else
      let (c2, s2) ← parts s2
      if c1.tm == c2.tm then
        TRANS (WTerm.INST [(c1, xtm), (s1, xstm), (s2, ystm)] ths[1]!) (go s1 s2)
      else
        let itm ← WTerm.INST [(c1, xtm), (c2, ytm), (s1, xstm), (s2, ystm)] ths[2]!
        MP itm (CHAR_DISTINCTNESS c1 c2)
  go s1 s2

/-- The conversion for equations of the constants of a type, with a rule for different ones -/
def EQ_CONV (rule : {T : Theory} → WTerm T → WTerm T → HolM Thm) : TermConv := fun tm => do
  let (l, r) ← dest_eq tm
  if l == r then EQT_INTRO (REFL l) else
  let T := (← get).theory
  let (l, r) ← (← WTerm.check T tm).args2
  rule l r

end CharString

/-- `|- (c1 = c2) <=> b` for characters -/
def CHAR_EQ_CONV : TermConv := EQ_CONV CHAR_DISTINCTNESS
/-- `|- (s1 = s2) <=> b` for strings -/
def STRING_EQ_CONV : TermConv := EQ_CONV STRING_DISTINCTNESS

/-! ### Lemmas for the SMT rule to instantiate, about NULL, HD and TL (the constructors are dealt
with by its solver for recursive types). -/

hol_step extend_smt_lemmas
 [prove (hol!`!l:A list. NULL l <=> l = []`,
        MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC [NULL, NOT_CONS_NIL]),
  prove (hol!`!l:A list. l = [] \/ l = CONS (HD l) (TL l)`,
        MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC [HD, TL])]

hol_load loadListsMl

/-- Load everything up to `lists.ml`. -/
def loadLists : HolM Unit := do
  loadIndTypes
  loadListsMl

end HOL
