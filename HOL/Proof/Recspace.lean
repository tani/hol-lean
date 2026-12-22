import HOL.Proof.Grobner
/-
Inductive (or free recursive) types, first part: `ind_types.ml` of HOL Light (John Harrison,
University of Cambridge Computer Laboratory; copyright University of Cambridge 1998, John
Harrison 1998-2007; see its LICENSE), up to the first version of `define_type_raw`.  The rest
of that file is in `DefineTypeRaw.lean` and `Ind_types.lean`.

All theorems of upstream's file are here, with its statements and proofs.
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq

/-! ### Abstract left inverses for binary injections (we could construct them...) -/

hol_thm INJ_INVERSE2 := prove
 (hol!`!P:A->B->C.
    (!x1 y1 x2 y2. (P x1 y1 = P x2 y2) <=> (x1 = x2) /\ (y1 = y2))
    ==> ?X Y. !x y. (X(P x y) = x) /\ (Y(P x y) = y)`,
  GEN_TAC THEN DISCH_TAC THEN
  EXISTS_TAC hol!`\z:C. @x:A. ?y:B. P x y = z` THEN
  EXISTS_TAC hol!`\z:C. @y:B. ?x:A. P x y = z` THEN
  REPEAT GEN_TAC THEN ASM_REWRITE_TAC [BETA_THM] THEN
  CONJ_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN GEN_TAC THEN BETA_TAC THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN
  (return fun gl => do (← EXISTS_TAC (do rand (← dest_exists gl.2).2)) gl) THEN REFL_TAC)

/-! ### Define an injective pairing function on ":num". -/

hol_thm NUMPAIR := new_definition
  hol!`NUMPAIR x y = (2 EXP x) * (2 * y + 1)`

hol_thm NUMPAIR_INJ_LEMMA := prove
 (hol!`!x1 y1 x2 y2. (NUMPAIR x1 y1 = NUMPAIR x2 y2) ==> (x1 = x2)`,
  REWRITE_TAC [NUMPAIR] THEN REPEAT (INDUCT_TAC THEN GEN_TAC) THEN
  ASM_REWRITE_TAC [EXP, GSYM MULT_ASSOC, ARITH, EQ_MULT_LCANCEL,
    NOT_SUC, GSYM NOT_SUC, SUC_INJ] THEN
  DISCH_THEN (MP_TAC ∘ AP_TERM hol!`EVEN`) THEN
  REWRITE_TAC [EVEN_MULT, EVEN_ADD, ARITH])

hol_thm NUMPAIR_INJ := prove
 (hol!`!x1 y1 x2 y2. (NUMPAIR x1 y1 = NUMPAIR x2 y2) <=> (x1 = x2) /\ (y1 = y2)`,
  REPEAT GEN_TAC THEN EQ_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC [] THEN
  FIRST_ASSUM (SUBST_ALL_TAC ∘ MATCH_MP NUMPAIR_INJ_LEMMA) THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC [NUMPAIR] THEN
  REWRITE_TAC [EQ_MULT_LCANCEL, EQ_ADD_RCANCEL, EXP_EQ_0, ARITH])

hol_thm NUMPAIR_DEST := new_specification
  ["NUMFST", "NUMSND"]
  (MATCH_MP INJ_INVERSE2 NUMPAIR_INJ)

/-! ### Also, an injective map bool->num->num (even easier!) -/

hol_thm NUMSUM := new_definition
  hol!`NUMSUM b x = if b then SUC(2 * x) else 2 * x`

hol_thm NUMSUM_INJ := prove
 (hol!`!b1 x1 b2 x2. (NUMSUM b1 x1 = NUMSUM b2 x2) <=> (b1 = b2) /\ (x1 = x2)`,
  REPEAT GEN_TAC THEN EQ_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC [] THEN
  POP_ASSUM (MP_TAC ∘ REWRITE_RULE [NUMSUM]) THEN
  DISCH_THEN (fun th => MP_TAC th THEN MP_TAC (AP_TERM hol!`EVEN` th)) THEN
  REPEAT COND_CASES_TAC THEN REWRITE_TAC [EVEN, EVEN_DOUBLE] THEN
  REWRITE_TAC [SUC_INJ, EQ_MULT_LCANCEL, ARITH])

hol_thm NUMSUM_DEST := new_specification
  ["NUMLEFT", "NUMRIGHT"]
  (MATCH_MP INJ_INVERSE2 NUMSUM_INJ)

/-! ### Injection num->Z, where Z == num->A->bool. -/

hol_thm INJN := new_definition
 hol!`INJN (m:num) = \(n:num) (a:A). n = m`

hol_thm INJN_INJ := prove
 (hol!`!n1 n2. (INJN n1 :num->A->bool = INJN n2) <=> (n1 = n2)`,
  REPEAT GEN_TAC THEN EQ_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC [] THEN
  POP_ASSUM (MP_TAC ∘ (fun th => AP_THM th hol!`n1:num`) ∘ REWRITE_RULE [INJN]) THEN
  DISCH_THEN (MP_TAC ∘ (fun th => AP_THM th hol!`a:A`)) THEN REWRITE_TAC [BETA_THM])

/-! ### Injection A->Z, where Z == num->A->bool. -/

hol_thm INJA := new_definition
 hol!`INJA (a:A) = \(n:num) b. b = a`

hol_thm INJA_INJ := prove
 (hol!`!a1 a2. (INJA a1 = INJA a2) <=> (a1:A = a2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC [INJA, FUN_EQ_THM] THEN EQ_TAC THENL
   [DISCH_THEN (MP_TAC ∘ SPEC hol!`a1:A`) THEN REWRITE_TAC [],
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC []])

/-! ### Injection (num->Z)->Z, where Z == num->A->bool. -/

hol_thm INJF := new_definition
  hol!`INJF (f:num->(num->A->bool)) = \n. f (NUMFST n) (NUMSND n)`

hol_thm INJF_INJ := prove
 (hol!`!f1 f2. (INJF f1 :num->A->bool = INJF f2) <=> (f1 = f2)`,
  REPEAT GEN_TAC THEN EQ_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC [] THEN
  REWRITE_TAC [FUN_EQ_THM] THEN
  MAP_EVERY X_GEN_TAC [hol!`n:num`, hol!`m:num`, hol!`a:A`] THEN
  POP_ASSUM (MP_TAC ∘ REWRITE_RULE [INJF]) THEN
  DISCH_THEN (MP_TAC ∘ (fun th => AP_THM th hol!`a:A`) ∘
    (fun th => AP_THM th hol!`NUMPAIR n m`)) THEN
  REWRITE_TAC [NUMPAIR_DEST])

/-! ### Injection Z->Z->Z, where Z == num->A->bool. -/

hol_thm INJP := new_definition
  hol!`INJP f1 f2:num->A->bool =
        \n a. if NUMLEFT n then f1 (NUMRIGHT n) a else f2 (NUMRIGHT n) a`

hol_thm INJP_INJ := prove
 (hol!`!(f1:num->A->bool) f1' f2 f2'.
        (INJP f1 f2 = INJP f1' f2') <=> (f1 = f1') /\ (f2 = f2')`,
  REPEAT GEN_TAC THEN EQ_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC [] THEN
  ONCE_REWRITE_TAC [FUN_EQ_THM] THEN REWRITE_TAC [AND_FORALL_THM] THEN
  X_GEN_TAC hol!`n:num` THEN POP_ASSUM (MP_TAC ∘ REWRITE_RULE [INJP]) THEN
  DISCH_THEN (MP_TAC ∘ GEN hol!`b:bool` ∘ (fun th => AP_THM th hol!`NUMSUM b n`)) THEN
  DISCH_THEN (fun th => MP_TAC (SPEC hol!`T` th) THEN MP_TAC (SPEC hol!`F` th)) THEN
  ASM_SIMP_TAC [NUMSUM_DEST, ETA_AX])

/-! ### Now, set up "constructor" and "bottom" element. -/

hol_thm ZCONSTR := new_definition
  hol!`ZCONSTR c i r :num->A->bool
     = INJP (INJN (SUC c)) (INJP (INJA i) (INJF r))`

hol_thm ZBOT := new_definition
  hol!`ZBOT = INJP (INJN 0) (@z:num->A->bool. T)`

hol_thm ZCONSTR_ZBOT := prove
 (hol!`!c i r. ~(ZCONSTR c i r :num->A->bool = ZBOT)`,
  REWRITE_TAC [ZCONSTR, ZBOT, INJP_INJ, INJN_INJ, NOT_SUC])

/-! ### Carve out an inductively defined set. -/

hol_thm (ZRECSPACE_RULES, ZRECSPACE_INDUCT, ZRECSPACE_CASES) :=
  new_inductive_definition
   hol!`ZRECSPACE (ZBOT:num->A->bool) /\
    (!c i r. (!n. ZRECSPACE (r n)) ==> ZRECSPACE (ZCONSTR c i r))`

/-- `fst recspace_tydef` and `snd recspace_tydef` -/
hol_thm (recspace_tydef_1, recspace_tydef_2) :=
  new_basic_type_definition "recspace" ("_mk_rec", "_dest_rec")
  (CONJUNCT1 ZRECSPACE_RULES)

/-! ### Define lifted constructors. -/

hol_thm BOTTOM := new_definition
  hol!`BOTTOM = _mk_rec (ZBOT:num->A->bool)`

hol_thm CONSTR := new_definition
  hol!`CONSTR c i r :(A)recspace
     = _mk_rec (ZCONSTR c i (\n. _dest_rec(r n)))`

/-! ### Some lemmas. -/

hol_thm MK_REC_INJ := prove
 (hol!`!x y. (_mk_rec x :(A)recspace = _mk_rec y)
         ==> (ZRECSPACE x /\ ZRECSPACE y ==> (x = y))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC [recspace_tydef_2] THEN
  DISCH_THEN (fun th => ONCE_REWRITE_TAC [GSYM th]) THEN
  ASM_REWRITE_TAC [])

hol_thm DEST_REC_INJ := prove
 (hol!`!x y. (_dest_rec x = _dest_rec y) <=> (x:(A)recspace = y)`,
  REPEAT GEN_TAC THEN EQ_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC [] THEN
  POP_ASSUM (MP_TAC ∘ AP_TERM
    hol!`_mk_rec:(num->A->bool)->(A)recspace`) THEN
  REWRITE_TAC [recspace_tydef_1])

/-! ### Show that the set is freely inductively generated. -/

hol_thm CONSTR_BOT := prove
 (hol!`!c i r. ~(CONSTR c i r :(A)recspace = BOTTOM)`,
  REPEAT GEN_TAC THEN REWRITE_TAC [CONSTR, BOTTOM] THEN
  DISCH_THEN (MP_TAC ∘ MATCH_MP MK_REC_INJ) THEN
  REWRITE_TAC [ZCONSTR_ZBOT, ZRECSPACE_RULES] THEN
  MATCH_MP_TAC (CONJUNCT2 ZRECSPACE_RULES) THEN
  REWRITE_TAC [recspace_tydef_1, recspace_tydef_2])

/-- `W(C SUBGOAL_THEN ASSUME_TAC o funpow 2 lhand o snd)` -/
private def SUBGOAL_LHAND_TAC : Tactic := return fun gl => do
  (← SUBGOAL_THEN (funpowM 2 lhand gl.2) ASSUME_TAC) gl

hol_thm CONSTR_INJ := prove
 (hol!`!c1 i1 r1 c2 i2 r2. (CONSTR c1 i1 r1 :(A)recspace = CONSTR c2 i2 r2) <=>
                       (c1 = c2) /\ (i1 = i2) /\ (r1 = r2)`,
  REPEAT GEN_TAC THEN EQ_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC [] THEN
  POP_ASSUM (MP_TAC ∘ REWRITE_RULE [CONSTR]) THEN
  DISCH_THEN (MP_TAC ∘ MATCH_MP MK_REC_INJ) THEN
  SUBGOAL_LHAND_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC (CONJUNCT2 ZRECSPACE_RULES) THEN
    REWRITE_TAC [recspace_tydef_1, recspace_tydef_2],
    ASM_REWRITE_TAC [] THEN REWRITE_TAC [ZCONSTR] THEN
    REWRITE_TAC [INJP_INJ, INJN_INJ, INJF_INJ, INJA_INJ] THEN
    ONCE_REWRITE_TAC [FUN_EQ_THM] THEN BETA_TAC THEN
    REWRITE_TAC [SUC_INJ, DEST_REC_INJ]])

hol_thm CONSTR_IND := prove
 (hol!`!P. P(BOTTOM) /\
       (!c i r. (!n. P(r n)) ==> P(CONSTR c i r))
       ==> !x:(A)recspace. P(x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPEC hol!`\z:num->A->bool. ZRECSPACE(z) /\ P(_mk_rec z)`
         ZRECSPACE_INDUCT) THEN
  BETA_TAC THEN ASM_REWRITE_TAC [ZRECSPACE_RULES, GSYM BOTTOM] THEN
  SUBGOAL_LHAND_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC [FORALL_AND_THM] THEN
    REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC (CONJUNCT2 ZRECSPACE_RULES) THEN ASM_REWRITE_TAC [],
      FIRST_ASSUM (ANTE_RES_THEN MP_TAC) THEN
      REWRITE_TAC [CONSTR] THEN
      RULE_ASSUM_TAC (REWRITE_RULE [recspace_tydef_2]) THEN
      ASM_SIMP_TAC [ETA_AX]],
    ASM_REWRITE_TAC [] THEN
    DISCH_THEN (MP_TAC ∘ SPEC hol!`_dest_rec (x:(A)recspace)`) THEN
    REWRITE_TAC [recspace_tydef_1] THEN
    REWRITE_TAC [ITAUT hol!`(a ==> a /\ b) <=> (a ==> b)`] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC [recspace_tydef_1, recspace_tydef_2]])

/-! ### Now prove the recursion theorem (this subcase is all we need). -/

hol_thm CONSTR_REC := prove
 (hol!`!Fn:num->A->(num->(A)recspace)->(num->B)->B.
     ?f. (!c i r. f (CONSTR c i r) = Fn c i r (\n. f (r n)))`,
  REPEAT STRIP_TAC THEN (MP_TAC ∘ prove_inductive_relations_exist)
    hol!`(Z:(A)recspace->B->bool) BOTTOM b /\
     (!c i r y. (!n. Z (r n) (y n)) ==> Z (CONSTR c i r) (Fn c i r y))` THEN
  DISCH_THEN (CHOOSE_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC ∘ GSYM)) THEN
  SUBGOAL_THEN hol!`!x. ?!y. (Z:(A)recspace->B->bool) x y` MP_TAC THENL
   [(return fun gl => do (← MP_TAC (apply_conv (PART_MATCH rand CONSTR_IND) gl.2)) gl) THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN REPEAT GEN_TAC THENL
     [FIRST_ASSUM (fun t => GEN_REWRITE_TAC BINDER_CONV [GSYM t]) THEN
      REWRITE_TAC [GSYM CONSTR_BOT, EXISTS_UNIQUE_REFL],
      DISCH_THEN (MP_TAC ∘ REWRITE_RULE [EXISTS_UNIQUE_THM, FORALL_AND_THM]) THEN
      DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
      DISCH_THEN (MP_TAC ∘ REWRITE_RULE [SKOLEM_THM]) THEN
      DISCH_THEN (X_CHOOSE_THEN hol!`y:num->B` ASSUME_TAC) THEN
      REWRITE_TAC [EXISTS_UNIQUE_THM] THEN
      FIRST_ASSUM (fun th => CHANGED_TAC (ONCE_REWRITE_TAC [GSYM th])) THEN
      CONJ_TAC THENL
       [EXISTS_TAC hol!`(Fn:num->A->(num->(A)recspace)->(num->B)->B) c i r y` THEN
        REWRITE_TAC [CONSTR_BOT, CONSTR_INJ, GSYM CONJ_ASSOC] THEN
        REWRITE_TAC [UNWIND_THM1, RIGHT_EXISTS_AND_THM] THEN
        EXISTS_TAC hol!`y:num->B` THEN ASM_REWRITE_TAC [],
        REWRITE_TAC [CONSTR_BOT, CONSTR_INJ, GSYM CONJ_ASSOC] THEN
        REWRITE_TAC [UNWIND_THM1, RIGHT_EXISTS_AND_THM] THEN
        REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THEN
        REPEAT AP_TERM_TAC THEN ONCE_REWRITE_TAC [FUN_EQ_THM] THEN
        X_GEN_TAC hol!`w:num` THEN FIRST_ASSUM MATCH_MP_TAC THEN
        EXISTS_TAC hol!`w:num` THEN ASM_REWRITE_TAC []]],
    REWRITE_TAC [UNIQUE_SKOLEM_ALT] THEN
    DISCH_THEN (X_CHOOSE_THEN hol!`fn:(A)recspace->B` (ASSUME_TAC ∘ GSYM)) THEN
    EXISTS_TAC hol!`fn:(A)recspace->B` THEN ASM_REWRITE_TAC [] THEN
    REPEAT GEN_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN GEN_TAC THEN
    FIRST_ASSUM (fun th => GEN_REWRITE_TAC I [GSYM th]) THEN
    REWRITE_TAC [BETA_THM]])

/-! ### The following is useful for coding up functions casewise. -/

hol_thm FCONS := new_recursive_definition num_RECURSION
 hol!`(!a f. FCONS (a:A) f 0 = a) /\
  (!a f n. FCONS (a:A) f (SUC n) = f n)`

hol_thm FCONS_UNDO := prove
 (hol!`!f:num->A. f = FCONS (f 0) (f o SUC)`,
  GEN_TAC THEN REWRITE_TAC [FUN_EQ_THM] THEN
  INDUCT_TAC THEN REWRITE_TAC [FCONS, o_THM])

hol_thm FNIL := new_definition
  hol!`FNIL (n:num) = @x:A. T`

hol_load loadRecspace

end HOL
