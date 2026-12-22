import HOL.Proof.Iterate_sum
/-
The file `cart.ml` of HOL Light (John Harrison, Andrea Gabrielli, Marco Maggesi; copyright
John Harrison 1998-2007, Andrea Gabrielli, Marco Maggesi 2017-2018; see its LICENSE):
finite Cartesian products `A^N`, with the size `dimindex(:N)` of a type of indices, types for
numerals such as `:32`, `DIMINDEX_CONV` and `HAS_SIZE_DIMINDEX_RULE`, and pairs of vectors, `pastecart`.

All theorems of upstream's file are in this file, in its order, with its statements and proofs.
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq

/-! ### Association of a number with an indexing type. -/

hol_thm dimindex := new_definition
  hol!`dimindex(s:A->bool) = if FINITE(:A) then CARD(:A) else 1`

hol_thm DIMINDEX_NONZERO := prove
 (hol!`!s:A->bool. ~(dimindex(s) = 0)`,
  GEN_TAC THEN REWRITE_TAC [dimindex] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC [CARD_EQ_0, ARITH] THEN SET_TAC [])

hol_thm DIMINDEX_GE_1 := prove
 (hol!`!s:A->bool. 1 <= dimindex(s)`,
  REWRITE_TAC [ARITH_RULE hol!`1 <= x <=> ~(x = 0)`, DIMINDEX_NONZERO])

hol_thm DIMINDEX_UNIV := prove
 (hol!`!s. dimindex(s:A->bool) = dimindex(:A)`,
  REWRITE_TAC [dimindex])

hol_thm DIMINDEX_UNIQUE := prove
 (hol!`(:A) HAS_SIZE n ==> dimindex(:A) = n`,
  MESON_TAC [dimindex, HAS_SIZE])

hol_thm UNIV_HAS_SIZE_DIMINDEX := prove
 (hol!`(:N) HAS_SIZE dimindex (:N) <=> FINITE(:N)`,
  MESON_TAC [HAS_SIZE, dimindex])

hol_thm HAS_SIZE_1 := prove
 (hol!`(:1) HAS_SIZE 1`,
  SUBGOAL_THEN hol!`(:1) = {one}` SUBST1_TAC THENL
   [REWRITE_TAC [EXTENSION, IN_UNIV, IN_SING] THEN MESON_TAC [one],
    SIMP_TAC [NOT_IN_EMPTY, HAS_SIZE, FINITE_RULES, CARD_CLAUSES, ARITH]])

hol_thm NUMSEG_LT_DIMINDEX := prove
 (hol!`{i | i < dimindex(:N)} = 0..dimindex(:N)-1`,
  REWRITE_TAC [NUMSEG_LT, DIMINDEX_NONZERO])

hol_thm DIMINDEX_1 := MATCH_MP DIMINDEX_UNIQUE HAS_SIZE_1

/-! ### An indexing type with that size, parametrized by base type. -/

hol_thm finite_image_tybij :=
  new_type_definition "finite_image" ("finite_index", "dest_finite_image")
  (prove
   (hol!`?x. x IN 1..dimindex(:A)`,
    EXISTS_TAC hol!`1` THEN REWRITE_TAC [IN_NUMSEG, LE_REFL, DIMINDEX_GE_1]))

hol_thm FINITE_IMAGE_IMAGE := prove
 (hol!`UNIV:(A)finite_image->bool = IMAGE finite_index (1..dimindex(:A))`,
  REWRITE_TAC [EXTENSION, IN_UNIV, IN_IMAGE] THEN
  MESON_TAC [finite_image_tybij])

/-! ### Dimension of such a type, and indexing over it. -/

hol_thm HAS_SIZE_FINITE_IMAGE := prove
 (hol!`!s. (UNIV:(A)finite_image->bool) HAS_SIZE dimindex(s:A->bool)`,
  GEN_TAC THEN SIMP_TAC [FINITE_IMAGE_IMAGE] THEN
  MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
  ONCE_REWRITE_TAC [DIMINDEX_UNIV] THEN REWRITE_TAC [HAS_SIZE_NUMSEG_1] THEN
  MESON_TAC [finite_image_tybij])

hol_thm CARD_FINITE_IMAGE := prove
 (hol!`!s. CARD(UNIV:(A)finite_image->bool) = dimindex(s:A->bool)`,
  MESON_TAC [HAS_SIZE_FINITE_IMAGE, HAS_SIZE])

hol_thm FINITE_FINITE_IMAGE := prove
 (hol!`FINITE(UNIV:(A)finite_image->bool)`,
  MESON_TAC [HAS_SIZE_FINITE_IMAGE, HAS_SIZE])

hol_thm DIMINDEX_FINITE_IMAGE := prove
 (hol!`!s t. dimindex(s:(A)finite_image->bool) = dimindex(t:A->bool)`,
  SMT_TAC [HAS_SIZE, HAS_SIZE_FINITE_IMAGE, dimindex])

hol_thm FINITE_INDEX_WORKS := prove
 (hol!`!i:(A)finite_image.
        ?!n. 1 <= n /\ n <= dimindex(:A) /\ (finite_index n = i)`,
  REWRITE_TAC [CONJ_ASSOC, GSYM IN_NUMSEG] THEN MESON_TAC [finite_image_tybij])

hol_thm FINITE_INDEX_INJ := prove
 (hol!`!i j. 1 <= i /\ i <= dimindex(:A) /\
         1 <= j /\ j <= dimindex(:A)
         ==> ((finite_index i :A finite_image = finite_index j) <=>
              (i = j))`,
  MESON_TAC [FINITE_INDEX_WORKS])

hol_thm FORALL_FINITE_INDEX := prove
 (hol!`(!k:(N)finite_image. P k) =
   (!i. 1 <= i /\ i <= dimindex(:N) ==> P(finite_index i))`,
  MESON_TAC [FINITE_INDEX_WORKS])

/-! ### Hence finite Cartesian products, with indexing and lambdas. -/

hol_thm cart_tybij :=
  new_type_definition "cart" ("mk_cart", "dest_cart")
   (prove (hol!`?f:(B)finite_image->A. T`,REWRITE_TAC []))

hol_step parse_as_infix ("$", (25, "left"))

hol_thm finite_index := new_definition
  hol!`(x:A^N)$i = dest_cart x (finite_index i)`

hol_thm CART_EQ := prove
 (hol!`!x:A^B y.
    (x = y) <=> !i. 1 <= i /\ i <= dimindex(:B) ==> (x$i = y$i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC [finite_index, GSYM FORALL_FINITE_INDEX] THEN
  REWRITE_TAC [GSYM FUN_EQ_THM, ETA_AX] THEN MESON_TAC [cart_tybij])

hol_step parse_as_binder "lambda"

hol_thm lambda := new_definition
  hol!`(lambda) g =
     @f:A^B. !i. 1 <= i /\ i <= dimindex(:B) ==> (f$i = g i)`

hol_thm LAMBDA_BETA := prove
 (hol!`!i. 1 <= i /\ i <= dimindex(:B)
       ==> (((lambda) g:A^B) $i = g i)`,
  REWRITE_TAC [lambda] THEN CONV_TAC SELECT_CONV THEN
  EXISTS_TAC hol!`mk_cart(\k. g(@i. 1 <= i /\  i <= dimindex(:B) /\
                                (finite_index i = k))):A^B` THEN
  REWRITE_TAC [finite_index, REWRITE_RULE [] cart_tybij] THEN
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN
  GEN_TAC THEN REWRITE_TAC [] THEN
  ASM_MESON_TAC [FINITE_INDEX_INJ, DIMINDEX_FINITE_IMAGE])

hol_thm LAMBDA_UNIQUE := prove
 (hol!`!f:A^B g.
        (!i. 1 <= i /\ i <= dimindex(:B) ==> (f$i = g i)) <=>
        ((lambda) g = f)`,
  SIMP_TAC [CART_EQ, LAMBDA_BETA] THEN MESON_TAC [])

hol_thm LAMBDA_ETA := prove
 (hol!`!g. (lambda i. g$i):A^B = g`,
  REWRITE_TAC [CART_EQ, LAMBDA_BETA])

/-! ### For some purposes we can avoid side-conditions on the index. -/

hol_thm FINITE_INDEX_INRANGE := prove
 (hol!`!i. ?k. 1 <= k /\ k <= dimindex(:N) /\ !x:A^N. x$i = x$k`,
  REWRITE_TAC [finite_index] THEN MESON_TAC [FINITE_INDEX_WORKS])

hol_thm FINITE_INDEX_INRANGE_2 := prove
 (hol!`!i. ?k. 1 <= k /\ k <= dimindex(:N) /\
           (!x:A^N. x$i = x$k) /\ (!y:B^N. y$i = y$k)`,
  REWRITE_TAC [finite_index] THEN MESON_TAC [FINITE_INDEX_WORKS])

hol_thm CART_EQ_FULL := prove
 (hol!`!x y:A^N. x = y <=> !i. x$i = y$i`,
  REPEAT GEN_TAC THEN EQ_TAC THEN SIMP_TAC [] THEN SIMP_TAC [CART_EQ])

/-! ### We need a non-standard sum to "paste" together Cartesian products. -/

hol_thm finite_sum_tybij.th := prove
   (hol!`?x. x IN 1..(dimindex(:A) + dimindex(:B))`,
    EXISTS_TAC hol!`1` THEN SIMP_TAC [IN_NUMSEG, LE_REFL, DIMINDEX_GE_1,
      ARITH_RULE hol!`1 <= a ==> 1 <= a + b`])

hol_thm finite_sum_tybij :=
  new_type_definition "finite_sum" ("mk_finite_sum", "dest_finite_sum") finite_sum_tybij.th

hol_thm pastecart := new_definition
  hol!`(pastecart:A^M->A^N->A^(M,N)finite_sum) f g =
        lambda i. if i <= dimindex(:M) then f$i
                  else g$(i - dimindex(:M))`

hol_thm fstcart := new_definition
  hol!`(fstcart:A^(M,N)finite_sum->A^M) f = lambda i. f$i`

hol_thm sndcart := new_definition
  hol!`(sndcart:A^(M,N)finite_sum->A^N) f =
        lambda i. f$(i + dimindex(:M))`

hol_thm FINITE_SUM_IMAGE := prove
 (hol!`UNIV:(A,B)finite_sum->bool =
       IMAGE mk_finite_sum (1..(dimindex(:A)+dimindex(:B)))`,
  REWRITE_TAC [EXTENSION, IN_UNIV, IN_IMAGE] THEN
  MESON_TAC [finite_sum_tybij])

hol_thm DIMINDEX_HAS_SIZE_FINITE_SUM := prove
 (hol!`(UNIV:(M,N)finite_sum->bool) HAS_SIZE (dimindex(:M) + dimindex(:N))`,
  SIMP_TAC [FINITE_SUM_IMAGE] THEN
  MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
  ONCE_REWRITE_TAC [DIMINDEX_UNIV] THEN REWRITE_TAC [HAS_SIZE_NUMSEG_1] THEN
  MESON_TAC [finite_sum_tybij])

hol_thm DIMINDEX_FINITE_SUM := prove
 (hol!`dimindex(:(M,N)finite_sum) = dimindex(:M) + dimindex(:N)`,
  GEN_REWRITE_TAC LAND_CONV [dimindex] THEN
  REWRITE_TAC [REWRITE_RULE [HAS_SIZE] DIMINDEX_HAS_SIZE_FINITE_SUM])

hol_thm FSTCART_PASTECART := prove
 (hol!`!x y. fstcart(pastecart (x:A^M) (y:A^N)) = x`,
  SIMP_TAC [pastecart, fstcart, CART_EQ, LAMBDA_BETA, DIMINDEX_FINITE_SUM,
           ARITH_RULE hol!`a <= b ==> a <= b + c`])

hol_thm SNDCART_PASTECART := prove
 (hol!`!x y. sndcart(pastecart (x:A^M) (y:A^N)) = y`,
  SMT_TAC [CART_EQ, DIMINDEX_FINITE_SUM, LAMBDA_BETA, pastecart, sndcart])

hol_thm PASTECART_FST_SND := prove
 (hol!`!z. pastecart (fstcart z) (sndcart z):A^(M,N)finite_sum = z`,
  SMT_TAC [CART_EQ, DIMINDEX_FINITE_SUM, LAMBDA_BETA, fstcart, pastecart,
          sndcart])

hol_thm PASTECART_EQ := prove
 (hol!`!x y:A^(M,N)finite_sum.
        x = y <=> fstcart x = fstcart y /\ sndcart x = sndcart y`,
  MESON_TAC [PASTECART_FST_SND])

hol_thm FORALL_PASTECART := prove
 (hol!`(!p:A^(M,N)finite_sum. P p) <=> !x y. P (pastecart x y)`,
  MESON_TAC [PASTECART_FST_SND, FSTCART_PASTECART, SNDCART_PASTECART])

hol_thm EXISTS_PASTECART := prove
 (hol!`(?p:A^(M,N)finite_sum. P p) <=> ?x y. P (pastecart x y)`,
  MESON_TAC [PASTECART_FST_SND, FSTCART_PASTECART, SNDCART_PASTECART])

hol_thm PASTECART_INJ := prove
 (hol!`!x:A^M y:A^N w z. pastecart x y = pastecart w z <=> x = w /\ y = z`,
  REWRITE_TAC [PASTECART_EQ, FSTCART_PASTECART, SNDCART_PASTECART])

hol_thm FSTCART_COMPONENT := prove
 (hol!`!x:A^(M,N)finite_sum i. 1 <= i /\ i <= dimindex(:M)
                           ==> fstcart x$i = x$i`,
  SIMP_TAC [fstcart, LAMBDA_BETA])

hol_thm SNDCART_COMPONENT := prove
 (hol!`!x:A^(M,N)finite_sum i. 1 <= i /\ i <= dimindex(:N)
                           ==> sndcart x$i = x$(i + dimindex(:M))`,
  SIMP_TAC [sndcart, LAMBDA_BETA])

hol_thm PASTECART_COMPONENT := prove
 (hol!`(!u:A^M v:A^N i. 1 <= i /\ i <= dimindex(:M) ==> pastecart u v$i = u$i) /\
   (!u:A^M v:A^N i. dimindex(:M) + 1 <= i /\ i <= dimindex(:M) + dimindex(:N)
                    ==> pastecart u v$i = v$(i - dimindex(:M)))`,
  SMT_TAC [DIMINDEX_FINITE_SUM, LAMBDA_BETA, pastecart])

/-! ### Likewise a "subtraction" function on type indices. -/

hol_thm finite_diff_tybij.th := prove
   (hol!`?x. x IN 1..(if dimindex(:B) < dimindex(:A)
                  then dimindex(:A) - dimindex(:B) else 1)`,
    EXISTS_TAC hol!`1` THEN REWRITE_TAC [IN_NUMSEG] THEN ARITH_TAC)

hol_thm finite_diff_tybij :=
  new_type_definition "finite_diff" ("mk_finite_diff", "dest_finite_diff") finite_diff_tybij.th

hol_thm FINITE_DIFF_IMAGE := prove
 (hol!`UNIV:(A,B)finite_diff->bool =
       IMAGE mk_finite_diff
       (1..(if dimindex(:B) < dimindex(:A)
                  then dimindex(:A) - dimindex(:B) else 1))`,
  REWRITE_TAC [EXTENSION, IN_UNIV, IN_IMAGE] THEN
  MESON_TAC [finite_diff_tybij])

hol_thm DIMINDEX_HAS_SIZE_FINITE_DIFF := prove
 (hol!`(UNIV:(M,N)finite_diff->bool) HAS_SIZE
   (if dimindex(:N) < dimindex(:M) then dimindex(:M) - dimindex(:N) else 1)`,
  SIMP_TAC [FINITE_DIFF_IMAGE] THEN
  MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
  ONCE_REWRITE_TAC [DIMINDEX_UNIV] THEN REWRITE_TAC [HAS_SIZE_NUMSEG_1] THEN
  SMT_TAC [finite_diff_tybij])

hol_thm DIMINDEX_FINITE_DIFF := prove
 (hol!`dimindex(:(M,N)finite_diff) =
     if dimindex(:N) < dimindex(:M) then dimindex(:M) - dimindex(:N) else 1`,
  GEN_REWRITE_TAC LAND_CONV [dimindex] THEN
  REWRITE_TAC [REWRITE_RULE [HAS_SIZE] DIMINDEX_HAS_SIZE_FINITE_DIFF])

/-! ### And a finite-forcing "multiplication" on type indices. -/

hol_thm finite_prod_tybij.th := prove
   (hol!`?x. x IN 1..(dimindex(:A) * dimindex(:B))`,
     EXISTS_TAC hol!`1` THEN REWRITE_TAC [IN_NUMSEG, LE_REFL] THEN
     SMT_TAC [LE_1, DIMINDEX_GE_1, MULT_EQ_0])

hol_thm finite_prod_tybij :=
  new_type_definition "finite_prod" ("mk_finite_prod", "dest_finite_prod") finite_prod_tybij.th

hol_thm FINITE_PROD_IMAGE := prove
 (hol!`UNIV:(A,B)finite_prod->bool =
       IMAGE mk_finite_prod (1..(dimindex(:A)*dimindex(:B)))`,
  REWRITE_TAC [EXTENSION, IN_UNIV, IN_IMAGE] THEN
  MESON_TAC [finite_prod_tybij])

hol_thm DIMINDEX_HAS_SIZE_FINITE_PROD := prove
 (hol!`(UNIV:(M,N)finite_prod->bool) HAS_SIZE (dimindex(:M) * dimindex(:N))`,
  SIMP_TAC [FINITE_PROD_IMAGE] THEN
  MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
  ONCE_REWRITE_TAC [DIMINDEX_UNIV] THEN REWRITE_TAC [HAS_SIZE_NUMSEG_1] THEN
  MESON_TAC [finite_prod_tybij])

hol_thm DIMINDEX_FINITE_PROD := prove
 (hol!`dimindex(:(M,N)finite_prod) = dimindex(:M) * dimindex(:N)`,
  GEN_REWRITE_TAC LAND_CONV [dimindex] THEN
  REWRITE_TAC [REWRITE_RULE [HAS_SIZE] DIMINDEX_HAS_SIZE_FINITE_PROD])

/-! ### Type constructors for setting up finite types indexed by binary numbers. -/

hol_thm (tybit0_INDUCT, tybit0_RECURSION) := define_type
  "tybit0 = mktybit0((A,A)finite_sum)"

hol_thm (tybit1_INDUCT, tybit1_RECURSION) := define_type
  "tybit1 = mktybit1(((A,A)finite_sum,1)finite_sum)"

hol_thm HAS_SIZE_TYBIT0 := prove
 (hol!`(:(A)tybit0) HAS_SIZE 2 * dimindex(:A)`,
  SUBGOAL_THEN
   hol!`(:(A)tybit0) = IMAGE mktybit0 (:(A,A)finite_sum)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SURJECTIVE_IMAGE_EQ THEN
    REWRITE_TAC [IN_UNIV] THEN MESON_TAC [cases "tybit0"],
    MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
    REWRITE_TAC [IN_UNIV, injectivity "tybit0"] THEN
    (return fun gl => do
      (← MP_TAC (apply_conv (PART_MATCH lhand DIMINDEX_HAS_SIZE_FINITE_SUM) (lhand gl.2))) gl) THEN
    REWRITE_TAC [DIMINDEX_FINITE_SUM, GSYM MULT_2]])

hol_thm HAS_SIZE_TYBIT1 := prove
 (hol!`(:(A)tybit1) HAS_SIZE 2 * dimindex(:A) + 1`,
  SUBGOAL_THEN
   hol!`(:(A)tybit1) = IMAGE mktybit1 (:((A,A)finite_sum,1)finite_sum)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SURJECTIVE_IMAGE_EQ THEN
    REWRITE_TAC [IN_UNIV] THEN MESON_TAC [cases "tybit1"],
    MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
    REWRITE_TAC [IN_UNIV, injectivity "tybit1"] THEN
    (return fun gl => do
      (← MP_TAC (apply_conv (PART_MATCH lhand DIMINDEX_HAS_SIZE_FINITE_SUM) (lhand gl.2))) gl) THEN
    REWRITE_TAC [DIMINDEX_FINITE_SUM, DIMINDEX_1, GSYM MULT_2]])

hol_thm DIMINDEX_TYBIT0 := prove
 (hol!`dimindex(:(A)tybit0) = 2 * dimindex(:A)`,
  MATCH_MP_TAC DIMINDEX_UNIQUE THEN MATCH_ACCEPT_TAC HAS_SIZE_TYBIT0)

hol_thm DIMINDEX_TYBIT1 := prove
 (hol!`dimindex(:(A)tybit1) = 2 * dimindex(:A) + 1`,
  MATCH_MP_TAC DIMINDEX_UNIQUE THEN MATCH_ACCEPT_TAC HAS_SIZE_TYBIT1)

hol_thm DIMINDEX_CLAUSES := prove
 (hol!`dimindex(:1) = 1 /\
   dimindex(:(A)tybit0) = 2 * dimindex(:A) /\
   dimindex(:(A)tybit1) = 2 * dimindex(:A) + 1`,
 SMT_TAC [DIMINDEX_1, DIMINDEX_UNIQUE, HAS_SIZE_TYBIT0, HAS_SIZE_TYBIT1])

hol_thm FINITE_1 := prove
 (hol!`FINITE (:1)`,
  MESON_TAC [HAS_SIZE_1, HAS_SIZE])

hol_thm FINITE_TYBIT0 := prove
 (hol!`FINITE (:A tybit0)`,
  MESON_TAC [HAS_SIZE_TYBIT0, HAS_SIZE])

hol_thm FINITE_TYBIT1 := prove
 (hol!`FINITE (:A tybit1)`,
  MESON_TAC [HAS_SIZE_TYBIT1, HAS_SIZE])

hol_thm FINITE_CLAUSES := prove
 (hol!`FINITE(:1) /\ FINITE(:A tybit0) /\ FINITE(:A tybit1)`,
  REWRITE_TAC [FINITE_1, FINITE_TYBIT0, FINITE_TYBIT1])

/-! ### Computing dimindex of fintypes. -/

hol_thms [DIMINDEX_CONV.pth_num, DIMINDEX_CONV.pth0, DIMINDEX_CONV.pth1, DIMINDEX_CONV.pth_one] :=
 (CONJUNCTS ∘ prove)
   (hol!`(dimindex(:A) = n <=> dimindex(s:A->bool) = NUMERAL n) /\
     (dimindex(:A) = n <=> dimindex(:A tybit0) = BIT0 n) /\
     (dimindex(:A) = n <=> dimindex(:A tybit1) = BIT1 n) /\
     dimindex(:1) = BIT1 _0`,
    CONJ_TAC THENL [REWRITE_TAC [NUMERAL, dimindex], ALL_TAC] THEN
    REWRITE_TAC [DIMINDEX_CLAUSES] THEN CONV_TAC BITS_ELIM_CONV THEN
    ARITH_TAC)

/-- `⊢ dimindex(:n) = n`, with the number written without `NUMERAL` -/
def DIMINDEX_CONV.calc_dimindex : Ty → HolM Thm
  | .app "1" _ => pth_one
  | .app "tybit0" (ty' :: _) => step ty' pth0
  | .app "tybit1" (ty' :: _) => step ty' pth1
  | _ => failwith ""
where
  step (ty' : Ty) (pth : HolM Thm) : HolM Thm := do
    let th ← calc_dimindex ty'
    let n ← rand (concl th)
    EQ_MP (INST [(n, hol!`n:num`)] (INST_TYPE [(ty', pure aty)] pth)) th

/-- `dimindex(s:32->bool)` gives `⊢ dimindex(s:32->bool) = 32`. -/
def DIMINDEX_CONV : TermConv
  | .comb (.const "dimindex" _) tm => do
    let uty := type_of tm
    let (_, sty :: _) ← dest_type uty | failwith "DIMINDEX_CONV"
    let th ← DIMINDEX_CONV.calc_dimindex sty
    let ntm ← rand (concl th)
    EQ_MP (INST [(tm, mk_var ("s", uty)), (ntm, hol!`n:num`)]
      (INST_TYPE [(sty, pure aty)] DIMINDEX_CONV.pth_num)) th
  | _ => failwith "DIMINDEX_CONV"

hol_thm HAS_SIZE_DIMINDEX_RULE.pth := prove
   (hol!`(:A) HAS_SIZE n <=> FINITE(:A) /\ dimindex(:A) = n`,
    MESON_TAC [UNIV_HAS_SIZE_DIMINDEX, HAS_SIZE])

/-- `:32` gives `⊢ (:32) HAS_SIZE 32`. -/
def HAS_SIZE_DIMINDEX_RULE (nty : HolM Ty) : HolM Thm := do
  let nty ← nty
  let conv := GEN_REWRITE_CONV I [HAS_SIZE_DIMINDEX_RULE.pth]
  let rule := fun tm => EQT_ELIM (apply_conv (GEN_REWRITE_CONV I [FINITE_CLAUSES]) tm)
  let tm ← mk_comb (inst [(nty, aty)] (← hol!`(HAS_SIZE) (:A)`), ← mk_numeral (← dest_finty nty))
  let th1 ← apply_conv conv tm
  let r ← rand (concl th1)
  EQ_MP (SYM th1) (CONJ (rule (← lhand r)) (DIMINDEX_CONV (← lhand (← rand r))))

/-- Compute the sizes `dimindex(:n)` in the goal. -/
def DIMINDEX_TAC : Tactic :=
  CONV_TAC (ONCE_DEPTH_CONV DIMINDEX_CONV)

/-! ### Remember cases 2, 3 and 4, which are especially useful for real^N. -/

hol_thm DIMINDEX_2 := prove
 (hol!`dimindex (:2) = 2`,
  DIMINDEX_TAC THEN REFL_TAC)

hol_thm DIMINDEX_3 := prove
 (hol!`dimindex (:3) = 3`,
  DIMINDEX_TAC THEN REFL_TAC)

hol_thm DIMINDEX_4 := prove
 (hol!`dimindex (:4) = 4`,
  DIMINDEX_TAC THEN REFL_TAC)

hol_thm HAS_SIZE_2 := HAS_SIZE_DIMINDEX_RULE hol!`:2`

hol_thm HAS_SIZE_3 := HAS_SIZE_DIMINDEX_RULE hol!`:3`

hol_thm HAS_SIZE_4 := HAS_SIZE_DIMINDEX_RULE hol!`:4`

/-! ### Finiteness lemma. -/

hol_thm FINITE_CART := prove
 (hol!`!P. (!i. 1 <= i /\ i <= dimindex(:N) ==> FINITE {x | P i x})
       ==> FINITE {v:A^N | !i. 1 <= i /\ i <= dimindex(:N) ==> P i (v$i)}`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   hol!`!n. n <= dimindex(:N)
        ==> FINITE {v:A^N | (!i. 1 <= i /\ i <= dimindex(:N) /\ i <= n
                                 ==> P i (v$i)) /\
                            (!i. 1 <= i /\ i <= dimindex(:N) /\ n < i
                                 ==> v$i = @x. F)}`
   (MP_TAC ∘ SPEC hol!`dimindex(:N)`) THEN REWRITE_TAC [LE_REFL, LET_ANTISYM] THEN
  INDUCT_TAC THENL
   [REWRITE_TAC [ARITH_RULE hol!`1 <= i /\ i <= n /\ i <= 0 <=> F`] THEN
    SIMP_TAC [ARITH_RULE hol!`1 <= i /\ i <= n /\ 0 < i <=> 1 <= i /\ i <= n`] THEN
    SUBGOAL_THEN
     hol!`{v | !i. 1 <= i /\ i <= dimindex (:N) ==> v$i = (@x. F)} =
      {(lambda i. @x. F):A^N}`
     (fun th => SIMP_TAC [FINITE_RULES, th]) THEN
    SIMP_TAC [EXTENSION, IN_SING, IN_ELIM_THM, CART_EQ, LAMBDA_BETA],
    ALL_TAC] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC
   hol!`IMAGE (\(x:A,v:A^N). (lambda i. if i = SUC n then x else v$i):A^N)
          {x,v | x IN {x:A | P (SUC n) x} /\
                 v IN {v:A^N | (!i. 1 <= i /\ i <= dimindex(:N) /\ i <= n
                                ==> P i (v$i)) /\
                           (!i. 1 <= i /\ i <= dimindex (:N) /\ n < i
                                ==> v$i = (@x. F))}}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN
    ASM_SIMP_TAC [FINITE_PRODUCT, ARITH_RULE hol!`1 <= SUC n`,
                 ARITH_RULE hol!`SUC n <= m ==> n <= m`],
    ALL_TAC] THEN
  REWRITE_TAC [SUBSET, IN_IMAGE, IN_ELIM_PAIR_THM, EXISTS_PAIR_THM] THEN
  X_GEN_TAC hol!`v:A^N` THEN REWRITE_TAC [IN_ELIM_THM] THEN
  STRIP_TAC THEN EXISTS_TAC hol!`(v:A^N)$(SUC n)` THEN
  EXISTS_TAC hol!`(lambda i. if i = SUC n then @x. F else (v:A^N)$i):A^N` THEN
  SIMP_TAC [CART_EQ, LAMBDA_BETA, ARITH_RULE hol!`i <= n ==> ~(i = SUC n)`] THEN
  ASM_SMT_TAC [LE, ARITH_RULE hol!`1 <= SUC n`,
                ARITH_RULE hol!`n < i /\ ~(i = SUC n) ==> SUC n < i`])

/-! ### More cardinality results for whole universe. -/

hol_thm HAS_SIZE_CART_UNIV := prove
 (hol!`!m. (:A) HAS_SIZE m ==> (:A^N) HAS_SIZE m EXP (dimindex(:N))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   hol!`(:(N)finite_image->A) HAS_SIZE m EXP (dimindex(:N))`
  MP_TAC THENL
   [ASM_SIMP_TAC [HAS_SIZE_FUNSPACE_UNIV, HAS_SIZE_FINITE_IMAGE],
    DISCH_THEN (MP_TAC ∘ ISPEC hol!`mk_cart:((N)finite_image->A)->A^N` ∘
      MATCH_MP (REWRITE_RULE [IMP_CONJ_ALT] HAS_SIZE_IMAGE_INJ)) THEN
    REWRITE_TAC [IN_UNIV] THEN
    ANTS_TAC THENL [MESON_TAC [cart_tybij], MATCH_MP_TAC EQ_IMP] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC SURJECTIVE_IMAGE_EQ THEN
    REWRITE_TAC [IN_UNIV] THEN MESON_TAC [cart_tybij]])

hol_thm CARD_CART_UNIV := prove
 (hol!`FINITE(:A) ==> CARD(:A^N) = CARD(:A) EXP dimindex(:N)`,
  MESON_TAC [HAS_SIZE_CART_UNIV, HAS_SIZE])

hol_thm FINITE_CART_UNIV := prove
 (hol!`FINITE(:A) ==> FINITE(:A^N)`,
  MESON_TAC [HAS_SIZE_CART_UNIV, HAS_SIZE])

/-! ### Explicit construction of a vector from a list of components. -/

hol_thm vector := new_definition
  hol!`(vector l):A^N = lambda i. EL (i - 1) l`

/-! ### Convenient set membership elimination theorem. -/

hol_thm IN_ELIM_PASTECART_THM := prove
 (hol!`!P (a:A^M) (b:A^N). pastecart a b IN {pastecart x y | P x y} <=> P a b`,
  SMT_TAC [FSTCART_PASTECART, SNDCART_PASTECART])

/-! ### Variant of product types using pasting of vectors. -/

hol_step parse_as_infix ("PCROSS", (22, "right"))

hol_thm PCROSS := new_definition
 hol!`s PCROSS t = {pastecart (x:A^M) (y:A^N) | x IN s /\ y IN t}`

hol_thm FORALL_IN_PCROSS := prove
 (hol!`(!z:A^(M,N)finite_sum. z IN s PCROSS t ==> P z) <=>
   (!x y. x IN s /\ y IN t ==> P(pastecart x y))`,
  REWRITE_TAC [PCROSS, FORALL_IN_GSPEC])

hol_thm EXISTS_IN_PCROSS := prove
 (hol!`(?z:A^(M,N)finite_sum. z IN s PCROSS t /\ P z) <=>
   (?x y. x IN s /\ y IN t /\ P(pastecart x y))`,
  REWRITE_TAC [PCROSS, EXISTS_IN_GSPEC, CONJ_ASSOC])

hol_thm PASTECART_IN_PCROSS := prove
 (hol!`!s t (x:A^M) (y:A^N). (pastecart x y) IN (s PCROSS t) <=> x IN s /\ y IN t`,
  REWRITE_TAC [PCROSS, IN_ELIM_PASTECART_THM])

hol_thm PCROSS_EQ_EMPTY := prove
 (hol!`!(s:A^M->bool) (t:A^N->bool). s PCROSS t = {} <=> s = {} \/ t = {}`,
  REWRITE_TAC [PCROSS] THEN SET_TAC [])

hol_thm PCROSS_EMPTY := prove
 (hol!`(!s. (s PCROSS {}) :A^(M,N)finite_sum->bool = {}) /\
   (!t. ({} PCROSS t) :A^(M,N)finite_sum->bool = {})`,
  REWRITE_TAC [PCROSS_EQ_EMPTY])

hol_thm PCROSS_SING := prove
 (hol!`!(x:A^M) (y:A^N). {x} PCROSS {y} = {pastecart x y}`,
  REWRITE_TAC [EXTENSION, FORALL_PASTECART, IN_SING, PASTECART_IN_PCROSS,
              PASTECART_INJ])

hol_thm SUBSET_PCROSS := prove
 (hol!`!(s:A^M->bool) (t:A^N->bool) s' t'.
        s PCROSS t SUBSET s' PCROSS t' <=>
        s = {} \/ t = {} \/ s SUBSET s' /\ t SUBSET t'`,
  SIMP_TAC [PCROSS, EXTENSION, IN_ELIM_PASTECART_THM, SUBSET,
   FORALL_PASTECART, PASTECART_IN_PCROSS, NOT_IN_EMPTY] THEN MESON_TAC [])

hol_thm PCROSS_MONO := prove
 (hol!`!(s:A^M->bool) (t:A^N->bool) s' t'.
        s SUBSET s' /\ t SUBSET t' ==> s PCROSS t SUBSET s' PCROSS t'`,
  SIMP_TAC [SUBSET_PCROSS])

hol_thm PCROSS_EQ := prove
 (hol!`!s s':real^M->bool t t':real^N->bool.
        s PCROSS t = s' PCROSS t' <=>
        (s = {} \/ t = {}) /\ (s' = {} \/ t' = {}) \/ s = s' /\ t = t'`,
  REWRITE_TAC [GSYM SUBSET_ANTISYM_EQ, SUBSET_PCROSS] THEN SMT_TAC [])

hol_thm UNIV_PCROSS_UNIV := prove
 (hol!`(:A^M) PCROSS (:A^N) = (:A^(M,N)finite_sum)`,
  REWRITE_TAC [EXTENSION, FORALL_PASTECART, PASTECART_IN_PCROSS, IN_UNIV])

hol_thm HAS_SIZE_PCROSS := prove
 (hol!`!(s:A^M->bool) (t:A^N->bool) m n.
        s HAS_SIZE m /\ t HAS_SIZE n ==> (s PCROSS t) HAS_SIZE (m * n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM (MP_TAC ∘ MATCH_MP HAS_SIZE_PRODUCT) THEN
  MATCH_MP_TAC EQ_IMP THEN SPEC_TAC (hol!`m * n:num`, hol!`k:num`) THEN
  MATCH_MP_TAC BIJECTIONS_HAS_SIZE_EQ THEN
  EXISTS_TAC hol!`\(x:A^M,y:A^N). pastecart x y` THEN
  EXISTS_TAC hol!`\z:A^(M,N)finite_sum. fstcart z,sndcart z` THEN
  REWRITE_TAC [FORALL_IN_GSPEC, PASTECART_IN_PCROSS] THEN
  REWRITE_TAC [IN_ELIM_PAIR_THM, PASTECART_FST_SND] THEN
  REWRITE_TAC [FORALL_IN_PCROSS, FSTCART_PASTECART, SNDCART_PASTECART])

hol_thm FINITE_PCROSS := prove
 (hol!`!(s:A^M->bool) (t:A^N->bool).
        FINITE s /\ FINITE t ==> FINITE(s PCROSS t)`,
  MESON_TAC [REWRITE_RULE [HAS_SIZE] HAS_SIZE_PCROSS])

hol_thm FINITE_PCROSS_EQ := prove
 (hol!`!(s:A^M->bool) (t:A^N->bool).
        FINITE(s PCROSS t) <=> s = {} \/ t = {} \/ FINITE s /\ FINITE t`,
  REPEAT GEN_TAC THEN
  MAP_EVERY ASM_CASES_TAC [hol!`s:A^M->bool = {}`, hol!`t:A^N->bool = {}`] THEN
  ASM_REWRITE_TAC [PCROSS_EMPTY, FINITE_EMPTY] THEN
  EQ_TAC THEN SIMP_TAC [FINITE_PCROSS] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THENL
   [EXISTS_TAC hol!`IMAGE fstcart ((s PCROSS t):A^(M,N)finite_sum->bool)`,
    EXISTS_TAC hol!`IMAGE sndcart ((s PCROSS t):A^(M,N)finite_sum->bool)`] THEN
  ASM_SIMP_TAC [FINITE_IMAGE, SUBSET, IN_IMAGE, EXISTS_PASTECART] THEN
  REWRITE_TAC [PASTECART_IN_PCROSS, FSTCART_PASTECART, SNDCART_PASTECART] THEN
  ASM SET_TAC [])

hol_thm IMAGE_FSTCART_PCROSS := prove
 (hol!`!s:real^M->bool t:real^N->bool.
        IMAGE fstcart (s PCROSS t) = if t = {} then {} else s`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC [PCROSS_EMPTY, IMAGE_CLAUSES] THEN
  REWRITE_TAC [EXTENSION, IN_IMAGE] THEN ONCE_REWRITE_TAC [CONJ_SYM] THEN
  REWRITE_TAC [EXISTS_IN_PCROSS, FSTCART_PASTECART] THEN ASM SET_TAC [])

hol_thm IMAGE_SNDCART_PCROSS := prove
 (hol!`!s:real^M->bool t:real^N->bool.
        IMAGE sndcart (s PCROSS t) = if s = {} then {} else t`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC [PCROSS_EMPTY, IMAGE_CLAUSES] THEN
  REWRITE_TAC [EXTENSION, IN_IMAGE] THEN ONCE_REWRITE_TAC [CONJ_SYM] THEN
  REWRITE_TAC [EXISTS_IN_PCROSS, SNDCART_PASTECART] THEN ASM SET_TAC [])

hol_thm PCROSS_INTER := prove
 (hol!`(!(s:A^M->bool) (t:A^N->bool) u.
        s PCROSS (t INTER u) = (s PCROSS t) INTER (s PCROSS u)) /\
   (!(s:A^M->bool) t (u:A^N->bool).
        (s INTER t) PCROSS u = (s PCROSS u) INTER (t PCROSS u))`,
  REWRITE_TAC [EXTENSION, FORALL_PASTECART, IN_INTER, PASTECART_IN_PCROSS] THEN
  REPEAT STRIP_TAC THEN CONV_TAC TAUT)

hol_thm PCROSS_UNION := prove
 (hol!`(!(s:A^M->bool) (t:A^N->bool) u.
        s PCROSS (t UNION u) = (s PCROSS t) UNION (s PCROSS u)) /\
   (!(s:A^M->bool) t (u:A^N->bool).
        (s UNION t) PCROSS u = (s PCROSS u) UNION (t PCROSS u))`,
  REWRITE_TAC [EXTENSION, FORALL_PASTECART, IN_UNION, PASTECART_IN_PCROSS] THEN
  REPEAT STRIP_TAC THEN CONV_TAC TAUT)

hol_thm PCROSS_DIFF := prove
 (hol!`(!(s:A^M->bool) (t:A^N->bool) u.
        s PCROSS (t DIFF u) = (s PCROSS t) DIFF (s PCROSS u)) /\
   (!(s:A^M->bool) t (u:A^N->bool).
        (s DIFF t) PCROSS u = (s PCROSS u) DIFF (t PCROSS u))`,
  REWRITE_TAC [EXTENSION, FORALL_PASTECART, IN_DIFF, PASTECART_IN_PCROSS] THEN
  REPEAT STRIP_TAC THEN CONV_TAC TAUT)

hol_thm INTER_PCROSS := prove
 (hol!`!(s:A^M->bool) s' (t:A^N->bool) t'.
      (s PCROSS t) INTER (s' PCROSS t') = (s INTER s') PCROSS (t INTER t')`,
  REWRITE_TAC [EXTENSION, IN_INTER, FORALL_PASTECART, PASTECART_IN_PCROSS] THEN
  CONV_TAC TAUT)

hol_thm (PCROSS_UNIONS_UNIONS, PCROSS_UNIONS) := (CONJ_PAIR ∘ prove)
 (hol!`(!f g. ((UNIONS f) PCROSS (UNIONS g)) :A^(M,N)finite_sum->bool =
          UNIONS {s PCROSS t | s IN f /\ t IN g}) /\
   (!s f. (s PCROSS (UNIONS f)) :A^(M,N)finite_sum->bool =
          UNIONS {s PCROSS t | t IN f}) /\
   (!f t. ((UNIONS f) PCROSS t) :A^(M,N)finite_sum->bool =
          UNIONS {s PCROSS t | s IN f})`,
  REWRITE_TAC [UNIONS_GSPEC, EXTENSION, FORALL_PASTECART, IN_ELIM_THM,
              PASTECART_IN_PCROSS] THEN
  SET_TAC [])

hol_thm (PCROSS_INTERS_INTERS, PCROSS_INTERS) := (CONJ_PAIR ∘ prove)
 (hol!`(!f g. ((INTERS f) PCROSS (INTERS g)) :A^(M,N)finite_sum->bool =
          if f = {} then INTERS {UNIV PCROSS t | t IN g}
          else if g = {} then INTERS {s PCROSS UNIV | s IN f}
          else INTERS {s PCROSS t | s IN f /\ t IN g}) /\
   (!s f. (s PCROSS (INTERS f)) :A^(M,N)finite_sum->bool =
          if f = {} then s PCROSS UNIV else INTERS {s PCROSS t | t IN f}) /\
   (!f t. ((INTERS f) PCROSS t) :A^(M,N)finite_sum->bool =
          if f = {} then UNIV PCROSS t else INTERS {s PCROSS t | s IN f})`,
  REPEAT STRIP_TAC THEN REPEAT (COND_CASES_TAC THEN REWRITE_TAC []) THEN
  ASM_REWRITE_TAC [INTERS_GSPEC, EXTENSION, FORALL_PASTECART, IN_ELIM_THM,
                  PASTECART_IN_PCROSS, NOT_IN_EMPTY] THEN
  ASM SET_TAC [])

hol_thm DISJOINT_PCROSS := prove
 (hol!`!s:A^M->bool t:A^N->bool s' t'.
        DISJOINT (s PCROSS t) (s' PCROSS t') <=>
        DISJOINT s s' \/ DISJOINT t t'`,
  REWRITE_TAC [DISJOINT, INTER_PCROSS, PCROSS_EQ_EMPTY])


hol_load loadCartMl

/-- Load everything up to `cart.ml`. -/
def loadCart : HolM Unit := do
  loadIterate
  loadCartMl

end HOL
