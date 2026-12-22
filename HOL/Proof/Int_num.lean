import HOL.Proof.Int_divides
/-
The last part of `int.ml` of HOL Light (John Harrison, University of Cambridge Computer Laboratory;
copyright University of Cambridge 1998, John Harrison 1998-2007; see its LICENSE): divisibility
and gcd over the natural numbers, the decision procedures `ARITH_RULE` for the natural numbers and
`INT_ARITH` for the integers with `div` and `rem`, integers in the rule `SMT`, and integer powers of
real numbers.
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq
open IntSyntax

/-! ### Mapping from nonnegative integers back to natural numbers. -/

hol_thm num_of_int := new_definition
  hol!`num_of_int x = @n. &n = x`

hol_thm NUM_OF_INT_OF_NUM := prove
 (hol!`!n. num_of_int(&n) = n`,
  REWRITE_TAC [num_of_int, INT_OF_NUM_EQ, SELECT_UNIQUE])

hol_thm INT_OF_NUM_OF_INT := prove
 (hol!`!x. &0 <= x ==> &(num_of_int x) = x`,
  REWRITE_TAC [GSYM INT_FORALL_POS, num_of_int] THEN
  GEN_TAC THEN CONV_TAC SELECT_CONV THEN MESON_TAC [])

hol_thm NUM_OF_INT := prove
 (hol!`!x. &0 <= x <=> (&(num_of_int x) = x)`,
  MESON_TAC [INT_OF_NUM_OF_INT, INT_POS])

hol_thm NUM_OF_INT_ADD := prove
 (hol!`!x y. &0 <= x /\ &0 <= y
         ==> num_of_int(x + y) = num_of_int x + num_of_int y`,
  REWRITE_TAC [RIGHT_FORALL_IMP_THM, IMP_CONJ] THEN
  REWRITE_TAC [GSYM INT_FORALL_POS, INT_OF_NUM_ADD, NUM_OF_INT_OF_NUM])

hol_thm NUM_OF_INT_MUL := prove
 (hol!`!x y. &0 <= x /\ &0 <= y
         ==> num_of_int(x * y) = num_of_int x * num_of_int y`,
  REWRITE_TAC [RIGHT_FORALL_IMP_THM, IMP_CONJ] THEN
  REWRITE_TAC [GSYM INT_FORALL_POS, INT_OF_NUM_MUL, NUM_OF_INT_OF_NUM])

hol_thm NUM_OF_INT_POW := prove
 (hol!`!x n. &0 <= x ==> num_of_int(x pow n) = num_of_int x EXP n`,
  GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN
  REWRITE_TAC [GSYM INT_FORALL_POS, INT_OF_NUM_POW, NUM_OF_INT_OF_NUM])

/-! ### Now define similar notions over the natural numbers. -/

hol_step do overload_interface ("divides", ← hol!`num_divides:num->num->bool`)

hol_step do overload_interface ("mod", ← hol!`num_mod:num->num->num->bool`)

hol_step do overload_interface ("coprime", ← hol!`num_coprime:num#num->bool`)

hol_step do overload_interface ("gcd", ← hol!`num_gcd:num#num->num`)

hol_step do overload_interface ("lcm", ← hol!`num_lcm:num#num->num`)

hol_thm num_divides := new_definition
 hol!`a divides b <=> &a divides &b`

hol_thm num_mod := new_definition
  hol!`(mod n) x y <=> (mod &n) (&x) (&y)`

hol_thm num_congruent := prove
 (hol!`!x y n. (x == y) (mod n) <=> (&x == &y) (mod &n)`,
  REWRITE_TAC [cong, num_mod])

hol_thm num_coprime := new_definition
 hol!`coprime(a,b) <=> coprime(&a,&b)`

hol_thm num_gcd := new_definition
 hol!`gcd(a,b) = num_of_int(gcd(&a,&b))`

hol_thm num_lcm := new_definition
 hol!`lcm(a,b) = num_of_int(lcm(&a,&b))`

/-! ### Map an assertion over N to an integer equivalent.
To make this work nicely, all variables of type num should be quantified. -/

hol_step do
  let pth_relativize ← prove
   (hol!`((!n. P(&n)) <=> (!i. ~(&0 <= i) \/ P i)) /\
     ((?n. P(&n)) <=> (?i. &0 <= i /\ P i))`,
    REWRITE_TAC [INT_EXISTS_POS, INT_FORALL_POS] THEN MESON_TAC [])
  freeze_net "NUM_TO_INT_CONV.relation" (List.map (fun th : HolM Thm => GSYM th)
   [INT_OF_NUM_EQ, INT_OF_NUM_LE, INT_OF_NUM_LT, INT_OF_NUM_GE, INT_OF_NUM_GT,
    INT_OF_NUM_SUC, INT_OF_NUM_ADD, INT_OF_NUM_MUL, INT_OF_NUM_POW])
  freeze_net "NUM_TO_INT_CONV.quantifier" [pth_relativize]

def NUM_TO_INT_CONV : TermConv := fun tm => do
  (← NUM_SIMPLIFY_CONV THENC
    FROZEN_REWRITE_CONV "NUM_TO_INT_CONV.relation" TOP_SWEEP_CONV THENC
    FROZEN_REWRITE_CONV "NUM_TO_INT_CONV.quantifier" DEPTH_CONV) tm

/-! ### Linear decision procedure for the naturals at last! -/

hol_step freeze_net "ARITH_RULE" (List.map (fun th : HolM Thm => GSYM th)
      [INT_OF_NUM_EQ, INT_OF_NUM_LE, INT_OF_NUM_LT, INT_OF_NUM_GE,
       INT_OF_NUM_GT, INT_OF_NUM_ADD, SPEC hol!`NUMERAL k` INT_OF_NUM_MUL,
       INT_OF_NUM_MAX, INT_OF_NUM_MIN])

def ARITH_RULE.init_conv : Conv :=
  NUM_SIMPLIFY_CONV THENC
  FROZEN_REWRITE_CONV "ADD1" DEPTH_CONV THENC
  PROP_ATOM_CONV (BINOP_CONV NUM_NORMALIZE_CONV) THENC
  PRENEX_CONV THENC
  FROZEN_REWRITE_CONV "ARITH_RULE" TOP_SWEEP_CONV

/-- `&n` for a natural number `n` that is not a numeral -/
def ARITH_RULE.is_numimage : Term → Bool
  | .comb (.const "int_of_num" _) n => !is_numeral n
  | _ => false

def ARITH_RULE (tm : HolM Term) : HolM Thm := do
  let tm ← tm
  tryCatch (do
    let th1 ← (← ARITH_RULE.init_conv) tm
    let tm1 ← rand (concl th1)
    let (avs, bod) := strip_forall tm1
    let nim := setify compare_term (find_terms ARITH_RULE.is_numimage bod)
    let gvs := genvars [bod] (nim.map type_of)
    let pths ← nim.mapM fun v => do SPEC (← rand v) INT_POS
    let ibod ← itlistM (fun th b => mk_imp (concl th, b)) pths bod
    let gbod ← subst (← zip gvs nim) ibod
    let th2 ← INST (← zip nim gvs) (INT_ARITH.basic gbod)
    let th3 ← GENL (avs.map pure) (rev_itlistM (fun p th => MP th p) pths th2)
    EQ_MP (SYM th1) th3) fun msg => do
    failwith s!"ARITH_RULE {← string_of_small_term tm}: {msg}"

def ARITH_TAC : Tactic := CONV_TAC (fun tm => EQT_INTRO (ARITH_RULE tm) : TermConv)

def ASM_ARITH_TAC : Tactic :=
  GEN_ASM_ARITH_TAC (return RealSyntax.num) ["=", "<", "<=", ">", ">="]
   ["+", "-", "*", "SUC", "PRE"] ARITH_TAC

/-! ### Enhanced integer procedures eliminating div and rem (replacing first one) -/

hol_step do
  let tac : Tactic :=
      REWRITE_TAC [GSYM INT_LT_DISCRETE] THEN
      ASM_CASES_TAC hol!`n:int = &0` THEN ASM_REWRITE_TAC [] THENL
       [ASM_REWRITE_TAC [INT_ABS_NUM, INT_LET_ANTISYM] THEN
        REWRITE_TAC [UNWIND_THM2, GSYM CONJ_ASSOC, RIGHT_EXISTS_AND_THM] THEN
        REWRITE_TAC [INT_DIV_0, INT_REM_0],
        EQ_TAC THEN STRIP_TAC THENL
         [MAP_EVERY EXISTS_TAC [hol!`m div n`, hol!`m rem n`] THEN
          ASM_SIMP_TAC [INT_DIVISION, INT_LE_DIV],
          ASM_SMT_TAC [INT_DIVMOD_UNIQ]]]
  let DIVREM_ELIM_THM ← prove
     (hol!`P (m div n) (m rem n) <=>
       ?q r. (n = &0 /\ q = &0 /\ r = m \/
              m = q * n + r /\
              &0 <= r /\ r + &1 <= abs n) /\
             P q r`,
      tac)
  let DIVREM_ELIM_THM' ← prove
     (hol!`P (m div n) (m rem n) <=>
       ?q r. (n = &0 /\ q = &0 /\ r = m \/
              m = q * n + r /\
              (&0 <= m /\ &0 <= n ==> &0 <= q) /\
              &0 <= r /\ r + &1 <= abs n) /\
             P q r`,
      tac)
  let DIVREM_ELIM_THM_POS ← prove
     (hol!`&0 <= m /\ &0 <= n
       ==> (P (m div n) (m rem n) <=>
            ?q r. (n = &0 /\ q = &0 /\ r = m \/
                   m = q * n + r /\
                   &0 <= q /\
                   &0 <= r /\ r + &1 <= n) /\
                  P q r)`,
      SIMP_TAC [DIVREM_ELIM_THM', INT_ABS])
  save_table "INT_ARITH" #[DIVREM_ELIM_THM, DIVREM_ELIM_THM_POS,
    ← SPEC hol!`n:num` INT_POS, ← SPECL [hol!`x:int`, hol!`y:int`] INT_LE_ADD,
    ← SPECL [hol!`x:int`, hol!`y:int`] INT_LE_MUL, ← SPECL [hol!`x:int`, hol!`n:num`] INT_POW_LE]

namespace INT_ARITH

private def x_tm : Term := .var "x" int
private def y_tm : Term := .var "y" int
private def n_tm : Term := .var "n" RealSyntax.num

/-- `|- &0 <= tm` -/
def INT_POS_RULE (tab : Array Thm) : Term → HolM Thm
  | .comb (.const "int_of_num" _) rtm => INST [(rtm, n_tm)] tab[2]!
  | .comb (.comb (.const "int_add" _) ltm) rtm => do
    let lth ← INT_POS_RULE tab ltm
    let rth ← INT_POS_RULE tab rtm
    MP (INST [(ltm, x_tm), (rtm, y_tm)] tab[3]!) (CONJ lth rth)
  | .comb (.comb (.const "int_mul" _) ltm) rtm => do
    let lth ← INT_POS_RULE tab ltm
    let rth ← INT_POS_RULE tab rtm
    MP (INST [(ltm, x_tm), (rtm, y_tm)] tab[4]!) (CONJ lth rth)
  | .comb (.comb (.const "int_pow" _) ltm) rtm => do
    let lth ← INT_POS_RULE tab ltm
    MP (INST [(ltm, x_tm), (rtm, n_tm)] tab[5]!) lth
  | _ => failwith "INT_POS_RULE"

private def BETA2_CONV : Conv := RATOR_CONV BETA_CONV THENC BETA_CONV

def is_divrem : Term → Bool
  | .comb (.comb (.const s _) _) _ => s == "div" || s == "rem"
  | _ => false

/-- Eliminate `div` and `rem` from a formula without quantifiers above them, innermost first. -/
partial def elim_CONV (tab : Array Thm) (tm : Term) : HolM Thm := do
  let step : HolM Thm := do
    let t ← hd (sort free_in (find_terms (fun t => is_divrem t && free_in t tm) tm))
    let x ← lhand t
    let y ← rand t
    let dtm ← mk_comb (← mk_comb (.const "div" iii, x), y)
    let rtm ← mk_comb (← mk_comb (.const "rem" iii, x), y)
    let n := genvar_index [tm]
    let vd := mk_genvar (n, type_of dtm)
    let vr := mk_genvar (n + 1, type_of rtm)
    let p ← list_mk_abs ([vd, vr], ← subst [(vd, dtm), (vr, rtm)] tm)
    let i : TmInst := [(p, .var "P" (.fn int (.fn int .bool))), (x, .var "m" int), (y, .var "n" int)]
    let th0 ← INST i tab[1]!
    let th1 ← (show HolM Thm from do
        let (ltm, rtm) ← dest_conj (← lhand (concl th0))
        MP th0 (CONJ (INT_POS_RULE tab (← rand ltm)) (INT_POS_RULE tab (← rand rtm))))
      <|> INST i tab[0]!
    let th2 ← CONV_RULE (COMB2_CONV (RAND_CONV BETA2_CONV)
      (BINDER_CONV (BINDER_CONV (RAND_CONV BETA2_CONV)))) th1
    let th3 ← CONV_RULE (RAND_CONV (BINDER_CONV (BINDER_CONV INT_REDUCE_CONV))) th2
    CONV_RULE (RAND_CONV (BINDER_CONV (BINDER_CONV
      (RAND_CONV (fun t => elim_CONV tab t : TermConv))))) th3
  step <|> REFL tm

partial def INT_DIVREM_ELIM_CONV : TermConv := fun tm => do
  if is_forall tm || is_exists tm then (← BINDER_CONV INT_DIVREM_ELIM_CONV) tm
  else elim_CONV (← thm_table "INT_ARITH") tm

end INT_ARITH

def INT_ARITH (tm : HolM Term) : HolM Thm := do
  let tm ← tm
  tryCatch (INT_ARITH.refute (INT_ARITH.init_CONV THENC
      INT_REDUCE_CONV THENC INT_ARITH.INT_DIVREM_ELIM_CONV THENC
      INT_ARITH.NNF_NORM_CONV) tm) fun m => do
    failwith s!"INT_ARITH {← string_of_small_term tm}: {m}"

def INT_ARITH_TAC : Tactic := CONV_TAC (fun tm => EQT_INTRO (INT_ARITH tm) : TermConv)

def ASM_INT_ARITH_TAC : Tactic := INT_ARITH.ASM INT_ARITH_TAC

/-! ### The integers in the SMT rule

Integer constants are values, on which these operations are evaluated. Linear arithmetic is done by
the solver set up in `Smt_arith.lean`, by way of the embedding in the reals. And div, rem and
num_of_int are not interpreted by it, but constrained by lemmas that the rule instantiates by
matching. -/

instance : BasicConvs := BasicConvs.extendValue inferInstance "int" is_intconst
hol_step extend_smt_values "int" int_red_conv_list

hol_step freeze_net "SMT_ARITH int" [prove
   (hol!`(x < y <=> real_of_int x + &1 <= real_of_int y) /\
     (x <= y <=> real_of_int x <= real_of_int y) /\
     (x > y <=> real_of_int y + &1 <= real_of_int x) /\
     (x >= y <=> real_of_int y <= real_of_int x) /\
     (x = y <=> real_of_int x = real_of_int y) /\
     (~(x < y) <=> real_of_int y <= real_of_int x) /\
     (~(x <= y) <=> real_of_int y + &1 <= real_of_int x) /\
     (~(x > y) <=> real_of_int x <= real_of_int y) /\
     (~(x >= y) <=> real_of_int x + &1 <= real_of_int y)`,
    REWRITE_TAC [GSYM int_of_num_th, GSYM int_add_th] THEN
    REWRITE_TAC [GSYM int_le, GSYM int_eq] THEN INT_ARITH_TAC)]

instance : BasicConvs := BasicConvs.extend inferInstance "SMT_ARITH int"
  (FROZEN_REWRITE_CONV "SMT_ARITH int" I)

hol_step extend_smt_arith "int"
 (["int_lt", "int_le", "int_gt", "int_ge"],
  ["int_add", "int_sub"], ["int_mul"], ["int_pow"],
  ["int_neg", "int_of_num", "real_of_int"])
 ("SMT_ARITH int",
  [int_of_num_th, int_neg_th, int_add_th, int_sub_th, int_mul_th,
   int_pow_th])
 (INT_ARITH hol!`x:int = y \/ x < y \/ y < x`, hol!`&0:int`,
  some (INT_ARITH hol!`x:int <= k \/ k < x`, return .embedded amp_tm neg_tm))
 [("int_abs", INT_ARITH hol!`x:int <= abs x /\ --x <= abs x`,
              INT_ARITH hol!`abs x:int = x \/ abs x = --x`, 1),
  ("int_max", INT_ARITH hol!`x:int <= max x y /\ y <= max x y`,
              INT_ARITH hol!`max x y:int = x \/ max x y = y`, 1),
  ("int_min", INT_ARITH hol!`x:int >= min x y /\ y >= min x y`,
              INT_ARITH hol!`min x y:int = x \/ min x y = y`, 2)]

hol_step modify fun st => { st with
  smt_commutative := ["int_add", "int_mul"] ++ st.smt_commutative }

hol_step extend_smt_lemmas [INT_DIVISION, INT_OF_NUM_OF_INT]

/-! ### A few miscellaneous natural number lemmas. -/

hol_thm BINARY_INDUCT := prove
 (hol!`!P. P 0 /\ (!n. P n ==> P(2 * n) /\ P(2 * n + 1)) ==> !n. P n`,
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC num_WF THEN GEN_TAC THEN
  STRIP_ASSUME_TAC (ARITH_RULE
   hol!`n = 0 \/ n DIV 2 < n /\ (n = 2 * n DIV 2 \/ n = 2 * n DIV 2 + 1)`) THEN
  ASM_MESON_TAC [])

hol_thm NUM_CASES_BINARY := prove
 (hol!`!P. (!n. P n) <=> (!n. P(2 * n)) /\ (!n. P(2 * n + 1))`,
  MESON_TAC [ARITH_RULE hol!`n = 2 * n DIV 2 \/ n = 2 * n DIV 2 + 1`])

hol_thm num_WF_DOWN := prove
 (hol!`!P m:num.
        (!n. m <= n ==> P n) /\
        (!n. n < m /\ (!p. n < p ==> P p) ==> P n)
        ==> (!n. P n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC hol!`m = 0` THENL [ASM_MESON_TAC [LE_0], ALL_TAC] THEN
  SUBGOAL_THEN hol!`!i. P(m - 1 - i)` MP_TAC THENL
   [MATCH_MP_TAC num_WF THEN GEN_TAC THEN
    DISCH_THEN (fun th => FIRST_X_ASSUM MATCH_MP_TAC THEN ASSUME_TAC th) THEN
    CONJ_TAC THENL [ASM_ARITH_TAC, X_GEN_TAC hol!`p:num`] THEN
    ASM_CASES_TAC hol!`m:num <= p` THEN ASM_SIMP_TAC [] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM (MP_TAC ∘ SPEC hol!`m - 1 - p`) THEN
    ASM_SIMP_TAC [ARITH_RULE
     hol!`~(m <= p) ==> m - 1 - (m - 1 - p) = p`] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC,
    ASM_MESON_TAC [ARITH_RULE hol!`~(m <= n) ==> n = m - 1 - (m - 1 - n)`]])

hol_thm INT_REM_REM_POW_MIN := prove
 (hol!`!x p m n. x rem (p pow m) rem (p pow n) = x rem (p pow MIN m n)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC hol!`x:int = &0` THEN
  ASM_REWRITE_TAC [INT_REM_ZERO] THEN ASM_CASES_TAC hol!`p:int = &0` THENL
   [ASM_REWRITE_TAC [INT_POW_ZERO, ARITH_RULE
     hol!`MIN a b = 0 <=> a = 0 \/ b = 0`] THEN
    MAP_EVERY ASM_CASES_TAC [hol!`m = 0`, hol!`n = 0`] THEN
    ASM_REWRITE_TAC [INT_REM_0, INT_REM_1],
    REWRITE_TAC [ARITH_RULE hol!`MIN m n = if n <= m then n else m`]] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC [] THENL
   [FIRST_X_ASSUM (CHOOSE_THEN SUBST1_TAC ∘ GEN_REWRITE_RULE I [LE_EXISTS]) THEN
    REWRITE_TAC [INT_POW_ADD, INT_REM_REM_MUL],
    RULE_ASSUM_TAC (REWRITE_RULE [NOT_LE])] THEN
  MATCH_MP_TAC INT_REM_REM_LE THEN
  ASM_REWRITE_TAC [INT_POW_EQ_0, INT_ABS_POW] THEN
  MATCH_MP_TAC INT_POW_MONO THEN ASM_SIMP_TAC [LT_IMP_LE] THEN
  ASM_INT_ARITH_TAC)

/-! ### Also a similar divisibility procedure for natural numbers. -/

hol_thm NUM_GCD := prove
 (hol!`!a b. &(gcd(a,b)) = gcd(&a,&b)`,
  REWRITE_TAC [num_gcd, GSYM NUM_OF_INT, int_gcd])

hol_thm NUM_LCM := prove
 (hol!`!a b. &(lcm(a,b)) = lcm(&a,&b)`,
  REWRITE_TAC [num_lcm, GSYM NUM_OF_INT, INT_LCM_POS])

hol_thm CONG := prove
 (hol!`!x y n. (x == y) (mod n) <=> x MOD n = y MOD n`,
  REWRITE_TAC [num_congruent, GSYM INT_REM_EQ, INT_OF_NUM_REM, INT_OF_NUM_EQ])

hol_thm CONG_LMOD := prove
 (hol!`!x y n. (x MOD n == y) (mod n) <=> (x == y) (mod n)`,
  REWRITE_TAC [CONG, MOD_MOD_REFL])

hol_thm CONG_RMOD := prove
 (hol!`!x y n. (x == y MOD n) (mod n) <=> (x == y) (mod n)`,
  REWRITE_TAC [CONG, MOD_MOD_REFL])

hol_thm CONG_DIV2 := prove
 (hol!`!a b m n. (a == b) (mod (m * n)) ==> (a DIV m == b DIV m) (mod n)`,
  SIMP_TAC [CONG, DIV_MOD])

hol_thm divides := prove
 (hol!`a divides b <=> ?x:num. b = a * x`,
  REWRITE_TAC [num_divides, int_divides] THEN
  EQ_TAC THENL [ALL_TAC, MESON_TAC [INT_OF_NUM_MUL, INT_OF_NUM_EQ]] THEN
  DISCH_THEN (X_CHOOSE_TAC hol!`x:int`) THEN EXISTS_TAC hol!`num_of_int(abs x)` THEN
  SIMP_TAC [GSYM INT_OF_NUM_EQ,
           INT_ARITH hol!`&m:int = &n <=> abs(&m :int) = abs(&n)`] THEN
  ASM_REWRITE_TAC [GSYM INT_OF_NUM_MUL, INT_ABS_MUL] THEN
  SIMP_TAC [INT_OF_NUM_OF_INT, INT_ABS_POS, INT_ABS_ABS])

hol_thm DIVIDES_LE := prove
 (hol!`!m n. m divides n ==> m <= n \/ n = 0`,
  SUBGOAL_THEN hol!`!m n. m <= m * n \/ m * n = 0`
    (fun th => MESON_TAC [divides, th]) THEN
  REWRITE_TAC [LE_MULT_LCANCEL, MULT_EQ_0, ARITH_RULE
   hol!`m <= m * n <=> m * 1 <= m * n`] THEN
  ASM_ARITH_TAC)

hol_thm DIVIDES_LE_STRONG := prove
 (hol!`!m n. m divides n ==> 1 <= m /\ m <= n \/ n = 0`,
  SMT_TAC [DIVIDES_LE, divides])

hol_thm DIVIDES_LE_IMP := prove
 (hol!`!m n. m divides n /\ (n = 0 ==> m = 0) ==> m <= n`,
  MESON_TAC [DIVIDES_LE, LE_REFL])

hol_thm PROPERLY_DIVIDES_LE_IMP := prove
 (hol!`!m n. m divides n /\ ~(n = 0) /\ ~(m = n) ==> 2 * m <= n`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC [MULT_SYM] THEN
  SIMP_TAC [IMP_CONJ, divides, LEFT_IMP_EXISTS_THM] THEN
  REWRITE_TAC [NUM_RING hol!`~(m = m * d) <=> ~(m = 0) /\ ~(d = 1)`] THEN
  SIMP_TAC [LE_MULT_LCANCEL, MULT_EQ_0] THEN ARITH_TAC)

hol_thm DIVIDES_ANTISYM := prove
 (hol!`!m n. m divides n /\ n divides m <=> m = n`,
  SMT_TAC [DIVIDES_LE_STRONG, divides])

hol_thm DIVIDES_ONE := prove
 (hol!`!n. n divides 1 <=> n = 1`,
  REWRITE_TAC [divides] THEN MESON_TAC [MULT_EQ_1, MULT_CLAUSES])

hol_thm DIV_ADD := prove
 (hol!`!d a b. d divides a \/ d divides b
           ==> (a + b) DIV d = a DIV d + b DIV d`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC hol!`d = 0` THEN
  ASM_SIMP_TAC [DIV_ZERO, ADD_CLAUSES] THEN
  REWRITE_TAC [divides] THEN STRIP_TAC THEN
  ASM_SIMP_TAC [DIV_MULT_ADD, DIV_MULT])

hol_thm DIVIDES_MOD := prove
 (hol!`!m n. m divides n <=> n MOD m = 0`,
  REWRITE_TAC [divides, MOD_EQ_0] THEN MESON_TAC [MULT_SYM])

hol_thm DIVIDES_DIV_MULT := prove
 (hol!`!m n. m divides n <=> ((n DIV m) * m = n)`,
  REWRITE_TAC [GSYM INT_OF_NUM_EQ, GSYM INT_OF_NUM_MUL, GSYM INT_OF_NUM_DIV,
              INT_MUL_DIV_EQ, GSYM num_divides])

hol_thm DIV_BY_DIV := prove
 (hol!`!m n. ~(n = 0) /\ m divides n ==> n DIV (n DIV m) = m`,
  REWRITE_TAC [GSYM INT_OF_NUM_EQ, GSYM INT_OF_NUM_DIV, num_divides,
              INT_DIV_BY_DIV])

hol_thm DIVIDES_DIV_DIVIDES := prove
 (hol!`!n d e. d divides n /\ (n = 0 ==> e = 0)
           ==> (n DIV d divides e <=> n divides d * e)`,
  REWRITE_TAC [GSYM INT_OF_NUM_EQ, GSYM INT_OF_NUM_DIV, num_divides,
              GSYM INT_OF_NUM_MUL, INT_DIVIDES_DIV_DIVIDES])

hol_thm DIVIDES_DIV_SELF := prove
 (hol!`!n d. d divides n ==> n DIV d divides n`,
  REWRITE_TAC [num_divides, GSYM INT_OF_NUM_DIV, INT_DIVIDES_DIV_SELF])

hol_thm DIVIDES_DIVIDES_DIV := prove
 (hol!`!n d e. d divides n ==> (e divides (n DIV d) <=> (d * e) divides n)`,
  REWRITE_TAC [GSYM INT_OF_NUM_EQ, GSYM INT_OF_NUM_DIV, num_divides,
              GSYM INT_OF_NUM_MUL, INT_DIVIDES_DIVIDES_DIV])

hol_thm DIVIDES_DIVIDES_DIV_EQ := prove
 (hol!`!n d e:num. d divides n /\ e divides n DIV d <=> d * e divides n`,
  REWRITE_TAC [num_divides, GSYM INT_OF_NUM_DIV, GSYM INT_OF_NUM_MUL] THEN
  REWRITE_TAC [INT_DIVIDES_DIVIDES_DIV_EQ])

hol_thm DIVIDES_DIVIDES_DIV_IMP := prove
 (hol!`!n d e. d * e divides n ==> e divides n DIV d`,
  MESON_TAC [DIVIDES_DIVIDES_DIV_EQ])

hol_thm MULT_DIV := prove
 (hol!`(!m n p. p divides m ==> (m * n) DIV p = m DIV p * n) /\
   (!m n p. p divides n ==> (m * n) DIV p = m * n DIV p)`,
  MATCH_MP_TAC (TAUT hol!`(a ==> b) /\ a ==> a /\ b`) THEN CONJ_TAC THENL
   [MESON_TAC [MULT_SYM], SIMP_TAC [divides, LEFT_IMP_EXISTS_THM]] THEN
  REPEAT GEN_TAC THEN ASM_CASES_TAC hol!`p = 0` THEN
  ASM_SIMP_TAC [MULT_CLAUSES, DIV_0, GSYM MULT_ASSOC, DIV_MULT])

hol_step do
  let pth_relativize ← prove
   (hol!`((!n. P(&n)) <=> (!i:int. &0 <= i ==> P i)) /\
     ((?n. P(&n)) <=> (?i:int. &0 <= i /\ P i))`,
    GEN_REWRITE_TAC RAND_CONV [TAUT hol!`(a <=> b) <=> (~a <=> ~b)`] THEN
    REWRITE_TAC [NOT_EXISTS_THM, INT_FORALL_POS] THEN MESON_TAC [])
  freeze_net "NUMBER_TAC.antisym" [GSYM DIVIDES_ANTISYM]
  freeze_net "NUMBER_TAC.relation"
    (num_divides :: num_congruent :: num_coprime :: NUM_GCD :: NUM_LCM ::
     List.map (fun th : HolM Thm => GSYM th)
    [INT_OF_NUM_EQ, INT_OF_NUM_LE, INT_OF_NUM_LT, INT_OF_NUM_GE, INT_OF_NUM_GT,
     INT_OF_NUM_SUC, INT_OF_NUM_ADD, INT_OF_NUM_MUL, INT_OF_NUM_POW])
  freeze_net "NUMBER_TAC.quantifier" [pth_relativize]
  freeze_rewrite_net "NUMBER_TAC.RIGHT_IMP_FORALL_THM" [RIGHT_IMP_FORALL_THM] true

partial def NUMBER_TAC.antisym_conv : TermConv := fun tm => do
  if is_forall tm || is_exists tm then (← BINDER_CONV antisym_conv) tm
  else if is_conj tm || is_disj tm then (← BINOP_CONV antisym_conv) tm
  else if is_imp tm then (← RAND_CONV antisym_conv) tm
  else (← FROZEN_REWRITE_CONV "NUMBER_TAC.antisym" TRY_CONV) tm

def NUMBER_TAC : Tactic :=
  REPEAT (CONJ_TAC ORELSE GEN_TAC ORELSE EQ_TAC) THEN CONV_TAC NUMBER_TAC.antisym_conv THEN
  (return fun gl => do
    (← MAP_EVERY (fun v : Term => SPEC_TAC (pure v, pure v)) (frees gl.2)) gl) THEN
  CONV_TAC (FROZEN_REWRITE_CONV "NUMBER_TAC.relation" TOP_SWEEP_CONV THENC
    FROZEN_REWRITE_CONV "NUMBER_TAC.quantifier" DEPTH_CONV) THEN
  INTEGER_TAC.FROZEN_REWRITE_TAC "NUMBER_TAC.RIGHT_IMP_FORALL_THM" THEN REPEAT GEN_TAC THEN
  INTEGER_TAC

def NUMBER_RULE (tm : HolM Term) : HolM Thm := prove (tm, NUMBER_TAC)

hol_thm COPRIME_LMOD := prove
 (hol!`!a n. coprime(a MOD n,n) <=> coprime(a,n)`,
  MESON_TAC [CONG_LMOD, NUMBER_RULE hol!`(x:num == x) (mod n)`, NUMBER_RULE
   hol!`(a:num == b) (mod n) /\ coprime(a,n) ==> coprime(b,n)`])

hol_thm COPRIME_RMOD := prove
 (hol!`!a n. coprime(n,a MOD n) <=> coprime(n,a)`,
  ONCE_REWRITE_TAC [NUMBER_RULE hol!`coprime(a:num,b) <=> coprime(b,a)`] THEN
  REWRITE_TAC [COPRIME_LMOD])

hol_thm INT_CONG_NUM_EXISTS := prove
 (hol!`!x y:int.
        (y = &0 ==> &0 <= x)
        ==> ?n. (&n == x) (mod y)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC hol!`num_of_int(x + abs(x * y))` THEN
  (return fun gl => do
    (← MP_TAC (apply_conv (PART_MATCH (fun t => do lhand (← rand t)) INT_OF_NUM_OF_INT)
      (do lhand (← rator gl.2)))) gl) THEN
  ANTS_TAC THENL
   [POP_ASSUM MP_TAC THEN ASM_CASES_TAC hol!`y:int = &0` THEN
    ASM_REWRITE_TAC [] THENL [ASM_ARITH_TAC, ALL_TAC] THEN
    MATCH_MP_TAC (INT_ARITH hol!`abs(x) * &1:int <= y ==> &0 <= x + y`) THEN
    REWRITE_TAC [INT_ABS_MUL] THEN MATCH_MP_TAC INT_LE_LMUL THEN
    ASM_INT_ARITH_TAC,
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC [INTEGER_RULE hol!`(x + a:int == x) (mod n) <=> n divides a`] THEN
    REWRITE_TAC [INT_ABS] THEN COND_CASES_TAC THEN CONV_TAC INTEGER_RULE])

hol_thm GCD := prove
 (hol!`!a b. (gcd(a,b) divides a /\ gcd(a,b) divides b) /\
         (!e. e divides a /\ e divides b ==> e divides gcd(a,b))`,
  NUMBER_TAC)

hol_thm coprime := prove
 (hol!`coprime(a,b) <=> !d. d divides a /\ d divides b ==> d = 1`,
  EQ_TAC THENL [CONV_TAC NUMBER_RULE, ALL_TAC] THEN
  DISCH_THEN (MP_TAC ∘ SPEC hol!`gcd(a,b)`) THEN REWRITE_TAC [GCD] THEN
  NUMBER_TAC)

/-! ### Definition (and not much more) of primality. -/

hol_thm prime := new_definition
  hol!`prime(p) <=> ~(p = 1) /\ !x. x divides p ==> x = 1 \/ x = p`

hol_thm ONE_OR_PRIME := prove
 (hol!`!p. p = 1 \/ prime p <=> !n. n divides p ==> n = 1 \/ n = p`,
  GEN_TAC THEN REWRITE_TAC [prime] THEN
  ASM_CASES_TAC hol!`p = 1` THEN ASM_REWRITE_TAC [DIVIDES_ONE])

hol_thm ONE_OR_PRIME_DIVIDES_OR_COPRIME := prove
 (hol!`!p. p = 1 \/ prime p <=> !n. p divides n \/ coprime(p,n)`,
  GEN_TAC THEN EQ_TAC THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC [] THEN GEN_TAC THEN DISJ1_TAC THEN CONV_TAC NUMBER_RULE,
    ASM_MESON_TAC [prime, coprime],
    REWRITE_TAC [ONE_OR_PRIME] THEN
    X_GEN_TAC hol!`n:num` THEN DISCH_TAC THEN ONCE_REWRITE_TAC [DISJ_SYM] THEN
    FIRST_X_ASSUM (MP_TAC ∘ SPEC hol!`n:num`) THEN MATCH_MP_TAC MONO_OR THEN
    CONJ_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC NUMBER_RULE])

hol_thm PRIME_COPRIME_EQ_NONDIVISIBLE := prove
 (hol!`!p. prime p <=> !n. coprime(p,n) <=> ~(p divides n)`,
  X_GEN_TAC hol!`p:num` THEN ASM_CASES_TAC hol!`p = 1` THEN ASM_REWRITE_TAC [] THENL
   [ASM_REWRITE_TAC [prime] THEN DISCH_THEN (MP_TAC ∘ SPEC hol!`1`) THEN
    MATCH_MP_TAC (TAUT hol!`p /\ q ==> (p <=> ~q) ==> F`) THEN CONV_TAC NUMBER_RULE,
    MP_TAC (SPEC hol!`p:num` ONE_OR_PRIME_DIVIDES_OR_COPRIME) THEN
    ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN
    EQ_TAC THEN MATCH_MP_TAC MONO_FORALL THEN SIMP_TAC [TAUT hol!`p \/ ~p`] THEN
    GEN_TAC THEN MATCH_MP_TAC (TAUT hol!`~(p /\ q) ==> q \/ p ==> (p <=> ~q)`) THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC [CONTRAPOS_THM] THEN
    CONV_TAC NUMBER_RULE])

hol_thm ZERO_ONE_OR_PRIME_DIVPROD := prove
 (hol!`!p a b.
        p = 0 \/ p = 1 \/ prime p
        ==> (p divides (a * b) <=> p divides a \/ p divides b)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [NUMBER_RULE hol!`1 divides n`] THEN
  ASM_REWRITE_TAC [NUMBER_RULE hol!`0 divides n <=> n = 0`, MULT_EQ_0] THEN
  EQ_TAC THENL [ALL_TAC, CONV_TAC NUMBER_RULE] THEN
  ASM_MESON_TAC [prime, coprime, NUMBER_RULE
   hol!`!d a b:num. d divides (a * b) /\ coprime(d,a) ==> d divides b`])

hol_thm ZERO_ONE_OR_PRIME := prove
 (hol!`!p. p = 0 \/ p = 1 \/ prime p <=>
       !a b. p divides (a * b) ==> p divides a \/ p divides b`,
  GEN_TAC THEN EQ_TAC THEN SIMP_TAC [ZERO_ONE_OR_PRIME_DIVPROD] THEN
  DISCH_TAC THEN REWRITE_TAC [TAUT hol!`p \/ q <=> ~p ==> q`] THEN
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC [prime, divides, LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [hol!`a:num`, hol!`b:num`] THEN DISCH_THEN (ASSUME_TAC ∘ SYM) THEN
  FIRST_X_ASSUM (MP_TAC ∘ SPECL [hol!`a:num`, hol!`b:num`]) THEN
  FIRST_X_ASSUM (SUBST_ALL_TAC ∘ SYM) THEN
  RULE_ASSUM_TAC (REWRITE_RULE [MULT_EQ_0, MULT_EQ_1, DE_MORGAN_THM]) THEN
  REWRITE_TAC [NUMBER_RULE hol!`(n:num) divides n`] THEN
  STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC ∘ MATCH_MP DIVIDES_LE_STRONG) THEN
  ONCE_REWRITE_TAC [ARITH_RULE hol!`a * b <= a <=> a * b <= a * 1`,
                   ARITH_RULE hol!`a * b <= b <=> a * b <= 1 * b`]THEN
  REWRITE_TAC [LE_MULT_LCANCEL, LE_MULT_RCANCEL] THEN
  ASM_SIMP_TAC [MULT_CLAUSES, ARITH_RULE hol!`n <= 1 <=> n = 0 \/ n = 1`])

/-! ### Integer powers of real numbers. -/

hol_step do make_overloadable "zpow" (← hol!`:A->int->A`)

hol_step parse_as_infix ("zpow", (24, "left"))

hol_step do overload_interface ("zpow", ← hol!`real_zpow:real->int->real`)

hol_thm real_zpow := new_definition
 hol!`(z:real) zpow (i:int) = if &0 <= i then z pow (num_of_int i)
                          else inv(z pow (num_of_int(--i)))`

hol_thm REAL_POW_ZPOW := prove
 (hol!`!x n. x pow n = x zpow (&n)`,
  REWRITE_TAC [real_zpow, INT_POS, NUM_OF_INT_OF_NUM])

hol_thm REAL_ZPOW_NUM := prove
 (hol!`!x n. x zpow (&n) = x pow n`,
  REWRITE_TAC [real_zpow, INT_POS, NUM_OF_INT_OF_NUM])

hol_thm REAL_ZPOW_0 := prove
 (hol!`!x:real. x zpow (&0) = &1`,
  REWRITE_TAC [REAL_ZPOW_NUM, real_pow])

hol_thm REAL_ZPOW_1 := prove
 (hol!`!x:real. x zpow (&1) = x`,
  REWRITE_TAC [REAL_ZPOW_NUM, REAL_POW_1])

hol_thm REAL_ZPOW_2 := prove
 (hol!`!x:real. x zpow (&2) = x * x`,
  REWRITE_TAC [REAL_ZPOW_NUM, REAL_POW_2])

hol_thm REAL_ZPOW_ONE := prove
 (hol!`!n. &1 zpow n = &1`,
  REWRITE_TAC [real_zpow, REAL_POW_ONE, REAL_INV_1, COND_ID])

hol_thm REAL_ZPOW_NEG := prove
 (hol!`!x n. x zpow (--n) = inv(x zpow n)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC hol!`n:int = &0` THEN
  ASM_REWRITE_TAC [INT_NEG_0, REAL_ZPOW_0, REAL_INV_1] THEN
  ASM_SIMP_TAC [real_zpow, COND_SWAP, INT_NEG_NEG, INT_ARITH
   hol!`~(n:int = &0) ==> (&0 <= --n <=> ~(&0 <= n))`] THEN
  MESON_TAC [REAL_INV_INV])

hol_thm REAL_ZPOW_MINUS1 := prove
 (hol!`!x. x zpow --(&1) = inv x`,
  REWRITE_TAC [REAL_ZPOW_NEG, REAL_ZPOW_1])

hol_thm REAL_ZPOW_ZERO := prove
 (hol!`!n. &0 zpow n = if n = &0 then &1 else &0`,
  REWRITE_TAC [FORALL_INT_CASES, REAL_ZPOW_NEG, REAL_ZPOW_NUM] THEN
  REWRITE_TAC [REAL_POW_ZERO, INT_NEG_EQ_0, INT_OF_NUM_EQ] THEN
  MESON_TAC [REAL_INV_0, REAL_INV_1])

hol_thm REAL_ZPOW_POW := prove
 (hol!`(!(x:real) n. x zpow (&n) = x pow n) /\
   (!(x:real) n. x zpow (-- &n) = inv(x pow n))`,
  REWRITE_TAC [REAL_ZPOW_NEG, REAL_ZPOW_NUM])

hol_thm REAL_INV_ZPOW := prove
 (hol!`!(x:real) n. inv(x zpow n) = inv(x) zpow n`,
  REWRITE_TAC [FORALL_INT_CASES, REAL_ZPOW_POW] THEN
  REWRITE_TAC [REAL_INV_POW, REAL_INV_INV])

hol_thm REAL_ZPOW_INV := prove
 (hol!`!(x:real) n. inv x zpow n = inv(x zpow n)`,
  REWRITE_TAC [REAL_INV_ZPOW])

hol_thm REAL_ZPOW_ZPOW := prove
 (hol!`!(x:real) m n. (x zpow m) zpow n = x zpow (m * n)`,
  REWRITE_TAC [FORALL_INT_CASES, INT_MUL_LNEG, INT_MUL_RNEG, INT_NEG_NEG] THEN
  REWRITE_TAC [REAL_ZPOW_POW, REAL_INV_POW, INT_OF_NUM_MUL, REAL_INV_INV] THEN
  REWRITE_TAC [REAL_POW_POW])

hol_thm REAL_ZPOW_MUL := prove
 (hol!`!(x:real) (y:real) n. (x * y) zpow n = x zpow n * y zpow n`,
  REWRITE_TAC [FORALL_INT_CASES, REAL_ZPOW_POW, REAL_POW_MUL, REAL_INV_MUL])

hol_thm REAL_ZPOW_DIV := prove
 (hol!`!(x:real) (y:real) n. (x / y) zpow n = x zpow n / y zpow n`,
  REWRITE_TAC [real_div, REAL_INV_ZPOW, REAL_ZPOW_MUL])

hol_thm REAL_ZPOW_ADD := prove
 (hol!`!(x:real) m n.
        ~(x = &0) ==> x zpow (m + n) = x zpow m * x zpow n`,
  REWRITE_TAC [FORALL_INT_CASES, GSYM INT_NEG_ADD, INT_OF_NUM_ADD] THEN
  REWRITE_TAC [REAL_ZPOW_POW, REAL_POW_ADD, REAL_INV_MUL] THEN
  X_GEN_TAC hol!`x:real` THEN GEN_REWRITE_TAC LAND_CONV [SWAP_FORALL_THM] THEN
  GEN_REWRITE_TAC (LAND_CONV ∘ ONCE_DEPTH_CONV)
    [REAL_MUL_SYM, INT_ADD_SYM] THEN
  REWRITE_TAC [RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC WLOG_LE THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_EQ_INV2] THEN
    REWRITE_TAC [REAL_INV_MUL, REAL_INV_INV, GSYM REAL_ZPOW_NEG] THEN
    REWRITE_TAC [INT_ARITH hol!`--(--x + y):int = --y + x`] THEN
    REWRITE_TAC [REAL_MUL_AC],
    MAP_EVERY X_GEN_TAC [hol!`n:num`, hol!`p:num`] THEN
    REWRITE_TAC [LE_EXISTS, LEFT_IMP_EXISTS_THM] THEN
    SIMP_TAC [GSYM INT_OF_NUM_ADD, ARITH_RULE hol!`--n + (n + m):int = m`] THEN
    REWRITE_TAC [REAL_POW_ADD, REAL_ZPOW_NUM, REAL_MUL_ASSOC] THEN
    ASM_SIMP_TAC [REAL_MUL_LINV, REAL_POW_EQ_0, REAL_MUL_LID]])

hol_thm REAL_ZPOW_SUB := prove
 (hol!`!(x:real) m n.
        ~(x = &0) ==> x zpow (m - n) = x zpow m / x zpow n`,
  SIMP_TAC [INT_SUB, REAL_ZPOW_ADD, REAL_ZPOW_NEG, real_div])

hol_thm REAL_ZPOW_LE := prove
 (hol!`!x n. &0 <= x ==> &0 <= x zpow n`,
  SIMP_TAC [FORALL_INT_CASES, REAL_ZPOW_POW, REAL_LE_INV_EQ, REAL_POW_LE])

hol_thm REAL_ZPOW_MONO := prove
 (hol!`!x m n. &1 <= x /\ m <= n ==> x zpow m <= x zpow n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN hol!`n:int = m + (n - m)` SUBST1_TAC THENL
   [INT_ARITH_TAC, ALL_TAC] THEN
  ASM_SIMP_TAC [REAL_ZPOW_ADD, REAL_ARITH hol!`&1 <= x:real ==> ~(x = &0)`] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_SIMP_TAC [REAL_ZPOW_LE, REAL_ARITH hol!`&1 <= x:real ==> &0 <= x`] THEN
  SUBGOAL_THEN hol!`n - m:int = &(num_of_int(n - m))` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
    ASM_REWRITE_TAC [INT_SUB_LE],
    ASM_SIMP_TAC [REAL_ZPOW_NUM, REAL_POW_LE_1]])

hol_thm REAL_ZPOW_LT := prove
 (hol!`!x n. &0 < x ==> &0 < x zpow n`,
  SIMP_TAC [FORALL_INT_CASES, REAL_ZPOW_POW, REAL_LT_INV_EQ, REAL_POW_LT])

hol_thm REAL_ZPOW_MONO_LT := prove
 (hol!`!x m n. &1 < x /\ m < n ==> x zpow m < x zpow n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN hol!`n:int = m + (n - m)` SUBST1_TAC THENL
   [INT_ARITH_TAC, ALL_TAC] THEN
  ASM_SIMP_TAC [REAL_ZPOW_ADD, REAL_ARITH hol!`&1 < x:real ==> ~(x = &0)`] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LT_LMUL THEN
  ASM_SIMP_TAC [REAL_ZPOW_LT, REAL_ARITH hol!`&1 < x:real ==> &0 < x`] THEN
  SUBGOAL_THEN hol!`n - m:int = &(num_of_int(n - m))` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
    ASM_SIMP_TAC [INT_SUB_LE, INT_LT_IMP_LE],
    REWRITE_TAC [REAL_ZPOW_NUM] THEN MATCH_MP_TAC REAL_POW_LT_1 THEN
    ASM_REWRITE_TAC [GSYM INT_OF_NUM_EQ] THEN
    ASM_SIMP_TAC [INT_OF_NUM_OF_INT, INT_SUB_LE, INT_LT_IMP_LE] THEN
    ASM_INT_ARITH_TAC])

hol_thm REAL_ZPOW_EQ_0 := prove
 (hol!`!x n. x zpow n = &0 <=> x = &0 /\ ~(n = &0)`,
  REWRITE_TAC [FORALL_INT_CASES, REAL_ZPOW_POW, REAL_INV_EQ_0] THEN
  REWRITE_TAC [INT_NEG_EQ_0, REAL_POW_EQ_0, INT_OF_NUM_EQ])

hol_thm REAL_ABS_ZPOW := prove
 (hol!`!x n. abs(x zpow n) = abs(x) zpow n`,
  REWRITE_TAC [FORALL_INT_CASES, REAL_ZPOW_POW, REAL_ABS_INV, REAL_ABS_POW])

hol_thm REAL_SGN_ZPOW := prove
 (hol!`!x n. real_sgn(x zpow n) = real_sgn(x) zpow n`,
  REWRITE_TAC [FORALL_INT_CASES, REAL_ZPOW_POW] THEN
  REWRITE_TAC [GSYM REAL_SGN_POW] THEN
  REWRITE_TAC [REAL_SGN_INV, REAL_INV_SGN])

/-! ### Make sure we give priority to N. -/

hol_step prioritize_num

hol_load loadIntNumMl

/-- Load everything up to `int.ml`. -/
def loadInt : HolM Unit := do
  loadIntDivides
  loadIntNumMl

end HOL
