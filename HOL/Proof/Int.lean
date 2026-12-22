import HOL.Proof.Smt_arith
/-
Theory of integers: the first part of `int.ml` of HOL Light (John Harrison, University of Cambridge
Computer Laboratory; copyright University of Cambridge 1998, John Harrison 1998-2007; see its
LICENSE), up to the conversions for constants, the normalizer and the ring procedure.  Division,
divisibility and gcd are in `Int_divides.lean`, the natural numbers and `ARITH_RULE` in
`Int_num.lean`.

The integers are carved out of the real numbers; hence all the universal theorems can be derived
trivially from the real analog.
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq

/-! ### Representing predicate. The "is_int" variant is useful for backwards
compatibility with former definition of "is_int" constant, now removed. -/

hol_thm integer := new_definition
  hol!`integer(x) <=> ?n. abs(x) = &n`

hol_thm is_int := prove
 (hol!`integer(x) <=> ?n. x = &n \/ x = -- &n`,
  REWRITE_TAC [integer] THEN AP_TERM_TAC THEN ABS_TAC THEN REAL_ARITH_TAC)

/-! ### Type of integers. -/

hol_thm int_tybij := new_type_definition "int" ("int_of_real","real_of_int")
 (prove (hol!`?x. integer x`,
       EXISTS_TAC hol!`&0` THEN
       REWRITE_TAC [is_int, REAL_OF_NUM_EQ, EXISTS_OR_THM, GSYM EXISTS_REFL]))

hol_thm (int_abstr, int_rep) := do
  return (← SPEC_ALL (CONJUNCT1 int_tybij), ← SPEC_ALL (CONJUNCT2 int_tybij))

hol_thm dest_int_rep := prove
 (hol!`!i. ?n. (real_of_int i = &n) \/ (real_of_int i = --(&n))`,
  REWRITE_TAC [GSYM is_int, int_rep, int_abstr])

hol_thm INTEGER_REAL_OF_INT := prove
 (hol!`!x. integer(real_of_int x)`,
  MESON_TAC [int_tybij])

/-! ### We want the following too. -/

hol_thm int_eq := prove
 (hol!`!x y. (x = y) <=> (real_of_int x = real_of_int y)`,
  SMT_TAC [int_abstr])

/-! ### Set up interface map. -/

hol_step do
  for (s, tm) in [
    ("+", hol!`int_add:int->int->int`),
    ("-", hol!`int_sub:int->int->int`),
    ("*", hol!`int_mul:int->int->int`),
    ("<", hol!`int_lt:int->int->bool`),
    ("<=", hol!`int_le:int->int->bool`),
    (">", hol!`int_gt:int->int->bool`),
    (">=", hol!`int_ge:int->int->bool`),
    ("--", hol!`int_neg:int->int`),
    ("pow", hol!`int_pow:int->num->int`),
    ("abs", hol!`int_abs:int->int`),
    ("max", hol!`int_max:int->int->int`),
    ("min", hol!`int_min:int->int->int`),
    ("&", hol!`int_of_num:num->int`)] do
    overload_interface (s, ← tm)

def prioritize_int : HolM Unit := do prioritize_overload (← mk_type ("int", []))

/-! ### Definitions and closure derivations of all operations but "inv" and "/". -/

hol_thm int_le := new_definition
  hol!`x <= y <=> (real_of_int x) <= (real_of_int y)`

hol_thm int_lt := new_definition
  hol!`x < y <=> (real_of_int x) < (real_of_int y)`

hol_thm int_ge := new_definition
  hol!`x >= y <=> (real_of_int x) >= (real_of_int y)`

hol_thm int_gt := new_definition
  hol!`x > y <=> (real_of_int x) > (real_of_int y)`

hol_thm int_of_num := new_definition
  hol!`&n = int_of_real(real_of_num n)`

hol_thm int_of_num_th := prove
 (hol!`!n. real_of_int(int_of_num n) = real_of_num n`,
  REWRITE_TAC [int_of_num, GSYM int_rep, is_int] THEN
  REWRITE_TAC [REAL_OF_NUM_EQ, EXISTS_OR_THM, GSYM EXISTS_REFL])

hol_thm int_neg := new_definition
 hol!`--i = int_of_real(--(real_of_int i))`

hol_thm int_neg_th := prove
 (hol!`!x. real_of_int(int_neg x) = --(real_of_int x)`,
  REWRITE_TAC [int_neg, GSYM int_rep, is_int] THEN
  GEN_TAC THEN STRIP_ASSUME_TAC (SPEC hol!`x:int` dest_int_rep) THEN
  ASM_REWRITE_TAC [REAL_NEG_NEG, EXISTS_OR_THM, REAL_EQ_NEG2,
    REAL_OF_NUM_EQ, GSYM EXISTS_REFL])

hol_thm int_add := new_definition
 hol!`x + y = int_of_real((real_of_int x) + (real_of_int y))`

hol_thm int_add_th := prove
 (hol!`!x y. real_of_int(x + y) = (real_of_int x) + (real_of_int y)`,
  REWRITE_TAC [int_add, GSYM int_rep, is_int] THEN REPEAT GEN_TAC THEN
  X_CHOOSE_THEN hol!`m:num` DISJ_CASES_TAC (SPEC hol!`x:int` dest_int_rep) THEN
  X_CHOOSE_THEN hol!`n:num` DISJ_CASES_TAC (SPEC hol!`y:int` dest_int_rep) THEN
  ASM_REWRITE_TAC [REAL_OF_NUM_ADD, REAL_OF_NUM_EQ, EXISTS_OR_THM] THEN
  REWRITE_TAC [GSYM EXISTS_REFL] THEN
  DISJ_CASES_THEN MP_TAC (SPECL [hol!`m:num`, hol!`n:num`] LE_CASES) THEN
  REWRITE_TAC [LE_EXISTS] THEN DISCH_THEN (X_CHOOSE_THEN hol!`d:num` SUBST1_TAC) THEN
  REWRITE_TAC [GSYM REAL_OF_NUM_ADD, OR_EXISTS_THM, REAL_NEG_ADD] THEN
  TRY (EXISTS_TAC hol!`d:num` THEN REAL_ARITH_TAC) THEN
  REWRITE_TAC [EXISTS_OR_THM, GSYM REAL_NEG_ADD, REAL_EQ_NEG2,
    REAL_OF_NUM_ADD, REAL_OF_NUM_EQ, GSYM EXISTS_REFL])

hol_thm int_sub := new_definition
  hol!`x - y = int_of_real(real_of_int x - real_of_int y)`

hol_thm int_sub_th := prove
 (hol!`!x y. real_of_int(x - y) = (real_of_int x) - (real_of_int y)`,
  REWRITE_TAC [int_sub, real_sub, GSYM int_neg_th, GSYM int_add_th] THEN
  REWRITE_TAC [int_abstr])

hol_thm int_mul := new_definition
  hol!`x * y = int_of_real ((real_of_int x) * (real_of_int y))`

hol_thm int_mul_th := prove
 (hol!`!x y. real_of_int(x * y) = (real_of_int x) * (real_of_int y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC [int_mul, GSYM int_rep, is_int] THEN
  X_CHOOSE_THEN hol!`m:num` DISJ_CASES_TAC (SPEC hol!`x:int` dest_int_rep) THEN
  X_CHOOSE_THEN hol!`n:num` DISJ_CASES_TAC (SPEC hol!`y:int` dest_int_rep) THEN
  ASM_REWRITE_TAC [REAL_OF_NUM_ADD, REAL_OF_NUM_EQ, EXISTS_OR_THM] THEN
  REWRITE_TAC [REAL_MUL_LNEG, REAL_MUL_RNEG, REAL_NEG_NEG, REAL_OF_NUM_MUL] THEN
  REWRITE_TAC [REAL_EQ_NEG2, REAL_OF_NUM_EQ, GSYM EXISTS_REFL])

hol_thm int_abs := new_definition
  hol!`abs x = int_of_real(abs(real_of_int x))`

hol_thm int_abs_th := prove
 (hol!`!x. real_of_int(abs x) = abs(real_of_int x)`,
  GEN_TAC THEN REWRITE_TAC [int_abs, real_abs] THEN COND_CASES_TAC THEN
  REWRITE_TAC [GSYM int_neg, int_neg_th, int_abstr])

hol_thm int_sgn := new_definition
  hol!`int_sgn x = int_of_real(real_sgn(real_of_int x))`

hol_thm int_sgn_th := prove
 (hol!`!x. real_of_int(int_sgn x) = real_sgn(real_of_int x)`,
  SMT_TAC [int_rep, int_sgn, is_int, real_sgn])

hol_thm int_max := new_definition
  hol!`int_max x y = int_of_real(max (real_of_int x) (real_of_int y))`

hol_thm int_max_th := prove
 (hol!`!x y. real_of_int(max x y) = max (real_of_int x) (real_of_int y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC [int_max, real_max] THEN
  COND_CASES_TAC THEN REWRITE_TAC [int_abstr])

hol_thm int_min := new_definition
  hol!`int_min x y = int_of_real(min (real_of_int x) (real_of_int y))`

hol_thm int_min_th := prove
 (hol!`!x y. real_of_int(min x y) = min (real_of_int x) (real_of_int y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC [int_min, real_min] THEN
  COND_CASES_TAC THEN REWRITE_TAC [int_abstr])

hol_thm int_pow := new_definition
  hol!`x pow n = int_of_real((real_of_int x) pow n)`

hol_thm int_pow_th := prove
 (hol!`!x n. real_of_int(x pow n) = (real_of_int x) pow n`,
  GEN_TAC THEN REWRITE_TAC [int_pow] THEN INDUCT_TAC THEN
  REWRITE_TAC [real_pow] THENL
   [REWRITE_TAC [GSYM int_of_num, int_of_num_th],
    POP_ASSUM (SUBST1_TAC ∘ SYM) THEN
    ASM_REWRITE_TAC [GSYM int_mul, int_mul_th]])

/-! ### All collected into a single rewrite -/

hol_thm REAL_OF_INT_CLAUSES := prove
 (hol!`(!x y. real_of_int x = real_of_int y <=> x = y) /\
   (!x y. real_of_int x >= real_of_int y <=> x >= y) /\
   (!x y. real_of_int x > real_of_int y <=> x > y) /\
   (!x y. real_of_int x <= real_of_int y <=> x <= y) /\
   (!x y. real_of_int x < real_of_int y <=> x < y) /\
   (!x y. max (real_of_int x) (real_of_int y) = real_of_int(max x y)) /\
   (!x y. min (real_of_int x) (real_of_int y) = real_of_int(min x y)) /\
   (!n. &n = real_of_int(&n)) /\
   (!x. --real_of_int x = real_of_int(--x)) /\
   (!x. abs(real_of_int x) = real_of_int(abs x)) /\
   (!x y. max (real_of_int x) (real_of_int y) = real_of_int(max x y)) /\
   (!x y. min (real_of_int x) (real_of_int y) = real_of_int(min x y)) /\
   (!x. real_sgn (real_of_int x) = real_of_int(int_sgn x)) /\
   (!x y. real_of_int x + real_of_int y = real_of_int(x + y)) /\
   (!x y. real_of_int x - real_of_int y = real_of_int(x - y)) /\
   (!x y. real_of_int x * real_of_int y = real_of_int(x * y)) /\
   (!x n. real_of_int x pow n = real_of_int(x pow n))`,
  REWRITE_TAC [int_eq, int_ge, int_gt, int_le, int_lt, int_max_th, int_min_th,
              int_of_num_th, int_neg_th, int_abs_th, int_max_th, int_min_th,
              int_sgn_th, int_add_th, int_sub_th, int_mul_th, int_pow_th])

/-! ### A few convenient theorems about the integer type. -/

hol_thm INT_IMAGE := prove
 (hol!`!x. (?n. x = &n) \/ (?n. x = --(&n))`,
  GEN_TAC THEN
  X_CHOOSE_THEN hol!`n:num` DISJ_CASES_TAC (SPEC hol!`x:int` dest_int_rep) THEN
  POP_ASSUM (MP_TAC ∘ AP_TERM hol!`int_of_real`) THEN REWRITE_TAC [int_abstr] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [int_of_num, int_neg] THENL
   [DISJ1_TAC, DISJ2_TAC] THEN
  EXISTS_TAC hol!`n:num` THEN REWRITE_TAC [int_abstr] THEN
  REWRITE_TAC [GSYM int_of_num, int_of_num_th])

hol_thm FORALL_INT_CASES := prove
 (hol!`!P:int->bool. (!x. P x) <=> (!n. P(&n)) /\ (!n. P(-- &n))`,
  MESON_TAC [INT_IMAGE])

hol_thm EXISTS_INT_CASES := prove
 (hol!`!P:int->bool. (?x. P x) <=> (?n. P(&n)) \/ (?n. P(-- &n))`,
  MESON_TAC [INT_IMAGE])

hol_thm INT_LT_DISCRETE := prove
 (hol!`!x y. x < y <=> (x + &1) <= y`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC [int_le, int_lt, int_add_th] THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN hol!`m:num` SUBST1_TAC )
   (SPEC hol!`x:int` INT_IMAGE) THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN hol!`n:num` SUBST1_TAC )
   (SPEC hol!`y:int` INT_IMAGE) THEN
  REWRITE_TAC [int_neg_th, int_of_num_th] THEN
  REWRITE_TAC [REAL_LE_NEG2, REAL_LT_NEG2] THEN
  REWRITE_TAC [REAL_LE_LNEG, REAL_LT_LNEG, REAL_LE_RNEG, REAL_LT_RNEG] THEN
  REWRITE_TAC [GSYM REAL_ADD_ASSOC] THEN
  ONCE_REWRITE_TAC [REAL_ADD_SYM] THEN
  REWRITE_TAC [GSYM real_sub, REAL_LE_SUB_RADD] THEN
  REWRITE_TAC [REAL_OF_NUM_LE, REAL_OF_NUM_LT, REAL_OF_NUM_ADD] THEN
  REWRITE_TAC [GSYM ADD1, ONCE_REWRITE_RULE [ADD_SYM] (GSYM ADD1)] THEN
  REWRITE_TAC [SYM (apply_conv (REWRITE_CONV [ARITH_SUC]) hol!`SUC 0`)] THEN
  REWRITE_TAC [ADD_CLAUSES, LE_SUC_LT, LT_SUC_LE])

hol_thm INT_GT_DISCRETE := prove
 (hol!`!x y. x > y <=> x >= (y + &1)`,
  REWRITE_TAC [int_gt, int_ge, real_ge, real_gt, GSYM int_le, GSYM int_lt] THEN
  MATCH_ACCEPT_TAC INT_LT_DISCRETE)

/-! ### Conversions of integer constants to and from OCaml numbers. -/

namespace IntSyntax
def int : Ty := .app "int" []
def ii : Ty := .fn int int
def iii : Ty := .fn int ii
/-- `--` -/
def neg_tm : Term := .const "int_neg" ii
/-- `&` -/
def amp_tm : Term := .const "int_of_num" (.fn RealSyntax.num int)
def add_tm : Term := .const "int_add" iii
def sub_tm : Term := .const "int_sub" iii
def mul_tm : Term := .const "int_mul" iii
def pow_tm : Term := .const "int_pow" (.fn int (.fn RealSyntax.num int))
end IntSyntax

/-- `dest_intconst`, without exceptions -/
def dest_intconst? : Term → Option Int
  | .comb (.const "int_of_num" _) n => (dest_numeral? n).map Int.ofNat
  | .comb (.const "int_neg" _) (.comb (.const "int_of_num" _) n) =>
    match dest_numeral? n with
    | some (k + 1) => some (.negSucc k)
    | _ => none
  | _ => none

def is_intconst (tm : Term) : Bool := (dest_intconst? tm).isSome

def dest_intconst (tm : Term) : HolM Rat :=
  match tm with
  | .comb (.const "int_of_num" _) n => return (← dest_numeral n : Nat)
  | .comb (.const "int_neg" _) (.comb (.const "int_of_num" _) n) => do
    let nn ← dest_numeral n
    if nn != 0 then return -(nn : Rat) else failwith "dest_intconst"
  | _ => failwith "dest_intconst"

/-- For a fraction this rounds the absolute value down, as `mk_numeral` upstream. -/
def mk_intconst (x : Rat) : HolM Term := do
  let mk_numconst (n : Rat) : HolM Term := do
    mk_comb (IntSyntax.amp_tm, ← mk_numeral n.floor.toNat)
  if x < 0 then mk_comb (IntSyntax.neg_tm, ← mk_numconst (-x)) else mk_numconst x

/-! ### A simple procedure to lift most universal real theorems to integers.
For a more complete procedure, give required term to INT_ARITH (below). -/

hol_step do
  let cond_th ← prove
   (hol!`real_of_int(if b then x else y) =
       if b then real_of_int x else real_of_int y`,
    COND_CASES_TAC THEN REWRITE_TAC [])
  freeze_net "INT_OF_REAL_THM" (List.map (fun th : HolM Thm => GSYM th)
   [int_eq, int_le, int_lt, int_ge, int_gt,
    int_of_num_th, int_neg_th, int_add_th, int_mul_th, int_sgn_th,
    int_sub_th, int_abs_th, int_max_th, int_min_th, int_pow_th, cond_th])

namespace INT_OF_REAL_THM
open RealSyntax IntSyntax

def int_tm_of_real_var : Term → HolM Term
  | v@(.var s ty) => if ty == real then mk_comb (.const "real_of_int" (.fn int real), .var s int)
    else return v
  | _ => failwith "dest_var: not a variable"

def int_of_real_var : Term → HolM Term
  | v@(.var s ty) => return if ty == real then .var s int else v
  | _ => failwith "dest_var: not a variable"

def INT_OF_REAL_THM1 (th : Thm) : HolM Thm := do
  let newavs := subtract (frees (concl th)) (freesl (hyp th))
  let (avs, _) := strip_forall (concl th)
  let avs' := (newavs ++ avs).map int_tm_of_real_var
  let avs'' := avs.map int_of_real_var
  GENL avs'' (CONV_RULE (FROZEN_REWRITE_CONV "INT_OF_REAL_THM" DEPTH_CONV)
    (SPECL avs' (GENL (newavs.map pure) th)))

partial def conv (th : Thm) : HolM Thm := do
  if is_conj (concl th) then CONJ (conv (← CONJUNCT1 th)) (conv (← CONJUNCT2 th))
  else INT_OF_REAL_THM1 th

end INT_OF_REAL_THM

def INT_OF_REAL_THM (th : HolM Thm) : HolM Thm := do INT_OF_REAL_THM.conv (← th)

/-! ### Collect together all the theorems derived automatically. -/

hol_thm INT_ABS_0 := INT_OF_REAL_THM REAL_ABS_0
hol_thm INT_ABS_1 := INT_OF_REAL_THM REAL_ABS_1
hol_thm INT_ABS_ABS := INT_OF_REAL_THM REAL_ABS_ABS
hol_thm INT_ABS_BETWEEN := INT_OF_REAL_THM REAL_ABS_BETWEEN
hol_thm INT_ABS_BETWEEN1 := INT_OF_REAL_THM REAL_ABS_BETWEEN1
hol_thm INT_ABS_BETWEEN2 := INT_OF_REAL_THM REAL_ABS_BETWEEN2
hol_thm INT_ABS_BOUND := INT_OF_REAL_THM REAL_ABS_BOUND
hol_thm INT_ABS_BOUNDS := INT_OF_REAL_THM REAL_ABS_BOUNDS
hol_thm INT_ABS_CASES := INT_OF_REAL_THM REAL_ABS_CASES
hol_thm INT_ABS_CIRCLE := INT_OF_REAL_THM REAL_ABS_CIRCLE
hol_thm INT_ABS_LE := INT_OF_REAL_THM REAL_ABS_LE
hol_thm INT_ABS_MUL := INT_OF_REAL_THM REAL_ABS_MUL
hol_thm INT_ABS_NEG := INT_OF_REAL_THM REAL_ABS_NEG
hol_thm INT_ABS_NUM := INT_OF_REAL_THM REAL_ABS_NUM
hol_thm INT_ABS_NZ := INT_OF_REAL_THM REAL_ABS_NZ
hol_thm INT_ABS_POS := INT_OF_REAL_THM REAL_ABS_POS
hol_thm INT_ABS_POW := INT_OF_REAL_THM REAL_ABS_POW
hol_thm INT_ABS_REFL := INT_OF_REAL_THM REAL_ABS_REFL
hol_thm INT_ABS_SGN := INT_OF_REAL_THM REAL_ABS_SGN
hol_thm INT_ABS_SIGN := INT_OF_REAL_THM REAL_ABS_SIGN
hol_thm INT_ABS_SIGN2 := INT_OF_REAL_THM REAL_ABS_SIGN2
hol_thm INT_ABS_STILLNZ := INT_OF_REAL_THM REAL_ABS_STILLNZ
hol_thm INT_ABS_SUB := INT_OF_REAL_THM REAL_ABS_SUB
hol_thm INT_ABS_SUB_ABS := INT_OF_REAL_THM REAL_ABS_SUB_ABS
hol_thm INT_ABS_TRIANGLE := INT_OF_REAL_THM REAL_ABS_TRIANGLE
hol_thm INT_ABS_ZERO := INT_OF_REAL_THM REAL_ABS_ZERO
hol_thm INT_ADD2_SUB2 := INT_OF_REAL_THM REAL_ADD2_SUB2
hol_thm INT_ADD_AC := INT_OF_REAL_THM REAL_ADD_AC
hol_thm INT_ADD_ASSOC := INT_OF_REAL_THM REAL_ADD_ASSOC
hol_thm INT_ADD_LDISTRIB := INT_OF_REAL_THM REAL_ADD_LDISTRIB
hol_thm INT_ADD_LID := INT_OF_REAL_THM REAL_ADD_LID
hol_thm INT_ADD_LINV := INT_OF_REAL_THM REAL_ADD_LINV
hol_thm INT_ADD_RDISTRIB := INT_OF_REAL_THM REAL_ADD_RDISTRIB
hol_thm INT_ADD_RID := INT_OF_REAL_THM REAL_ADD_RID
hol_thm INT_ADD_RINV := INT_OF_REAL_THM REAL_ADD_RINV
hol_thm INT_ADD_SUB := INT_OF_REAL_THM REAL_ADD_SUB
hol_thm INT_ADD_SUB2 := INT_OF_REAL_THM REAL_ADD_SUB2
hol_thm INT_ADD_SYM := INT_OF_REAL_THM REAL_ADD_SYM
hol_thm INT_BOUNDS_LE := INT_OF_REAL_THM REAL_BOUNDS_LE
hol_thm INT_BOUNDS_LT := INT_OF_REAL_THM REAL_BOUNDS_LT
hol_thm INT_DIFFSQ := INT_OF_REAL_THM REAL_DIFFSQ
hol_thm INT_ENTIRE := INT_OF_REAL_THM REAL_ENTIRE
hol_thm INT_EQ_ADD_LCANCEL := INT_OF_REAL_THM REAL_EQ_ADD_LCANCEL
hol_thm INT_EQ_ADD_LCANCEL_0 := INT_OF_REAL_THM REAL_EQ_ADD_LCANCEL_0
hol_thm INT_EQ_ADD_RCANCEL := INT_OF_REAL_THM REAL_EQ_ADD_RCANCEL
hol_thm INT_EQ_ADD_RCANCEL_0 := INT_OF_REAL_THM REAL_EQ_ADD_RCANCEL_0
hol_thm INT_EQ_IMP_LE := INT_OF_REAL_THM REAL_EQ_IMP_LE
hol_thm INT_EQ_LCANCEL_IMP := INT_OF_REAL_THM REAL_EQ_LCANCEL_IMP
hol_thm INT_EQ_MUL_LCANCEL := INT_OF_REAL_THM REAL_EQ_MUL_LCANCEL
hol_thm INT_EQ_MUL_RCANCEL := INT_OF_REAL_THM REAL_EQ_MUL_RCANCEL
hol_thm INT_EQ_NEG2 := INT_OF_REAL_THM REAL_EQ_NEG2
hol_thm INT_EQ_RCANCEL_IMP := INT_OF_REAL_THM REAL_EQ_RCANCEL_IMP
hol_thm INT_EQ_SGN_ABS := INT_OF_REAL_THM REAL_EQ_SGN_ABS
hol_thm INT_EQ_SQUARE_ABS := INT_OF_REAL_THM REAL_EQ_SQUARE_ABS
hol_thm INT_EQ_SUB_LADD := INT_OF_REAL_THM REAL_EQ_SUB_LADD
hol_thm INT_EQ_SUB_RADD := INT_OF_REAL_THM REAL_EQ_SUB_RADD
hol_thm INT_EVENPOW_ABS := INT_OF_REAL_THM REAL_EVENPOW_ABS
hol_thm INT_LET_ADD := INT_OF_REAL_THM REAL_LET_ADD
hol_thm INT_LET_ADD2 := INT_OF_REAL_THM REAL_LET_ADD2
hol_thm INT_LET_ANTISYM := INT_OF_REAL_THM REAL_LET_ANTISYM
hol_thm INT_LET_TOTAL := INT_OF_REAL_THM REAL_LET_TOTAL
hol_thm INT_LET_TRANS := INT_OF_REAL_THM REAL_LET_TRANS
hol_thm INT_LE_01 := INT_OF_REAL_THM REAL_LE_01
hol_thm INT_LE_ADD := INT_OF_REAL_THM REAL_LE_ADD
hol_thm INT_LE_ADD2 := INT_OF_REAL_THM REAL_LE_ADD2
hol_thm INT_LE_ADDL := INT_OF_REAL_THM REAL_LE_ADDL
hol_thm INT_LE_ADDR := INT_OF_REAL_THM REAL_LE_ADDR
hol_thm INT_LE_ANTISYM := INT_OF_REAL_THM REAL_LE_ANTISYM
hol_thm INT_LE_DOUBLE := INT_OF_REAL_THM REAL_LE_DOUBLE
hol_thm INT_LE_LADD := INT_OF_REAL_THM REAL_LE_LADD
hol_thm INT_LE_LADD_IMP := INT_OF_REAL_THM REAL_LE_LADD_IMP
hol_thm INT_LE_LCANCEL_IMP := INT_OF_REAL_THM REAL_LE_LCANCEL_IMP
hol_thm INT_LE_LMUL := INT_OF_REAL_THM REAL_LE_LMUL
hol_thm INT_LE_LMUL_EQ := INT_OF_REAL_THM REAL_LE_LMUL_EQ
hol_thm INT_LE_LNEG := INT_OF_REAL_THM REAL_LE_LNEG
hol_thm INT_LE_LT := INT_OF_REAL_THM REAL_LE_LT
hol_thm INT_LE_MAX := INT_OF_REAL_THM REAL_LE_MAX
hol_thm INT_LE_MIN := INT_OF_REAL_THM REAL_LE_MIN
hol_thm INT_LE_MUL := INT_OF_REAL_THM REAL_LE_MUL
hol_thm INT_LE_MUL2 := INT_OF_REAL_THM REAL_LE_MUL2
hol_thm INT_LE_MUL_EQ := INT_OF_REAL_THM REAL_LE_MUL_EQ
hol_thm INT_LE_NEG2 := INT_OF_REAL_THM REAL_LE_NEG2
hol_thm INT_LE_NEGL := INT_OF_REAL_THM REAL_LE_NEGL
hol_thm INT_LE_NEGR := INT_OF_REAL_THM REAL_LE_NEGR
hol_thm INT_LE_NEGTOTAL := INT_OF_REAL_THM REAL_LE_NEGTOTAL
hol_thm INT_LE_POW2 := INT_OF_REAL_THM REAL_LE_POW2
hol_thm INT_LE_POW_2 := INT_OF_REAL_THM REAL_LE_POW_2
hol_thm INT_LE_RADD := INT_OF_REAL_THM REAL_LE_RADD
hol_thm INT_LE_RCANCEL_IMP := INT_OF_REAL_THM REAL_LE_RCANCEL_IMP
hol_thm INT_LE_REFL := INT_OF_REAL_THM REAL_LE_REFL
hol_thm INT_LE_RMUL := INT_OF_REAL_THM REAL_LE_RMUL
hol_thm INT_LE_RMUL_EQ := INT_OF_REAL_THM REAL_LE_RMUL_EQ
hol_thm INT_LE_RNEG := INT_OF_REAL_THM REAL_LE_RNEG
hol_thm INT_LE_SQUARE := INT_OF_REAL_THM REAL_LE_SQUARE
hol_thm INT_LE_SQUARE_ABS := INT_OF_REAL_THM REAL_LE_SQUARE_ABS
hol_thm INT_LE_SUB_LADD := INT_OF_REAL_THM REAL_LE_SUB_LADD
hol_thm INT_LE_SUB_RADD := INT_OF_REAL_THM REAL_LE_SUB_RADD
hol_thm INT_LE_TOTAL := INT_OF_REAL_THM REAL_LE_TOTAL
hol_thm INT_LE_TRANS := INT_OF_REAL_THM REAL_LE_TRANS
hol_thm INT_LNEG_UNIQ := INT_OF_REAL_THM REAL_LNEG_UNIQ
hol_thm INT_LTE_ADD := INT_OF_REAL_THM REAL_LTE_ADD
hol_thm INT_LTE_ADD2 := INT_OF_REAL_THM REAL_LTE_ADD2
hol_thm INT_LTE_ANTISYM := INT_OF_REAL_THM REAL_LTE_ANTISYM
hol_thm INT_LTE_TOTAL := INT_OF_REAL_THM REAL_LTE_TOTAL
hol_thm INT_LTE_TRANS := INT_OF_REAL_THM REAL_LTE_TRANS
hol_thm INT_LT_01 := INT_OF_REAL_THM REAL_LT_01
hol_thm INT_LT_ADD := INT_OF_REAL_THM REAL_LT_ADD
hol_thm INT_LT_ADD1 := INT_OF_REAL_THM REAL_LT_ADD1
hol_thm INT_LT_ADD2 := INT_OF_REAL_THM REAL_LT_ADD2
hol_thm INT_LT_ADDL := INT_OF_REAL_THM REAL_LT_ADDL
hol_thm INT_LT_ADDNEG := INT_OF_REAL_THM REAL_LT_ADDNEG
hol_thm INT_LT_ADDNEG2 := INT_OF_REAL_THM REAL_LT_ADDNEG2
hol_thm INT_LT_ADDR := INT_OF_REAL_THM REAL_LT_ADDR
hol_thm INT_LT_ADD_SUB := INT_OF_REAL_THM REAL_LT_ADD_SUB
hol_thm INT_LT_ANTISYM := INT_OF_REAL_THM REAL_LT_ANTISYM
hol_thm INT_LT_GT := INT_OF_REAL_THM REAL_LT_GT
hol_thm INT_LT_IMP_LE := INT_OF_REAL_THM REAL_LT_IMP_LE
hol_thm INT_LT_IMP_NE := INT_OF_REAL_THM REAL_LT_IMP_NE
hol_thm INT_LT_LADD := INT_OF_REAL_THM REAL_LT_LADD
hol_thm INT_LT_LADD_IMP := INT_OF_REAL_THM REAL_LT_LADD_IMP
hol_thm INT_LT_LCANCEL_IMP := INT_OF_REAL_THM REAL_LT_LCANCEL_IMP
hol_thm INT_LT_LE := INT_OF_REAL_THM REAL_LT_LE
hol_thm INT_LT_LMUL := INT_OF_REAL_THM REAL_LT_LMUL
hol_thm INT_LT_LMUL_EQ := INT_OF_REAL_THM REAL_LT_LMUL_EQ
hol_thm INT_LT_LNEG := INT_OF_REAL_THM REAL_LT_LNEG
hol_thm INT_LT_MAX := INT_OF_REAL_THM REAL_LT_MAX
hol_thm INT_LT_MIN := INT_OF_REAL_THM REAL_LT_MIN
hol_thm INT_LT_MUL := INT_OF_REAL_THM REAL_LT_MUL
hol_thm INT_LT_MUL2 := INT_OF_REAL_THM REAL_LT_MUL2
hol_thm INT_LT_MUL_EQ := INT_OF_REAL_THM REAL_LT_MUL_EQ
hol_thm INT_LT_NEG2 := INT_OF_REAL_THM REAL_LT_NEG2
hol_thm INT_LT_NEGTOTAL := INT_OF_REAL_THM REAL_LT_NEGTOTAL
hol_thm INT_LT_POW2 := INT_OF_REAL_THM REAL_LT_POW2
hol_thm INT_LT_POW_2 := INT_OF_REAL_THM REAL_LT_POW_2
hol_thm INT_LT_RADD := INT_OF_REAL_THM REAL_LT_RADD
hol_thm INT_LT_RCANCEL_IMP := INT_OF_REAL_THM REAL_LT_RCANCEL_IMP
hol_thm INT_LT_REFL := INT_OF_REAL_THM REAL_LT_REFL
hol_thm INT_LT_RMUL := INT_OF_REAL_THM REAL_LT_RMUL
hol_thm INT_LT_RMUL_EQ := INT_OF_REAL_THM REAL_LT_RMUL_EQ
hol_thm INT_LT_RNEG := INT_OF_REAL_THM REAL_LT_RNEG
hol_thm INT_LT_SQUARE := INT_OF_REAL_THM REAL_LT_SQUARE
hol_thm INT_LT_SQUARE_ABS := INT_OF_REAL_THM REAL_LT_SQUARE_ABS
hol_thm INT_LT_SUB_LADD := INT_OF_REAL_THM REAL_LT_SUB_LADD
hol_thm INT_LT_SUB_RADD := INT_OF_REAL_THM REAL_LT_SUB_RADD
hol_thm INT_LT_TOTAL := INT_OF_REAL_THM REAL_LT_TOTAL
hol_thm INT_LT_TRANS := INT_OF_REAL_THM REAL_LT_TRANS
hol_thm INT_MAX_ACI := INT_OF_REAL_THM REAL_MAX_ACI
hol_thm INT_MAX_ASSOC := INT_OF_REAL_THM REAL_MAX_ASSOC
hol_thm INT_MAX_LE := INT_OF_REAL_THM REAL_MAX_LE
hol_thm INT_MAX_LT := INT_OF_REAL_THM REAL_MAX_LT
hol_thm INT_MAX_MAX := INT_OF_REAL_THM REAL_MAX_MAX
hol_thm INT_MAX_MIN := INT_OF_REAL_THM REAL_MAX_MIN
hol_thm INT_MAX_SYM := INT_OF_REAL_THM REAL_MAX_SYM
hol_thm INT_MIN_ACI := INT_OF_REAL_THM REAL_MIN_ACI
hol_thm INT_MIN_ASSOC := INT_OF_REAL_THM REAL_MIN_ASSOC
hol_thm INT_MIN_LE := INT_OF_REAL_THM REAL_MIN_LE
hol_thm INT_MIN_LT := INT_OF_REAL_THM REAL_MIN_LT
hol_thm INT_MIN_MAX := INT_OF_REAL_THM REAL_MIN_MAX
hol_thm INT_MIN_MIN := INT_OF_REAL_THM REAL_MIN_MIN
hol_thm INT_MIN_SYM := INT_OF_REAL_THM REAL_MIN_SYM
hol_thm INT_MUL_2 := INT_OF_REAL_THM REAL_MUL_2
hol_thm INT_MUL_AC := INT_OF_REAL_THM REAL_MUL_AC
hol_thm INT_MUL_ASSOC := INT_OF_REAL_THM REAL_MUL_ASSOC
hol_thm INT_MUL_LID := INT_OF_REAL_THM REAL_MUL_LID
hol_thm INT_MUL_LNEG := INT_OF_REAL_THM REAL_MUL_LNEG
hol_thm INT_MUL_LZERO := INT_OF_REAL_THM REAL_MUL_LZERO
hol_thm INT_MUL_POS_LE := INT_OF_REAL_THM REAL_MUL_POS_LE
hol_thm INT_MUL_POS_LT := INT_OF_REAL_THM REAL_MUL_POS_LT
hol_thm INT_MUL_RID := INT_OF_REAL_THM REAL_MUL_RID
hol_thm INT_MUL_RNEG := INT_OF_REAL_THM REAL_MUL_RNEG
hol_thm INT_MUL_RZERO := INT_OF_REAL_THM REAL_MUL_RZERO
hol_thm INT_MUL_SYM := INT_OF_REAL_THM REAL_MUL_SYM
hol_thm INT_NEG_0 := INT_OF_REAL_THM REAL_NEG_0
hol_thm INT_NEG_ADD := INT_OF_REAL_THM REAL_NEG_ADD
hol_thm INT_NEG_EQ := INT_OF_REAL_THM REAL_NEG_EQ
hol_thm INT_NEG_EQ_0 := INT_OF_REAL_THM REAL_NEG_EQ_0
hol_thm INT_NEG_GE0 := INT_OF_REAL_THM REAL_NEG_GE0
hol_thm INT_NEG_GT0 := INT_OF_REAL_THM REAL_NEG_GT0
hol_thm INT_NEG_LE0 := INT_OF_REAL_THM REAL_NEG_LE0
hol_thm INT_NEG_LMUL := INT_OF_REAL_THM REAL_NEG_LMUL
hol_thm INT_NEG_LT0 := INT_OF_REAL_THM REAL_NEG_LT0
hol_thm INT_NEG_MINUS1 := INT_OF_REAL_THM REAL_NEG_MINUS1
hol_thm INT_NEG_MUL2 := INT_OF_REAL_THM REAL_NEG_MUL2
hol_thm INT_NEG_NEG := INT_OF_REAL_THM REAL_NEG_NEG
hol_thm INT_NEG_RMUL := INT_OF_REAL_THM REAL_NEG_RMUL
hol_thm INT_NEG_SUB := INT_OF_REAL_THM REAL_NEG_SUB
hol_thm INT_NOT_EQ := INT_OF_REAL_THM REAL_NOT_EQ
hol_thm INT_NOT_LE := INT_OF_REAL_THM REAL_NOT_LE
hol_thm INT_NOT_LT := INT_OF_REAL_THM REAL_NOT_LT
hol_thm INT_OF_NUM_ADD := INT_OF_REAL_THM REAL_OF_NUM_ADD
hol_thm INT_OF_NUM_CLAUSES := INT_OF_REAL_THM REAL_OF_NUM_CLAUSES
hol_thm INT_OF_NUM_EQ := INT_OF_REAL_THM REAL_OF_NUM_EQ
hol_thm INT_OF_NUM_GE := INT_OF_REAL_THM REAL_OF_NUM_GE
hol_thm INT_OF_NUM_GT := INT_OF_REAL_THM REAL_OF_NUM_GT
hol_thm INT_OF_NUM_LE := INT_OF_REAL_THM REAL_OF_NUM_LE
hol_thm INT_OF_NUM_LT := INT_OF_REAL_THM REAL_OF_NUM_LT
hol_thm INT_OF_NUM_MAX := INT_OF_REAL_THM REAL_OF_NUM_MAX
hol_thm INT_OF_NUM_MIN := INT_OF_REAL_THM REAL_OF_NUM_MIN
hol_thm INT_OF_NUM_MOD := INT_OF_REAL_THM REAL_OF_NUM_MOD
hol_thm INT_OF_NUM_MUL := INT_OF_REAL_THM REAL_OF_NUM_MUL
hol_thm INT_OF_NUM_POW := INT_OF_REAL_THM REAL_OF_NUM_POW
hol_thm INT_OF_NUM_SUB := INT_OF_REAL_THM REAL_OF_NUM_SUB
hol_thm INT_OF_NUM_SUB_CASES := INT_OF_REAL_THM REAL_OF_NUM_SUB_CASES
hol_thm INT_OF_NUM_SUC := INT_OF_REAL_THM REAL_OF_NUM_SUC
hol_thm INT_POS := INT_OF_REAL_THM REAL_POS
hol_thm INT_POS_EQ_SQUARE := INT_OF_REAL_THM REAL_POS_EQ_SQUARE
hol_thm INT_POS_NZ := INT_OF_REAL_THM REAL_LT_IMP_NZ
hol_thm INT_POW2_ABS := INT_OF_REAL_THM REAL_POW2_ABS
hol_thm INT_POW_1 := INT_OF_REAL_THM REAL_POW_1
hol_thm INT_POW_1_LE := INT_OF_REAL_THM REAL_POW_1_LE
hol_thm INT_POW_1_LT := INT_OF_REAL_THM REAL_POW_1_LT
hol_thm INT_POW_2 := INT_OF_REAL_THM REAL_POW_2
hol_thm INT_POW_ADD := INT_OF_REAL_THM REAL_POW_ADD
hol_thm INT_POW_EQ := INT_OF_REAL_THM REAL_POW_EQ
hol_thm INT_POW_EQ_0 := INT_OF_REAL_THM REAL_POW_EQ_0
hol_thm INT_POW_EQ_1 := INT_OF_REAL_THM REAL_POW_EQ_1
hol_thm INT_POW_EQ_1_IMP := INT_OF_REAL_THM REAL_POW_EQ_1_IMP
hol_thm INT_POW_EQ_ABS := INT_OF_REAL_THM REAL_POW_EQ_ABS
hol_thm INT_POW_EQ_EQ := INT_OF_REAL_THM REAL_POW_EQ_EQ
hol_thm INT_POW_EQ_ODD := INT_OF_REAL_THM REAL_POW_EQ_ODD
hol_thm INT_POW_EQ_ODD_EQ := INT_OF_REAL_THM REAL_POW_EQ_ODD_EQ
hol_thm INT_POW_LBOUND := INT_OF_REAL_THM REAL_POW_LBOUND
hol_thm INT_POW_LE := INT_OF_REAL_THM REAL_POW_LE
hol_thm INT_POW_LE2 := INT_OF_REAL_THM REAL_POW_LE2
hol_thm INT_POW_LE2_ODD := INT_OF_REAL_THM REAL_POW_LE2_ODD
hol_thm INT_POW_LE2_ODD_EQ := INT_OF_REAL_THM REAL_POW_LE2_ODD_EQ
hol_thm INT_POW_LE2_REV := INT_OF_REAL_THM REAL_POW_LE2_REV
hol_thm INT_POW_LE_1 := INT_OF_REAL_THM REAL_POW_LE_1
hol_thm INT_POW_LT := INT_OF_REAL_THM REAL_POW_LT
hol_thm INT_POW_LT2 := INT_OF_REAL_THM REAL_POW_LT2
hol_thm INT_POW_LT2_ODD := INT_OF_REAL_THM REAL_POW_LT2_ODD
hol_thm INT_POW_LT2_ODD_EQ := INT_OF_REAL_THM REAL_POW_LT2_ODD_EQ
hol_thm INT_POW_LT2_REV := INT_OF_REAL_THM REAL_POW_LT2_REV
hol_thm INT_POW_LT_1 := INT_OF_REAL_THM REAL_POW_LT_1
hol_thm INT_POW_MONO := INT_OF_REAL_THM REAL_POW_MONO
hol_thm INT_POW_MONO_LT := INT_OF_REAL_THM REAL_POW_MONO_LT
hol_thm INT_POW_MUL := INT_OF_REAL_THM REAL_POW_MUL
hol_thm INT_POW_NEG := INT_OF_REAL_THM REAL_POW_NEG
hol_thm INT_POW_NZ := INT_OF_REAL_THM REAL_POW_NZ
hol_thm INT_POW_ONE := INT_OF_REAL_THM REAL_POW_ONE
hol_thm INT_POW_POW := INT_OF_REAL_THM REAL_POW_POW
hol_thm INT_POW_ZERO := INT_OF_REAL_THM REAL_POW_ZERO
hol_thm INT_RNEG_UNIQ := INT_OF_REAL_THM REAL_RNEG_UNIQ
hol_thm INT_SGN := INT_OF_REAL_THM real_sgn
hol_thm INT_SGNS_EQ := INT_OF_REAL_THM REAL_SGNS_EQ
hol_thm INT_SGNS_EQ_ALT := INT_OF_REAL_THM REAL_SGNS_EQ_ALT
hol_thm INT_SGN_0 := INT_OF_REAL_THM REAL_SGN_0
hol_thm INT_SGN_ABS := INT_OF_REAL_THM REAL_SGN_ABS
hol_thm INT_SGN_ABS_ALT := INT_OF_REAL_THM REAL_SGN_ABS_ALT
hol_thm INT_SGN_CASES := INT_OF_REAL_THM REAL_SGN_CASES
hol_thm INT_SGN_EQ := INT_OF_REAL_THM REAL_SGN_EQ
hol_thm INT_SGN_EQ_INEQ := INT_OF_REAL_THM REAL_SGN_EQ_INEQ
hol_thm INT_SGN_INEQS := INT_OF_REAL_THM REAL_SGN_INEQS
hol_thm INT_SGN_INT_SGN := INT_OF_REAL_THM REAL_SGN_REAL_SGN
hol_thm INT_SGN_MUL := INT_OF_REAL_THM REAL_SGN_MUL
hol_thm INT_SGN_NEG := INT_OF_REAL_THM REAL_SGN_NEG
hol_thm INT_SGN_POW := INT_OF_REAL_THM REAL_SGN_POW
hol_thm INT_SGN_POW_2 := INT_OF_REAL_THM REAL_SGN_POW_2
hol_thm INT_SOS_EQ_0 := INT_OF_REAL_THM REAL_SOS_EQ_0
hol_thm INT_SUB_0 := INT_OF_REAL_THM REAL_SUB_0
hol_thm INT_SUB_ABS := INT_OF_REAL_THM REAL_SUB_ABS
hol_thm INT_SUB_ADD := INT_OF_REAL_THM REAL_SUB_ADD
hol_thm INT_SUB_ADD2 := INT_OF_REAL_THM REAL_SUB_ADD2
hol_thm INT_SUB_LDISTRIB := INT_OF_REAL_THM REAL_SUB_LDISTRIB
hol_thm INT_SUB_LE := INT_OF_REAL_THM REAL_SUB_LE
hol_thm INT_SUB_LNEG := INT_OF_REAL_THM REAL_SUB_LNEG
hol_thm INT_SUB_LT := INT_OF_REAL_THM REAL_SUB_LT
hol_thm INT_SUB_LZERO := INT_OF_REAL_THM REAL_SUB_LZERO
hol_thm INT_SUB_NEG2 := INT_OF_REAL_THM REAL_SUB_NEG2
hol_thm INT_SUB_RDISTRIB := INT_OF_REAL_THM REAL_SUB_RDISTRIB
hol_thm INT_SUB_REFL := INT_OF_REAL_THM REAL_SUB_REFL
hol_thm INT_SUB_RNEG := INT_OF_REAL_THM REAL_SUB_RNEG
hol_thm INT_SUB_RZERO := INT_OF_REAL_THM REAL_SUB_RZERO
hol_thm INT_SUB_SUB := INT_OF_REAL_THM REAL_SUB_SUB
hol_thm INT_SUB_SUB2 := INT_OF_REAL_THM REAL_SUB_SUB2
hol_thm INT_SUB_TRIANGLE := INT_OF_REAL_THM REAL_SUB_TRIANGLE

hol_thm INT_WLOG_LE := prove
 (hol!`(!x y:int. P x y <=> P y x) /\ (!x y. x <= y ==> P x y) ==> !x y. P x y`,
  MESON_TAC [INT_LE_TOTAL])

hol_thm INT_WLOG_LT := prove
 (hol!`(!x:int. P x x) /\ (!x y. P x y <=> P y x) /\ (!x y. x < y ==> P x y)
   ==> !x y. P x y`,
  MESON_TAC [INT_LT_TOTAL])

hol_thm INT_WLOG_LE_3 := prove
 (hol!`!P. (!x y z. P x y z ==> P y x z /\ P x z y) /\
       (!x y z:int. x <= y /\ y <= z ==> P x y z)
       ==> !x y z. P x y z`,
  SMT_TAC [INT_LE_TOTAL])

/-! ### More useful "image" theorems. -/

hol_thm INT_FORALL_POS := prove
 (hol!`!P. (!n. P(&n)) <=> (!i:int. &0 <= i ==> P(i))`,
  GEN_TAC THEN EQ_TAC THEN DISCH_TAC THEN GEN_TAC THENL
   [DISJ_CASES_THEN (CHOOSE_THEN SUBST1_TAC) (SPEC hol!`i:int` INT_IMAGE) THEN
    ASM_REWRITE_TAC [INT_LE_RNEG, INT_ADD_LID, INT_OF_NUM_LE, LE] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC [INT_NEG_0],
    FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC [INT_OF_NUM_LE, LE_0]])

hol_thm INT_EXISTS_POS := prove
 (hol!`!P. (?n. P(&n)) <=> (?i:int. &0 <= i /\ P(i))`,
  GEN_TAC THEN GEN_REWRITE_TAC I [TAUT hol!`(p <=> q) <=> (~p <=> ~q)`] THEN
  REWRITE_TAC [NOT_EXISTS_THM, INT_FORALL_POS] THEN MESON_TAC [])

hol_thm INT_FORALL_ABS := prove
 (hol!`!P. (!n. P(&n)) <=> (!x:int. P(abs x))`,
  REWRITE_TAC [INT_FORALL_POS] THEN MESON_TAC [INT_ABS_POS, INT_ABS_REFL])

hol_thm INT_EXISTS_ABS := prove
 (hol!`!P. (?n. P(&n)) <=> (?x:int. P(abs x))`,
  GEN_TAC THEN GEN_REWRITE_TAC I [TAUT hol!`(p <=> q) <=> (~p <=> ~q)`] THEN
  REWRITE_TAC [NOT_EXISTS_THM, INT_FORALL_ABS] THEN MESON_TAC [])

/-! ### A few "pseudo definitions". -/

hol_thm INT_POW := prove
 (hol!`(x pow 0 = &1) /\
   (!n. x pow (SUC n) = x * x pow n)`,
  (do REWRITE_TAC ((← CONJUNCTS real_pow).map fun th => INT_OF_REAL_THM th)))

hol_thm INT_ABS := prove
 (hol!`!x. abs(x) = if &0 <= x then x else --x`,
  GEN_TAC THEN MP_TAC (INT_OF_REAL_THM (SPEC hol!`x:real` real_abs)) THEN
  COND_CASES_TAC THEN REWRITE_TAC [int_eq])

hol_thm INT_GE := prove
 (hol!`!x y. x >= y <=> y <= x`,
  REWRITE_TAC [int_ge, int_le, real_ge])

hol_thm INT_GT := prove
 (hol!`!x y. x > y <=> y < x`,
  REWRITE_TAC [int_gt, int_lt, real_gt])

hol_thm INT_LT := prove
 (hol!`!x y. x < y <=> ~(y <= x)`,
  REWRITE_TAC [int_lt, int_le, real_lt])

/-! ### An initial bootstrapping procedure for the integers, enhanced later. -/

hol_step do
  freeze_net "INT_ARITH.atom_CONV" [prove
      (hol!`(~(x:int <= y) <=> y + &1 <= x) /\
        (~(x < y) <=> y <= x) /\
        (~(x = y) <=> x + &1 <= y \/ y + &1 <= x) /\
        (x < y <=> x + &1 <= y)`,
       REWRITE_TAC [INT_NOT_LE, INT_NOT_LT, INT_NOT_EQ, INT_LT_DISCRETE])]
  freeze_net "INT_ARITH.bub_CONV"
   [int_eq, int_le, int_lt, int_ge, int_gt,
    int_of_num_th, int_neg_th, int_add_th, int_mul_th,
    int_sub_th, int_pow_th, int_abs_th, int_max_th, int_min_th]
  freeze_net "INT_ARITH.gt_ge" [INT_GT, INT_GE]
hol_thm INT_ARITH.pth := TAUT hol!`~ ~p <=> p`

namespace INT_ARITH

def NNF_NORM_CONV : Conv := do
  let base_CONV ← TRY_CONV (FROZEN_REWRITE_CONV "INT_ARITH.atom_CONV" I) THENC
    FROZEN_REWRITE_CONV "INT_ARITH.bub_CONV" TOP_SWEEP_CONV
  GEN_NNF_CONV false (base_CONV, fun t => return (← base_CONV t, ← base_CONV (← mk_neg t)))

/-- The steps before the arithmetic, up to the elimination of conditionals -/
def init_CONV : Conv :=
  TOP_DEPTH_CONV BETA_CONV THENC
  PRESIMP_CONV THENC
  FROZEN_REWRITE_CONV "INT_ARITH.gt_ge" DEPTH_CONV THENC
  NNF_CONV THENC DEPTH_BINOP_CONV hol!`(\/)` CONDS_ELIM_CONV

/-- `|- tm` by a refutation over the reals, after the given conversion for the negation -/
def refute (init_CONV : Conv) (tm : Term) : HolM Thm := do
  let th0 ← INST [(tm, Term.var "p" .bool)] INT_ARITH.pth
  let th1 ← (← init_CONV) (← mk_neg tm)
  let th2 ← REAL_ARITH (mk_neg (← rand (concl th1)))
  EQ_MP th0 (EQ_MP (AP_TERM (Term.const "~" (.fn .bool .bool)) (SYM th1)) th2)

end INT_ARITH

/-- The first version: `INT_ARITH` until it is defined again in `Int_num.lean` -/
def INT_ARITH.basic (tm : HolM Term) : HolM Thm := do
  INT_ARITH.refute (INT_ARITH.init_CONV THENC INT_ARITH.NNF_NORM_CONV) (← tm)

/-- `GEN_ASM_ARITH_TAC` for the integers, with a given `INT_ARITH_TAC` -/
def INT_ARITH.ASM (tac : Tactic) : Tactic :=
  GEN_ASM_ARITH_TAC (return IntSyntax.int) ["=", "int_lt", "int_le", "int_gt", "int_ge"]
   ["int_add", "int_sub", "int_mul", "int_neg", "int_abs", "int_max",
    "int_min", "int_pow", "int_of_num"]
   tac

def INT_ARITH_TAC.basic : Tactic := CONV_TAC (fun tm => EQT_INTRO (INT_ARITH.basic tm) : TermConv)

def ASM_INT_ARITH_TAC.basic : Tactic := INT_ARITH.ASM INT_ARITH_TAC.basic

local notation "INT_ARITH" => INT_ARITH.basic
local notation "INT_ARITH_TAC" => INT_ARITH_TAC.basic
local notation "ASM_INT_ARITH_TAC" => ASM_INT_ARITH_TAC.basic

/-! ### Some pseudo-definitions. -/

hol_thm INT_SUB := INT_ARITH hol!`!x y. x - y = x + --y`

hol_thm INT_MAX := INT_ARITH hol!`!x y. max x y = if x <= y then y else x`

hol_thm INT_MIN := INT_ARITH hol!`!x y. min x y = if x <= y then x else y`

/-! ### Additional useful lemmas. -/

hol_thm INT_OF_NUM_EXISTS := prove
 (hol!`!x:int. (?n. x = &n) <=> &0 <= x`,
  GEN_TAC THEN EQ_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC [INT_POS] THEN
  MP_TAC (ISPEC hol!`x:int` INT_IMAGE) THEN
  REWRITE_TAC [OR_EXISTS_THM] THEN MATCH_MP_TAC MONO_EXISTS THEN
  ASM_INT_ARITH_TAC)

hol_thm INT_LE_DISCRETE := INT_ARITH hol!`!x y:int. x <= y <=> x < y + &1`

hol_thm INT_LE_TRANS_LE := prove
 (hol!`!x y:int. x <= y <=> (!z. y <= z ==> x <= z)`,
  MESON_TAC [INT_LE_TRANS, INT_LE_REFL])

hol_thm INT_LE_TRANS_LT := prove
 (hol!`!x y:int. x <= y <=> (!z. y < z ==> x < z)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL [INT_ARITH_TAC, ALL_TAC] THEN
  DISCH_THEN (MP_TAC ∘ SPEC hol!`y + &1:int`) THEN INT_ARITH_TAC)

hol_thm INT_MUL_EQ_1 := prove
 (hol!`!x y:int. x * y = &1 <=> x = &1 /\ y = &1 \/ x = --(&1) /\ y = --(&1)`,
  REPEAT GEN_TAC THEN
  MP_TAC (ISPEC hol!`x:int` INT_IMAGE) THEN
  MP_TAC (ISPEC hol!`y:int` INT_IMAGE) THEN
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC [INT_MUL_LNEG, INT_MUL_RNEG, INT_NEG_NEG,
     INT_ARITH hol!`~(--(&n:int) = &1)`, INT_OF_NUM_MUL,
     INT_ARITH hol!`~(&n:int = -- &1)`, INT_OF_NUM_EQ, INT_NEG_EQ] THEN
  REWRITE_TAC [MULT_EQ_1])

hol_thm INT_ABS_MUL_1 := prove
 (hol!`!x y. abs(x * y) = &1 <=> abs(x) = &1 /\ abs(y) = &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC [INT_ABS_MUL] THEN
  MP_TAC (SPEC hol!`y:int` INT_ABS_POS) THEN SPEC_TAC (hol!`abs(y)`, hol!`b:int`) THEN
  MP_TAC (SPEC hol!`x:int` INT_ABS_POS) THEN SPEC_TAC (hol!`abs(x)`, hol!`a:int`) THEN
  REWRITE_TAC [GSYM INT_FORALL_POS, INT_OF_NUM_MUL, INT_OF_NUM_EQ, MULT_EQ_1])

hol_thm INT_WOP := prove
 (hol!`(?x. &0 <= x /\ P x) <=>
   (?x. &0 <= x /\ P x /\ !y. &0 <= y /\ P y ==> x <= y)`,
  ONCE_REWRITE_TAC [MESON [] hol!`(?x. P x /\ Q x) <=> ~(!x. P x ==> ~Q x)`] THEN
  REWRITE_TAC [IMP_CONJ, GSYM INT_FORALL_POS, INT_OF_NUM_LE] THEN
  REWRITE_TAC [NOT_FORALL_THM] THEN GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  REWRITE_TAC [GSYM NOT_LE, CONTRAPOS_THM])

/-! ### Archimedian property for the integers. -/

hol_thm INT_ARCH := prove
 (hol!`!x d. ~(d = &0) ==> ?c. x < c * d`,
  SUBGOAL_THEN hol!`!x. &0 <= x ==> ?n. x <= &n` ASSUME_TAC THENL
   [REWRITE_TAC [GSYM INT_FORALL_POS, INT_OF_NUM_LE] THEN MESON_TAC [LE_REFL],
    ALL_TAC] THEN
  SUBGOAL_THEN hol!`!x. ?n. x <= &n` ASSUME_TAC THENL
   [ASM_MESON_TAC [INT_LE_TOTAL], ALL_TAC] THEN
  SUBGOAL_THEN hol!`!x d. &0 < d ==> ?c. x < c * d` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC [INT_LT_DISCRETE, INT_ADD_LID] THEN
    ASM_MESON_TAC [INT_POS, INT_LE_LMUL, INT_ARITH
        hol!`x + &1 <= &n /\ &n * &1 <= &n * d ==> x + &1 <= &n * d`],
    ALL_TAC] THEN
  SUBGOAL_THEN hol!`!x d. ~(d = &0) ==> ?c. x < c * d` ASSUME_TAC THENL
   [ASM_MESON_TAC [INT_ARITH hol!`--x * y = x * --y`,
                  INT_ARITH hol!`~(d = &0) ==> &0 < d \/ &0 < --d`],
    ALL_TAC] THEN
  ASM_MESON_TAC [INT_ARITH hol!`--x * y = x * --y`,
                INT_ARITH hol!`~(d = &0) ==> &0 < d \/ &0 < --d`])

/-! ### Definitions of ("Euclidean") integer division and remainder. -/

hol_thm INT_DIVMOD_EXIST_0 := prove
 (hol!`!m n:int. ?q r. if n = &0 then q = &0 /\ r = m
                   else &0 <= r /\ r < abs(n) /\ m = q * n + r`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC hol!`n = &0` THEN
  ASM_REWRITE_TAC [RIGHT_EXISTS_AND_THM, EXISTS_REFL] THEN
  GEN_REWRITE_TAC I [SWAP_EXISTS_THM] THEN
  SUBGOAL_THEN hol!`?r. &0 <= r /\ ?q:int. m = n * q + r` MP_TAC THENL
   [FIRST_ASSUM (MP_TAC ∘ SPEC hol!`--m:int` ∘ MATCH_MP INT_ARCH) THEN
    DISCH_THEN (X_CHOOSE_TAC hol!`s:int`) THEN
    EXISTS_TAC hol!`m + s * n:int` THEN CONJ_TAC THENL
     [ASM_INT_ARITH_TAC, EXISTS_TAC hol!`--s:int` THEN INT_ARITH_TAC],
    GEN_REWRITE_TAC LAND_CONV [INT_WOP] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC hol!`r:int` THEN
    REWRITE_TAC [LEFT_AND_EXISTS_THM, RIGHT_AND_EXISTS_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC hol!`q:int` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM (MP_TAC ∘ SPEC hol!`r - abs n`) THEN
    REWRITE_TAC [LEFT_IMP_EXISTS_THM] THEN
    DISCH_THEN (MP_TAC ∘ SPEC hol!`if &0 <= n then q + &1 else q - &1`) THEN
    ASM_INT_ARITH_TAC])

hol_step parse_as_infix ("div", (22, "left"))

hol_step parse_as_infix ("rem", (22, "left"))

hol_thm INT_DIVISION_0 := new_specification ["div", "rem"]
  (REWRITE_RULE [SKOLEM_THM] INT_DIVMOD_EXIST_0)

hol_thm INT_DIVISION := prove
 (hol!`!m n. ~(n = &0)
         ==> m = m div n * n + m rem n /\ &0 <= m rem n /\ m rem n < abs n`,
  MESON_TAC [INT_DIVISION_0])

hol_thm INT_DIVISION_SIMP := prove
 (hol!`!m n. m div n * n + m rem n = m`,
  MP_TAC INT_DIVISION_0 THEN REPEAT (MATCH_MP_TAC MONO_FORALL THEN GEN_TAC) THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC [] THEN CONV_TAC INT_ARITH)

hol_thm INT_REM_POS := prove
 (hol!`!a b. ~(b = &0) ==> &0 <= a rem b`,
  MESON_TAC [INT_DIVISION])

hol_thm INT_DIV_0 := prove
 (hol!`!m. m div &0 = &0`,
  MESON_TAC [INT_DIVISION_0])

hol_thm INT_REM_0 := prove
 (hol!`!m. m rem &0 = m`,
  MESON_TAC [INT_DIVISION_0])

hol_thm INT_REM_POS_EQ := prove
 (hol!`!m n. &0 <= m rem n <=> n = &0 ==> &0 <= m`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC hol!`n:int = &0` THEN
  ASM_SIMP_TAC [INT_REM_0, INT_REM_POS])

hol_thm INT_REM_DIV := prove
 (hol!`!m n. m rem n = m - m div n * n`,
  REWRITE_TAC [INT_ARITH hol!`a:int = b - c <=> c + a = b`] THEN
  REWRITE_TAC [INT_DIVISION_SIMP])

hol_thm INT_LT_REM := prove
 (hol!`!x n. &0 < n ==> x rem n < n`,
  MESON_TAC [INT_DIVISION, INT_LT_REFL, INT_ARITH hol!`&0:int < n ==> abs n = n`])

hol_thm INT_LT_REM_EQ := prove
 (hol!`!m n. m rem n < n <=> &0 < n \/ n = &0 /\ m < &0`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC hol!`n:int = &0` THEN
  ASM_SIMP_TAC [INT_REM_0, INT_LT_REFL] THEN
  EQ_TAC THEN REWRITE_TAC [INT_LT_REM] THEN
  MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] INT_LET_TRANS) THEN
  ASM_SIMP_TAC [INT_REM_POS])

/-! ### Arithmetic operations on integers. Essentially a clone of stuff for reals
in the file "calc_int.ml", except for div and rem, which are more like N. -/

/-! Upstream makes all five relations in one phrase. -/

open IntSyntax
open CalcInt

hol_step do
  let pths_le ← (CONJUNCTS ∘ prove)
   (hol!`(--(&m) <= &n <=> T) /\
     (&m <= &n <=> m <= n) /\
     (--(&m) <= --(&n) <=> n <= m) /\
     (&m <= --(&n) <=> (m = 0) /\ (n = 0))`,
    REWRITE_TAC [INT_LE_NEG2] THEN
    REWRITE_TAC [INT_LE_LNEG, INT_LE_RNEG] THEN
    REWRITE_TAC [INT_OF_NUM_ADD, INT_OF_NUM_LE, LE_0] THEN
    REWRITE_TAC [LE, ADD_EQ_0])
  freeze3 "INT_LE_CONV" pths_le
  let pths_lt ← (CONJUNCTS ∘ prove)
   (hol!`(&m < --(&n) <=> F) /\
     (&m < &n <=> m < n) /\
     (--(&m) < --(&n) <=> n < m) /\
     (--(&m) < &n <=> ~((m = 0) /\ (n = 0)))`,
    REWRITE_TAC (pths_le ++ [GSYM NOT_LE, INT_LT]) THEN
    CONV_TAC TAUT)
  freeze3 "INT_LT_CONV" pths_lt
  let pths_ge ← (CONJUNCTS ∘ prove)
   (hol!`(&m >= --(&n) <=> T) /\
     (&m >= &n <=> n <= m) /\
     (--(&m) >= --(&n) <=> m <= n) /\
     (--(&m) >= &n <=> (m = 0) /\ (n = 0))`,
    REWRITE_TAC (pths_le ++ [INT_GE]) THEN
    CONV_TAC TAUT)
  freeze3 "INT_GE_CONV" pths_ge
  let pths_gt ← (CONJUNCTS ∘ prove)
   (hol!`(--(&m) > &n <=> F) /\
     (&m > &n <=> n < m) /\
     (--(&m) > --(&n) <=> m < n) /\
     (&m > --(&n) <=> ~((m = 0) /\ (n = 0)))`,
    REWRITE_TAC (pths_lt ++ [INT_GT]) THEN
    CONV_TAC TAUT)
  freeze3 "INT_GT_CONV" pths_gt
  let pths_eq ← (CONJUNCTS ∘ prove)
   (hol!`((&m = &n) <=> (m = n)) /\
     ((--(&m) = --(&n)) <=> (m = n)) /\
     ((--(&m) = &n) <=> (m = 0) /\ (n = 0)) /\
     ((&m = --(&n)) <=> (m = 0) /\ (n = 0))`,
    REWRITE_TAC [GSYM INT_LE_ANTISYM, GSYM LE_ANTISYM] THEN
    REWRITE_TAC (pths_le ++ [LE, LE_0]) THEN
    CONV_TAC TAUT)
  let [pth_eq1a, pth_eq1b, pth_eq2a, pth_eq2b] := pths_eq | failwith "Match_failure"
  freeze_net "INT_EQ_CONV.1" [pth_eq1a, pth_eq1b]
  freeze_net "INT_EQ_CONV.2" [pth_eq2a, pth_eq2b]

def INT_LE_CONV : TermConv := fun tm => do
  (← REL_CONV "INT_LE_CONV" NUM_LE_CONV NUM2_EQ_CONV) tm
def INT_LT_CONV : TermConv := fun tm => do
  (← REL_CONV "INT_LT_CONV" NUM_LT_CONV NUM2_NE_CONV) tm
def INT_GE_CONV : TermConv := fun tm => do
  (← REL_CONV "INT_GE_CONV" NUM_LE_CONV NUM2_EQ_CONV) tm
def INT_GT_CONV : TermConv := fun tm => do
  (← REL_CONV "INT_GT_CONV" NUM_LT_CONV NUM2_NE_CONV) tm
def INT_EQ_CONV : TermConv := fun tm => do
  (← FIRST_CONV
   [FROZEN_REWRITE_CONV "INT_EQ_CONV.1" I THENC NUM_EQ_CONV,
    FROZEN_REWRITE_CONV "INT_EQ_CONV.2" I THENC NUM2_EQ_CONV]) tm

hol_step freeze_net "INT_NEG_CONV" [prove
   (hol!`(--(&0) = &0) /\
     (--(--(&x)) = &x)`,
    REWRITE_TAC [INT_NEG_NEG, INT_NEG_0])]

def INT_NEG_CONV : TermConv := fun tm => do
  (← FROZEN_REWRITE_CONV "INT_NEG_CONV" I) tm

hol_step do
  let pth0 ← prove
   (hol!`(&0 * &x = &0) /\
     (&0 * --(&x) = &0) /\
     (&x * &0 = &0) /\
     (--(&x) * &0 = &0)`,
    REWRITE_TAC [INT_MUL_LZERO, INT_MUL_RZERO])
  let (pth1, pth2) ← (CONJ_PAIR ∘ prove)
   (hol!`((&m * &n = &(m * n)) /\
      (--(&m) * --(&n) = &(m * n))) /\
     ((--(&m) * &n = --(&(m * n))) /\
      (&m * --(&n) = --(&(m * n))))`,
    REWRITE_TAC [INT_MUL_LNEG, INT_MUL_RNEG, INT_NEG_NEG] THEN
    REWRITE_TAC [INT_OF_NUM_MUL])
  freeze_net "INT_MUL_CONV.0" [pth0]
  freeze_net "INT_MUL_CONV.1" [pth1]
  freeze_net "INT_MUL_CONV.2" [pth2]

def INT_MUL_CONV : TermConv := fun tm => do
  (← FIRST_CONV
   [FROZEN_REWRITE_CONV "INT_MUL_CONV.0" I,
    FROZEN_REWRITE_CONV "INT_MUL_CONV.1" I THENC RAND_CONV NUM_MULT_CONV,
    FROZEN_REWRITE_CONV "INT_MUL_CONV.2" I THENC RAND_CONV (RAND_CONV NUM_MULT_CONV)]) tm

hol_step freeze_net "INT_ADD_CONV" [prove
   (hol!`(--(&m) + &m = &0) /\
     (&m + --(&m) = &0)`,
    REWRITE_TAC [INT_ADD_LINV, INT_ADD_RINV])]
hol_step do
  let pths ← (CONJUNCTS ∘ prove)
   (hol!`(--(&m) + --(&n) = --(&(m + n))) /\
     (--(&m) + &(m + n) = &n) /\
     (--(&(m + n)) + &m = --(&n)) /\
     (&(m + n) + --(&m) = &n) /\
     (&m + --(&(m + n)) = --(&n)) /\
     (&m + &n = &(m + n))`,
    REWRITE_TAC [GSYM INT_OF_NUM_ADD, INT_NEG_ADD] THEN
    REWRITE_TAC [INT_ADD_ASSOC, INT_ADD_LINV, INT_ADD_LID] THEN
    REWRITE_TAC [INT_ADD_RINV, INT_ADD_LID] THEN
    ONCE_REWRITE_TAC [INT_ADD_SYM] THEN
    REWRITE_TAC [INT_ADD_ASSOC, INT_ADD_LINV, INT_ADD_LID] THEN
    REWRITE_TAC [INT_ADD_RINV, INT_ADD_LID])
  save_table "INT_ADD_CONV" pths.toArray

def INT_ADD_CONV : TermConv := fun tm => do
  (← FROZEN_REWRITE_CONV "INT_ADD_CONV" I ORELSEC
    ADD_CONV "INT_ADD_CONV" neg_tm amp_tm add_tm is_intconst) tm

hol_step freeze_net "INT_SUB_CONV" [INT_SUB]

def INT_SUB_CONV : TermConv := fun tm => do
  (← FROZEN_REWRITE_CONV "INT_SUB_CONV" I THENC
  TRY_CONV (RAND_CONV INT_NEG_CONV) THENC
  INT_ADD_CONV) tm

hol_step do
  let (pth1, pth2) ← (CONJ_PAIR ∘ prove)
   (hol!`(&x pow n = &(x EXP n)) /\
     ((--(&x)) pow n = if EVEN n then &(x EXP n) else --(&(x EXP n)))`,
    REWRITE_TAC [INT_OF_NUM_POW, INT_POW_NEG])
  let tth ← prove
   (hol!`((if T then x:int else y) = x) /\ ((if F then x:int else y) = y)`,
    REWRITE_TAC [])
  freeze_net "INT_POW_CONV.1" [pth1]
  freeze_net "INT_POW_CONV.2" [pth2]
  freeze_net "INT_POW_CONV.3" [tth]

def INT_POW_CONV : TermConv := fun tm => do
  (← (FROZEN_REWRITE_CONV "INT_POW_CONV.1" I THENC RAND_CONV NUM_EXP_CONV) ORELSEC
  (FROZEN_REWRITE_CONV "INT_POW_CONV.2" I THENC
   RATOR_CONV (RATOR_CONV (RAND_CONV NUM_EVEN_CONV)) THENC
   FROZEN_REWRITE_CONV "INT_POW_CONV.3" I THENC
   (fun tm => do
     if (← rator tm) == neg_tm then (← RAND_CONV (RAND_CONV NUM_EXP_CONV)) tm
     else (← RAND_CONV NUM_EXP_CONV) tm : TermConv))) tm

hol_step freeze_net "INT_ABS_CONV" [prove
   (hol!`(abs(--(&x)) = &x) /\
     (abs(&x) = &x)`,
    REWRITE_TAC [INT_ABS_NEG, INT_ABS_NUM])]

def INT_ABS_CONV : TermConv := fun tm => do
  (← FROZEN_REWRITE_CONV "INT_ABS_CONV" I) tm

def INT_MAX_CONV : TermConv := fun tm => do
  (← REWR_CONV INT_MAX THENC
  RATOR_CONV (RATOR_CONV (RAND_CONV INT_LE_CONV)) THENC
  FROZEN_REWRITE_CONV "COND_CLAUSES" I) tm

def INT_MIN_CONV : TermConv := fun tm => do
  (← REWR_CONV INT_MIN THENC
  RATOR_CONV (RATOR_CONV (RAND_CONV INT_LE_CONV)) THENC
  FROZEN_REWRITE_CONV "COND_CLAUSES" I) tm

hol_step freeze_net "INT_SGN_CONV" [INT_SGN]

def INT_SGN_CONV : TermConv := fun tm => do
  (← FROZEN_REWRITE_CONV "INT_SGN_CONV" I THENC
  RATOR_CONV (LAND_CONV INT_LT_CONV) THENC
  (FROZEN_REWRITE_CONV "COND_CLAUSES.1" I ORELSEC
   (FROZEN_REWRITE_CONV "COND_CLAUSES.2" I THENC
    RATOR_CONV (LAND_CONV INT_LT_CONV) THENC
    FROZEN_REWRITE_CONV "COND_CLAUSES" I))) tm

/-! ### Instantiate the normalizer. -/

hol_step do
  let sth ← prove
   (hol!`(!x y z. x + (y + z) = (x + y) + z) /\
     (!x y. x + y = y + x) /\
     (!x. &0 + x = x) /\
     (!x y z. x * (y * z) = (x * y) * z) /\
     (!x y. x * y = y * x) /\
     (!x. &1 * x = x) /\
     (!x. &0 * x = &0) /\
     (!x y z. x * (y + z) = x * y + x * z) /\
     (!x. x pow 0 = &1) /\
     (!x n. x pow (SUC n) = x * x pow n)`,
    REWRITE_TAC [INT_POW] THEN INT_ARITH_TAC)
  let rth ← prove
   (hol!`(!x. --x = --(&1) * x) /\
     (!x y. x - y = x + --(&1) * y)`,
    INT_ARITH_TAC)
  save_table "INT_POLY_CONV" (← Normalizer.thms sth rth)

def INT_POLY_CONV : TermConv := fun tm => do
  Normalizer.lift (← thm_table "INT_POLY_CONV")
    { is_semiring_constant := is_intconst
      SEMIRING_ADD_CONV := INT_ADD_CONV
      SEMIRING_MUL_CONV := INT_MUL_CONV
      SEMIRING_POW_CONV := INT_POW_CONV
      variable_order := fun s t => compare_term s t == .lt } Normalizer.POLYNOMIAL_CONV tm

/-! ### Instantiate the ring and ideal procedures. -/

hol_thm INT_RING.INT_INTEGRAL := prove
   (hol!`(!x. &0 * x = &0) /\
     (!x y z. (x + y = x + z) <=> (y = z)) /\
     (!w x y z. (w * y + x * z = w * z + x * y) <=> (w = x) \/ (y = z))`,
    REWRITE_TAC [MULT_CLAUSES, EQ_ADD_LCANCEL] THEN
    REWRITE_TAC [GSYM INT_OF_NUM_EQ,
                GSYM INT_OF_NUM_ADD, GSYM INT_OF_NUM_MUL] THEN
    ONCE_REWRITE_TAC [GSYM INT_SUB_0] THEN
    REWRITE_TAC [GSYM INT_ENTIRE] THEN INT_ARITH_TAC)

/-- The integers as an instance for `RING` and `ideal_cofactors` -/
def INT_RING.parms : HolM RingParms := do
  let nop_tm : Term := .var "nop" .bool
  return {
    ring_dest_const := dest_intconst
    ring_mk_const := mk_intconst
    RING_EQ_CONV := INT_EQ_CONV
    ring_neg_tm := neg_tm
    ring_add_tm := add_tm
    ring_sub_tm := sub_tm
    ring_inv_tm := nop_tm
    ring_mul_tm := mul_tm
    ring_div_tm := nop_tm
    ring_pow_tm := pow_tm
    RING_INTEGRAL := ← INT_RING.INT_INTEGRAL
    RABINOWITSCH_THM := ← TRUTH
    RING_NORMALIZE_CONV := INT_POLY_CONV }

def INT_RING [BasicConvs] (tm : HolM Term) : HolM Thm := do RING (← INT_RING.parms) tm

def int_ideal_cofactors (tms : List (HolM Term)) (tm : HolM Term) : HolM (List Term) := do
  let tms ← runAll tms
  let tm ← tm
  if (tm :: tms).all fun t => type_of t == int then
    ideal_cofactors (← INT_RING.parms) tms tm
  else failwith "int_ideal_cofactors: not all terms have type :int"

hol_load loadIntRingMl

/-- Load everything up to the normalizer and the ring procedure for integers in `int.ml`. -/
def loadIntRing : HolM Unit := do
  loadCalcRat
  loadIntRingMl

end HOL
