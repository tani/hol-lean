import HOL.Proof.Realax
/-
Calculation with integer-valued reals: `calc_int.ml` of HOL Light (John Harrison, University of
Cambridge Computer Laboratory; copyright University of Cambridge 1998, John Harrison 1998-2007;
see its LICENSE).

Upstream's numbers of type `num` are of the type `Rat` of Lean.
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq

/-! ### Syntax operations on integer constants of type ":real". -/

namespace RealSyntax
def real : Ty := .app "real" []
def num : Ty := .app "num" []
def rr : Ty := .fn real real
def rrr : Ty := .fn real rr
def rrb : Ty := .fn real (.fn real .bool)
/-- `(--)` -/
def neg_tm : Term := .const "real_neg" rr
/-- `(&)` -/
def amp_tm : Term := .const "real_of_num" (.fn num real)
def add_tm : Term := .const "real_add" rrr
def mul_tm : Term := .const "real_mul" rrr
def div_tm : Term := .const "real_div" rrr
end RealSyntax
open RealSyntax

/-- `dest_realintconst`, without exceptions -/
def dest_realintconst? : Term → Option Int
  | .comb (.const "real_of_num" _) n => (dest_numeral? n).map Int.ofNat
  | .comb (.const "real_neg" _) (.comb (.const "real_of_num" _) n) =>
    match dest_numeral? n with
    | some (k + 1) => some (.negSucc k)
    | _ => none
  | _ => none

def is_realintconst (tm : Term) : Bool := (dest_realintconst? tm).isSome

def dest_realintconst (tm : Term) : HolM Rat :=
  match tm with
  | .comb (.const "real_of_num" _) n => return (← dest_numeral n : Nat)
  | .comb (.const "real_neg" _) (.comb (.const "real_of_num" _) n) => do
    let nn ← dest_numeral n
    if nn != 0 then return -(nn : Rat) else failwith "dest_realintconst"
  | _ => failwith "dest_realintconst"

/-- For a fraction this rounds the absolute value down, as `mk_numeral` upstream. -/
def mk_realintconst (x : Rat) : HolM Term := do
  let mk_numconst (n : Rat) : HolM Term := do mk_comb (amp_tm, ← mk_numeral n.floor.toNat)
  if x < 0 then mk_comb (neg_tm, ← mk_numconst (-x)) else mk_numconst x

/-- `rat_of_term`, without exceptions -/
def rat_of_term? (tm : Term) : Option Rat :=
  match tm with
  | .comb (.comb (.const "real_div" _) p) q =>
    match dest_realintconst? p, dest_realintconst? q with
    | some m, some n => if n > 1 && m.gcd n == 1 then some ((m : Rat) / (n : Rat)) else none
    | _, _ => none
  | _ => (dest_realintconst? tm).map fun (n : Int) => (n : Rat)

def is_ratconst (tm : Term) : Bool := (rat_of_term? tm).isSome

def rat_of_term (tm : Term) : HolM Rat :=
  match tm with
  | .comb (.comb (.const "real_div" _) p) q => do
    let m ← dest_realintconst p
    let n ← dest_realintconst q
    if n > 1 && m.num.gcd n.num == 1 then return m / n else failwith "rat_of_term"
  | _ => dest_realintconst tm

def term_of_rat (x : Rat) : HolM Term := do
  let ptm ← mk_realintconst x.num
  if x.den = 1 then return ptm
  else mk_binop div_tm ptm (← mk_realintconst x.den)

/-! ### Some elementary "bootstrapping" lemmas we need below. -/

hol_thm REAL_ADD_AC := prove
 (hol!`(m + n = n + m) /\
   ((m + n) + p = m + (n + p)) /\
   (m + (n + p) = n + (m + p))`,
  MESON_TAC [REAL_ADD_ASSOC, REAL_ADD_SYM])

hol_thm REAL_ADD_RINV := prove
 (hol!`!x. x + --x = &0`,
  MESON_TAC [REAL_ADD_SYM, REAL_ADD_LINV])

hol_thm REAL_EQ_ADD_LCANCEL := prove
 (hol!`!x y z. (x + y = x + z) <=> (y = z)`,
  REPEAT GEN_TAC THEN EQ_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC [] THEN
  POP_ASSUM (MP_TAC ∘ AP_TERM hol!`(+) (--x)`) THEN
  REWRITE_TAC [REAL_ADD_ASSOC, REAL_ADD_LINV, REAL_ADD_LID])

hol_thm REAL_EQ_ADD_RCANCEL := prove
 (hol!`!x y z. (x + z = y + z) <=> (x = y)`,
  MESON_TAC [REAL_ADD_SYM, REAL_EQ_ADD_LCANCEL])

hol_thm REAL_MUL_RZERO := prove
 (hol!`!x. x * &0 = &0`,
  SMT_TAC [REAL_EQ_ADD_RCANCEL, REAL_ADD_LDISTRIB, REAL_ADD_LID])

hol_thm REAL_MUL_LZERO := prove
 (hol!`!x. &0 * x = &0`,
  MESON_TAC [REAL_MUL_SYM, REAL_MUL_RZERO])

hol_thm REAL_NEG_NEG := prove
 (hol!`!x. --(--x) = x`,
  MESON_TAC
   [REAL_EQ_ADD_RCANCEL, REAL_ADD_LINV, REAL_ADD_SYM, REAL_ADD_LINV])

hol_thm REAL_MUL_RNEG := prove
 (hol!`!x y. x * (--y) = -- (x * y)`,
  SMT_TAC [REAL_EQ_ADD_RCANCEL, REAL_ADD_LDISTRIB, REAL_ADD_LINV,
            REAL_MUL_RZERO])

hol_thm REAL_MUL_LNEG := prove
 (hol!`!x y. (--x) * y = -- (x * y)`,
  MESON_TAC [REAL_MUL_SYM, REAL_MUL_RNEG])

hol_thm REAL_NEG_ADD := prove
 (hol!`!x y. --(x + y) = --x + --y`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC (GEN_ALL (Prod.fst <$> EQ_IMP_RULE (SPEC_ALL REAL_EQ_ADD_RCANCEL))) THEN
  EXISTS_TAC hol!`x + y` THEN REWRITE_TAC [REAL_ADD_LINV] THEN
  ONCE_REWRITE_TAC [apply_conv (AC REAL_ADD_AC) hol!`(a + b) + (c + d) = (a + c) + (b + d)`] THEN
  REWRITE_TAC [REAL_ADD_LINV, REAL_ADD_LID])

hol_thm REAL_ADD_RID := prove
 (hol!`!x. x + &0 = x`,
  MESON_TAC [REAL_ADD_SYM, REAL_ADD_LID])

hol_thm REAL_NEG_0 := prove
 (hol!`--(&0) = &0`,
  MESON_TAC [REAL_ADD_LINV, REAL_ADD_RID])

hol_thm REAL_LE_LNEG := prove
 (hol!`!x y. --x <= y <=> &0 <= x + y`,
  REPEAT GEN_TAC THEN EQ_TAC THEN
  DISCH_THEN (MP_TAC ∘ MATCH_MP REAL_LE_LADD_IMP) THENL
   [DISCH_THEN (MP_TAC ∘ SPEC hol!`x:real`) THEN
    REWRITE_TAC [ONCE_REWRITE_RULE [REAL_ADD_SYM] REAL_ADD_LINV],
    DISCH_THEN (MP_TAC ∘ SPEC hol!`--x`) THEN
    REWRITE_TAC [REAL_ADD_LINV, REAL_ADD_ASSOC, REAL_ADD_LID,
        ONCE_REWRITE_RULE [REAL_ADD_SYM] REAL_ADD_LID]])

hol_thm REAL_LE_NEG2 := prove
 (hol!`!x y. --x <= --y <=> y <= x`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (RAND_CONV ∘ LAND_CONV) [GSYM REAL_NEG_NEG] THEN
  REWRITE_TAC [REAL_LE_LNEG] THEN
  AP_TERM_TAC THEN MATCH_ACCEPT_TAC REAL_ADD_SYM)

hol_thm REAL_LE_RNEG := prove
 (hol!`!x y. x <= --y <=> x + y <= &0`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV ∘ LAND_CONV) [GSYM REAL_NEG_NEG] THEN
  REWRITE_TAC [REAL_LE_LNEG, GSYM REAL_NEG_ADD] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_LE_NEG2] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC [GSYM REAL_ADD_LINV] THEN
  REWRITE_TAC [REAL_NEG_ADD, REAL_NEG_NEG] THEN
  MATCH_ACCEPT_TAC REAL_ADD_SYM)

hol_thm REAL_OF_NUM_POW := prove
 (hol!`!x n. (&x) pow n = &(x EXP n)`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC [real_pow, EXP, REAL_OF_NUM_MUL])

hol_thm REAL_POW_NEG := prove
 (hol!`!x n. (--x) pow n = if EVEN n then x pow n else --(x pow n)`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC [real_pow, EVEN] THEN
  ASM_CASES_TAC hol!`EVEN n` THEN
  ASM_REWRITE_TAC [REAL_MUL_RNEG, REAL_MUL_LNEG, REAL_NEG_NEG])

hol_thm REAL_ABS_NUM := prove
 (hol!`!n. abs(&n) = &n`,
  REWRITE_TAC [real_abs, REAL_OF_NUM_LE, LE_0])

hol_thm REAL_ABS_NEG := prove
 (hol!`!x. abs(--x) = abs x`,
  REWRITE_TAC [real_abs, REAL_LE_RNEG, REAL_NEG_NEG, REAL_ADD_LID] THEN
  MESON_TAC [REAL_LE_TOTAL, REAL_LE_ANTISYM, REAL_NEG_0])

/-! ### First, the conversions on integer constants. -/

hol_step do
  let tth ← TAUT hol!`(F /\ F <=> F) /\ (F /\ T <=> F) /\
          (T /\ F <=> F) /\ (T /\ T <=> T)`
  let nth ← TAUT hol!`(~T <=> F) /\ (~F <=> T)`
  freeze_net "NUM2_EQ_CONV" [tth]
  freeze_net "NUM2_NE_CONV" [nth]

namespace CalcInt

def NUM2_EQ_CONV : Conv := BINOP_CONV NUM_EQ_CONV THENC FROZEN_REWRITE_CONV "NUM2_EQ_CONV" I
def NUM2_NE_CONV : Conv := RAND_CONV NUM2_EQ_CONV THENC FROZEN_REWRITE_CONV "NUM2_NE_CONV" I

/-- Store the nets for the clauses 1, 2 with 3, and 4 of a theorem. -/
def freeze3 (name : String) (ths : List Thm) : HolM Unit := do
  let [pth1, pth2a, pth2b, pth3] := ths | failwith "Match_failure"
  freeze_net (name ++ ".1") [pth1]
  freeze_net (name ++ ".2") [pth2a, pth2b]
  freeze_net (name ++ ".3") [pth3]

def REL_CONV (name : String) (c2 c3 : Conv) : Conv := FIRST_CONV
  [FROZEN_REWRITE_CONV (name ++ ".1") I,
   FROZEN_REWRITE_CONV (name ++ ".2") I THENC c2,
   FROZEN_REWRITE_CONV (name ++ ".3") I THENC c3]

end CalcInt
open CalcInt

/-! Upstream makes all five relations in one phrase. -/

hol_step do
  let pths_le ← (CONJUNCTS ∘ prove)
   (hol!`(--(&m) <= &n <=> T) /\
     (&m <= &n <=> m <= n) /\
     (--(&m) <= --(&n) <=> n <= m) /\
     (&m <= --(&n) <=> (m = 0) /\ (n = 0))`,
    REWRITE_TAC [REAL_LE_NEG2] THEN
    REWRITE_TAC [REAL_LE_LNEG, REAL_LE_RNEG] THEN
    REWRITE_TAC [REAL_OF_NUM_ADD, REAL_OF_NUM_LE, LE_0] THEN
    REWRITE_TAC [LE, ADD_EQ_0])
  freeze3 "REAL_INT_LE_CONV" pths_le
  let pths_lt ← (CONJUNCTS ∘ prove)
   (hol!`(&m < --(&n) <=> F) /\
     (&m < &n <=> m < n) /\
     (--(&m) < --(&n) <=> n < m) /\
     (--(&m) < &n <=> ~((m = 0) /\ (n = 0)))`,
    REWRITE_TAC (pths_le ++ [GSYM NOT_LE, real_lt]) THEN
    CONV_TAC TAUT)
  freeze3 "REAL_INT_LT_CONV" pths_lt
  let pths_ge ← (CONJUNCTS ∘ prove)
   (hol!`(&m >= --(&n) <=> T) /\
     (&m >= &n <=> n <= m) /\
     (--(&m) >= --(&n) <=> m <= n) /\
     (--(&m) >= &n <=> (m = 0) /\ (n = 0))`,
    REWRITE_TAC (pths_le ++ [real_ge]) THEN
    CONV_TAC TAUT)
  freeze3 "REAL_INT_GE_CONV" pths_ge
  let pths_gt ← (CONJUNCTS ∘ prove)
   (hol!`(--(&m) > &n <=> F) /\
     (&m > &n <=> n < m) /\
     (--(&m) > --(&n) <=> m < n) /\
     (&m > --(&n) <=> ~((m = 0) /\ (n = 0)))`,
    REWRITE_TAC (pths_lt ++ [real_gt]) THEN
    CONV_TAC TAUT)
  freeze3 "REAL_INT_GT_CONV" pths_gt
  let pths_eq ← (CONJUNCTS ∘ prove)
   (hol!`((&m = &n) <=> (m = n)) /\
     ((--(&m) = --(&n)) <=> (m = n)) /\
     ((--(&m) = &n) <=> (m = 0) /\ (n = 0)) /\
     ((&m = --(&n)) <=> (m = 0) /\ (n = 0))`,
    REWRITE_TAC [GSYM REAL_LE_ANTISYM, GSYM LE_ANTISYM] THEN
    REWRITE_TAC (pths_le ++ [LE, LE_0]) THEN
    CONV_TAC TAUT)
  let [pth_eq1a, pth_eq1b, pth_eq2a, pth_eq2b] := pths_eq | failwith "Match_failure"
  freeze_net "REAL_INT_EQ_CONV.1" [pth_eq1a, pth_eq1b]
  freeze_net "REAL_INT_EQ_CONV.2" [pth_eq2a, pth_eq2b]

def REAL_INT_LE_CONV : TermConv := fun tm => do
  (← REL_CONV "REAL_INT_LE_CONV" NUM_LE_CONV NUM2_EQ_CONV) tm
def REAL_INT_LT_CONV : TermConv := fun tm => do
  (← REL_CONV "REAL_INT_LT_CONV" NUM_LT_CONV NUM2_NE_CONV) tm
def REAL_INT_GE_CONV : TermConv := fun tm => do
  (← REL_CONV "REAL_INT_GE_CONV" NUM_LE_CONV NUM2_EQ_CONV) tm
def REAL_INT_GT_CONV : TermConv := fun tm => do
  (← REL_CONV "REAL_INT_GT_CONV" NUM_LT_CONV NUM2_NE_CONV) tm
def REAL_INT_EQ_CONV : TermConv := fun tm => do
  (← FIRST_CONV
   [FROZEN_REWRITE_CONV "REAL_INT_EQ_CONV.1" I THENC NUM_EQ_CONV,
    FROZEN_REWRITE_CONV "REAL_INT_EQ_CONV.2" I THENC NUM2_EQ_CONV]) tm

hol_step freeze_net "REAL_INT_NEG_CONV" [prove
   (hol!`(--(&0) = &0) /\
     (--(--(&x)) = &x)`,
    REWRITE_TAC [REAL_NEG_NEG, REAL_NEG_0])]

def REAL_INT_NEG_CONV : TermConv := fun tm => do
  (← FROZEN_REWRITE_CONV "REAL_INT_NEG_CONV" I) tm

hol_step do
  let pth0 ← prove
   (hol!`(&0 * &x = &0) /\
     (&0 * --(&x) = &0) /\
     (&x * &0 = &0) /\
     (--(&x) * &0 = &0)`,
    REWRITE_TAC [REAL_MUL_LZERO, REAL_MUL_RZERO])
  let (pth1, pth2) ← (CONJ_PAIR ∘ prove)
   (hol!`((&m * &n = &(m * n)) /\
      (--(&m) * --(&n) = &(m * n))) /\
     ((--(&m) * &n = --(&(m * n))) /\
      (&m * --(&n) = --(&(m * n))))`,
    REWRITE_TAC [REAL_MUL_LNEG, REAL_MUL_RNEG, REAL_NEG_NEG] THEN
    REWRITE_TAC [REAL_OF_NUM_MUL])
  freeze_net "REAL_INT_MUL_CONV.0" [pth0]
  freeze_net "REAL_INT_MUL_CONV.1" [pth1]
  freeze_net "REAL_INT_MUL_CONV.2" [pth2]

def REAL_INT_MUL_CONV : TermConv := fun tm => do
  (← FIRST_CONV
   [FROZEN_REWRITE_CONV "REAL_INT_MUL_CONV.0" I,
    FROZEN_REWRITE_CONV "REAL_INT_MUL_CONV.1" I THENC RAND_CONV NUM_MULT_CONV,
    FROZEN_REWRITE_CONV "REAL_INT_MUL_CONV.2" I THENC RAND_CONV (RAND_CONV NUM_MULT_CONV)]) tm

hol_step freeze_net "REAL_INT_ADD_CONV" [prove
   (hol!`(--(&m) + &m = &0) /\
     (&m + --(&m) = &0)`,
    REWRITE_TAC [REAL_ADD_LINV, REAL_ADD_RINV])]
hol_step do
  let pths ← (CONJUNCTS ∘ prove)
   (hol!`(--(&m) + --(&n) = --(&(m + n))) /\
     (--(&m) + &(m + n) = &n) /\
     (--(&(m + n)) + &m = --(&n)) /\
     (&(m + n) + --(&m) = &n) /\
     (&m + --(&(m + n)) = --(&n)) /\
     (&m + &n = &(m + n))`,
    REWRITE_TAC [GSYM REAL_OF_NUM_ADD, REAL_NEG_ADD] THEN
    REWRITE_TAC [REAL_ADD_ASSOC, REAL_ADD_LINV, REAL_ADD_LID] THEN
    REWRITE_TAC [REAL_ADD_RINV, REAL_ADD_LID] THEN
    ONCE_REWRITE_TAC [REAL_ADD_SYM] THEN
    REWRITE_TAC [REAL_ADD_ASSOC, REAL_ADD_LINV, REAL_ADD_LID] THEN
    REWRITE_TAC [REAL_ADD_RINV, REAL_ADD_LID])
  save_table "REAL_INT_ADD_CONV" pths.toArray

/-- The addition of constants that are not opposite, in a table with the six lemmas above: for the
reals here and for the integers in `Int.lean`, with the constants `--`, `&` and `+` and a
recognizer for integer constants. -/
def CalcInt.ADD_CONV (name : String) (neg_tm amp_tm add_tm : Term) (is_const : Term → Bool) :
    TermConv := fun tm => withFailure name do
  let pths ← thm_table name
  let nadd (m n : Term) : HolM Thm := do
    NUM_ADD_CONV (← mk_binop (.const "+" (.fn num (.fn num num))) m n)
  let AMP (th : HolM Thm) : HolM Thm := AP_TERM amp_tm th
  let NEG (th : HolM Thm) : HolM Thm := AP_TERM neg_tm th
  let ADD (th1 th2 : HolM Thm) : HolM Thm := MK_COMB (AP_TERM add_tm th1, th2)
  let inst (m n : Term) (i : Nat) : HolM Thm :=
    INST [(m, Term.var "m" num), (n, Term.var "n" num)] pths[i - 1]!
  let (l, r) ← dest_binop add_tm tm
  if !is_const l || !is_const r then fail
  if (← rator l) == neg_tm then
    let m ← rand (← rand l)
    if (← rator r) == neg_tm then
      let n ← rand (← rand r)
      TRANS (inst m n 1) (NEG (AMP (nadd m n)))
    else
      let n ← rand r
      let m' ← dest_numeral m
      let n' ← dest_numeral n
      if m' ≤ n' then
        let p ← mk_numeral (n' - m')
        TRANS (ADD (REFL l) (AMP (SYM (nadd m p)))) (inst m p 2)
      else
        let p ← mk_numeral (m' - n')
        TRANS (ADD (NEG (AMP (SYM (nadd n p)))) (REFL r)) (inst n p 3)
  else
    let m ← rand l
    if (← rator r) == neg_tm then
      let n ← rand (← rand r)
      let m' ← dest_numeral m
      let n' ← dest_numeral n
      if n' ≤ m' then
        let p ← mk_numeral (m' - n')
        TRANS (ADD (AMP (SYM (nadd n p))) (REFL r)) (inst n p 4)
      else
        let p ← mk_numeral (n' - m')
        TRANS (ADD (REFL l) (NEG (AMP (SYM (nadd m p))))) (inst m p 5)
    else
      let n ← rand r
      TRANS (inst m n 6) (AMP (nadd m n))

def REAL_INT_ADD_CONV : TermConv := fun tm => do
  (← FROZEN_REWRITE_CONV "REAL_INT_ADD_CONV" I ORELSEC
    ADD_CONV "REAL_INT_ADD_CONV" neg_tm amp_tm add_tm is_realintconst) tm

hol_step freeze_net "REAL_INT_SUB_CONV" [real_sub]

def REAL_INT_SUB_CONV : TermConv := fun tm => do
  (← FROZEN_REWRITE_CONV "REAL_INT_SUB_CONV" I THENC
  TRY_CONV (RAND_CONV REAL_INT_NEG_CONV) THENC
  REAL_INT_ADD_CONV) tm

hol_step do
  let (pth1, pth2) ← (CONJ_PAIR ∘ prove)
   (hol!`(&x pow n = &(x EXP n)) /\
     ((--(&x)) pow n = if EVEN n then &(x EXP n) else --(&(x EXP n)))`,
    REWRITE_TAC [REAL_OF_NUM_POW, REAL_POW_NEG])
  let tth ← prove
   (hol!`((if T then x:real else y) = x) /\ ((if F then x:real else y) = y)`,
    REWRITE_TAC [])
  freeze_net "REAL_INT_POW_CONV.1" [pth1]
  freeze_net "REAL_INT_POW_CONV.2" [pth2]
  freeze_net "REAL_INT_POW_CONV.3" [tth]

def REAL_INT_POW_CONV : TermConv := fun tm => do
  (← (FROZEN_REWRITE_CONV "REAL_INT_POW_CONV.1" I THENC RAND_CONV NUM_EXP_CONV) ORELSEC
  (FROZEN_REWRITE_CONV "REAL_INT_POW_CONV.2" I THENC
   RATOR_CONV (RATOR_CONV (RAND_CONV NUM_EVEN_CONV)) THENC
   FROZEN_REWRITE_CONV "REAL_INT_POW_CONV.3" I THENC
   (fun tm => do
     if (← rator tm) == neg_tm then (← RAND_CONV (RAND_CONV NUM_EXP_CONV)) tm
     else (← RAND_CONV NUM_EXP_CONV) tm : TermConv))) tm

hol_step freeze_net "REAL_INT_ABS_CONV" [prove
   (hol!`(abs(--(&x)) = &x) /\
     (abs(&x) = &x)`,
    REWRITE_TAC [REAL_ABS_NEG, REAL_ABS_NUM])]

def REAL_INT_ABS_CONV : TermConv := fun tm => do
  (← FROZEN_REWRITE_CONV "REAL_INT_ABS_CONV" I) tm

/-- The conversions of `real_int_red_conv_list`, by name -/
def real_int_red_conv? : String → Option Conv
  | "REAL_INT_LE_CONV" => some REAL_INT_LE_CONV
  | "REAL_INT_LT_CONV" => some REAL_INT_LT_CONV
  | "REAL_INT_GE_CONV" => some REAL_INT_GE_CONV
  | "REAL_INT_GT_CONV" => some REAL_INT_GT_CONV
  | "REAL_INT_EQ_CONV" => some REAL_INT_EQ_CONV
  | "CHANGED_CONV REAL_INT_NEG_CONV" => some (CHANGED_CONV REAL_INT_NEG_CONV)
  | "REAL_INT_ABS_CONV" => some REAL_INT_ABS_CONV
  | "REAL_INT_ADD_CONV" => some REAL_INT_ADD_CONV
  | "REAL_INT_SUB_CONV" => some REAL_INT_SUB_CONV
  | "REAL_INT_MUL_CONV" => some REAL_INT_MUL_CONV
  | "REAL_INT_POW_CONV" => some REAL_INT_POW_CONV
  | _ => none

instance calcIntConvs : BasicConvs :=
  let old : BasicConvs := inferInstance
  { old with find? := fun s => (real_int_red_conv? s).orElse fun _ => old.find? s }

/-- `real_int_red_conv_list`, with names in place of the conversions.  The variables have types,
since later files overload the operators again. -/
def real_int_red_conv_list : List (String × HolM Term) :=
  [("REAL_INT_LE_CONV", hol!`(x:real) <= y`),
   ("REAL_INT_LT_CONV", hol!`(x:real) < y`),
   ("REAL_INT_GE_CONV", hol!`(x:real) >= y`),
   ("REAL_INT_GT_CONV", hol!`(x:real) > y`),
   ("REAL_INT_EQ_CONV", hol!`x:real = y`),
   ("CHANGED_CONV REAL_INT_NEG_CONV", hol!`--(x:real)`),
   ("REAL_INT_ABS_CONV", hol!`abs(x:real)`),
   ("REAL_INT_ADD_CONV", hol!`(x:real) + y`),
   ("REAL_INT_SUB_CONV", hol!`(x:real) - y`),
   ("REAL_INT_MUL_CONV", hol!`(x:real) * y`),
   ("REAL_INT_POW_CONV", hol!`(x:real) pow n`)]

hol_step freeze_convs "REAL_INT_RED_CONV" real_int_red_conv_list

def REAL_INT_RED_CONV : TermConv := fun tm => do (← FROZEN_CONV "REAL_INT_RED_CONV") tm

def REAL_INT_REDUCE_CONV : TermConv := fun tm => do
  (← DEPTH_CONV (FROZEN_CONV "REAL_INT_RED_CONV")) tm

/-- Add the conversions to a set of rewrites for `Compute`; the result is the new set. -/
def real_int_compute_add_convs (compset : Compute.Compset) : HolM Compute.Compset :=
  itlistM (fun (name, pat) cs => do
    let (c, args) := strip_comb (← pat)
    Compute.add_conv (c, args.length, name) cs) real_int_red_conv_list compset

hol_step do
  let cs ← Compute.bool_compset
  let cs ← Compute.set_skip cs hol!`COND: bool -> A -> A -> A` (some 1)
  Compute.save_compset "REAL_INT_COMPUTE_CONV" (real_int_compute_add_convs cs)

def REAL_INT_COMPUTE_CONV : TermConv := fun tm => do
  Compute.WEAK_CBV_CONV (← Compute.saved_compset "REAL_INT_COMPUTE_CONV") tm

hol_load loadCalcInt

end HOL
