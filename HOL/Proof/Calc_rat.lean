import HOL.Proof.Real
/-
Calculation with rational-valued reals: the first part of `calc_rat.ml` of HOL Light (John
Harrison, University of Cambridge Computer Laboratory; copyright University of Cambridge 1998,
John Harrison 1998-2007; see its LICENSE).  Linear arithmetic for the rule `SMT`, the second part
of that file, is in `Smt_arith.lean`.
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq
open RealSyntax

section
open RealArith (REAL_ARITH)
local notation "REAL_ARITH_TAC" => CONV_TAC REAL_ARITH

/-! ### Constant for decimal fractions written #xxx.yyy -/

hol_thm DECIMAL := new_definition
  hol!`DECIMAL x y = &x / &y`

/-! ### Various handy lemmas. -/

hol_thm RAT_LEMMA1 := prove
 (hol!`~(y1 = &0) /\ ~(y2 = &0) ==>
      ((x1 / y1) + (x2 / y2) = (x1 * y2 + x2 * y1) * inv(y1) * inv(y2))`,
  STRIP_TAC THEN REWRITE_TAC [real_div, REAL_ADD_RDISTRIB] THEN BINOP_TAC THENL
   [REWRITE_TAC [GSYM REAL_MUL_ASSOC] THEN AP_TERM_TAC THEN ONCE_REWRITE_TAC
     [apply_conv (AC REAL_MUL_AC) hol!`a * b * c = (b * a) * c`],
    REWRITE_TAC [REAL_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
  REWRITE_TAC [GSYM REAL_MUL_ASSOC] THEN REWRITE_TAC [REAL_EQ_MUL_LCANCEL] THEN
  DISJ2_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_MUL_RINV THEN
  ASM_REWRITE_TAC [])

hol_thm RAT_LEMMA2 := prove
 (hol!`&0 < y1 /\ &0 < y2 ==>
      ((x1 / y1) + (x2 / y2) = (x1 * y2 + x2 * y1) * inv(y1) * inv(y2))`,
  SMT_TAC [RAT_LEMMA1, REAL_LT_REFL])

hol_thm RAT_LEMMA3 := prove
 (hol!`&0 < y1 /\ &0 < y2 ==>
      ((x1 / y1) - (x2 / y2) = (x1 * y2 - x2 * y1) * inv(y1) * inv(y2))`,
  DISCH_THEN (MP_TAC ∘ GEN_ALL ∘ MATCH_MP RAT_LEMMA2) THEN
  REWRITE_TAC [real_div] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC [real_sub, GSYM REAL_MUL_LNEG])

hol_thm RAT_LEMMA4.lemma := prove
   (hol!`&0 < y ==> (&0 <= x * y <=> &0 <= x)`,
  DISCH_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN hol!`&0 <= x * (y * inv y)` MP_TAC THENL
     [REWRITE_TAC [REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LE_INV THEN
      MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_REWRITE_TAC [],
      SUBGOAL_THEN hol!`y * inv y = &1` (fun th =>
        REWRITE_TAC [th, REAL_MUL_RID]) THEN
      MATCH_MP_TAC REAL_MUL_RINV THEN
      UNDISCH_TAC hol!`&0 < y` THEN REAL_ARITH_TAC],
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC [] THEN
    MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_REWRITE_TAC []])

hol_thm RAT_LEMMA4 := prove
 (hol!`&0 < y1 /\ &0 < y2 ==> (x1 / y1 <= x2 / y2 <=> x1 * y2 <= x2 * y1)`,
  ONCE_REWRITE_TAC [CONJ_SYM] THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC [REAL_ARITH hol!`a <= b <=> &0 <= b - a`] THEN
  FIRST_ASSUM (fun th => REWRITE_TAC [MATCH_MP RAT_LEMMA3 th]) THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC hol!`&0 <= (x2 * y1 - x1 * y2) * inv y2` THEN
  REWRITE_TAC [REAL_MUL_ASSOC] THEN CONJ_TAC THEN
  MATCH_MP_TAC lemma THEN MATCH_MP_TAC REAL_LT_INV THEN
  ASM_REWRITE_TAC [])

hol_thm RAT_LEMMA5 := prove
 (hol!`&0 < y1 /\ &0 < y2 ==> ((x1 / y1 = x2 / y2) <=> (x1 * y2 = x2 * y1))`,
  REPEAT DISCH_TAC THEN REWRITE_TAC [GSYM REAL_LE_ANTISYM] THEN
  MATCH_MP_TAC (TAUT hol!`(a <=> a') /\ (b <=> b') ==> (a /\ b <=> a' /\ b')`) THEN
  CONJ_TAC THEN MATCH_MP_TAC RAT_LEMMA4 THEN ASM_REWRITE_TAC [])

end

/-! ### Create trivial rational from integer or decimal, and postconvert back. -/

hol_step freeze_net "REAL_INT_RAT_CONV" [prove
   (hol!`(&x = &x / &1) /\
     (--(&x) = --(&x) / &1) /\
     (DECIMAL x y = &x / &y) /\
     (--(DECIMAL x y) = --(&x) / &y)`,
    REWRITE_TAC [REAL_DIV_1, DECIMAL] THEN
    REWRITE_TAC [real_div, REAL_MUL_LNEG])]

def REAL_INT_RAT_CONV : TermConv := fun tm => do
  (← TRY_CONV (FROZEN_REWRITE_CONV "REAL_INT_RAT_CONV" I)) tm

/-! ### Use the conversion for integer constants if both arguments are integer
constants, as they mostly are in practice, and otherwise the general one. -/

def REAL_INT_ELSE_RAT_CONV (iconv rconv : Conv) : TermConv := fun tm => do
  match tm with
  | .comb (.comb _ l) r =>
    if is_realintconst l && is_realintconst r then (← iconv) tm else (← rconv) tm
  | _ => (← rconv) tm

/-! ### Relational operations. -/

hol_step do
  save_table "REAL_RAT_CONV" #[
    ← prove
     (hol!`&0 < y1 ==> &0 < y2 ==> (x1 / y1 <= x2 / y2 <=> x1 * y2 <= x2 * y1)`,
      REWRITE_TAC [IMP_IMP, RAT_LEMMA4]),
    ← prove
     (hol!`&0 < y1 ==> &0 < y2 ==> (x1 / y1 < x2 / y2 <=> x1 * y2 < x2 * y1)`,
      REWRITE_TAC [IMP_IMP] THEN
      GEN_REWRITE_TAC (RAND_CONV ∘ ONCE_DEPTH_CONV) [GSYM REAL_NOT_LE] THEN
      SIMP_TAC [TAUT hol!`(~a <=> ~b) <=> (a <=> b)`, RAT_LEMMA4]),
    ← prove
     (hol!`&0 < y1 ==> &0 < y2 ==> ((x1 / y1 = x2 / y2) <=> (x1 * y2 = x2 * y1))`,
      REWRITE_TAC [IMP_IMP, RAT_LEMMA5]),
    ← prove
     (hol!`&0 < y1 ==> &0 < y2 ==> &0 < y3 ==>
       ((x1 * y2 + x2 * y1) * y3 = x3 * y1 * y2)
       ==> (x1 / y1 + x2 / y2 = x3 / y3)`,
      REPEAT DISCH_TAC THEN
      MP_TAC RAT_LEMMA2 THEN
      ASM_REWRITE_TAC [] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC [GSYM REAL_INV_MUL, GSYM real_div] THEN
      SUBGOAL_THEN hol!`&0 < y1 * y2 /\ &0 < y3` MP_TAC THENL
       [ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LT_MUL THEN
        ASM_REWRITE_TAC [],
        DISCH_THEN (fun th => ASM_REWRITE_TAC [MATCH_MP RAT_LEMMA5 th])]),
    ← prove
     (hol!`(x1 / y1) * (x2 / y2) = (x1 * x2) / (y1 * y2)`,
      REWRITE_TAC [real_div, REAL_INV_MUL, REAL_MUL_AC]),
    ← prove
     (hol!`~(d1 = &0) /\ ~(d2 = &0) /\
       (d1 * u1 = x1) /\ (d2 * u2 = x2) /\
       (d2 * v1 = y1) /\ (d1 * v2 = y2)
       ==> ((x1 / y1) * (x2 / y2) = (u1 * u2) / (v1 * v2))`,
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC ∘ SYM)) THEN
      ASM_REWRITE_TAC [real_div, REAL_INV_MUL] THEN
      ONCE_REWRITE_TAC [apply_conv (AC REAL_MUL_AC)
       hol!`((d1 * u1) * (id2 * iv1)) * ((d2 * u2) * id1 * iv2) =
        (u1 * u2) * (iv1 * iv2) * (id2 * d2) * (id1 * d1)`] THEN
      ASM_SIMP_TAC [REAL_MUL_LINV, REAL_MUL_RID])]
  freeze_net "REAL_DIV_1" [REAL_DIV_1]
  freeze_net "COND_CLAUSES" [COND_CLAUSES]
  freeze_net "COND_CLAUSES.1" [CONJUNCT1 (SPEC_ALL COND_CLAUSES)]
  freeze_net "COND_CLAUSES.2" [CONJUNCT2 (SPEC_ALL COND_CLAUSES)]
  freeze_net "REAL_RAT_GE_CONV" [real_ge]
  freeze_net "REAL_RAT_GT_CONV" [real_gt]
  freeze_net "REAL_RAT_SGN_CONV" [real_sgn]
  freeze_net "REAL_RAT_DIV_CONV" [prove
   (hol!`x / y = x * inv(y)`,
    REWRITE_TAC [real_div])]

namespace CalcRat

def rvar (s : String) : Term := .var s real

/-- The common part of the conversions for `<=`, `<` and `=`: the lemma `i` reduces a relation
`op` of fractions to one between products of integers, for which there is the conversion `iconv`. -/
def REL_CONV (i : Nat) (op : Term) (iconv : TermConv) : TermConv :=
  let raw : TermConv := fun tm => do
    let (l, r) ← dest_binop op tm
    let (lx, ly) ← dest_binop div_tm l
    let (rx, ry) ← dest_binop div_tm r
    let pth := (← thm_table "REAL_RAT_CONV")[i]!
    let th0 := INST [(lx, rvar "x1"), (ly, rvar "y1"), (rx, rvar "x2"), (ry, rvar "y2")] pth
    let th1 ← funpow 2 (MP_CONV REAL_INT_LT_CONV) th0
    let th2 ← (← BINOP_CONV REAL_INT_MUL_CONV THENC iconv) (← rand (concl th1))
    TRANS th1 th2
  REAL_INT_ELSE_RAT_CONV iconv (BINOP_CONV REAL_INT_RAT_CONV THENC raw)

end CalcRat
open CalcRat

def REAL_RAT_LE_CONV : TermConv := CalcRat.REL_CONV 0 (.const "real_le" rrb) REAL_INT_LE_CONV

def REAL_RAT_LT_CONV : TermConv := CalcRat.REL_CONV 1 (.const "real_lt" rrb) REAL_INT_LT_CONV

def REAL_RAT_GE_CONV : TermConv := fun tm => do
  (← FROZEN_REWRITE_CONV "REAL_RAT_GE_CONV" I THENC REAL_RAT_LE_CONV) tm

def REAL_RAT_GT_CONV : TermConv := fun tm => do
  (← FROZEN_REWRITE_CONV "REAL_RAT_GT_CONV" I THENC REAL_RAT_LT_CONV) tm

def REAL_RAT_EQ_CONV : TermConv := CalcRat.REL_CONV 2 (.const "=" rrb) REAL_INT_EQ_CONV

def REAL_RAT_SGN_CONV : TermConv := fun tm => do
  (← FROZEN_REWRITE_CONV "REAL_RAT_SGN_CONV" I THENC
  RATOR_CONV (LAND_CONV REAL_RAT_LT_CONV) THENC
  (FROZEN_REWRITE_CONV "COND_CLAUSES.1" I ORELSEC
   (FROZEN_REWRITE_CONV "COND_CLAUSES.2" I THENC
    RATOR_CONV (LAND_CONV REAL_RAT_LT_CONV) THENC
    FROZEN_REWRITE_CONV "COND_CLAUSES" I))) tm

/-! ### The unary operations; all easy. -/

hol_step freeze_net "REAL_RAT_NEG_CONV" [prove
   (hol!`(--(&0) = &0) /\
     (--(--(&n)) = &n) /\
     (--(&m / &n) = --(&m) / &n) /\
     (--(--(&m) / &n) = &m / &n) /\
     (--(DECIMAL m n) = --(&m) / &n)`,
    REWRITE_TAC [real_div, REAL_INV_NEG, REAL_MUL_LNEG, REAL_NEG_NEG,
     REAL_NEG_0, DECIMAL])]

def REAL_RAT_NEG_CONV : TermConv := fun tm => withFailure "REAL_RAT_NEG_CONV" do
  (do (← FROZEN_REWRITE_CONV "REAL_RAT_NEG_CONV" I) tm) <|> do
    let (l, r) ← dest_comb tm
    if l == neg_tm && (dest_realintconst? r).any (· > 0) then REFL tm else fail

hol_step freeze_net "REAL_RAT_ABS_CONV" [prove
   (hol!`(abs(&n) = &n) /\
     (abs(--(&n)) = &n) /\
     (abs(&m / &n) = &m / &n) /\
     (abs(--(&m) / &n) = &m / &n) /\
     (abs(DECIMAL m n) = &m / &n) /\
     (abs(--(DECIMAL m n)) = &m / &n)`,
    REWRITE_TAC [DECIMAL, REAL_ABS_DIV, REAL_ABS_NEG, REAL_ABS_NUM])]

def REAL_RAT_ABS_CONV : TermConv := fun tm => do
  (← FROZEN_REWRITE_CONV "REAL_RAT_ABS_CONV" I) tm

hol_step do
  freeze_net "REAL_RAT_INV_CONV.1" [prove
   (hol!`(inv(&0) = &0) /\
     (inv(&1) = &1) /\
     (inv(-- &1) = --(&1)) /\
     (inv(&1 / &n) = &n) /\
     (inv(-- &1 / &n) = -- &n)`,
    REWRITE_TAC [REAL_INV_0, REAL_INV_1, REAL_INV_NEG,
                REAL_INV_DIV, REAL_DIV_1] THEN
    REWRITE_TAC [real_div, REAL_INV_NEG, REAL_MUL_RNEG, REAL_INV_1,
                REAL_MUL_RID])]
  freeze_net "REAL_RAT_INV_CONV.2" [prove
   (hol!`(inv(&n) = &1 / &n) /\
     (inv(--(&n)) = --(&1) / &n) /\
     (inv(&m / &n) = &n / &m) /\
     (inv(--(&m) / &n) = --(&n) / &m) /\
     (inv(DECIMAL m n) = &n / &m) /\
     (inv(--(DECIMAL m n)) = --(&n) / &m)`,
    REWRITE_TAC [DECIMAL, REAL_INV_DIV] THEN
    REWRITE_TAC [REAL_INV_NEG, real_div, REAL_MUL_RNEG, REAL_MUL_AC,
      REAL_MUL_LID, REAL_MUL_LNEG, REAL_INV_MUL, REAL_INV_INV])]

def REAL_RAT_INV_CONV : TermConv := fun tm => do
  (← FROZEN_REWRITE_CONV "REAL_RAT_INV_CONV.1" I ORELSEC
     FROZEN_REWRITE_CONV "REAL_RAT_INV_CONV.2" I) tm

/-! ### Addition. -/

/-- Numerator and denominator of a fraction of integer constants -/
def CalcRat.dest_frac (tm : Term) : HolM ((Term × Term) × (Int × Int)) := do
  let (x, y) ← dest_binop div_tm tm
  return ((x, y), ((← dest_realintconst x).num, (← dest_realintconst y).num))

def REAL_RAT_ADD_CONV.raw : TermConv := fun tm => do
  let (r1, r2) ← dest_binop add_tm tm
  let ((x1', y1'), (x1n, y1n)) ← dest_frac r1
  let ((x2', y2'), (x2n, y2n)) ← dest_frac r2
  let x3n := x1n * y2n + x2n * y1n
  let y3n := y1n * y2n
  let d : Int := x3n.gcd y3n
  let x3n' := x3n / d
  let y3n' := y3n / d
  let (x3n'', y3n'') := if y3n' > 0 then (x3n', y3n') else (-x3n', -y3n')
  let x3' ← mk_realintconst x3n''
  let y3' ← mk_realintconst y3n''
  let pth := (← thm_table "REAL_RAT_CONV")[3]!
  let th0 := INST [(x1', rvar "x1"), (y1', rvar "y1"), (x2', rvar "x2"), (y2', rvar "y2"),
    (x3', rvar "x3"), (y3', rvar "y3")] pth
  let th1 ← funpow 3 (MP_CONV REAL_INT_LT_CONV) th0
  let (tm2, tm3) ← dest_eq (← dest_imp (concl th1)).1
  let th2 ← (← LAND_CONV (BINOP_CONV REAL_INT_MUL_CONV THENC REAL_INT_ADD_CONV) THENC
    REAL_INT_MUL_CONV) tm2
  let th3 ← (← RAND_CONV REAL_INT_MUL_CONV THENC REAL_INT_MUL_CONV) tm3
  MP th1 (TRANS th2 (SYM th3))

def REAL_RAT_ADD_CONV : TermConv :=
  REAL_INT_ELSE_RAT_CONV REAL_INT_ADD_CONV
    (BINOP_CONV REAL_INT_RAT_CONV THENC
     REAL_RAT_ADD_CONV.raw THENC TRY_CONV (FROZEN_REWRITE_CONV "REAL_DIV_1" I))

/-! ### Subtraction. -/

def REAL_RAT_SUB_CONV : TermConv :=
  REAL_INT_ELSE_RAT_CONV REAL_INT_SUB_CONV
   (FROZEN_REWRITE_CONV "REAL_INT_SUB_CONV" I THENC
    RAND_CONV REAL_RAT_NEG_CONV THENC REAL_RAT_ADD_CONV)

/-! ### Multiplication. -/

def REAL_RAT_MUL_CONV.raw : TermConv := fun tm => do
  let (r1, r2) ← dest_binop mul_tm tm
  let ((x1', y1'), (x1n, y1n)) ← dest_frac r1
  let ((x2', y2'), (x2n, y2n)) ← dest_frac r2
  let d1n : Int := x1n.gcd y2n
  let d2n : Int := x2n.gcd y1n
  let insts := [(x1', rvar "x1"), (y1', rvar "y1"), (x2', rvar "x2"), (y2', rvar "y2")]
  let pths ← thm_table "REAL_RAT_CONV"
  if d1n == 1 && d2n == 1 then
    let th0 ← INST insts pths[4]!
    TRANS th0 ((← BINOP_CONV REAL_INT_MUL_CONV) (← rand (concl th0)))
  else
    let const (n : Int) (s : String) : HolM (Term × Term) := do
      return (← mk_realintconst n, rvar s)
    let insts' ← runAll [const (x1n / d1n) "u1", const (y1n / d2n) "v1",
      const (x2n / d2n) "u2", const (y2n / d1n) "v2", const d1n "d1", const d2n "d2"]
    let th0 ← INST (insts ++ insts') pths[5]!
    let th1 ← EQT_ELIM (REAL_INT_REDUCE_CONV (← lhand (concl th0)))
    let th2 ← MP th0 th1
    TRANS th2 ((← BINOP_CONV REAL_INT_MUL_CONV) (← rand (concl th2)))

def REAL_RAT_MUL_CONV : TermConv :=
  REAL_INT_ELSE_RAT_CONV REAL_INT_MUL_CONV
    (BINOP_CONV REAL_INT_RAT_CONV THENC
     REAL_RAT_MUL_CONV.raw THENC TRY_CONV (FROZEN_REWRITE_CONV "REAL_DIV_1" I))

/-! ### Division. -/

def REAL_RAT_DIV_CONV : TermConv := fun tm => do
  (← FROZEN_REWRITE_CONV "REAL_RAT_DIV_CONV" I THENC
  RAND_CONV REAL_RAT_INV_CONV THENC REAL_RAT_MUL_CONV) tm

/-! ### Powers. -/

hol_step freeze_net "REAL_RAT_POW_CONV" [prove
   (hol!`(x / y) pow n = (x pow n) / (y pow n)`,
    REWRITE_TAC [REAL_POW_DIV])]

def REAL_RAT_POW_CONV : TermConv := fun tm => do
  (← REAL_INT_POW_CONV ORELSEC
  (LAND_CONV REAL_INT_RAT_CONV THENC
   FROZEN_REWRITE_CONV "REAL_RAT_POW_CONV" I THENC
   BINOP_CONV REAL_INT_POW_CONV)) tm

/-! ### Max and min. -/

def REAL_RAT_MAX_CONV : TermConv := fun tm => do
  (← REWR_CONV real_max THENC
  RATOR_CONV (RATOR_CONV (RAND_CONV REAL_RAT_LE_CONV)) THENC
  FROZEN_REWRITE_CONV "COND_CLAUSES" I) tm

def REAL_RAT_MIN_CONV : TermConv := fun tm => do
  (← REWR_CONV real_min THENC
  RATOR_CONV (RATOR_CONV (RAND_CONV REAL_RAT_LE_CONV)) THENC
  FROZEN_REWRITE_CONV "COND_CLAUSES" I) tm

/-! ### Everything. -/

/-- The conversions of `real_rat_red_conv_list`, by name -/
def real_rat_red_conv? : String → Option Conv
  | "REAL_RAT_LE_CONV" => some REAL_RAT_LE_CONV
  | "REAL_RAT_LT_CONV" => some REAL_RAT_LT_CONV
  | "REAL_RAT_GE_CONV" => some REAL_RAT_GE_CONV
  | "REAL_RAT_GT_CONV" => some REAL_RAT_GT_CONV
  | "REAL_RAT_EQ_CONV" => some REAL_RAT_EQ_CONV
  | "CHANGED_CONV REAL_RAT_NEG_CONV" => some (CHANGED_CONV REAL_RAT_NEG_CONV)
  | "REAL_RAT_SGN_CONV" => some REAL_RAT_SGN_CONV
  | "REAL_RAT_ABS_CONV" => some REAL_RAT_ABS_CONV
  | "REAL_RAT_INV_CONV" => some REAL_RAT_INV_CONV
  | "REAL_RAT_ADD_CONV" => some REAL_RAT_ADD_CONV
  | "REAL_RAT_SUB_CONV" => some REAL_RAT_SUB_CONV
  | "REAL_RAT_MUL_CONV" => some REAL_RAT_MUL_CONV
  | "CHANGED_CONV REAL_RAT_DIV_CONV" => some (CHANGED_CONV REAL_RAT_DIV_CONV)
  | "REAL_RAT_POW_CONV" => some REAL_RAT_POW_CONV
  | "REAL_RAT_MAX_CONV" => some REAL_RAT_MAX_CONV
  | "REAL_RAT_MIN_CONV" => some REAL_RAT_MIN_CONV
  | _ => none

instance calcRatConvs : BasicConvs :=
  let old : BasicConvs := inferInstance
  { old with find? := fun s => (real_rat_red_conv? s).orElse fun _ => old.find? s }

/-- `real_rat_red_conv_list`, with names in place of the conversions -/
def real_rat_red_conv_list : List (String × HolM Term) :=
  [("REAL_RAT_LE_CONV", hol!`(x:real) <= y`),
   ("REAL_RAT_LT_CONV", hol!`(x:real) < y`),
   ("REAL_RAT_GE_CONV", hol!`(x:real) >= y`),
   ("REAL_RAT_GT_CONV", hol!`(x:real) > y`),
   ("REAL_RAT_EQ_CONV", hol!`x:real = y`),
   ("CHANGED_CONV REAL_RAT_NEG_CONV", hol!`--(x:real)`),
   ("REAL_RAT_SGN_CONV", hol!`real_sgn(x)`),
   ("REAL_RAT_ABS_CONV", hol!`abs(x:real)`),
   ("REAL_RAT_INV_CONV", hol!`inv(x:real)`),
   ("REAL_RAT_ADD_CONV", hol!`(x:real) + y`),
   ("REAL_RAT_SUB_CONV", hol!`(x:real) - y`),
   ("REAL_RAT_MUL_CONV", hol!`(x:real) * y`),
   ("CHANGED_CONV REAL_RAT_DIV_CONV", hol!`(x:real) / y`),
   ("REAL_RAT_POW_CONV", hol!`(x:real) pow n`),
   ("REAL_RAT_MAX_CONV", hol!`max (x:real) y`),
   ("REAL_RAT_MIN_CONV", hol!`min (x:real) y`)]

hol_step freeze_convs "REAL_RAT_RED_CONV" real_rat_red_conv_list

def REAL_RAT_RED_CONV : TermConv := fun tm => do (← FROZEN_CONV "REAL_RAT_RED_CONV") tm

def REAL_RAT_REDUCE_CONV : TermConv := fun tm => do
  (← DEPTH_CONV (FROZEN_CONV "REAL_RAT_RED_CONV")) tm

/-- Add the conversions to a set of rewrites for `Compute`; the result is the new set. -/
def real_rat_compute_add_convs (compset : Compute.Compset) : HolM Compute.Compset :=
  itlistM (fun (name, pat) cs => do
    let (c, args) := strip_comb (← pat)
    Compute.add_conv (c, args.length, name) cs) real_rat_red_conv_list compset

hol_step do
  let cs ← Compute.bool_compset
  let cs ← Compute.set_skip cs hol!`COND: bool -> A -> A -> A` (some 1)
  Compute.save_compset "REAL_RAT_COMPUTE_CONV" (real_rat_compute_add_convs cs)

def REAL_RAT_COMPUTE_CONV : TermConv := fun tm => do
  Compute.WEAK_CBV_CONV (← Compute.saved_compset "REAL_RAT_COMPUTE_CONV") tm

/-! ### Real normalizer dealing with rational constants. -/

/-- One of the normalizers for polynomials with rational coefficients.  The lemmas are those that
the normalizers for integer coefficients (`RealArith.INT_POLY`) have stored. -/
def CalcRat.POLY (c : {T : Theory} → Normalizer.Env T → WTerm T → HolM Thm) : TermConv := fun tm => do
  Normalizer.lift (← thm_table "REAL_INT_POLY_CONV")
    { is_semiring_constant := is_ratconst
      SEMIRING_ADD_CONV := REAL_RAT_ADD_CONV
      SEMIRING_MUL_CONV := REAL_RAT_MUL_CONV
      SEMIRING_POW_CONV := REAL_RAT_POW_CONV
      variable_order := fun s t => compare_term s t == .lt } c tm

def REAL_POLY_NEG_CONV : TermConv := CalcRat.POLY Normalizer.POLYNOMIAL_NEG_CONV
def REAL_POLY_ADD_CONV : TermConv := CalcRat.POLY Normalizer.POLYNOMIAL_ADD_CONV
def REAL_POLY_SUB_CONV : TermConv := CalcRat.POLY Normalizer.POLYNOMIAL_SUB_CONV
def REAL_POLY_MUL_CONV : TermConv := CalcRat.POLY Normalizer.POLYNOMIAL_MUL_CONV
def REAL_POLY_POW_CONV : TermConv := CalcRat.POLY Normalizer.POLYNOMIAL_POW_CONV

/-! ### Extend normalizer to handle "inv" and division by rational constants, and
normalize inside nested "max", "min" and "abs" terms. -/

partial def REAL_POLY_CONV : TermConv := fun tm => do
  if !is_comb tm || is_ratconst tm then REFL tm else
  let (lop, r) ← dest_comb tm
  match lop with
  | .const op _ =>
    if op == "real_neg" then
      let th1 ← AP_TERM lop (REAL_POLY_CONV r)
      TRANS th1 (REAL_POLY_NEG_CONV (← rand (concl th1)))
    else if op == "real_inv" then
      let th1 ← AP_TERM lop (REAL_POLY_CONV r)
      TRANS th1 ((← TRY_CONV REAL_RAT_INV_CONV) (← rand (concl th1)))
    else if op == "real_abs" then
      AP_TERM lop (REAL_POLY_CONV r)
    else REFL tm
  | .comb op@(.const c _) l =>
    if c == "real_pow" then
      let th1 ← AP_THM (AP_TERM op (REAL_POLY_CONV l)) r
      TRANS th1 ((← TRY_CONV REAL_POLY_POW_CONV) (← rand (concl th1)))
    else if c == "real_add" || c == "real_mul" || c == "real_sub" then
      let th1 ← MK_COMB (AP_TERM op (REAL_POLY_CONV l), REAL_POLY_CONV r)
      let fn := if c == "real_add" then REAL_POLY_ADD_CONV
                else if c == "real_mul" then REAL_POLY_MUL_CONV
                else REAL_POLY_SUB_CONV
      TRANS th1 (fn (← rand (concl th1)))
    else if c == "real_div" then
      let th1 ← (← REWR_CONV real_div) tm
      TRANS th1 (REAL_POLY_CONV (← rand (concl th1)))
    else if c == "real_min" || c == "real_max" then
      MK_COMB (AP_TERM op (REAL_POLY_CONV l), REAL_POLY_CONV r)
    else REFL tm
  | _ => REFL tm

/-! ### Basic ring and ideal conversions. -/

hol_thm REAL_RING.REAL_INTEGRAL := prove
   (hol!`(!x. &0 * x = &0) /\
     (!x y z. (x + y = x + z) <=> (y = z)) /\
     (!w x y z. (w * y + x * z = w * z + x * y) <=> (w = x) \/ (y = z))`,
    REWRITE_TAC [MULT_CLAUSES, EQ_ADD_LCANCEL] THEN
    REWRITE_TAC [GSYM REAL_OF_NUM_EQ,
                GSYM REAL_OF_NUM_ADD, GSYM REAL_OF_NUM_MUL] THEN
    ONCE_REWRITE_TAC [GSYM REAL_SUB_0] THEN
    REWRITE_TAC [GSYM REAL_ENTIRE] THEN CONV_TAC RealArith.REAL_ARITH)
hol_thm REAL_RING.REAL_RABINOWITSCH := prove
   (hol!`!x y:real. ~(x = y) <=> ?z. (x - y) * z = &1`,
    REPEAT GEN_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV ∘ RAND_CONV) [GSYM REAL_SUB_0] THEN
    MESON_TAC [REAL_MUL_RINV, REAL_MUL_LZERO, RealArith.REAL_ARITH hol!`~(&1 = &0)`])
hol_step freeze_net "DECIMAL" [DECIMAL]

/-- The real numbers as an instance for `RING` and `ideal_cofactors` -/
def REAL_RING.parms : HolM RingParms := do
  return {
    ring_dest_const := rat_of_term
    ring_mk_const := term_of_rat
    RING_EQ_CONV := REAL_RAT_EQ_CONV
    ring_neg_tm := neg_tm
    ring_add_tm := add_tm
    ring_sub_tm := .const "real_sub" rrr
    ring_inv_tm := .const "real_inv" rr
    ring_mul_tm := mul_tm
    ring_div_tm := div_tm
    ring_pow_tm := .const "real_pow" (.fn real (.fn num real))
    RING_INTEGRAL := ← REAL_RING.REAL_INTEGRAL
    RABINOWITSCH_THM := ← REAL_RING.REAL_RABINOWITSCH
    RING_NORMALIZE_CONV := REAL_POLY_CONV }

/-- Expand the decimals in a term, for a rule that gets the result. -/
def CalcRat.expandDecimals (rule : Term → HolM Thm) (tm : Term) : HolM Thm := do
  let th ← (← FROZEN_REWRITE_CONV "DECIMAL" ONCE_DEPTH_CONV) tm
  EQ_MP (SYM th) (rule (← rand (concl th)))

def REAL_RING [BasicConvs] (tm : HolM Term) : HolM Thm := do
  let R ← REAL_RING.parms
  expandDecimals (fun tm => RING R tm) (← tm)

def real_ideal_cofactors (tms : List (HolM Term)) (tm : HolM Term) : HolM (List Term) := do
  let tms ← runAll tms
  let tm ← tm
  if (tm :: tms).all fun t => type_of t == real then
    ideal_cofactors (← REAL_RING.parms) tms tm
  else failwith "real_ideal_cofactors: not all terms have type :real"

/-! ### Conversion for ideal membership. -/

def REAL_IDEAL_CONV (tms : List (HolM Term)) : TermConv := fun tm => do
  let tms ← runAll tms
  let cfs ← real_ideal_cofactors (tms.map pure) tm
  let tm' ← end_itlistM (mk_binop add_tm) (← map2M (mk_binop mul_tm) cfs tms)
  let th ← REAL_POLY_CONV tm
  let th' ← REAL_POLY_CONV tm'
  TRANS th (SYM th')

/-! ### Further specialize GEN_REAL_ARITH and REAL_ARITH (final versions). -/

def GEN_REAL_ARITH (PROVER : RealArith.Translator → RealArith.Hyps → HolM Thm) (tm : HolM Term) :
    HolM Thm :=
  RealArith.GEN_REAL_ARITH
    { mk_numeric := term_of_rat
      NUMERIC_EQ_CONV := REAL_RAT_EQ_CONV
      NUMERIC_GE_CONV := REAL_RAT_GE_CONV
      NUMERIC_GT_CONV := REAL_RAT_GT_CONV
      POLY_CONV := REAL_POLY_CONV
      POLY_NEG_CONV := REAL_POLY_NEG_CONV
      POLY_ADD_CONV := REAL_POLY_ADD_CONV
      POLY_MUL_CONV := REAL_POLY_MUL_CONV
      prover := PROVER } tm

def REAL_ARITH (tm : HolM Term) : HolM Thm := do
  let tm ← tm
  tryCatch (expandDecimals (fun tm => GEN_REAL_ARITH REAL_LINEAR_PROVER tm) tm) fun m => do
    failwith s!"REAL_ARITH {← string_of_small_term tm}: {m}"

def REAL_ARITH_TAC : Tactic := CONV_TAC REAL_ARITH

/-! ### Arithmetic tactics using the assumptions

`GEN_ASM_ARITH_TAC ty rels ops tac`, as used for `ASM_REAL_ARITH_TAC`, `ASM_INT_ARITH_TAC` and
`ASM_ARITH_TAC`, first tries `tac` with only the arithmetic assumptions (boolean combinations of
the relations `rels` over `ty`) that share an atom with the goal, directly or through other such
assumptions, where the atoms are the maximal subterms that are neither built by `ops` nor
numerals.  Only if that fails does it use all the assumptions that are not universally
quantified. -/

namespace GEN_ASM_ARITH_TAC

def is_connective (tm : Term) : Bool := is_conj tm || is_disj tm || is_imp tm || is_iff tm

variable (ty : Ty) (rels ops : List String)

def is_rel : Term → Bool
  | .comb (.comb (.const s _) l) _ => rels.elem s && type_of l == ty
  | _ => false

partial def is_arith (tm : Term) : Bool :=
  match tm with
  | .comb (.const "~" _) p => is_arith p
  | .comb (.comb _ p) q =>
    if is_connective tm then is_arith p && is_arith q else is_rel ty rels tm
  | _ => false

partial def term_atoms (tm : Term) (acc : List Term) : List Term :=
  if is_numeral tm then acc else
  match strip_comb tm with
  | (.const s _, args) => if ops.elem s then itlist term_atoms args acc else insert tm acc
  | _ => insert tm acc

partial def fm_atoms (tm : Term) (acc : List Term) : List Term :=
  match tm with
  | .comb (.const "~" _) p => fm_atoms p acc
  | .comb (.comb _ p) q =>
    if is_connective tm then fm_atoms p (fm_atoms q acc)
    else if is_rel ty rels tm then term_atoms ops p (term_atoms ops q acc)
    else acc
  | _ => acc

partial def relevant (ats : List Term) (tths : List (Thm × List Term)) : List Thm :=
  let (tths1, tths2) := tths.partition fun (_, a) => a.any fun t => mem t ats
  if tths1.isEmpty then [] else
  tths1.map (·.1) ++ relevant (itlist (union ∘ (·.2)) tths1 ats) tths2

end GEN_ASM_ARITH_TAC

open GEN_ASM_ARITH_TAC in
def GEN_ASM_ARITH_TAC (ty : HolM Ty) (rels ops : List String) (tac : Tactic) : Tactic := do
  let ty ← ty
  let full : Tactic :=
    REPEAT (FIRST_X_ASSUM fun th => do
      let th ← th
      if is_forall (concl th) then failwith "check" else MP_TAC th) THEN tac
  return fun (asl, w) => do
    let ths := (asl.map (·.2)).filter fun th => !is_forall (concl th)
    let tths := (ths.filter fun th => is_arith ty rels (concl th)).map fun th =>
      (th, fm_atoms ty rels ops (concl th) [])
    let rel := relevant (fm_atoms ty rels ops w []) tths
    if rel.length == ths.length || ths.any (fun th => concl th == .const "F" .bool)
    then (← full) (asl, w)
    else (do (← MAP_EVERY (fun th => MP_TAC (pure th)) rel THEN tac) (asl, w))
      <|> (do (← full) (asl, w))

def ASM_REAL_ARITH_TAC : Tactic :=
  GEN_ASM_ARITH_TAC (return real) ["=", "real_lt", "real_le", "real_gt", "real_ge"]
   ["real_add", "real_sub", "real_mul", "real_neg", "real_abs", "real_max",
    "real_min", "real_pow", "real_div", "real_inv", "real_of_num"]
   REAL_ARITH_TAC

/-! ### A few handy equivalential forms of transitivity. -/

hol_thm REAL_LE_TRANS_LE := prove
 (hol!`!x y:real. x <= y <=> (!z. y <= z ==> x <= z)`,
  MESON_TAC [REAL_LE_TRANS, REAL_LE_REFL])

hol_thm REAL_LE_TRANS_LTE := prove
 (hol!`!x y:real. x <= y <=> (!z. y < z ==> x <= z)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN
  DISCH_THEN (MP_TAC ∘ SPEC hol!`y + (x - y) / &2`) THEN REAL_ARITH_TAC)

hol_thm REAL_LE_TRANS_LT := prove
 (hol!`!x y:real. x <= y <=> (!z. y < z ==> x < z)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN
  DISCH_THEN (MP_TAC ∘ SPEC hol!`y + (x - y) / &2`) THEN REAL_ARITH_TAC)

/-! ### A simple "field" rule. -/

/-- Upstream's `REWR_CONV(GSYM REAL_POW_INV) o check (is_numeral o rand o rand)` -/
def REAL_FIELD.POW_INV_CONV : TermConv := fun tm => do
  if is_numeral (← rand (← rand tm)) then (← REWR_CONV (GSYM REAL_POW_INV)) tm
  else failwith "check"

instance : BasicConvs :=
  BasicConvs.extend inferInstance "REAL_FIELD.POW_INV_CONV" REAL_FIELD.POW_INV_CONV

hol_step do
  let net := enterGconv [] (← hol!`inv((x:real) pow n)`, (2, .named "REAL_FIELD.POW_INV_CONV"))
    empty_convnet
  let net ← itlistM (fun th net => net_of_thm false (SPEC_ALL th) net)
     [FORALL_SIMP, EXISTS_SIMP, real_div, REAL_INV_INV, REAL_INV_MUL,
      REAL_POW_ADD] net
  save_net "REAL_FIELD.norm_net" net
  freeze_net "REAL_FIELD.nz" [MESON [REAL_POW_EQ_0, REAL_OF_NUM_EQ]
       hol!`~(x pow n = &0) <=>
        ~((x:real) = &0) \/ (&n = &0) \/ ~(x pow n = &0)`]
  freeze_net "REAL_FIELD.T_IMP" [TAUT hol!`(T ==> p) <=> p`]
  freeze_rewrite_net "REAL_FIELD.lt_net" [REAL_ARITH hol!`x < y <=> x < y /\ ~(x = y)`]

namespace REAL_FIELD
variable [BasicConvs]

def easy_nz_conv : Conv :=
  LAND_CONV (FROZEN_REWRITE_CONV "REAL_FIELD.nz" TRY_CONV) THENC
  TRY_CONV (LAND_CONV REAL_RAT_REDUCE_CONV THENC
           FROZEN_REWRITE_CONV "REAL_FIELD.T_IMP" I)

def prenex_conv : Conv :=
  TOP_DEPTH_CONV BETA_CONV THENC
  NUM_REDUCE_CONV THENC
  TOP_DEPTH_CONV (FROZEN_CONV "REAL_FIELD.norm_net") THENC
  NNFC_CONV THENC DEPTH_BINOP_CONV hol!`(/\)` CONDS_CELIM_CONV THENC
  PRENEX_CONV THENC
  ONCE_DEPTH_CONV (FROZEN_CONV "REAL_FIELD.lt_net")

def setup_conv : Conv := NNF_CONV THENC WEAK_CNF_CONV THENC CONJ_CANON_CONV

def core_rule (t : Term) : HolM Thm := REAL_RING t <|> REAL_ARITH t

def is_inv : Term → Bool
  | .comb (.comb (.const "real_div" _) _) r | .comb (.const "real_inv" _) r => !is_ratconst r
  | _ => false

def BASIC_REAL_FIELD (tm : Term) : HolM Thm := do
  let itms := setify compare_term
    (← (find_terms (fun t => is_inv t && free_in t tm) tm).mapM fun t => rand t)
  let hyps ← itms.mapM fun t => CONV_RULE easy_nz_conv (SPEC t REAL_MUL_RINV)
  let tm' ← itlistM (fun th t => mk_imp (concl th, t)) hyps tm
  let th1 ← (← setup_conv) tm'
  let cjs := conjuncts (← rand (concl th1))
  let ths ← cjs.mapM core_rule
  let th2 ← EQ_MP (SYM th1) (end_itlistM (fun a b => CONJ a b) ths)
  rev_itlistM (fun h th => MP th h) hyps th2

end REAL_FIELD

def REAL_FIELD [BasicConvs] (tm : HolM Term) : HolM Thm := do
  let th0 ← (← REAL_FIELD.prenex_conv) (← tm)
  let (avs, bod) := strip_forall (← rand (concl th0))
  let th1 ← (← REAL_FIELD.setup_conv) bod
  let ths ← (conjuncts (← rand (concl th1))).mapM REAL_FIELD.BASIC_REAL_FIELD
  EQ_MP (SYM th0) (GENL (avs.map pure) (EQ_MP (SYM th1) (end_itlistM (fun a b => CONJ a b) ths)))

/-! ### Useful monotone mappings between R and (-1,1) -/

hol_thm REAL_SHRINK_RANGE := prove
 (hol!`!x. abs(x / (&1 + abs x)) < &1`,
  GEN_TAC THEN
  REWRITE_TAC [REAL_ABS_DIV, REAL_ARITH hol!`abs(&1 + abs x) = &1 + abs x`] THEN
  SIMP_TAC [REAL_LT_LDIV_EQ, REAL_ARITH hol!`&0 < &1 + abs x`] THEN
  REAL_ARITH_TAC)

hol_thm REAL_SHRINK_LT := prove
 (hol!`!x y. x / (&1 + abs x) < y / (&1 + abs y) <=> x < y`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC (REAL_ARITH
   hol!`(&0 < x' <=> &0 < x) /\ (&0 < y' <=> &0 < y) /\
    (abs x' < abs y' <=> abs x < abs y) /\ (abs y' < abs x' <=> abs y < abs x)
    ==> (x' < y' <=> x < y)`) THEN
  SIMP_TAC [REAL_LT_RDIV_EQ, REAL_ARITH hol!`&0 < &1 + abs x`, REAL_MUL_LZERO] THEN
  MAP_EVERY (fun t => SPEC_TAC (t, t)) [hol!`y:real`, hol!`x:real`] THEN
  REWRITE_TAC [MESON [] hol!`(!x y. P x y /\ P y x) <=> (!x y. P x y)`] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC [REAL_ABS_DIV, REAL_ARITH hol!`abs(&1 + abs x) = &1 + abs x`] THEN
  SIMP_TAC [REAL_LT_RDIV_EQ, REAL_ARITH hol!`&0 < &1 + abs x`] THEN
  ONCE_REWRITE_TAC [REAL_ARITH hol!`a / b * c:real = (a * c) / b`] THEN
  SIMP_TAC [REAL_LT_LDIV_EQ, REAL_ARITH hol!`&0 < &1 + abs x`] THEN
  REAL_ARITH_TAC)

hol_thm REAL_SHRINK_LE := prove
 (hol!`!x y. x / (&1 + abs x) <= y / (&1 + abs y) <=> x <= y`,
  REWRITE_TAC [GSYM REAL_NOT_LT, REAL_SHRINK_LT])

hol_thm REAL_SHRINK_EQ := prove
 (hol!`!x y. x / (&1 + abs x) = y / (&1 + abs y) <=> x = y`,
  REWRITE_TAC [GSYM REAL_LE_ANTISYM, REAL_SHRINK_LE])

hol_thm REAL_SHRINK_GALOIS := prove
 (hol!`!x y. x / (&1 + abs x) = y <=> abs y < &1 /\ y / (&1 - abs y) = x`,
  REPEAT GEN_TAC THEN EQ_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (SUBST1_TAC ∘ SYM) THEN
  ASM_REWRITE_TAC [REAL_SHRINK_RANGE] THEN
  ASM_SIMP_TAC [REAL_ABS_DIV, REAL_ARITH hol!`abs(&1 + abs x) = &1 + abs x`,
               REAL_ARITH hol!`abs y < &1 ==> abs(&1 - abs y) = &1 - abs y`] THEN
  MATCH_MP_TAC (REAL_ARITH hol!`x * inv y * inv z = x * &1 ==> x / y / z = x`) THEN
  AP_TERM_TAC THEN
  MATCH_MP_TAC (REAL_FIELD hol!`x * y = &1 ==> inv x * inv y = &1`) THEN
  REPEAT (POP_ASSUM MP_TAC) THEN CONV_TAC REAL_FIELD)

hol_thm REAL_GROW_SHRINK := prove
 (hol!`!x. x / (&1 + abs x) / (&1 - abs(x / (&1 + abs x))) = x`,
  MESON_TAC [REAL_SHRINK_GALOIS, REAL_SHRINK_RANGE])

hol_thm REAL_SHRINK_GROW_EQ := prove
 (hol!`!x. x / (&1 - abs x) / (&1 + abs(x / (&1 - abs x))) = x <=> abs x < &1`,
  MESON_TAC [REAL_SHRINK_GALOIS, REAL_SHRINK_RANGE])

hol_thm REAL_SHRINK_GROW := prove
 (hol!`!x. abs x < &1
       ==> x / (&1 - abs x) / (&1 + abs(x / (&1 - abs x))) = x`,
  REWRITE_TAC [REAL_SHRINK_GROW_EQ])

hol_load loadCalcRatMl

end HOL
