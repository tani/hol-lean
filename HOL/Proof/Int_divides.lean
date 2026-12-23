import HOL.Proof.Int
/-
Integer divisibility, congruences, gcd and lcm: the second part of `int.ml` of HOL Light (John
Harrison, University of Cambridge Computer Laboratory; copyright University of Cambridge 1998,
John Harrison 1998-2007; see its LICENSE).
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq
open IntSyntax

section
local notation "INT_ARITH" => INT_ARITH.basic
local notation "INT_ARITH_TAC" => INT_ARITH_TAC.basic
local notation "ASM_INT_ARITH_TAC" => ASM_INT_ARITH_TAC.basic

/-! ### Set up overloading so we can use same symbols for N, Z and even R. -/

hol_step do make_overloadable "divides" (← hol!`:A->A->bool`)
hol_step do make_overloadable "mod" (← hol!`:A->A->A->bool`)
hol_step do make_overloadable "coprime" (← hol!`:A#A->bool`)
hol_step do make_overloadable "gcd" (← hol!`:A#A->A`)
hol_step do make_overloadable "lcm" (← hol!`:A#A->A`)

/-! ### The general notion of congruence: just syntax for equivalence relation. -/

hol_step parse_as_infix ("==", (10, "right"))

hol_thm cong := new_definition
  hol!`(x == y) (rel:A->A->bool) <=> rel x y`

/-! ### Get real moduli defined and out of the way first. -/

hol_thm real_mod := new_definition
  hol!`real_mod n (x:real) y = ?q. integer q /\ x - y = q * n`

hol_step do overload_interface ("mod", ← hol!`real_mod`)

/-! ### Integer divisibility. -/

hol_step parse_as_infix ("divides", (12, "right"))

hol_step do overload_interface ("divides", ← hol!`int_divides:int->int->bool`)

hol_thm int_divides := new_definition
  hol!`a divides b <=> ?x:int. b = a * x`

hol_thm INT_DIVIDES_LE := prove
 (hol!`!x y:int. x divides y ==> abs(x) <= abs(y) \/ y = &0`,
  SIMP_TAC [int_divides, LEFT_IMP_EXISTS_THM, INT_ABS_MUL, INT_ENTIRE] THEN
  REWRITE_TAC [TAUT hol!`p \/ q \/ r <=> ~q /\ ~r ==> p`] THEN
  REWRITE_TAC [INT_ARITH hol!`x:int <= x * y <=> &0 <= x * (y - &1)`] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INT_LE_MUL THEN ASM_INT_ARITH_TAC)

/-! ### Integer congruences. -/

hol_step parse_as_prefix "mod"

hol_step do overload_interface ("mod", ← hol!`int_mod:int->int->int->bool`)

hol_thm int_mod := new_definition
  hol!`(mod n) x y = n divides (x - y)`

hol_thm int_congruent := prove
 (hol!`!x y n. (x == y) (mod n) <=> ?d. x - y = n * d`,
  REWRITE_TAC [int_mod, cong, int_divides])

hol_thm INT_CONG_IMP_EQ := prove
 (hol!`!x y n:int. abs(x - y) < n /\ (x == y) (mod n) ==> x = y`,
  REWRITE_TAC [int_congruent, GSYM int_divides] THEN
  REPEAT STRIP_TAC THEN FIRST_ASSUM (MP_TAC ∘ MATCH_MP INT_DIVIDES_LE) THEN
  ASM_INT_ARITH_TAC)

/-! ### Integer coprimality. -/

hol_step do overload_interface ("coprime", ← hol!`int_coprime:int#int->bool`)

hol_thm int_coprime := new_definition
 hol!`!a b. coprime(a,b) <=> ?x y. a * x + b * y = &1`

/-! ### A tactic for simple divisibility/congruence/coprimality goals. -/

hol_thm INTEGER_TAC.pth := INT_ARITH hol!`!a x. a = &0 <=> x = x + a`
hol_thm INTEGER_TAC.pth_neq := MESON [] hol!`~(x = y) ==> x = y \/ p ==> p`
hol_step do
  freeze_net "INTEGER_TAC.INT_SUB_0" [GSYM INT_SUB_0]
  freeze_rewrite_net "INTEGER_TAC.defs" [int_coprime, int_congruent, int_divides] true
  freeze_rewrite_net "INTEGER_TAC.exists" [LEFT_AND_EXISTS_THM, RIGHT_AND_EXISTS_THM,
              LEFT_OR_EXISTS_THM, RIGHT_OR_EXISTS_THM] true
  freeze_rewrite_net "INTEGER_TAC.entire" [GSYM INT_ENTIRE,
              TAUT hol!`a \/ (b /\ c) <=> (a \/ b) /\ (a \/ c)`] true

namespace INTEGER_TAC

def INT_POLYEQ_CONV : Conv :=
  FROZEN_REWRITE_CONV "INTEGER_TAC.INT_SUB_0" I THENC LAND_CONV INT_POLY_CONV

/-- Is the polynomial `t` equal to `v` plus monomials without `v`? -/
def is_defined (v t : Term) : HolM Bool := do
  let mons ← striplist (dest_binary "int_add") t
  return mem v mons && mons.all fun m => v == m || !free_in v m

/-- `|- eq <=> v = t` for the first of the variables that `eq` or its converse defines -/
def ISOLATE_VARIABLE (vars : List Term) (tm : Term) : HolM Thm := do
  let th ← (← INT_POLYEQ_CONV) tm
  let th' ← (← SYM_CONV THENC INT_POLYEQ_CONV) tm
  let find_defined (th : Thm) : HolM (Option Term) := do
    let p ← lhand (← rand (concl th))
    vars.findM? fun v => is_defined v p
  let (v, th1) ← match ← find_defined th with
    | some v => pure (v, th')
    | none => match ← find_defined th' with
      | some v => pure (v, th)
      | none => failwith "find"
  let th2 ← TRANS th1 (SPECL [← lhs (← rand (concl th1)), v] INTEGER_TAC.pth)
  CONV_RULE (RAND_CONV (RAND_CONV INT_POLY_CONV)) th2

def UNWIND_POLYS_CONV : TermConv := fun tm => do
  let (vars, bod) := strip_exists tm
  let cjs := conjuncts bod
  let th1 ← tryfind (ISOLATE_VARIABLE vars) cjs
  let eq ← lhand (concl th1)
  let bod' ← list_mk_conj (eq :: subtract cjs [eq])
  let th2 ← CONJ_ACI_RULE (mk_eq (bod, bod'))
  let th3 ← TRANS th2 (MK_CONJ th1 (REFL (← rand (← rand (concl th2)))))
  let v ← lhs (← lhand (← rand (concl th3)))
  let vars' := subtract vars [v] ++ [v]
  let th4 ← CONV_RULE (RAND_CONV (REWR_CONV UNWIND_THM2)) (MK_EXISTS v th3)
  let IMP_RULE (v v' : List Term) : HolM Thm := do
    let th ← itlistM (fun v th => SIMPLE_EXISTS v th) v' (← ASSUME bod)
    DISCH_ALL (itlistM (fun v th => SIMPLE_CHOOSE v th) v th)
  let th5 ← IMP_ANTISYM_RULE (IMP_RULE vars vars') (IMP_RULE vars' vars)
  TRANS th5 (itlistM (fun (v : Term) (th : Thm) => MK_EXISTS v th) (subtract vars [v]) th4)

def zero_tm : HolM Term := mk_intconst 0
def one_tm : HolM Term := mk_intconst 1

def isolate_monomials (vars : List Term) (tm : Term) : HolM (List Term × Term) := do
  let scrub_var (v m : Term) : HolM Term := do
    let ps' := subtract (← striplist (dest_binop mul_tm) m) [v]
    if ps'.isEmpty then one_tm else end_itlistM (mk_binop mul_tm) ps'
  let find_multipliers (v : Term) (mons : List Term) : HolM Term := do
    let mons2 ← (mons.filter fun m => free_in v m).mapM (scrub_var v)
    if mons2.isEmpty then zero_tm else end_itlistM (mk_binop add_tm) mons2
  let (cmons, vmons) := (← striplist (dest_binop add_tm) tm).partition fun m =>
    (intersect (frees m) vars).isEmpty
  let cofactors ← vars.mapM fun v => find_multipliers v vmons
  let cnc ← if cmons.isEmpty then zero_tm
    else mk_comb (neg_tm, ← end_itlistM (mk_binop add_tm) cmons)
  return (cofactors, cnc)

def isolate_variables (evs ps : List Term) (eq : Term) : HolM (Term × TmInst) := do
  let vars := evs.filter fun v => vfree_in v eq
  let (qs, p) ← isolate_monomials vars eq
  let rs := (qs ++ ps).filter fun t => type_of t == int
  let rs ← int_ideal_cofactors (rs.map pure) p
  return (eq, ← zip (← chop_list qs.length rs).1 vars)

def subst_in_poly (i : TmInst) (p : Term) : HolM Term := do
  rhs (concl (← INT_POLY_CONV (← vsubst i p)))

partial def solve_idealism (evs ps eqs : List Term) : HolM TmInst := do
  if evs.isEmpty then return [] else
  let (eq, cfs) ← tryfind (isolate_variables evs ps) eqs
  let evs' := subtract evs (cfs.map (·.2))
  let eqs' ← (subtract eqs [eq]).mapM (subst_in_poly cfs)
  return cfs ++ (← solve_idealism evs' ps eqs')

def GENVAR_EXISTS_CONV : List Term → Conv
  | [] => REFL_CONV
  | gv :: ogvs => GEN_ALPHA_CONV gv THENC BINDER_CONV (GENVAR_EXISTS_CONV ogvs)
where REFL_CONV : TermConv := fun tm => REFL tm

/-- Rename the existential variables apart from each other and from all the variables of the
goal, whose assumptions give the polynomials `ps` below. -/
def GENVAR_EXISTS_TAC : Tactic := return fun gl => do
  let n := genvar_index_goal gl
  let gvs := (strip_exists gl.2).1.zipIdx n |>.map fun (v, i) => mk_genvar (i, type_of v)
  (← CONV_TAC (GENVAR_EXISTS_CONV gvs)) gl

def EXISTS_POLY_TAC : Tactic := return fun gl => do
  let (evs, bod) := strip_exists gl.2
  let ps ← mapfilter (fun (_, th) => do check (fun t => type_of t == int) (← lhs (concl th))) gl.1
  let cfs ← solve_idealism evs ps (← (conjuncts bod).mapM fun t => lhs t)
  let zero ← zero_tm
  (← MAP_EVERY (fun v => EXISTS_TAC (pure (rev_assocd v cfs zero))) evs THEN
     REPEAT (POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING) gl

def SCRUB_NEQ_TAC : Thm_tactic := fun th => MATCH_MP_TAC (MATCH_MP INTEGER_TAC.pth_neq th)

/-- `REWRITE_TAC` with a net stored by `freeze_rewrite_net` -/
def FROZEN_REWRITE_TAC (name : String) : Tactic := CONV_TAC (TOP_DEPTH_CONV (FROZEN_CONV name))

end INTEGER_TAC

open INTEGER_TAC in
/-- The first version, for goals without `gcd` and `lcm` -/
def INTEGER_TAC.basic : Tactic :=
  FROZEN_REWRITE_TAC "INTEGER_TAC.defs" THEN
  REPEAT (STRIP_TAC ORELSE EQ_TAC) THEN
  FROZEN_REWRITE_TAC "INTEGER_TAC.exists" THEN
  CONV_TAC (REPEATC UNWIND_POLYS_CONV) THEN
  REPEAT (FIRST_X_ASSUM SCRUB_NEQ_TAC) THEN
  FROZEN_REWRITE_TAC "INTEGER_TAC.exists" THEN
  REPEAT (FIRST_X_ASSUM (MP_TAC ∘ SYM)) THEN
  CONV_TAC (ONCE_DEPTH_CONV INT_POLYEQ_CONV) THEN
  FROZEN_REWRITE_TAC "INTEGER_TAC.entire" THEN
  POP_ASSUM_LIST (fun _ => ALL_TAC) THEN
  REPEAT DISCH_TAC THEN GENVAR_EXISTS_TAC THEN
  CONV_TAC (ONCE_DEPTH_CONV INT_POLYEQ_CONV) THEN EXISTS_POLY_TAC

def INTEGER_RULE.basic (tm : HolM Term) : HolM Thm := prove (tm, INTEGER_TAC.basic)

local notation "INTEGER_TAC" => INTEGER_TAC.basic
local notation "INTEGER_RULE" => INTEGER_RULE.basic

/-! ### More div and rem properties. -/

hol_thm INT_DIVMOD_UNIQ := prove
 (hol!`!m n q r. m = q * n + r /\ &0 <= r /\ r < abs n
             ==> m div n = q /\ m rem n = r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN hol!`~(n = &0)` MP_TAC THENL [ASM_INT_ARITH_TAC, ALL_TAC] THEN
  DISCH_THEN (STRIP_ASSUME_TAC ∘ SPEC hol!`m:int` ∘ MATCH_MP INT_DIVISION) THEN
  ASM_CASES_TAC hol!`m div n = q` THENL
   [REPEAT (POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING, ALL_TAC] THEN
  SUBGOAL_THEN hol!`abs(m rem n - r) < abs n` MP_TAC THENL
   [ASM_INT_ARITH_TAC, MATCH_MP_TAC (TAUT hol!`~p ==> p ==> q`)] THEN
  MATCH_MP_TAC (INT_ARITH
   hol!`&1 * abs n <= abs(q - m div n) * abs n /\
    abs(m rem n - r) = abs((q - m div n) * n)
    ==> ~(abs(m rem n - r) < abs n)`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INT_LE_RMUL THEN ASM_INT_ARITH_TAC,
    AP_TERM_TAC THEN REPEAT (POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING])

hol_thm INT_DIV_UNIQ := prove
 (hol!`!m n q r. m = q * n + r /\ &0 <= r /\ r < abs n
             ==> m div n = q`,
  MESON_TAC [INT_DIVMOD_UNIQ])

hol_thm INT_REM_UNIQ := prove
 (hol!`!m n q r. m = q * n + r /\ &0 <= r /\ r < abs n
             ==> m rem n = r`,
    MESON_TAC [INT_DIVMOD_UNIQ])

hol_thm (INT_DIV_LT, INT_REM_LT) := (CONJ_PAIR ∘ prove)
 (hol!`(!m n. (~(n = &0) ==> &0 <= m) /\ m < n ==> m div n = &0) /\
   (!m n. (~(n = &0) ==> &0 <= m) /\ m < n ==> m rem n = m)`,
  REWRITE_TAC [AND_FORALL_THM] THEN REPEAT GEN_TAC THEN
  ASM_CASES_TAC hol!`n:int = &0` THEN ASM_REWRITE_TAC [INT_DIV_0, INT_REM_0] THEN
  REWRITE_TAC [TAUT hol!`(p ==> q) /\ (p ==> r) <=> p ==> q /\ r`] THEN
  STRIP_TAC THEN MATCH_MP_TAC INT_DIVMOD_UNIQ THEN ASM_INT_ARITH_TAC)

hol_thm (INT_DIV_RNEG, INT_REM_RNEG) := (CONJ_PAIR ∘ prove)
 (hol!`(!m n. m div (--n) = --(m div n)) /\
   (!m n. m rem (--n) = m rem n)`,
  REWRITE_TAC [AND_FORALL_THM] THEN REPEAT GEN_TAC THEN
  ASM_CASES_TAC hol!`n:int = &0` THEN
  ASM_REWRITE_TAC [INT_DIV_0, INT_REM_0, INT_NEG_0] THEN
  MATCH_MP_TAC INT_DIVMOD_UNIQ THEN
  MP_TAC (SPECL [hol!`m:int`, hol!`n:int`] INT_DIVISION) THEN
  ASM_INT_ARITH_TAC)

hol_thm INT_REM_RABS := prove
 (hol!`!x y. x rem (abs y) = x rem y`,
  REWRITE_TAC [FORALL_INT_CASES, INT_ABS_NEG, INT_REM_RNEG, INT_ABS_NUM])

hol_thm INT_REM_REM := prove
 (hol!`!m n. (m rem n) rem n = m rem n`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC hol!`n:int = &0` THEN ASM_REWRITE_TAC [INT_REM_0] THEN
  MATCH_MP_TAC INT_REM_UNIQ THEN EXISTS_TAC hol!`&0:int` THEN
  REWRITE_TAC [INT_MUL_LZERO, INT_ADD_LID] THEN
  ASM_MESON_TAC [INT_DIVISION])

hol_thm INT_REM_EQ := prove
 (hol!`!m n p. m rem p = n rem p <=> (m == n) (mod p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC [int_congruent] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC hol!`m div p - n div p` THEN
    MP_TAC (SPECL [hol!`m:int`, hol!`p:int`] INT_DIVISION_SIMP) THEN
    MP_TAC (SPECL [hol!`n:int`, hol!`p:int`] INT_DIVISION_SIMP) THEN
    ASM_REWRITE_TAC [] THEN CONV_TAC INT_RING,
    REWRITE_TAC [LEFT_IMP_EXISTS_THM, INT_EQ_SUB_RADD] THEN
    X_GEN_TAC hol!`d:int` THEN DISCH_THEN SUBST1_TAC THEN
    ASM_CASES_TAC hol!`p:int = &0` THEN
    ASM_REWRITE_TAC [INT_REM_0, INT_MUL_LZERO, INT_ADD_LID] THEN
    MATCH_MP_TAC INT_REM_UNIQ THEN EXISTS_TAC hol!`n div p + d` THEN
    MP_TAC (SPECL [hol!`n:int`, hol!`p:int`] INT_DIVISION) THEN
    ASM_SIMP_TAC [] THEN CONV_TAC INT_RING])

hol_thm (INT_DIV_ZERO, INT_REM_ZERO) := (CONJ_PAIR ∘ prove)
 (hol!`(!n. &0 div n = &0) /\ (!n. &0 rem n = &0)`,
  REWRITE_TAC [AND_FORALL_THM] THEN GEN_TAC THEN
  ASM_CASES_TAC hol!`n:int = &0` THEN ASM_REWRITE_TAC [INT_DIV_0, INT_REM_0] THEN
  MATCH_MP_TAC INT_DIVMOD_UNIQ THEN
  ASM_INT_ARITH_TAC)

hol_thm INT_REM_EQ_0 := prove
 (hol!`!m n. m rem n = &0 <=> n divides m`,
  REPEAT GEN_TAC THEN
  SUBST1_TAC (SYM (SPEC hol!`n:int` INT_REM_ZERO)) THEN
  REWRITE_TAC [INT_REM_EQ] THEN CONV_TAC INTEGER_RULE)

hol_thm INT_MUL_DIV_EQ := prove
 (hol!`(!m n. n * m div n = m <=> n divides m) /\
   (!m n. m div n * n = m <=> n divides m)`,
  REWRITE_TAC [AND_FORALL_THM] THEN REPEAT GEN_TAC THEN
  MP_TAC (SPECL [hol!`m:int`, hol!`n:int`] INT_DIVISION_SIMP) THEN
  REWRITE_TAC [GSYM INT_REM_EQ_0] THEN CONV_TAC INT_RING)

hol_thm INT_CONG_LREM := prove
 (hol!`!x y n. (x rem n == y) (mod n) <=> (x == y) (mod n)`,
  REWRITE_TAC [GSYM INT_REM_EQ, INT_REM_REM])

hol_thm INT_CONG_RREM := prove
 (hol!`!x y n. (x == y rem n) (mod n) <=> (x == y) (mod n)`,
  REWRITE_TAC [GSYM INT_REM_EQ, INT_REM_REM])

hol_thm INT_REM_MOD_SELF := prove
 (hol!`!m n. (m rem n == m) (mod n)`,
  REWRITE_TAC [INT_CONG_LREM] THEN CONV_TAC INTEGER_RULE)

hol_thm INT_REM_REM_MUL := prove
 (hol!`(!m n p. m rem (n * p) rem n = m rem n) /\
   (!m n p. m rem (n * p) rem p = m rem p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC [INT_REM_EQ] THENL
   [MP_TAC (ISPECL [hol!`m:int`, hol!`n * p:int`] INT_REM_MOD_SELF),
    MP_TAC (ISPECL [hol!`m:int`, hol!`n * p:int`] INT_REM_MOD_SELF)] THEN
  CONV_TAC INTEGER_RULE)

hol_thm INT_CONG_SOLVE_BOUNDS := prove
 (hol!`!a n:int. ~(n = &0) ==> ?x. &0 <= x /\ x < abs n /\ (x == a) (mod n)`,
  MESON_TAC [INT_DIVISION, INT_REM_MOD_SELF])

hol_thm INT_NEG_REM := prove
 (hol!`!n p. --(n rem p) rem p = --n rem p`,
  REPEAT GEN_TAC THEN REWRITE_TAC [INT_REM_EQ] THEN
  MATCH_MP_TAC (INTEGER_RULE
   hol!`(a:int == b) (mod n) ==> (--a == --b) (mod n)`) THEN
  REWRITE_TAC [INT_REM_MOD_SELF])

hol_thm INT_ADD_REM := prove
 (hol!`!m n p. (m rem p + n rem p) rem p = (m + n) rem p`,
  REPEAT GEN_TAC THEN REWRITE_TAC [INT_REM_EQ] THEN MATCH_MP_TAC (INTEGER_RULE
   hol!`(x:int == x') (mod n) /\ (y == y') (mod n)
    ==> (x + y == x' + y') (mod n)`) THEN
  REWRITE_TAC [INT_REM_MOD_SELF])

hol_thm INT_SUB_REM := prove
 (hol!`!m n p. (m rem p - n rem p) rem p = (m - n) rem p`,
  REPEAT GEN_TAC THEN REWRITE_TAC [INT_REM_EQ] THEN MATCH_MP_TAC (INTEGER_RULE
   hol!`(x:int == x') (mod n) /\ (y == y') (mod n)
    ==> (x - y == x' - y') (mod n)`) THEN
  REWRITE_TAC [INT_REM_MOD_SELF])

hol_thm INT_MUL_REM := prove
 (hol!`!m n p. (m rem p * n rem p) rem p = (m * n) rem p`,
  REPEAT GEN_TAC THEN REWRITE_TAC [INT_REM_EQ] THEN MATCH_MP_TAC (INTEGER_RULE
   hol!`(x:int == x') (mod n) /\ (y == y') (mod n)
    ==> (x * y == x' * y') (mod n)`) THEN
  REWRITE_TAC [INT_REM_MOD_SELF])

hol_thm INT_POW_REM := prove
 (hol!`!m n p. ((m rem p) pow n) rem p = (m pow n) rem p`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC [INT_POW] THEN
  GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM INT_MUL_REM] THEN
  ASM_REWRITE_TAC [] THEN REWRITE_TAC [INT_REM_REM] THEN
  REWRITE_TAC [INT_MUL_REM])

hol_thm (INT_OF_NUM_DIV, INT_OF_NUM_REM) := (CONJ_PAIR ∘ prove)
 (hol!`(!m n. &m div &n = &(m DIV n)) /\
   (!m n. &m rem &n = &(m MOD n))`,
  REWRITE_TAC [AND_FORALL_THM] THEN REPEAT GEN_TAC THEN
  ASM_CASES_TAC hol!`n = 0` THEN
  ASM_REWRITE_TAC [INT_DIV_0, INT_REM_0, DIV_ZERO, MOD_ZERO] THEN
  MATCH_MP_TAC INT_DIVMOD_UNIQ THEN
  REWRITE_TAC [INT_OF_NUM_MUL, INT_OF_NUM_ADD, INT_ABS_NUM] THEN
  REWRITE_TAC [INT_POS, INT_OF_NUM_EQ, INT_OF_NUM_LT] THEN
  MATCH_MP_TAC DIVISION THEN ASM_REWRITE_TAC [])

hol_thm (INT_DIV_REFL, INT_REM_REFL) := (CONJ_PAIR ∘ prove)
 (hol!`(!n. n div n = if n = &0 then &0 else &1) /\
   (!n. n rem n = &0)`,
  REWRITE_TAC [AND_FORALL_THM] THEN X_GEN_TAC hol!`n:int` THEN
  COND_CASES_TAC THENL [ASM_MESON_TAC [INT_DIV_0, INT_REM_0], ALL_TAC] THEN
  MATCH_MP_TAC INT_DIVMOD_UNIQ THEN ASM_INT_ARITH_TAC)

hol_thm (INT_DIV_LNEG, INT_REM_LNEG) := (CONJ_PAIR ∘ prove)
 (hol!`(!m n. --m div n =
          if m rem n = &0 then --(m div n) else --(m div n) - int_sgn n) /\
   (!m n. --m rem n =
          if m rem n = &0 then &0 else abs n - m rem n)`,
  REWRITE_TAC [AND_FORALL_THM] THEN MAP_EVERY X_GEN_TAC [hol!`m:int`, hol!`n:int`] THEN
  ASM_CASES_TAC hol!`n:int = &0` THENL
   [ASM_REWRITE_TAC [INT_DIV_0, INT_REM_0, INT_SGN_0] THEN INT_ARITH_TAC,
    ALL_TAC] THEN
  MATCH_MP_TAC INT_DIVMOD_UNIQ THEN
  FIRST_ASSUM (MP_TAC ∘ SPEC hol!`m:int` ∘ MATCH_MP INT_DIVISION) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC [INT_SGN_ABS_ALT, INT_ARITH
   hol!`--m:int = (--x - y) * z + w <=> m = x * z + y * z - w`] THEN
  ASM_REWRITE_TAC [] THEN ASM_INT_ARITH_TAC)

hol_thm INT_DIV_NEG2 := prove
 (hol!`!m n. --m div --n = if m rem n = &0 then m div n else m div n + int_sgn n`,
  REWRITE_TAC [INT_DIV_RNEG, INT_DIV_LNEG, INT_SGN_NEG, INT_REM_RNEG] THEN
  INT_ARITH_TAC)

hol_thm INT_REM_NEG2 := prove
 (hol!`!m n. --m rem --n = if m rem n = &0 then &0 else abs n - m rem n`,
  REWRITE_TAC [INT_REM_LNEG, INT_REM_RNEG] THEN INT_ARITH_TAC)

hol_thm (INT_DIV_1, INT_REM_1) := (CONJ_PAIR ∘ prove)
 (hol!`(!n. n div &1 = n) /\
   (!n. n rem &1 = &0)`,
  REWRITE_TAC [AND_FORALL_THM] THEN GEN_TAC THEN
  MATCH_MP_TAC INT_DIVMOD_UNIQ THEN INT_ARITH_TAC)

hol_thm (INT_DIV_MUL, INT_REM_MUL) := (CONJ_PAIR ∘ prove)
 (hol!`((!m n. ~(n = &0) ==> (m * n) div n = m) /\
    (!m n. ~(m = &0) ==> (m * n) div m = n)) /\
   ((!m n. (m * n) rem n = &0) /\
    (!m n. (m * n) rem m = &0))`,
  MATCH_MP_TAC (TAUT
   hol!`((p ==> p') /\ (q ==> q')) /\ p /\ q ==> (p /\ p') /\ (q /\ q')`) THEN
  CONJ_TAC THENL [MESON_TAC [INT_MUL_SYM], REWRITE_TAC [AND_FORALL_THM]] THEN
  REPEAT GEN_TAC THEN ASM_CASES_TAC hol!`n:int = &0` THEN
  ASM_REWRITE_TAC [INT_REM_0, INT_MUL_RZERO] THEN
  MATCH_MP_TAC INT_DIVMOD_UNIQ THEN ASM_INT_ARITH_TAC)

hol_thm INT_DIV_LT_EQ := prove
 (hol!`!a b c. &0 < a ==> (b div a < c <=> b < a * c)`,
  GEN_REWRITE_TAC I [FORALL_INT_CASES] THEN
  REWRITE_TAC [INT_ARITH hol!`~(&0:int < -- &n)`] THEN X_GEN_TAC hol!`n:num` THEN
  REWRITE_TAC [RIGHT_FORALL_IMP_THM, INT_OF_NUM_LT] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [FORALL_INT_CASES] THEN
  MATCH_MP_TAC (TAUT hol!`p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC [INT_OF_NUM_DIV, FORALL_INT_CASES] THEN
    REWRITE_TAC [INT_MUL_RNEG, INT_OF_NUM_MUL] THEN
    REWRITE_TAC [INT_OF_NUM_LT, INT_ARITH hol!`~(&m:int < -- &n)`] THEN
    ASM_SIMP_TAC [RDIV_LT_EQ, LE_1],
    DISCH_TAC] THEN
  X_GEN_TAC hol!`m:num` THEN
  REWRITE_TAC [INT_DIV_LNEG] THEN COND_CASES_TAC THENL
   [MP_TAC (SPECL [hol!`&m:int`, hol!`&n:int`] INT_DIVISION) THEN
    MAP_EVERY ABBREV_TAC [hol!`q = &m div &n`, hol!`r = &m rem &n`] THEN
    ASM_SIMP_TAC [INT_OF_NUM_EQ, LE_1] THEN DISCH_TAC THEN
    REWRITE_TAC [INT_ARITH hol!`--(q * &n + &0:int) = &n * --q`] THEN
    ASM_SIMP_TAC [INT_LT_LMUL_EQ, INT_OF_NUM_LT],
    ALL_TAC] THEN
  ASM_SIMP_TAC [INT_SGN, INT_OF_NUM_LT, LE_1] THEN
  REWRITE_TAC [INT_LT_SUB_RADD, GSYM INT_LE_DISCRETE] THEN
  ASM_REWRITE_TAC [INT_ARITH hol!`--a:int <= b <=> ~(a < --b)`] THEN
  REWRITE_TAC [INT_ARITH
   hol!`(~(m:int < n * --c) <=> --m < n * c) <=> ~(m = n * --c)`] THEN
  ASM_MESON_TAC [INT_REM_MUL])

hol_thm INT_LE_DIV_EQ := prove
 (hol!`!a b c. &0 < a ==> (c <= b div a <=> a * c <= b)`,
  SIMP_TAC [GSYM INT_NOT_LT, INT_DIV_LT_EQ])

hol_thm INT_DIV_LE_EQ := prove
 (hol!`!a b c. &0 < a ==> (b div a <= c <=> b < a * (c + &1))`,
  SIMP_TAC [INT_LE_DISCRETE, INT_DIV_LT_EQ])

hol_thm INT_LT_DIV_EQ := prove
 (hol!`!a b c. &0 < a ==> (c < b div a <=> a * (c + &1) <= b)`,
  SIMP_TAC [GSYM INT_NOT_LE, INT_DIV_LE_EQ])

hol_thm INT_DIV_LE := prove
 (hol!`!m n. abs(m div n) <= abs m`,
  GEN_REWRITE_TAC BINDER_CONV [FORALL_INT_CASES] THEN
  REWRITE_TAC [INT_DIV_RNEG, INT_ABS_NEG] THEN
  GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN X_GEN_TAC hol!`n:num` THEN
  ASM_CASES_TAC hol!`n = 0` THEN
  ASM_REWRITE_TAC [INT_DIV_0, INT_ABS_NUM, INT_ABS_POS] THEN
  REWRITE_TAC [INT_ARITH hol!`abs(x:int) <= a <=> --a <= x /\ x <= a`] THEN
  ASM_SIMP_TAC [INT_LE_DIV_EQ, INT_DIV_LE_EQ, INT_OF_NUM_LT, LE_1] THEN
  X_GEN_TAC hol!`m:int` THEN MATCH_MP_TAC (INT_ARITH
   hol!`&0:int < n /\ abs m * &1 <= abs m * n
    ==> n * --abs m <= m /\ m < n * (abs m + &1)`) THEN
  ASM_SIMP_TAC [INT_OF_NUM_LT, LE_1] THEN
  MATCH_MP_TAC INT_LE_LMUL THEN REWRITE_TAC [INT_ABS_POS] THEN
  ASM_SIMP_TAC [INT_OF_NUM_LE, LE_1])

hol_thm (INT_DIV_DIV, INT_REM_MUL_REM) := (CONJ_PAIR ∘ prove)
 (hol!`(!m n p. &0 <= n ==> (m div n) div p = m div (n * p)) /\
   (!m n p. &0 <= n ==> m rem (n * p) = n * (m div n) rem p + m rem n)`,
  REWRITE_TAC [AND_FORALL_THM] THEN REPEAT GEN_TAC THEN
  ASM_CASES_TAC hol!`n:int = &0` THEN
  ASM_REWRITE_TAC [INT_MUL_LZERO, INT_DIV_0, INT_REM_0,
                  INT_DIV_ZERO, INT_ADD_LID, INT_LE_LT] THEN
  ASM_CASES_TAC hol!`&0:int < n` THEN ASM_REWRITE_TAC [] THEN
  ASM_CASES_TAC hol!`p:int = &0` THEN
  ASM_REWRITE_TAC [INT_MUL_RZERO, INT_DIV_0, INT_REM_0] THENL
   [REWRITE_TAC [INT_REM_DIV] THEN INT_ARITH_TAC, ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [EQ_SYM_EQ] THEN
  MATCH_MP_TAC INT_DIVMOD_UNIQ THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC [INT_REM_DIV] THEN INT_ARITH_TAC,
    ASM_SIMP_TAC [INT_LE_ADD, INT_LE_MUL, INT_LT_IMP_LE, INT_DIVISION],
    TRANS_TAC INT_LTE_TRANS hol!`n * (abs p - &1) + n:int` THEN CONJ_TAC THENL
     [MATCH_MP_TAC INT_LET_ADD2 THEN ASM_SIMP_TAC [INT_LT_REM] THEN
      ASM_SIMP_TAC [INT_LE_LMUL_EQ, INT_LE_SUB_LADD, GSYM INT_LT_DISCRETE] THEN
      ASM_SIMP_TAC [INT_DIVISION],
      REWRITE_TAC [INT_ARITH hol!`n * (p - &1) + n:int = n * p`, INT_ABS_MUL] THEN
      MATCH_MP_TAC INT_LE_RMUL THEN INT_ARITH_TAC]])

hol_thm INT_DIV_EQ_0 := prove
 (hol!`!m n. m div n = &0 <=> n = &0 \/ &0 <= m /\ m < abs n`,
  GEN_REWRITE_TAC BINDER_CONV [FORALL_INT_CASES] THEN
  REWRITE_TAC [INT_DIV_RNEG, INT_NEG_EQ_0, INT_ABS_NEG] THEN
  MAP_EVERY X_GEN_TAC [hol!`m:int`, hol!`n:num`] THEN ASM_CASES_TAC hol!`n = 0` THEN
  ASM_REWRITE_TAC [INT_DIV_0, INT_OF_NUM_EQ, INT_ABS_NUM] THEN
  ASM_SIMP_TAC [GSYM INT_LE_ANTISYM, INT_DIV_LE_EQ, INT_LE_DIV_EQ, CONJ_SYM,
               INT_OF_NUM_LT, LE_1, INT_ADD_LID, INT_MUL_RZERO, INT_MUL_RID])

hol_thm INT_REM_EQ_SELF := prove
 (hol!`!m n. m rem n = m <=> n = &0 \/ &0 <= m /\ m < abs n`,
  REWRITE_TAC [INT_REM_DIV, INT_ARITH hol!`m - x:int = m <=> x = &0`] THEN
  REWRITE_TAC [INT_DIV_EQ_0, INT_ENTIRE] THEN INT_ARITH_TAC)

hol_thm INT_REM_UNIQUE := prove
 (hol!`!m n p. m rem n = p <=>
           (n = &0 /\ m = p \/ &0 <= p /\ p < abs n) /\ (m == p) (mod n)`,
  SMT_TAC [INT_REM_EQ, INT_REM_EQ_SELF, INT_REM_REM])

hol_thm INT_DIV_REM := prove
 (hol!`!m n p. &0 <= n ==> (m div n) rem p = (m rem (n * p)) div n`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC hol!`n:int = &0` THEN
  ASM_REWRITE_TAC [INT_LE_LT, INT_DIV_0, INT_REM_ZERO] THEN DISCH_TAC THEN
  ASM_SIMP_TAC [INT_REM_MUL_REM, INT_LT_IMP_LE] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_DIV_UNIQ THEN
  EXISTS_TAC hol!`m rem n` THEN ASM_SIMP_TAC [INT_DIVISION] THEN
  REWRITE_TAC [INT_ADD_AC, INT_MUL_AC])

hol_thm INT_REM_REM_LE := prove
 (hol!`!m n p. ~(n = &0) /\ abs n <= abs p ==> m rem n rem p = m rem n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC [INT_REM_EQ_SELF] THEN
  ASM_CASES_TAC hol!`p:int = &0` THEN ASM_REWRITE_TAC [INT_REM_POS_EQ] THEN
  TRANS_TAC INT_LTE_TRANS hol!`abs n:int` THEN ASM_MESON_TAC [INT_DIVISION])

hol_thm INT_LE_DIV := prove
 (hol!`!m n. &0 <= m /\ &0 <= n ==> &0 <= m div n`,
  REWRITE_TAC [GSYM INT_FORALL_POS, IMP_CONJ, RIGHT_FORALL_IMP_THM] THEN
  REWRITE_TAC [INT_OF_NUM_DIV, INT_POS])

hol_thm INT_LT_DIV := prove
 (hol!`!m n. &0 < n /\ n <= m ==> &0 < m div n`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC [INT_ARITH hol!`&0:int < x <=> &0 <= x /\ ~(x = &0)`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INT_LE_DIV THEN ASM_INT_ARITH_TAC,
    REWRITE_TAC [INT_DIV_EQ_0] THEN ASM_INT_ARITH_TAC])

hol_thm INT_REM_LE_EQ := prove
 (hol!`!m n. m rem n <= m <=> n = &0 \/ &0 <= m`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC hol!`n:int = &0` THEN
  ASM_SIMP_TAC [INT_REM_0, INT_LE_REFL] THEN
  EQ_TAC THENL [ASM_MESON_TAC [INT_REM_POS, INT_LE_TRANS], ALL_TAC] THEN
  ONCE_REWRITE_TAC [GSYM INT_REM_RABS] THEN
  MAP_EVERY (fun t => SPEC_TAC (t,t)) [hol!`m:int`, hol!`n:int`] THEN
  REWRITE_TAC [GSYM INT_FORALL_POS, GSYM INT_FORALL_ABS] THEN
  REWRITE_TAC [INT_OF_NUM_CLAUSES, INT_OF_NUM_REM, MOD_LE])

hol_thm INT_REM_LE := prove
 (hol!`!m n p. (n = &0 \/ &0 <= m) /\ m <= p ==> m rem n <= p`,
  MESON_TAC [INT_REM_LE_EQ, INT_LE_TRANS])

hol_thm INT_REM_MUL_ADD := prove
 (hol!`(!m n p. (m * n + p) rem n = p rem n) /\
   (!m n p. (n * m + p) rem n = p rem n) /\
   (!m n p. (p + m * n) rem n = p rem n) /\
   (!m n p. (p + n * m) rem n = p rem n)`,
  ONCE_REWRITE_TAC [GSYM INT_ADD_REM] THEN
  REWRITE_TAC [INT_REM_MUL, INT_ADD_LID, INT_ADD_RID, INT_REM_REM])

hol_thm INT_DIV_MUL_ADD := prove
 (hol!`(!m n p. ~(n = &0) ==> (m * n + p) div n = m + p div n) /\
   (!m n p. ~(n = &0) ==> (n * m + p) div n = m + p div n) /\
   (!m n p. ~(n = &0) ==> (p + m * n) div n = p div n + m) /\
   (!m n p. ~(n = &0) ==> (p + n * m) div n = p div n + m)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INT_DIV_UNIQ THEN
  EXISTS_TAC hol!`p rem n` THEN
  MP_TAC (SPECL [hol!`p:int`, hol!`n:int`] INT_DIVISION) THEN
  ASM_REWRITE_TAC [] THEN ASM_INT_ARITH_TAC)

hol_thm INT_CONG_DIV2 := prove
 (hol!`!a b m n.
      (a == b) (mod (m * n)) ==> (a div m == b div m) (mod n)`,
  GEN_REWRITE_TAC (funpow 2 BINDER_CONV) [FORALL_INT_CASES] THEN
  REWRITE_TAC [INT_DIV_RNEG, INT_MUL_LNEG,
     INTEGER_RULE hol!`(--a:int == --b) (mod n) <=> (a == b) (mod n)`,
     INTEGER_RULE hol!`(a:int == b) (mod(--n)) <=> (a == b) (mod n)`] THEN
  SIMP_TAC [GSYM INT_REM_EQ, INT_DIV_REM, INT_POS])

hol_thm INT_REM_2_CASES := prove
 (hol!`!n. n rem &2 = &0 \/ n rem &2 = &1`,
  GEN_TAC THEN MP_TAC (SPECL [hol!`n:int`, hol!`&2:int`] INT_DIVISION) THEN
  INT_ARITH_TAC)

hol_thm NOT_INT_REM_2 := prove
 (hol!`(!n. ~(n rem &2 = &0) <=> n rem &2 = &1) /\
   (!n. ~(n rem &2 = &1) <=> n rem &2 = &0)`,
  REWRITE_TAC [AND_FORALL_THM] THEN MP_TAC INT_REM_2_CASES THEN
  MATCH_MP_TAC MONO_FORALL THEN INT_ARITH_TAC)

hol_thm INT_REM_2_DIVIDES := prove
 (hol!`(!n. n rem &2 = &0 <=> &2 divides n) /\
   (!n. n rem &2 = &1 <=> ~(&2 divides n))`,
  REWRITE_TAC [GSYM (CONJUNCT1 NOT_INT_REM_2)] THEN
  REWRITE_TAC [INT_REM_EQ_0])

hol_thm INT_REM_2_EXPAND := prove
 (hol!`!x. x rem &2 = if &2 divides x then &0 else &1`,
  MESON_TAC [INT_REM_2_DIVIDES])

hol_thm INT_REM_2_NEG := prove
 (hol!`!x. --x rem &2 = x rem &2`,
  GEN_TAC THEN REWRITE_TAC [INT_REM_2_EXPAND] THEN
  REWRITE_TAC [INTEGER_RULE hol!`(a:int) divides --x <=> a divides x`])

hol_thm INT_DIVIDES_DIV_SELF := prove
 (hol!`!n d. d divides n ==> n div d divides n`,
  MESON_TAC [INT_MUL_DIV_EQ, int_divides])

hol_thm INT_DIV_BY_DIV := prove
 (hol!`!m n:int. ~(n = &0) /\ m divides n ==> n div (n div m) = m`,
  MESON_TAC [INT_DIVIDES_DIV_SELF, INT_MUL_DIV_EQ, INT_RING
    hol!`a * x:int = n /\ a * y = n /\ ~(n = &0) ==> x = y`])

hol_thm INT_DIVIDES_DIV_DIVIDES := prove
 (hol!`!n d e. d divides n /\ (n = &0 ==> e = &0)
           ==> (n div d divides e <=> n divides d * e)`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV ∘ LAND_CONV) [GSYM (CONJUNCT1 INT_MUL_DIV_EQ)] THEN
  ASM_CASES_TAC hol!`e:int = &0` THEN ASM_REWRITE_TAC [] THEN INTEGER_TAC)

hol_thm INT_DIVIDES_DIVIDES_DIV := prove
 (hol!`!n d e. d divides n ==> (e divides (n div d) <=> (d * e) divides n)`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM (CONJUNCT1 INT_MUL_DIV_EQ)] THEN
  ASM_CASES_TAC hol!`d:int = &0` THEN ASM_REWRITE_TAC [INT_DIV_ZERO, INT_DIV_0] THEN
  INTEGER_TAC)

hol_thm INT_DIVIDES_DIVIDES_DIV_EQ := prove
 (hol!`!n d e. d divides n /\ e divides (n div d) <=> (d * e) divides n`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC (TAUT
   hol!`(r ==> p) /\ (p ==> (q <=> r)) ==> (p /\ q <=> r)`) THEN
  REWRITE_TAC [INT_DIVIDES_DIVIDES_DIV] THEN INTEGER_TAC)

/-! ### Arithmetic operations also on div and rem, hence the whole lot. -/

hol_thm INT_DIVMOD_CONV.pth := prove
   (hol!`q * n + r = m ==> &0 <= r ==> r < abs n ==> m div n = q /\ m rem n = r`,
    MESON_TAC [INT_DIVMOD_UNIQ])

/-- `|- x div y = k /\ x rem y = l` -/
def INT_DIVMOD_CONV (x y : Rat) : HolM Thm := do
  let k ← mk_intconst (x.num / y.num : Int)
  let l ← mk_intconst (x.num % y.num : Int)
  let v (s : String) : Term := .var s int
  let th0 ← INST [(← mk_intconst x, v "m"), (← mk_intconst y, v "n"), (k, v "q"), (l, v "r")]
    INT_DIVMOD_CONV.pth
  let tm0 ← lhand (← lhand (concl th0))
  let th1 ← (← LAND_CONV INT_MUL_CONV THENC INT_ADD_CONV) tm0
  let th2 ← MP th0 th1
  let tm2 ← lhand (concl th2)
  let th3 ← MP th2 (EQT_ELIM (INT_LE_CONV tm2))
  let tm3 ← lhand (concl th3)
  MP th3 (EQT_ELIM (apply_conv (RAND_CONV INT_ABS_CONV THENC INT_LT_CONV) tm3))

def INT_DIV_CONV : TermConv := fun tm => withFailure "INT_DIV_CONV" do
  let (l, r) ← dest_binop (.const "div" iii) tm
  CONJUNCT1 (INT_DIVMOD_CONV (← dest_intconst l) (← dest_intconst r))

def INT_REM_CONV : TermConv := fun tm => withFailure "INT_MOD_CONV" do
  let (l, r) ← dest_binop (.const "rem" iii) tm
  CONJUNCT2 (INT_DIVMOD_CONV (← dest_intconst l) (← dest_intconst r))

/-- The conversions of `int_red_conv_list`, by name -/
def int_red_conv? : String → Option Conv
  | "INT_LE_CONV" => some INT_LE_CONV
  | "INT_LT_CONV" => some INT_LT_CONV
  | "INT_GE_CONV" => some INT_GE_CONV
  | "INT_GT_CONV" => some INT_GT_CONV
  | "INT_EQ_CONV" => some INT_EQ_CONV
  | "CHANGED_CONV INT_NEG_CONV" => some (CHANGED_CONV INT_NEG_CONV)
  | "INT_SGN_CONV" => some INT_SGN_CONV
  | "INT_ABS_CONV" => some INT_ABS_CONV
  | "INT_ADD_CONV" => some INT_ADD_CONV
  | "INT_SUB_CONV" => some INT_SUB_CONV
  | "INT_MUL_CONV" => some INT_MUL_CONV
  | "INT_DIV_CONV" => some INT_DIV_CONV
  | "INT_REM_CONV" => some INT_REM_CONV
  | "INT_POW_CONV" => some INT_POW_CONV
  | "INT_MAX_CONV" => some INT_MAX_CONV
  | "INT_MIN_CONV" => some INT_MIN_CONV
  | _ => none

instance intConvs : BasicConvs :=
  let old : BasicConvs := inferInstance
  { old with find? := fun s => (int_red_conv? s).orElse fun _ => old.find? s }

/-- `int_red_conv_list`, with names in place of the conversions -/
def int_red_conv_list : List (String × HolM Term) :=
  [("INT_LE_CONV", hol!`(x:int) <= y`),
   ("INT_LT_CONV", hol!`(x:int) < y`),
   ("INT_GE_CONV", hol!`(x:int) >= y`),
   ("INT_GT_CONV", hol!`(x:int) > y`),
   ("INT_EQ_CONV", hol!`x:int = y`),
   ("CHANGED_CONV INT_NEG_CONV", hol!`--(x:int)`),
   ("INT_SGN_CONV", hol!`int_sgn(x)`),
   ("INT_ABS_CONV", hol!`abs(x:int)`),
   ("INT_ADD_CONV", hol!`(x:int) + y`),
   ("INT_SUB_CONV", hol!`(x:int) - y`),
   ("INT_MUL_CONV", hol!`(x:int) * y`),
   ("INT_DIV_CONV", hol!`x div y`),
   ("INT_REM_CONV", hol!`x rem y`),
   ("INT_POW_CONV", hol!`(x:int) pow n`),
   ("INT_MAX_CONV", hol!`max (x:int) y`),
   ("INT_MIN_CONV", hol!`min (x:int) y`)]

hol_step freeze_convs "INT_RED_CONV" int_red_conv_list

def INT_RED_CONV : TermConv := fun tm => do (← FROZEN_CONV "INT_RED_CONV") tm

def INT_REDUCE_CONV : TermConv := fun tm => do
  (← DEPTH_CONV (FROZEN_CONV "INT_RED_CONV")) tm

/-- Add the conversions to a set of rewrites for `Compute`; the result is the new set. -/
def int_compute_add_convs (compset : Compute.Compset) : HolM Compute.Compset :=
  itlistM (fun (name, pat) cs => do
    let (c, args) := strip_comb (← pat)
    Compute.add_conv (c, args.length, name) cs) int_red_conv_list compset

hol_step do
  let cs ← Compute.bool_compset
  let cs ← Compute.set_skip cs hol!`COND: bool -> A -> A -> A` (some 1)
  Compute.save_compset "INT_COMPUTE_CONV" (int_compute_add_convs cs)

def INT_COMPUTE_CONV : TermConv := fun tm => do
  Compute.WEAK_CBV_CONV (← Compute.saved_compset "INT_COMPUTE_CONV") tm

/-! ### Integer analogs of the usual even/odd combining theorems EVEN_ADD etc. -/

hol_thm INT_2_DIVIDES_ADD := prove
 (hol!`!m n:int. &2 divides (m + n) <=> (&2 divides m <=> &2 divides n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC [GSYM INT_REM_2_DIVIDES] THEN
  ONCE_REWRITE_TAC [GSYM INT_ADD_REM] THEN
  DISJ_CASES_TAC (SPEC hol!`m:int` INT_REM_2_CASES) THEN
  DISJ_CASES_TAC (SPEC hol!`n:int` INT_REM_2_CASES) THEN
  ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV)

hol_thm INT_2_DIVIDES_SUB := prove
 (hol!`!m n:int. &2 divides (m - n) <=> (&2 divides m <=> &2 divides n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC [GSYM INT_REM_2_DIVIDES] THEN
  ONCE_REWRITE_TAC [GSYM INT_SUB_REM] THEN
  DISJ_CASES_TAC (SPEC hol!`m:int` INT_REM_2_CASES) THEN
  DISJ_CASES_TAC (SPEC hol!`n:int` INT_REM_2_CASES) THEN
  ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV)

hol_thm INT_2_DIVIDES_MUL := prove
 (hol!`!m n:int. &2 divides (m * n) <=> &2 divides m \/ &2 divides n`,
  REPEAT GEN_TAC THEN REWRITE_TAC [GSYM INT_REM_2_DIVIDES] THEN
  ONCE_REWRITE_TAC [GSYM INT_MUL_REM] THEN
  DISJ_CASES_TAC (SPEC hol!`m:int` INT_REM_2_CASES) THEN
  DISJ_CASES_TAC (SPEC hol!`n:int` INT_REM_2_CASES) THEN
  ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV)

hol_thm INT_2_DIVIDES_POW := prove
 (hol!`!n k. &2 divides (n pow k) <=> &2 divides n /\ ~(k = 0)`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC [INT_POW] THENL
   [REWRITE_TAC [GSYM (CONJUNCT2 INT_REM_2_DIVIDES)] THEN
    CONV_TAC INT_REDUCE_CONV,
    ASM_REWRITE_TAC [INT_2_DIVIDES_MUL, NOT_SUC] THEN
    CONV_TAC TAUT])

/-! ### Pushing and pulling to combine nested rem terms into a single rem. -/

hol_step do
  freeze_net "INT_REM_DOWN_CONV.addmul"
    [GSYM INT_NEG_REM, GSYM INT_ADD_REM, GSYM INT_SUB_REM,
     GSYM INT_MUL_REM, GSYM INT_POW_REM]
  freeze_net "INT_REM_DOWN_CONV.mod" [INT_REM_REM]
  freeze_net "INT_REM_DOWN_CONV.up"
     [INT_NEG_REM, INT_ADD_REM, INT_SUB_REM, INT_MUL_REM,
      INT_POW_REM, INT_REM_REM]

partial def INT_REM_DOWN_CONV.downconv (addmul_conv mod_conv : TermConv) : TermConv := fun tm => do
  let downconv := downconv addmul_conv mod_conv
  (← (addmul_conv THENC LAND_CONV downconv) ORELSEC
     (mod_conv THENC downconv) ORELSEC
     SUB_CONV downconv) tm

def INT_REM_DOWN_CONV : TermConv := fun tm => do
  let addmul_conv ← FROZEN_REWRITE_CONV "INT_REM_DOWN_CONV.addmul" I
  let mod_conv ← FROZEN_REWRITE_CONV "INT_REM_DOWN_CONV.mod" I
  (← INT_REM_DOWN_CONV.downconv addmul_conv mod_conv THENC
    FROZEN_REWRITE_CONV "INT_REM_DOWN_CONV.up" DEPTH_CONV) tm

/-! ### Reduction of (a pow k) rem n keeping intermediates reduced. -/

hol_step do
  let (pth_0, pth_1) ← (CONJ_PAIR ∘ prove)
   (hol!`((&m pow k) rem &n = &(m EXP k MOD n) /\
      (&m pow k) rem (-- &n) = &(m EXP k MOD n)) /\
     ((-- &m pow k) rem &n =
      if EVEN k then &(m EXP k MOD n) else (-- &(m EXP k MOD n)) rem &n) /\
     ((-- &m pow k) rem (-- &n) =
      if EVEN k then &(m EXP k MOD n) else (-- &(m EXP k MOD n)) rem &n)`,
    REWRITE_TAC [INT_REM_RNEG, INT_POW_NEG] THEN
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC [GSYM INT_OF_NUM_CLAUSES, GSYM INT_OF_NUM_REM] THEN
    CONV_TAC INT_REM_DOWN_CONV THEN REFL_TAC)
  freeze_net "INT_POW_REM_CONV.0" [pth_0]
  freeze_net "INT_POW_REM_CONV.1" [pth_1]

def INT_POW_REM_CONV.conv : Conv :=
  (FROZEN_REWRITE_CONV "INT_POW_REM_CONV.0" I THENC RAND_CONV EXP_MOD_CONV) ORELSEC
    (FROZEN_REWRITE_CONV "INT_POW_REM_CONV.1" I THENC
     RATOR_CONV (LAND_CONV NUM_EVEN_CONV) THENC
     FROZEN_REWRITE_CONV "COND_CLAUSES" I THENC
     (RAND_CONV EXP_MOD_CONV ORELSEC
      (LAND_CONV
       (RAND_CONV (RAND_CONV EXP_MOD_CONV THENC TRY_CONV INT_NEG_CONV)) THENC
        INT_REM_CONV)))

def INT_POW_REM_CONV : TermConv := fun tm => do
  match tm with
  | .comb (.comb (.const "rem" _) (.comb (.comb (.const "int_pow" _) m) k)) n =>
    if is_intconst m && is_numeral k && is_intconst n then (← INT_POW_REM_CONV.conv) tm
    else failwith "INT_POW_REM_CONV"
  | _ => failwith "INT_POW_REM_CONV"

/-! ### Existence of integer gcd, and the Bezout identity. -/

hol_thm WF_INT_MEASURE := prove
 (hol!`!P m. (!x. &0 <= m(x)) /\ (!x. (!y. m(y) < m(x) ==> P(y)) ==> P(x))
         ==> !x:A. P(x)`,
  REPEAT STRIP_TAC THEN SUBGOAL_THEN hol!`!n x:A. m(x) = &n ==> P(x)` MP_TAC THENL
   [MATCH_MP_TAC num_WF, ALL_TAC] THEN
  REWRITE_TAC [GSYM INT_OF_NUM_LT, INT_FORALL_POS] THEN ASM_MESON_TAC [])

hol_thm WF_INT_MEASURE_2 := prove
 (hol!`!P m. (!x y. &0 <= m x y) /\
         (!x y. (!x' y'. m x' y' < m x y ==> P x' y') ==> P x y)
         ==> !x:A y:B. P x y`,
  REWRITE_TAC [FORALL_UNCURRY, GSYM FORALL_PAIR_THM, WF_INT_MEASURE])

hol_thm INT_GCD_EXISTS.INT_GCD_EXISTS_CASES := INT_ARITH
   hol!`(a = &0 \/ b = &0) \/
    abs(a - b) + abs b < abs a + abs b \/ abs(a + b) + abs b < abs a + abs b \/
    abs a + abs(b - a) < abs a + abs b \/ abs a + abs(b + a) < abs a + abs b`

hol_thm INT_GCD_EXISTS := prove
 (hol!`!a b. ?d. d divides a /\ d divides b /\ ?x y. d = a * x + b * y`,
  MATCH_MP_TAC WF_INT_MEASURE_2 THEN EXISTS_TAC hol!`\x y. abs(x) + abs(y)` THEN
  REWRITE_TAC [] THEN REPEAT STRIP_TAC THENL [INT_ARITH_TAC, ALL_TAC] THEN
  DISJ_CASES_THEN MP_TAC INT_GCD_EXISTS.INT_GCD_EXISTS_CASES THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC [INTEGER_RULE hol!`d divides &0`] THEN
    REWRITE_TAC [INT_MUL_LZERO, INT_ADD_LID, INT_ADD_RID] THEN
    MESON_TAC [INTEGER_RULE hol!`d divides d`, INT_MUL_RID],
    DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN (ANTE_RES_THEN MP_TAC)) THEN
    MATCH_MP_TAC MONO_EXISTS THEN INTEGER_TAC])

hol_thm INT_GCD_EXISTS_POS := prove
 (hol!`!a b. ?d. &0 <= d /\ d divides a /\ d divides b /\ ?x y. d = a * x + b * y`,
  REPEAT GEN_TAC THEN
  X_CHOOSE_TAC hol!`d:int` (SPECL [hol!`a:int`, hol!`b:int`] INT_GCD_EXISTS) THEN
  DISJ_CASES_TAC (SPEC hol!`d:int` INT_LE_NEGTOTAL) THEN
  ASM_MESON_TAC [INTEGER_RULE hol!`(--d) divides x <=> d divides x`,
                INT_ARITH hol!`a * --x + b * --y = --(a * x + b * y)`])

/-! ### Hence define (positive) integer gcd and lcm operations, with a few
basic properties of the latter; most analogous gcd ones get automated. -/

hol_step do overload_interface ("gcd", ← hol!`int_gcd:int#int->int`)

hol_step do overload_interface ("lcm", ← hol!`int_lcm:int#int->int`)

hol_thm int_gcd := new_specification ["int_gcd"]
 (REWRITE_RULE [EXISTS_UNCURRY, SKOLEM_THM] INT_GCD_EXISTS_POS)

hol_thm int_lcm := new_definition
 hol!`int_lcm(m,n) = if m * n = &0 then &0 else abs(m * n) div gcd(m,n)`

hol_thm INT_DIVIDES_LABS := prove
 (hol!`!d n. abs(d) divides n <=> d divides n`,
  REPEAT GEN_TAC THEN SIMP_TAC [INT_ABS] THEN COND_CASES_TAC THEN INTEGER_TAC)

hol_thm INT_DIVIDES_RABS := prove
 (hol!`!d n. d divides (abs n) <=> d divides n`,
  REPEAT GEN_TAC THEN SIMP_TAC [INT_ABS] THEN COND_CASES_TAC THEN INTEGER_TAC)

hol_thm INT_DIVIDES_ABS := prove
 (hol!`(!d n. abs(d) divides n <=> d divides n) /\
   (!d n. d divides (abs n) <=> d divides n)`,
  REWRITE_TAC [INT_DIVIDES_LABS, INT_DIVIDES_RABS])

hol_thm INT_LCM_POS := prove
 (hol!`!m n. &0 <= lcm(m,n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC [int_lcm] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC [INT_POS, INT_ABS_POS, INT_LE_DIV, int_gcd])

hol_thm INT_MUL_GCD_LCM := prove
 (hol!`!m n:int. gcd(m,n) * lcm(m,n) = abs(m * n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC [int_lcm] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC [INT_MUL_RZERO, INT_ABS_NUM] THEN
  REWRITE_TAC [INT_MUL_DIV_EQ] THEN REWRITE_TAC [INT_ABS] THEN
  ASM_MESON_TAC [int_gcd, INTEGER_RULE
   hol!`d divides m ==> d divides (m * n:int) /\ d divides --(m * n)`])

hol_thm INT_MUL_LCM_GCD := prove
 (hol!`!m n:int. lcm(m,n) * gcd(m,n) = abs(m * n)`,
  MESON_TAC [INT_MUL_SYM, INT_MUL_GCD_LCM])

hol_thm INT_DIVIDES_LCM_GCD := prove
 (hol!`!m n d:int. d divides lcm(m,n) <=> d * gcd(m,n) divides m * n`,
  REPEAT GEN_TAC THEN REWRITE_TAC [int_lcm] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC [] THENL [INTEGER_TAC, ALL_TAC] THEN
  (return fun gl => do
    (← MP_TAC (apply_conv (PART_MATCH (fun t => do lhand (← rand t)) INT_DIVIDES_DIVIDES_DIV)
      (lhand gl.2))) gl) THEN
  ASM_REWRITE_TAC [INT_ABS_ZERO, INT_DIVIDES_ABS] THEN ANTS_TAC THENL
   [MESON_TAC [int_gcd, INTEGER_RULE hol!`d divides m ==> d divides (m * n:int)`],
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [INT_MUL_SYM]])

hol_thm INT_LCM_DIVIDES := prove
 (hol!`!m n d:int. lcm(m,n) divides d <=> m divides d /\ n divides d`,
  REPEAT GEN_TAC THEN REWRITE_TAC [int_lcm] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC [] THENL [INTEGER_TAC, ALL_TAC] THEN
  (return fun gl => do
    (← MP_TAC (apply_conv (PART_MATCH (fun t => do lhand (← rand t)) INT_DIVIDES_DIV_DIVIDES)
      (lhand gl.2))) gl) THEN
  ASM_REWRITE_TAC [INT_ABS_ZERO, INT_DIVIDES_ABS] THEN ANTS_TAC THENL
   [MESON_TAC [int_gcd, INTEGER_RULE hol!`d divides m ==> d divides (m * n:int)`],
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC (SPECL [hol!`m:int`, hol!`n:int`] int_gcd) THEN INTEGER_TAC)

hol_thm INT_LCM := prove
 (hol!`!m n. m divides lcm(m,n) /\
         n divides lcm(m,n) /\
         (!d. m divides d /\ n divides d ==> lcm(m,n) divides d)`,
  REWRITE_TAC [INT_LCM_DIVIDES, INT_DIVIDES_LCM_GCD] THEN
  REPEAT GEN_TAC THEN MP_TAC (SPECL [hol!`m:int`, hol!`n:int`] int_gcd) THEN
  INTEGER_TAC)

end

/-! ### Add their elimination to INTEGER_TAC (better for gcd at the moment). -/

def INTEGER_TAC.GCD_ELIM_TAC : Tactic :=
  let dest_gcd? : Term → Option Term
    | .comb (.const "int_gcd" _) r => some r
    | _ => none
  REPEAT GEN_TAC THEN
  (return fun gl => do
    let gts := find_terms (fun t => ((dest_gcd? t).map is_pair).getD false) gl.2
    let ths ← gts.mapM fun tm => do
      let (a, b) ← dest_pair ((dest_gcd? tm).getD tm)
      SPECL [a, b] int_gcd
    let n := max (genvar_index_goal gl) (genvar_index (ths.map concl))
    let gvs := gts.zipIdx n |>.map fun (t, i) => mk_genvar (i, type_of t)
    (← MAP_EVERY (fun th : Thm => MP_TAC th) ths THEN
       MAP_EVERY (fun (t, v) => SPEC_TAC (pure t, pure v)) (← zip gts gvs)) gl)

hol_thm INTEGER_TAC.pth_gcd := prove
   (hol!`!d a b:int. d divides gcd(a,b) <=> d divides a /\ d divides b`,
    INTEGER_TAC.GCD_ELIM_TAC THEN INTEGER_TAC.basic)
hol_step freeze_net "INTEGER_TAC.gcd_lcm"
   [INTEGER_TAC.pth_gcd, INT_DIVIDES_ABS, INT_DIVIDES_LCM_GCD, INT_LCM_DIVIDES]

def INTEGER_TAC : Tactic :=
  CONV_TAC (FROZEN_REWRITE_CONV "INTEGER_TAC.gcd_lcm" TOP_DEPTH_CONV) THEN
  REPEAT (GEN_TAC ORELSE CONJ_TAC) THEN INTEGER_TAC.GCD_ELIM_TAC THEN INTEGER_TAC.basic

def INTEGER_RULE (tm : HolM Term) : HolM Thm := prove (tm, INTEGER_TAC)

hol_load loadIntDividesMl

/-- Load everything up to the final `INTEGER_RULE` in `int.ml`. -/
def loadIntDivides : HolM Unit := do
  loadIntRing
  loadIntDividesMl

end HOL
