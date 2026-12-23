import HOL.Proof.Compute
/-
The axiom of infinity; construction of the natural numbers: `nums.ml` of HOL Light
(John Harrison, University of Cambridge Computer Laboratory; copyright University of
Cambridge 1998, John Harrison 1998-2007; see its LICENSE).
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq

/-! ### Declare a new type "ind" of individuals. -/

hol_step new_type ("ind", 0)

/-! ### We assert the axiom of infinity as in HOL88, but then we can forget it! -/

hol_thm ONE_ONE := new_definition
  hol!`ONE_ONE(f:A->B) = !x1 x2. (f x1 = f x2) ==> (x1 = x2)`

hol_thm ONTO := new_definition
  hol!`ONTO(f:A->B) = !y. ?x. y = f x`

hol_thm INFINITY_AX := new_axiom
  hol!`?f:ind->ind. ONE_ONE f /\ ~(ONTO f)`

/-! ### Actually introduce constants. -/

hol_thm IND_SUC_0_EXISTS := prove
 (hol!`?(f:ind->ind) z. (!x1 x2. (f x1 = f x2) = (x1 = x2)) /\ (!x. ~(f x = z))`,
  X_CHOOSE_TAC hol!`f:ind->ind` INFINITY_AX THEN EXISTS_TAC hol!`f:ind->ind` THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC [ONE_ONE, ONTO] THEN MESON_TAC [])

hol_thm IND_SUC_SPEC := do
  let th1 ← new_definition
   hol!`IND_SUC = @f:ind->ind. ?z. (!x1 x2. (f x1 = f x2) = (x1 = x2)) /\
                                (!x. ~(f x = z))`
  let th2 ← REWRITE_RULE [GSYM th1] (SELECT_RULE IND_SUC_0_EXISTS)
  let th3 ← new_definition
   hol!`IND_0 = @z:ind. (!x1 x2. IND_SUC x1 = IND_SUC x2 <=> x1 = x2) /\
                    (!x. ~(IND_SUC x = z))`
  REWRITE_RULE [GSYM th3] (SELECT_RULE th2)

hol_thm (IND_SUC_INJ, IND_SUC_0) := CONJ_PAIR IND_SUC_SPEC

/-! ### Carve out the natural numbers inductively. -/

hol_thm (NUM_REP_RULES, NUM_REP_INDUCT, NUM_REP_CASES) :=
  new_inductive_definition
   hol!`NUM_REP IND_0 /\
    (!i. NUM_REP i ==> NUM_REP (IND_SUC i))`

/-- `fst num_tydef` and `snd num_tydef` of upstream -/
hol_thm (num_tydef_1, num_tydef_2) := new_basic_type_definition
  "num" ("mk_num","dest_num")
    (CONJUNCT1 NUM_REP_RULES)

hol_thm ZERO_DEF := new_definition
 hol!`_0 = mk_num IND_0`

hol_thm SUC_DEF := new_definition
 hol!`SUC n = mk_num(IND_SUC(dest_num n))`

/-! ### Distinctness and injectivity of constructors.

Upstream proves `NOT_SUC`, `num_INDUCTION` and `num_Axiom` about `_0` first and then
replaces them by the versions about `0`.  As theorems are stored by name here, the first
versions are `NOT_SUC.basic` etc. -/

hol_thm NOT_SUC.basic := prove
 (hol!`!n. ~(SUC n = _0)`,
  REWRITE_TAC [SUC_DEF, ZERO_DEF] THEN
  MESON_TAC [NUM_REP_RULES, num_tydef_1, num_tydef_2, IND_SUC_0])

hol_thm SUC_INJ := prove
 (hol!`!m n. SUC m = SUC n <=> m = n`,
  REPEAT GEN_TAC THEN REWRITE_TAC [SUC_DEF] THEN
  EQ_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC [] THEN
  POP_ASSUM (MP_TAC ∘ AP_TERM hol!`dest_num`) THEN
  SUBGOAL_THEN hol!`!p. NUM_REP (IND_SUC (dest_num p))` MP_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC (CONJUNCT2 NUM_REP_RULES), ALL_TAC] THEN
  REWRITE_TAC [num_tydef_1, num_tydef_2] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC [IND_SUC_INJ] THEN
  DISCH_THEN (MP_TAC ∘ AP_TERM hol!`mk_num`) THEN
  REWRITE_TAC [num_tydef_1])

/-! ### Induction. -/

hol_thm num_INDUCTION.basic := prove
 (hol!`!P. P(_0) /\ (!n. P(n) ==> P(SUC n)) ==> !n. P n`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPEC hol!`\i. NUM_REP i /\ P(mk_num i):bool` NUM_REP_INDUCT) THEN
  ASM_REWRITE_TAC [GSYM ZERO_DEF, NUM_REP_RULES] THEN
  (return fun gl => do
    (← SUBGOAL_THEN (lhand (← lhand gl.2)) (fun t => REWRITE_TAC [t])) gl) THENL
   [REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC (CONJUNCT2 NUM_REP_RULES) THEN ASM_REWRITE_TAC [],
      SUBGOAL_THEN hol!`mk_num(IND_SUC i) = SUC(mk_num i)` SUBST1_TAC THENL
       [REWRITE_TAC [SUC_DEF] THEN REPEAT AP_TERM_TAC THEN
        CONV_TAC SYM_CONV THEN REWRITE_TAC [GSYM num_tydef_2] THEN
        FIRST_ASSUM MATCH_ACCEPT_TAC,
        FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC]],
    DISCH_THEN (MP_TAC ∘ SPEC hol!`dest_num n`) THEN
    REWRITE_TAC [num_tydef_1, num_tydef_2]])

/-! ### Recursion. -/

hol_thm num_Axiom.basic := prove
 (hol!`!(e:A) f. ?!fn. (fn _0 = e) /\
                   (!n. fn (SUC n) = f (fn n) n)`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC [EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [(MP_TAC ∘ prove_inductive_relations_exist)
      hol!`PRG _0 e /\ (!b:A n:num. PRG n b ==> PRG (SUC n) (f b n))` THEN
    DISCH_THEN (CHOOSE_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC ∘ GSYM)) THEN
    SUBGOAL_THEN hol!`!n:num. ?!y:A. PRG n y` MP_TAC THENL
     [MATCH_MP_TAC num_INDUCTION.basic THEN REPEAT STRIP_TAC THEN
      FIRST_ASSUM (fun th => GEN_REWRITE_TAC BINDER_CONV [GSYM th]) THEN
      REWRITE_TAC [GSYM NOT_SUC.basic, NOT_SUC.basic, SUC_INJ, EXISTS_UNIQUE_REFL] THEN
      REWRITE_TAC [UNWIND_THM1] THEN
      UNDISCH_TAC hol!`?!y. PRG (n:num) (y:A)` THEN
      REWRITE_TAC [EXISTS_UNIQUE_THM] THEN
      DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC hol!`y:A`) ASSUME_TAC) THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THENL
       [MAP_EVERY EXISTS_TAC [hol!`(f:A->num->A) y n`, hol!`y:A`],
        AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_ASSUM MATCH_MP_TAC] THEN
      ASM_REWRITE_TAC [],
      REWRITE_TAC [UNIQUE_SKOLEM_ALT] THEN
      DISCH_THEN (X_CHOOSE_THEN hol!`fn:num->A` (ASSUME_TAC ∘ GSYM)) THEN
      EXISTS_TAC hol!`fn:num->A` THEN ASM_REWRITE_TAC [] THEN
      GEN_TAC THEN FIRST_ASSUM (MATCH_MP_TAC ∘ CONJUNCT2) THEN
      FIRST_ASSUM (fun th => GEN_REWRITE_TAC I [GSYM th]) THEN REFL_TAC],
    REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC [FUN_EQ_THM] THEN
    MATCH_MP_TAC num_INDUCTION.basic THEN ASM_REWRITE_TAC [] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC []])

/-! ### The basic numeral tag; rewrite existing instances of "_0". -/

hol_thm NUMERAL := do
  let num_ty := type_of (← lhand (concl (← ZERO_DEF)))
  let funn_ty := mk_fun_ty num_ty num_ty
  let numeral_tm := mk_var ("NUMERAL", funn_ty)
  let n_tm := mk_var ("n", num_ty)
  new_definition (mk_eq (← mk_comb (numeral_tm, n_tm), n_tm))

hol_thm (NOT_SUC, num_INDUCTION, num_Axiom) := do
  let th ← prove (hol!`_0 = 0`, REWRITE_TAC [NUMERAL])
  let f (th' : HolM Thm) := GEN_REWRITE_RULE DEPTH_CONV [th] th'
  return (← f NOT_SUC.basic, ← f num_INDUCTION.basic, ← f num_Axiom.basic)

/-! ### Induction tactic. -/

def INDUCT_TAC : Tactic :=
  MATCH_MP_TAC num_INDUCTION THEN
  CONJ_TAC THENL [ALL_TAC, GEN_TAC THEN DISCH_TAC]

hol_thm num_RECURSION := do
  let (avs, _) := strip_forall (concl (← num_Axiom))
  GENL avs (EXISTENCE (SPECL (avs.map pure) num_Axiom))

/-! ### Cases theorem. -/

hol_thm num_CASES := prove
 (hol!`!m. (m = 0) \/ (?n. m = SUC n)`,
  INDUCT_TAC THEN MESON_TAC [])

/-! ### Augmenting inductive type store. -/

hol_step do
  let entry := ("num", 2, ← num_INDUCTION, ← num_RECURSION)
  modify fun st => { st with inductive_type_store := entry :: st.inductive_type_store }

/-! ### "Bitwise" binary representation of numerals. -/

hol_thm BIT0_DEF := do
  let funn_ty := type_of (← rator (← lhand (← dest_forall (concl (← NUMERAL))).2))
  let bit0_tm := mk_var ("BIT0", funn_ty)
  let df ← new_definition
   (mk_eq (bit0_tm, ← hol!`@fn. fn 0 = 0 /\ (!n. fn (SUC n) = SUC (SUC(fn n)))`))
  let th ← BETA_RULE (ISPECL [hol!`0`, hol!`\m n:num. SUC(SUC m)`] num_RECURSION)
  REWRITE_RULE [GSYM df] (SELECT_RULE th)

hol_thm BIT1_DEF := do
  let funn_ty := type_of (← rator (← lhand (← lhand (concl (← BIT0_DEF)))))
  let (_, num_ty) ← dest_fun_ty funn_ty
  let n_tm := mk_var ("n", num_ty)
  let bit1_tm := mk_var ("BIT1", funn_ty)
  new_definition (mk_eq (← mk_comb (bit1_tm, n_tm), ← hol!`SUC (BIT0 n)`))

/-! ### Syntax operations on numerals.

Upstream's `num` are arbitrary precision integers; the numbers here are of type `Nat`, so
there are no negative arguments, and `mk_small_numeral` is the same function. -/

/-- The numeral without the constant `NUMERAL`. -/
def mk_raw_numeral (n : Nat) : HolM Term := do
  let zero_tm ← mk_const ("_0", [])
  let bit0_tm ← mk_const ("BIT0", [])
  let bit1_tm ← mk_const ("BIT1", [])
  (go n).foldlM (fun t b => mk_comb (if b then bit1_tm else bit0_tm, t)) zero_tm
where
  /-- the binary digits, the highest first -/
  go (n : Nat) (l : List Bool := []) : List Bool :=
    if h : n = 0 then l else go (n / 2) ((n % 2 == 1) :: l)
  termination_by n

def mk_numeral (n : Nat) : HolM Term := do
  mk_comb (← mk_const ("NUMERAL", []), ← mk_raw_numeral n)

def mk_small_numeral (n : Nat) : HolM Term := mk_numeral n

def dest_small_numeral (t : Term) : HolM Nat := dest_numeral t

def is_numeral (t : Term) : Bool := (dest_numeral? t).isSome

/-! ### Derived principles of definition based on existence.

This is put here because we use numerals as tags to force different constants specified
with equivalent theorems to have different underlying definitions, ensuring that there
are no provable equalities between them and so in some sense the constants are
"underspecified" as the user might want for some applications.

`the_specifications` is a field of the state. -/

namespace new_specification

def mk_code (name : String) : HolM Term := do
  end_itlistM (fun s t => mk_pair (s, t))
    (← name.toUTF8.toList.mapM fun c => mk_small_numeral c.toNat)

def specify (name : String) (th : Thm) : HolM Thm := do
  let ntm ← mk_code name
  -- The tag argument of the underlying definition is a variable "tag", or a variant,
  -- distinct from all variables of the theorem.
  let gv := variant (variables (concl th)) (mk_var ("tag", type_of ntm))
  let th0 ← CONV_RULE (REWR_CONV SKOLEM_THM) (GEN gv th)
  let th1 ← CONV_RULE (RATOR_CONV (REWR_CONV EXISTS_THM) THENC BETA_CONV) th0
  let r ← rand (concl th1)
  let rn ← mk_comb (r, ntm)
  let th2 ← new_definition (mk_eq (mk_var (name, type_of rn), rn))
  GEN_REWRITE_RULE ONCE_DEPTH_CONV [GSYM th2] (SPEC ntm (CONV_RULE BETA_CONV th1))

end new_specification

def new_specification (names : List String) (th : HolM Thm) : HolM Thm := do
  let th ← th
  let (asl, c) := dest_thm th
  if !asl.isEmpty then
    failwith "new_specification: Assumptions not allowed in theorem"
  else if !(frees c).isEmpty then
    failwith ("new_specification: Free variables in predicate: " ++
      ", ".intercalate ((frees c).filterMap fun | .var name _ => some name | _ => none))
  else
  let (avs, _) := strip_exists c
  if names.length = 0 || names.length > avs.length then
    failwith "new_specification: Unsuitable number of constant names"
  else if names.eraseDups.length != names.length then
    failwith "new_specification: Constant names not distinct"
  else
  match (← get).the_specifications.find? fun ((names', th'), _) =>
      names' == names && aconv (concl th') (concl th) with
  | some (_, sth) =>
    warn true "Benign respecification"
    return sth
  | none =>
    let sth ← names.foldlM (fun th name => new_specification.specify name th) th
    modify fun st => { st with
      the_specifications := ((names, th), sth) :: st.the_specifications }
    return sth

hol_load loadNums

end HOL
