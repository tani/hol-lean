import HOL.Proof.Equal
import HOL.Proof.WTerm
/-
Boolean theory including (intuitionistic) definitions of logical connectives:
`bool.ml` of HOL Light (John Harrison, University of Cambridge Computer Laboratory;
copyright University of Cambridge 1998, John Harrison 1998-2007; see its LICENSE).

Where a rule of upstream proves an auxiliary theorem once when it is defined, here
that theorem is stored in the state as `RULE.pth` when the theory is loaded.
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq

/-! ### Parse status, orthodox notation for equations and equivalence -/

hol_step bool_syntax

/-! ### Special syntax for Boolean equations (IFF) -/

def is_iff : Term → Bool
  | .comb (.comb (.const "=" (.fn .bool _)) _) _ => true
  | _ => false
def dest_iff : Term → HolM (Term × Term)
  | .comb (.comb (.const "=" (.fn .bool _)) l) r => return (l, r)
  | _ => failwith "dest_iff"
def mk_iff : Term × Term → HolM Term
  | (l, r) => do mk_comb (← mk_comb (.const "=" (.fn .bool (.fn .bool .bool)), l), r)

/-- Rule allowing easy instantiation of polymorphic proformas. -/
def PINST (tyin : List (HolM Ty × HolM Ty)) (tmin : List (HolM Term × HolM Term))
    (th : HolM Thm) : HolM Thm := do
  let tyin : TyInst ← runPairs tyin
  let tmin : TmInst ← runPairs tmin
  let th ← th
  withFailure "PINST" do
    INST (tmin.map fun (t, x) => (pure t, pure (inst tyin x))) (INST_TYPE tyin th)

/-- Useful derived deductive rule. -/
def PROVE_HYP (ath bth : HolM Thm) : HolM Thm := do
  let ath ← ath
  let bth ← bth
  if (hyp bth).any (aconv (concl ath)) then EQ_MP (DEDUCT_ANTISYM_RULE ath bth) ath
  else return bth

-- variables of the proformas
private abbrev p : Term := .var "p" .bool
private abbrev q : Term := .var "q" .bool
private abbrev r : Term := .var "r" .bool
private abbrev t : Term := .var "t" .bool
private abbrev P : Term := .var "P" .bool
private abbrev Q : Term := .var "Q" .bool
private abbrev R : Term := .var "R" .bool
-- the same as variables for `WTerm.INST`
private abbrev pv : String × Ty := ("p", .bool)
private abbrev qv : String × Ty := ("q", .bool)
/-- `P:A->bool` -/
private abbrev PA : Term := .var "P" (.fn aty .bool)
/-- `x:A` -/
private abbrev xA : Term := .var "x" aty

/-! ### Rules for T -/

hol_thm T_DEF := new_basic_definition
 hol!`T = ((\p:bool. p) = (\p:bool. p))`

hol_thm TRUTH := EQ_MP (SYM T_DEF) (REFL hol!`\p:bool. p`)

def EQT_ELIM (th : HolM Thm) : HolM Thm := do
  let th ← th
  withFailure "EQT_ELIM" do EQ_MP (SYM th) TRUTH

hol_thm EQT_INTRO.pth := do
  let th1 ← DEDUCT_ANTISYM_RULE (ASSUME t) TRUTH
  let th2 ← EQT_ELIM (ASSUME (concl th1))
  DEDUCT_ANTISYM_RULE th2 th1

def EQT_INTRO (th : HolM Thm) : HolM Thm := do
  let th ← th
  EQ_MP (WTerm.INST [(← WTerm.concl (← get).theory th, ("t", .bool))] (← EQT_INTRO.pth)) th

/-! ### Rules for /\ -/

hol_thm AND_DEF := new_basic_definition
 hol!`(/\) = \p q. (\f:bool->bool->bool. f p q) = (\f. f T T)`

def mk_conj := mk_binary "/\\"
def list_mk_conj (l : List Term) : HolM Term := end_itlistM (fun a b => mk_conj (a, b)) l

/-- `|- c x y = t[x,y]`, from the definition `|- c = \p q. t[p,q]`. -/
private def applyDef (defth : HolM Thm) (x y : Term) : HolM Thm := do
  let th1 ← CONV_RULE (RAND_CONV BETA_CONV) (AP_THM defth x)
  CONV_RULE (RAND_CONV BETA_CONV) (AP_THM th1 y)

hol_thm CONJ.pth := do
  let f ← hol!`f:bool->bool->bool`
  let pth1 ← do
    let th3 ← EQ_MP (applyDef AND_DEF p q) (ASSUME (mk_conj (p, q)))
    EQT_ELIM (BETA_RULE (AP_THM th3 hol!`\(p:bool) (q:bool). q`))
  let pth2 ← do
    let pth ← ASSUME p
    let qth ← ASSUME q
    let th1 ← MK_COMB (AP_TERM f (EQT_INTRO pth), EQT_INTRO qth)
    let th2 ← ABS f th1
    let th3 ← BETA_RULE (AP_THM (AP_THM AND_DEF p) q)
    EQ_MP (SYM th3) th2
  DEDUCT_ANTISYM_RULE pth1 pth2

def CONJ (th1 th2 : HolM Thm) : HolM Thm := do
  let th1 ← th1
  let th2 ← th2
  let T := (← get).theory
  let th ← WTerm.INST [(← WTerm.concl T th1, pv), (← WTerm.concl T th2, qv)] (← CONJ.pth)
  EQ_MP (EQ_MP (DEDUCT_ANTISYM_RULE th1 th) th1) th2

hol_thm CONJUNCT1.pth := do
  let th3 ← EQ_MP (applyDef AND_DEF P Q) (ASSUME (mk_conj (P, Q)))
  EQT_ELIM (BETA_RULE (AP_THM th3 hol!`\(p:bool) (q:bool). p`))

def CONJUNCT1 (th : HolM Thm) : HolM Thm := do
  let th ← th
  withFailure "CONJUNCT1" do
    let _ ← dest_conj (concl th)
    let (l, r) ← (← WTerm.concl (← get).theory th).args2
    EQ_MP (DEDUCT_ANTISYM_RULE th
      (WTerm.INST [(l, ("P", .bool)), (r, ("Q", .bool))] (← CONJUNCT1.pth))) th

hol_thm CONJUNCT2.pth := do
  let th3 ← EQ_MP (applyDef AND_DEF P Q) (ASSUME (mk_conj (P, Q)))
  EQT_ELIM (BETA_RULE (AP_THM th3 hol!`\(p:bool) (q:bool). q`))

def CONJUNCT2 (th : HolM Thm) : HolM Thm := do
  let th ← th
  withFailure "CONJUNCT2" do
    let _ ← dest_conj (concl th)
    let (l, r) ← (← WTerm.concl (← get).theory th).args2
    EQ_MP (DEDUCT_ANTISYM_RULE th
      (WTerm.INST [(l, ("P", .bool)), (r, ("Q", .bool))] (← CONJUNCT2.pth))) th

def CONJ_PAIR (th : HolM Thm) : HolM (Thm × Thm) := do
  let th ← th
  withFailure "CONJ_PAIR: Not a conjunction" do return (← CONJUNCT1 th, ← CONJUNCT2 th)

def CONJUNCTS (th : HolM Thm) : HolM (List Thm) := do
  striplist (fun th => CONJ_PAIR th) (← th)

/-! ### Rules for ==> -/

hol_thm IMP_DEF := new_basic_definition
  hol!`(==>) = \p q. p /\ q <=> p`

def mk_imp := mk_binary "==>"

hol_thm MP.rth := do
  let pth ← do
    let th1 ← BETA_RULE (AP_THM (AP_THM IMP_DEF p) q)
    let th2 ← CONJ (ASSUME p) (ASSUME q)
    let th3 ← CONJUNCT1 (ASSUME (mk_conj (p, q)))
    EQ_MP (SYM th1) (DEDUCT_ANTISYM_RULE th2 th3)
  let qth ← do
    let th1 ← BETA_RULE (AP_THM (AP_THM IMP_DEF p) q)
    let th2 ← EQ_MP th1 (ASSUME (mk_imp (p, q)))
    CONJUNCT2 (EQ_MP (SYM th2) (ASSUME p))
  DEDUCT_ANTISYM_RULE pth qth

def MP (ith th : HolM Thm) : HolM Thm := do
  let ith ← ith
  let th ← th
  let _ ← dest_imp (concl ith)
  let (ant, con) ← (← WTerm.concl (← get).theory ith).args2
  if aconv ant.tm (concl th) then
    EQ_MP (EQ_MP (DEDUCT_ANTISYM_RULE th (WTerm.INST [(ant, pv), (con, qv)] (← MP.rth))) th) ith
  else failwith "MP: theorems do not agree"

hol_thm DISCH.pth := SYM (BETA_RULE (AP_THM (AP_THM IMP_DEF p) q))

def DISCH (a : HolM Term) (th : HolM Thm) : HolM Thm := do
  let a ← a
  let th ← th
  let th1 ← CONJ (ASSUME a) th
  let th2 ← CONJUNCT1 (ASSUME (concl th1))
  let th3 ← DEDUCT_ANTISYM_RULE th1 th2
  let th4 ← INST [(a, p), (concl th, q)] DISCH.pth
  EQ_MP th4 th3

partial def DISCH_ALL (th : HolM Thm) : HolM Thm := do
  let th ← th
  match hyp th with
  | [] => return th
  | h :: _ => tryCatch (do DISCH_ALL (← DISCH h th)) fun _ => return th

def UNDISCH (th : HolM Thm) : HolM Thm := do
  let th ← th
  withFailure "UNDISCH" do MP th (ASSUME (rand (← rator (concl th))))

partial def UNDISCH_ALL (th : HolM Thm) : HolM Thm := do
  let th ← th
  if is_imp (concl th) then UNDISCH_ALL (← UNDISCH th) else return th

hol_thm IMP_ANTISYM_RULE.pth := do
  let imp_tm ← hol!`(==>)`
  let pq ← mk_imp (p, q)
  let qp ← mk_imp (q, p)
  let (pth1, pth2) ← CONJ_PAIR (ASSUME (mk_conj (pq, qp)))
  let pth3 ← DEDUCT_ANTISYM_RULE (UNDISCH pth2) (UNDISCH pth1)
  let pth4 ← DISCH_ALL (ASSUME q)
  let pth5 ← ASSUME (mk_eq (p, q))
  let pth6 ← CONJ (EQ_MP (SYM (AP_THM (AP_TERM imp_tm pth5) q)) pth4)
                  (EQ_MP (SYM (AP_TERM (mk_comb (imp_tm, q)) pth5)) pth4)
  DEDUCT_ANTISYM_RULE pth6 pth3

def IMP_ANTISYM_RULE (th1 th2 : HolM Thm) : HolM Thm := do
  let th1 ← th1
  let th2 ← th2
  let (p1, q1) ← dest_imp (concl th1)
  EQ_MP (INST [(p1, p), (q1, q)] IMP_ANTISYM_RULE.pth) (CONJ th1 th2)

def ADD_ASSUM (tm : HolM Term) (th : HolM Thm) : HolM Thm := do
  let tm ← tm
  MP (DISCH tm th) (ASSUME tm)

hol_thm EQ_IMP_RULE.pth1 := do
  let peq ← hol!`p <=> q`
  DISCH peq (DISCH p (EQ_MP (ASSUME peq) (ASSUME p)))
hol_thm EQ_IMP_RULE.pth2 := do
  let peq ← hol!`p <=> q`
  DISCH peq (DISCH q (EQ_MP (SYM (ASSUME peq)) (ASSUME q)))

def EQ_IMP_RULE (th : HolM Thm) : HolM (Thm × Thm) := do
  let th ← th
  let (l, r) ← dest_iff (concl th)
  return (← MP (INST [(l, p), (r, q)] EQ_IMP_RULE.pth1) th,
          ← MP (INST [(l, p), (r, q)] EQ_IMP_RULE.pth2) th)

/-- `fst (EQ_IMP_RULE th)` -/
def EQ_IMP_RULE_fst (th : HolM Thm) : HolM Thm := return (← EQ_IMP_RULE th).1
/-- `snd (EQ_IMP_RULE th)` -/
def EQ_IMP_RULE_snd (th : HolM Thm) : HolM Thm := return (← EQ_IMP_RULE th).2

hol_thm IMP_TRANS.pth := do
  let pq ← hol!`p ==> q`
  let qr ← hol!`q ==> r`
  DISCH pq (DISCH qr (DISCH p (MP (ASSUME qr) (MP (ASSUME pq) (ASSUME p)))))

def IMP_TRANS (th1 th2 : HolM Thm) : HolM Thm := do
  let th1 ← th1
  let th2 ← th2
  let (x, y) ← dest_imp (concl th1)
  let (y', z) ← dest_imp (concl th2)
  if y != y' then failwith "IMP_TRANS" else
  MP (MP (INST [(x, p), (y, q), (z, r)] IMP_TRANS.pth) th1) th2

/-! ### Rules for ! -/

hol_thm FORALL_DEF := new_basic_definition
 hol!`(!) = \P:A->bool. P = \x. T`

def mk_forall := mk_binder "!"
def list_mk_forall : List Term × Term → HolM Term
  | (vs, bod) => itlistM (fun v b => mk_forall (v, b)) vs bod

hol_thm SPEC.pth := do
  let th1 ← EQ_MP (AP_THM FORALL_DEF hol!`P:A->bool`) (ASSUME hol!`(!)(P:A->bool)`)
  let th2 ← AP_THM (CONV_RULE BETA_CONV th1) hol!`x:A`
  let th3 ← CONV_RULE (RAND_CONV BETA_CONV) th2
  DISCH_ALL (EQT_ELIM th3)

def SPEC (tm : HolM Term) (th : HolM Thm) : HolM Thm := do
  let tm ← tm
  let th ← th
  withFailure "SPEC" do
    let abs ← rand (concl th)
    let .abs _ ty _ := abs | fail
    CONV_RULE BETA_CONV (MP (PINST [(ty, aty)] [(abs, PA), (tm, xA)] SPEC.pth) th)

def SPECL (tms : List (HolM Term)) (th : HolM Thm) : HolM Thm := do
  let tms ← runAll tms
  let th ← th
  withFailure "SPECL" do rev_itlistM (fun tm th => SPEC tm th) tms th

def SPEC_VAR (th : HolM Thm) : HolM (Term × Thm) := do
  let th ← th
  let bv := variant (thm_frees th) (← bndvar (← rand (concl th)))
  return (bv, ← SPEC bv th)

/-- Picks the same variables as iterating `SPEC_VAR`, but computes the free variables of
the theorem only once. -/
def SPEC_ALL (th : HolM Thm) : HolM Thm := do
  let th ← th
  if is_forall (concl th) then spec_all (thm_frees th) th else return th
where
  spec_all (fvs : List Term) (th : Thm) : HolM Thm := do
    let mut fvs := fvs
    let mut th := th
    repeat
      let some (v, bod) := dest_binder? "!" (concl th) | break
      let v' := variant fvs v
      if vfree_in v bod then fvs := v' :: fvs
      th ← SPEC v' th
    return th

def ISPEC (t : HolM Term) (th : HolM Thm) : HolM Thm := do
  let t ← t
  let th ← th
  let some (x, _) := dest_binder? "!" (concl th)
    | failwith "ISPEC: input theorem not universally quantified"
  let some tyins := type_match? (type_of x) (type_of t) []
    | failwith "ISPEC can't type-instantiate input theorem"
  withFailure "ISPEC: type variable(s) free in assumptions" do SPEC t (INST_TYPE tyins th)

def ISPECL (tms : List (HolM Term)) (th : HolM Thm) : HolM Thm := do
  let tms ← runAll tms
  let th ← th
  withFailure "ISPECL" do
  if tms.isEmpty then return th else
  let (avs, _) ← chop_list tms.length (strip_forall (concl th)).1
  let tyins ← itlist2M type_match (avs.map type_of) (tms.map type_of) []
  SPECL tms (INST_TYPE tyins th)

hol_thm GEN.pth := SYM (CONV_RULE (RAND_CONV BETA_CONV)
                          (AP_THM FORALL_DEF hol!`P:A->bool`))

def GEN (x : HolM Term) (th : HolM Thm) : HolM Thm := do
  let (_, ty) ← dest_var (← x)
  let qth ← INST_TYPE [(ty, aty)] GEN.pth
  let ptm ← rand (← rand (concl qth))
  let th' ← ABS x (EQT_INTRO th)
  let phi ← lhand (concl th')
  let rth ← INST [(phi, ptm)] qth
  EQ_MP rth th'

def GENL (vs : List (HolM Term)) (th : HolM Thm) : HolM Thm := do
  itlistM (fun v th => GEN v th) (← runAll vs) (← th)

def GEN_ALL (th : HolM Thm) : HolM Thm := do
  let th ← th
  let vars := subtract (frees (concl th)) (freesl (hyp th))
  GENL vars th

/-! ### Rules for ? -/

hol_thm EXISTS_DEF := new_basic_definition
 hol!`(?) = \P:A->bool. !q. (!x. P x ==> q) ==> q`

def mk_exists := mk_binder "?"
def list_mk_exists : List Term × Term → HolM Term
  | (vs, bod) => itlistM (fun v b => mk_exists (v, b)) vs bod

hol_thm EXISTS.pth := do
  let th1 ← CONV_RULE (RAND_CONV BETA_CONV) (AP_THM EXISTS_DEF PA)
  let th2 ← SPEC hol!`x:A` (ASSUME hol!`!x:A. P x ==> Q`)
  let th3 ← DISCH hol!`!x:A. P x ==> Q` (MP th2 (ASSUME hol!`(P:A->bool) x`))
  EQ_MP (SYM th1) (GEN hol!`Q:bool` th3)

def EXISTS : HolM Term × HolM Term → HolM Thm → HolM Thm
  | (etm, stm), th => do
    let etm ← etm
    let stm ← stm
    let th ← th
    withFailure "EXISTS" do
      let (_, abs) ← dest_comb etm
      let bth ← BETA_CONV (← mk_comb (abs, stm))
      let cth ← PINST [(type_of stm, aty)] [(abs, PA), (stm, xA)] EXISTS.pth
      PROVE_HYP (EQ_MP (SYM bth) th) cth

def SIMPLE_EXISTS (v : HolM Term) (th : HolM Thm) : HolM Thm := do
  let v ← v
  let th ← th
  EXISTS (mk_exists (v, concl th), v) th

hol_thm CHOOSE.pth := do
  let th1 ← CONV_RULE (RAND_CONV BETA_CONV) (AP_THM EXISTS_DEF PA)
  let th2 ← SPEC hol!`Q:bool` (UNDISCH (EQ_IMP_RULE_fst th1))
  DISCH_ALL (DISCH hol!`(?) (P:A->bool)` (UNDISCH th2))

def CHOOSE : HolM Term × HolM Thm → HolM Thm → HolM Thm
  | (v, th1), th2 => do
    let v ← v
    let th1 ← th1
    let th2 ← th2
    withFailure "CHOOSE" do
      let abs ← rand (concl th1)
      let (bv, bod) ← dest_abs abs
      let cmb ← mk_comb (abs, v)
      let pat ← vsubst [(v, bv)] bod
      let th3 ← CONV_RULE BETA_CONV (ASSUME cmb)
      let th4 ← GEN v (DISCH cmb (MP (DISCH pat th2) th3))
      let (_, ty) ← dest_var v
      let th5 ← PINST [(ty, aty)] [(abs, PA), (concl th2, Q)] CHOOSE.pth
      MP (MP th5 th4) th1

def SIMPLE_CHOOSE (v : HolM Term) (th : HolM Thm) : HolM Thm := do
  let v ← v
  let th ← th
  CHOOSE (v, ASSUME (mk_exists (v, ← hd (hyp th)))) th

/-! ### Rules for \/ -/

hol_thm OR_DEF := new_basic_definition
 hol!`(\/) = \p q. !r. (p ==> r) ==> (q ==> r) ==> r`

def mk_disj := mk_binary "\\/"
def list_mk_disj (l : List Term) : HolM Term := end_itlistM (fun a b => mk_disj (a, b)) l

hol_thm DISJ1.pth := do
  let th3 ← MP (ASSUME hol!`P ==> t`) (ASSUME hol!`P:bool`)
  let th4 ← GEN hol!`t:bool` (DISCH hol!`P ==> t` (DISCH hol!`Q ==> t` th3))
  EQ_MP (SYM (applyDef OR_DEF P Q)) th4

def DISJ1 (th : HolM Thm) (tm : HolM Term) : HolM Thm := do
  let th ← th
  let tm ← tm
  withFailure "DISJ1" do
    EQ_MP (DEDUCT_ANTISYM_RULE th (INST [(concl th, P), (tm, Q)] DISJ1.pth)) th

hol_thm DISJ2.pth := do
  let th3 ← MP (ASSUME hol!`Q ==> t`) (ASSUME hol!`Q:bool`)
  let th4 ← GEN hol!`t:bool` (DISCH hol!`P ==> t` (DISCH hol!`Q ==> t` th3))
  EQ_MP (SYM (applyDef OR_DEF P Q)) th4

def DISJ2 (tm : HolM Term) (th : HolM Thm) : HolM Thm := do
  let tm ← tm
  let th ← th
  withFailure "DISJ2" do
    EQ_MP (DEDUCT_ANTISYM_RULE th (INST [(tm, P), (concl th, Q)] DISJ2.pth)) th

hol_thm DISJ_CASES.pth := do
  let th3 ← SPEC hol!`R:bool` (EQ_MP (applyDef OR_DEF P Q) (ASSUME hol!`P \/ Q`))
  UNDISCH (UNDISCH th3)

def DISJ_CASES (th0 th1 th2 : HolM Thm) : HolM Thm := do
  let th0 ← th0
  let th1 ← th1
  let th2 ← th2
  withFailure "DISJ_CASES" do
    let c1 := concl th1
    if !aconv c1 (concl th2) then failwith "DISJ_CASES" else
    let (l, r) ← dest_disj (concl th0)
    let th ← INST [(l, P), (r, Q), (c1, R)] DISJ_CASES.pth
    PROVE_HYP (DISCH r th2) (PROVE_HYP (DISCH l th1)
      (EQ_MP (DEDUCT_ANTISYM_RULE th0 th) th0))

def SIMPLE_DISJ_CASES (th1 th2 : HolM Thm) : HolM Thm := do
  let th1 ← th1
  let th2 ← th2
  DISJ_CASES (ASSUME (mk_disj (← hd (hyp th1), ← hd (hyp th2)))) th1 th2

/-! ### Rules for negation and falsity -/

hol_thm F_DEF := new_basic_definition
 hol!`F = !p:bool. p`

hol_thm NOT_DEF := new_basic_definition
 hol!`(~) = \p. p ==> F`

def mk_neg (tm : Term) : HolM Term :=
  withFailure "mk_neg" do mk_comb (.const "~" (.fn .bool .bool), tm)

hol_thm NOT_ELIM.pth := CONV_RULE (RAND_CONV BETA_CONV) (AP_THM NOT_DEF P)

def NOT_ELIM (th : HolM Thm) : HolM Thm := do
  let th ← th
  withFailure "NOT_ELIM" do EQ_MP (INST [(rand (concl th), P)] NOT_ELIM.pth) th

hol_thm NOT_INTRO.pth := SYM (CONV_RULE (RAND_CONV BETA_CONV) (AP_THM NOT_DEF P))

def NOT_INTRO (th : HolM Thm) : HolM Thm := do
  let th ← th
  withFailure "NOT_INTRO" do
    EQ_MP (INST [(rand (← rator (concl th)), P)] NOT_INTRO.pth) th

hol_thm EQF_INTRO.pth := do
  let th1 ← NOT_ELIM (ASSUME hol!`~ P`)
  let th2 ← DISCH hol!`F` (SPEC P (EQ_MP F_DEF (ASSUME hol!`F`)))
  DISCH_ALL (IMP_ANTISYM_RULE th1 th2)

def EQF_INTRO (th : HolM Thm) : HolM Thm := do
  let th ← th
  withFailure "EQF_INTRO" do MP (INST [(rand (concl th), P)] EQF_INTRO.pth) th

hol_thm EQF_ELIM.pth := do
  let th1 ← EQ_MP (ASSUME hol!`P = F`) (ASSUME hol!`P:bool`)
  DISCH_ALL (NOT_INTRO (DISCH P th1))

def EQF_ELIM (th : HolM Thm) : HolM Thm := do
  let th ← th
  withFailure "EQF_ELIM" do MP (INST [(rand (← rator (concl th)), P)] EQF_ELIM.pth) th

hol_thm CONTR.pth := SPEC P (EQ_MP F_DEF (ASSUME hol!`F`))

def CONTR (tm : HolM Term) (th : HolM Thm) : HolM Thm := do
  let tm ← tm
  let th ← th
  if concl th != .const "F" .bool then failwith "CONTR"
  else EQ_MP (DEDUCT_ANTISYM_RULE th (INST [(tm, P)] CONTR.pth)) th

/-! ### Rules for unique existence -/

hol_thm EXISTS_UNIQUE_DEF := new_basic_definition
 hol!`(?!) = \P:A->bool. ((?) P) /\ (!x y. P x /\ P y ==> x = y)`

def mk_uexists := mk_binder "?!"

hol_thm EXISTENCE.pth := do
  let th1 ← CONV_RULE (RAND_CONV BETA_CONV) (AP_THM EXISTS_UNIQUE_DEF PA)
  let th2 ← UNDISCH (EQ_IMP_RULE_fst th1)
  DISCH_ALL (CONJUNCT1 th2)

def EXISTENCE (th : HolM Thm) : HolM Thm := do
  let th ← th
  withFailure "EXISTENCE" do
    let abs ← rand (concl th)
    let (_, ty) ← dest_var (← bndvar abs)
    MP (PINST [(ty, aty)] [(abs, PA)] EXISTENCE.pth) th

/-! ### More verbose syntax for quantifiers, T and F; enabled by default -/

def set_verbose_symbols : HolM Unit := do
  ["forall", "exists", "existsunique"].forM parse_as_binder
  override_interface ("true", ← hol!`T`)
  override_interface ("false", ← hol!`F`)
  override_interface ("forall", ← hol!`(!):(A->bool)->bool`)
  override_interface ("exists", ← hol!`(?):(A->bool)->bool`)
  override_interface ("existsunique", ← hol!`(?!):(A->bool)->bool`)

def unset_verbose_symbols : HolM Unit := do
  ["forall", "exists", "existsunique"].forM unparse_as_binder
  ["true", "false", "forall", "exists", "existsunique"].forM remove_interface

hol_step set_verbose_symbols

/-- Run the toplevel phrases of `bool.ml`. -/
hol_load loadBoolMl

end HOL
