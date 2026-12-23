import HOL.Proof.Trivia
/-
Reasonably efficient conversions for various canonical forms: `canon.ml` of HOL Light
(John Harrison, University of Cambridge Computer Laboratory; copyright University of
Cambridge 1998, John Harrison 1998-2007; see its LICENSE).
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq

/-! ### Pre-simplification -/

hol_step freeze_net "PRESIMP_CONV"
   [NOT_CLAUSES, AND_CLAUSES, OR_CLAUSES, IMP_CLAUSES, EQ_CLAUSES,
    FORALL_SIMP, EXISTS_SIMP, EXISTS_OR_THM, FORALL_AND_THM,
    LEFT_EXISTS_AND_THM, RIGHT_EXISTS_AND_THM,
    LEFT_FORALL_OR_THM, RIGHT_FORALL_OR_THM]

def PRESIMP_CONV : Conv := FROZEN_REWRITE_CONV "PRESIMP_CONV" TOP_DEPTH_CONV

-- variables of the proformas
private abbrev p_tm : Term := .var "p" .bool
private abbrev q_tm : Term := .var "q" .bool
private abbrev a_tm : Term := .var "a" .bool
private abbrev b_tm : Term := .var "b" .bool
private abbrev c_tm : Term := .var "c" .bool
private abbrev and_tm : Term := .const "/\\" (.fn .bool (.fn .bool .bool))
private abbrev or_tm : Term := .const "\\/" (.fn .bool (.fn .bool .bool))
private abbrev not_tm : Term := .const "~" (.fn .bool .bool)
private abbrev false_tm : Term := .const "F" .bool
private abbrev true_tm : Term := .const "T" .bool

/-! ### ACI rearrangements of conjunctions and disjunctions

This is much faster than `AC xxx_ACI` on large problems, as well as being more
controlled. -/

/-- Theorems by their conclusions (`(term,thm)func`). -/
private abbrev ThmFun := Std.TreeMap Term Thm compare_term
private def ThmFun.apply (fn : ThmFun) (tm : Term) : HolM Thm := getOrFail "apply" fn[tm]?

namespace CONJ_ACI_RULE
partial def mk_fun (th : Thm) (fn : ThmFun) : HolM ThmFun := do
  let tm := concl th
  if is_conj tm then
    let (th1, th2) ← CONJ_PAIR th
    mk_fun th1 (← mk_fun th2 fn)
  else return fn.insert tm th
partial def use_fun (fn : ThmFun) (tm : Term) : HolM Thm := do
  if is_conj tm then
    let (l, r) ← dest_conj tm
    CONJ (use_fun fn l) (use_fun fn r)
  else fn.apply tm
end CONJ_ACI_RULE

open CONJ_ACI_RULE in
def CONJ_ACI_RULE (fm : HolM Term) : HolM Thm := do
  let (p, p') ← dest_eq (← fm)
  if p == p' then REFL p else
  let th ← use_fun (← mk_fun (← ASSUME p) {}) p'
  let th' ← use_fun (← mk_fun (← ASSUME p') {}) p
  IMP_ANTISYM_RULE (DISCH_ALL th) (DISCH_ALL th')

hol_thm DISJ_ACI_RULE.pth_left := UNDISCH (TAUT hol!`~(a \/ b) ==> ~a`)
hol_thm DISJ_ACI_RULE.pth_right := UNDISCH (TAUT hol!`~(a \/ b) ==> ~b`)
hol_thm DISJ_ACI_RULE.pth := do
  repeatM (fun th => UNDISCH th) (← TAUT hol!`~a ==> ~b ==> ~(a \/ b)`)
hol_thm DISJ_ACI_RULE.pth_neg := UNDISCH (TAUT hol!`(~a <=> ~b) ==> (a <=> b)`)

namespace DISJ_ACI_RULE
def NOT_DISJ_PAIR (th : Thm) : HolM (Thm × Thm) := do
  let (p, q) ← dest_disj (← rand (concl th))
  let ilist : TmInst := [(p, a_tm), (q, b_tm)]
  return (← PROVE_HYP th (INST ilist pth_left), ← PROVE_HYP th (INST ilist pth_right))
def NOT_DISJ (th1 th2 : HolM Thm) : HolM Thm := do
  let th1 ← th1
  let th2 ← th2
  let th3 ← INST [(rand (concl th1), a_tm), (rand (concl th2), b_tm)] DISJ_ACI_RULE.pth
  PROVE_HYP th1 (PROVE_HYP th2 th3)
partial def mk_fun (th : Thm) (fn : ThmFun) : HolM ThmFun := do
  let tm ← rand (concl th)
  if is_disj tm then
    let (th1, th2) ← NOT_DISJ_PAIR th
    mk_fun th1 (← mk_fun th2 fn)
  else return fn.insert tm th
partial def use_fun (fn : ThmFun) (tm : Term) : HolM Thm := do
  if is_disj tm then
    let (l, r) ← dest_disj tm
    NOT_DISJ (use_fun fn l) (use_fun fn r)
  else fn.apply tm
end DISJ_ACI_RULE

open DISJ_ACI_RULE in
def DISJ_ACI_RULE (fm : HolM Term) : HolM Thm := do
  let (p, p') ← dest_eq (← fm)
  if p == p' then REFL p else
  let th ← use_fun (← mk_fun (← ASSUME (mk_neg p)) {}) p'
  let th' ← use_fun (← mk_fun (← ASSUME (mk_neg p')) {}) p
  let th1 ← IMP_ANTISYM_RULE (DISCH_ALL th) (DISCH_ALL th')
  PROVE_HYP th1 (INST [(p, a_tm), (p', b_tm)] DISJ_ACI_RULE.pth_neg)

/-! ### Order canonically, right-associate and remove duplicates -/

def CONJ_CANON_CONV : TermConv := fun tm => do
  let tm' ← list_mk_conj (setify compare_term (conjuncts tm))
  CONJ_ACI_RULE (mk_eq (tm, tm'))

def DISJ_CANON_CONV : TermConv := fun tm => do
  let tm' ← list_mk_disj (setify compare_term (disjuncts tm))
  DISJ_ACI_RULE (mk_eq (tm, tm'))

/-! ### General NNF conversion

The user supplies some conversion to be applied to atomic formulas.

"Iff"s are split conjunctively or disjunctively according to the flag argument
(conjuctively = true) until a universal quantifier (modulo current parity) is passed;
after that they are split conjunctively.  This is appropriate when the result is passed
to a disjunctive splitter followed by a clausal form inner core, such as MESON.

To avoid some duplicate computation, this function will in general enter a recursion
where it simultaneously computes NNF representations for `p` and `~p`, so the user needs
to supply an atomic "conversion" that does the same. -/

hol_thm GEN_NNF_CONV.pth_not_not := TAUT hol!`~ ~ p = p`
hol_thm GEN_NNF_CONV.pth_not_and := TAUT hol!`~(p /\ q) <=> ~p \/ ~q`
hol_thm GEN_NNF_CONV.pth_not_or := TAUT hol!`~(p \/ q) <=> ~p /\ ~q`
hol_thm GEN_NNF_CONV.pth_imp := TAUT hol!`p ==> q <=> ~p \/ q`
hol_thm GEN_NNF_CONV.pth_not_imp := TAUT hol!`~(p ==> q) <=> p /\ ~q`
hol_thm GEN_NNF_CONV.pth_eq := TAUT hol!`(p <=> q) <=> p /\ q \/ ~p /\ ~q`
hol_thm GEN_NNF_CONV.pth_not_eq := TAUT hol!`~(p <=> q) <=> p /\ ~q \/ ~p /\ q`
hol_thm GEN_NNF_CONV.pth_eq' := TAUT hol!`(p <=> q) <=> (p \/ ~q) /\ (~p \/ q)`
hol_thm GEN_NNF_CONV.pth_not_eq' := TAUT hol!`~(p <=> q) <=> (p \/ q) /\ (~p \/ ~q)`
hol_thm GEN_NNF_CONV.pth_not_quant := prove
   (hol!`(~((!) P) <=> ?x:A. ~(P x)) /\
     (~((?) P) <=> !x:A. ~(P x)) /\
     (~((?!) P) <=> (!x:A. ~(P x)) \/ ?x y. P x /\ P y /\ ~(y = x))`,
    REPEAT CONJ_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV ∘ RAND_CONV ∘ RAND_CONV) [GSYM ETA_AX] THEN
    REWRITE_TAC [NOT_EXISTS_THM, NOT_FORALL_THM, EXISTS_UNIQUE_DEF,
                DE_MORGAN_THM, NOT_IMP] THEN
    REWRITE_TAC [CONJ_ASSOC, EQ_SYM_EQ])
hol_thm GEN_NNF_CONV.pth_not_forall := CONJUNCT1 GEN_NNF_CONV.pth_not_quant
hol_thm GEN_NNF_CONV.pth_not_exists := CONJUNCT1 (CONJUNCT2 GEN_NNF_CONV.pth_not_quant)
hol_thm GEN_NNF_CONV.pth_not_exu := CONJUNCT2 (CONJUNCT2 GEN_NNF_CONV.pth_not_quant)
hol_thm GEN_NNF_CONV.pth_exu := prove
   (hol!`((?!) P) <=> (?x:A. P x) /\ !x y. ~(P x) \/ ~(P y) \/ (y = x)`,
    GEN_REWRITE_TAC (LAND_CONV ∘ RAND_CONV) [GSYM ETA_AX] THEN
    REWRITE_TAC [EXISTS_UNIQUE_DEF, TAUT hol!`a /\ b ==> c <=> ~a \/ ~b \/ c`] THEN
    REWRITE_TAC [EQ_SYM_EQ])

namespace GEN_NNF_CONV

/-- A conversion computing `|- p = p'` and `|- ~p = p''`. -/
abbrev DConv := Term → HolM (Thm × Thm)

/-- An instance of a proforma in `p` and `q`. -/
private def pq (l r : Term) (th : HolM Thm) : HolM Thm := INST [(l, p_tm), (r, q_tm)] th
/-- An instance of a proforma in `P:A->bool`. -/
private def PA (ty : Ty) (bod : Term) (th : HolM Thm) : HolM Thm :=
  INST [(bod, Term.var "P" (.fn ty .bool))] (INST_TYPE [(ty, aty)] th)
private def MK_AND (th1 th2 : HolM Thm) : HolM Thm := MK_COMB (AP_TERM and_tm th1, th2)
private def MK_OR (th1 th2 : HolM Thm) : HolM Thm := MK_COMB (AP_TERM or_tm th1, th2)
private def MK_NOT (th : HolM Thm) : HolM Thm := AP_TERM not_tm th

/-- What the cases of `?!` share: `y`, and theorems for `p` and `~p` with `x` and `y`. -/
private structure Exu where
  y : Term
  p : Thm
  n : Thm
  p' : Thm
  n' : Thm
  eq_p : Thm
  eq_n : Thm

private def mkExu (x t bod : Term) (th_p th_n : Thm) (base2 : DConv) : HolM Exu := do
  let y := variant (x :: frees t) x
  let (eq_p, eq_n) ← base2 (← mk_eq (y, x))
  let bth ← BETA (mk_comb (bod, x))
  let bth' ← BETA_CONV (← mk_comb (bod, y))
  return { y, eq_p, eq_n
           p := ← TRANS bth th_p, n := ← TRANS (MK_NOT bth) th_n
           p' := ← TRANS bth' (INST [(y, x)] th_p)
           n' := ← TRANS (MK_NOT bth') (INST [(y, x)] th_n) }

private def exuPos (x : Term) (e : Exu) : HolM Thm :=
  MK_AND (MK_EXISTS x e.p)
    (MK_FORALL x (MK_FORALL e.y (MK_OR e.n (MK_OR e.n' e.eq_p))))

private def exuNeg (x : Term) (e : Exu) : HolM Thm :=
  MK_OR (MK_FORALL x e.n)
    (MK_EXISTS x (MK_EXISTS e.y (MK_AND e.p (MK_AND e.p' e.eq_n))))

partial def NNF_DCONV (cf : Bool) (baseconvs : DConv) (tm : Term) : HolM (Thm × Thm) := do
  match tm with
  | .comb (.comb (.const "/\\" _) l) r =>
    let (th_lp, th_ln) ← NNF_DCONV cf baseconvs l
    let (th_rp, th_rn) ← NNF_DCONV cf baseconvs r
    return (← MK_AND th_lp th_rp, ← TRANS (pq l r pth_not_and) (MK_OR th_ln th_rn))
  | .comb (.comb (.const "\\/" _) l) r =>
    let (th_lp, th_ln) ← NNF_DCONV cf baseconvs l
    let (th_rp, th_rn) ← NNF_DCONV cf baseconvs r
    return (← MK_OR th_lp th_rp, ← TRANS (pq l r pth_not_or) (MK_AND th_ln th_rn))
  | .comb (.comb (.const "==>" _) l) r =>
    let (th_lp, th_ln) ← NNF_DCONV cf baseconvs l
    let (th_rp, th_rn) ← NNF_DCONV cf baseconvs r
    return (← TRANS (pq l r pth_imp) (MK_OR th_ln th_rp),
            ← TRANS (pq l r pth_not_imp) (MK_AND th_lp th_rn))
  | .comb (.comb (.const "=" (.fn .bool _)) l) r =>
    let (th_lp, th_ln) ← NNF_DCONV cf baseconvs l
    let (th_rp, th_rn) ← NNF_DCONV cf baseconvs r
    if cf then
      return (← TRANS (pq l r pth_eq') (MK_AND (MK_OR th_lp th_rn) (MK_OR th_ln th_rp)),
              ← TRANS (pq l r pth_not_eq') (MK_AND (MK_OR th_lp th_rp) (MK_OR th_ln th_rn)))
    else
      return (← TRANS (pq l r pth_eq) (MK_OR (MK_AND th_lp th_rp) (MK_AND th_ln th_rn)),
              ← TRANS (pq l r pth_not_eq) (MK_OR (MK_AND th_lp th_rn) (MK_AND th_ln th_rp)))
  | .comb q@(.const "!" _) bod@(.abs xn ty t) =>
    let x : Term := .var xn ty
    let (th_p, th_n) ← NNF_DCONV true baseconvs t
    let th1 ← PA ty bod pth_not_forall
    let th2 ← TRANS (MK_NOT (BETA (mk_comb (bod, x)))) th_n
    return (← AP_TERM q (ABS x th_p), ← TRANS th1 (MK_EXISTS x th2))
  | .comb q@(.const "?" _) bod@(.abs xn ty t) =>
    let x : Term := .var xn ty
    let (th_p, th_n) ← NNF_DCONV cf baseconvs t
    let th1 ← PA ty bod pth_not_exists
    let th2 ← TRANS (MK_NOT (BETA (mk_comb (bod, x)))) th_n
    return (← AP_TERM q (ABS x th_p), ← TRANS th1 (MK_FORALL x th2))
  | .comb (.const "?!" _) bod@(.abs xn ty t) =>
    let x : Term := .var xn ty
    let (th_p, th_n) ← NNF_DCONV cf baseconvs t
    let e ← mkExu x t bod th_p th_n baseconvs
    return (← TRANS (PA ty bod pth_exu) (exuPos x e),
            ← TRANS (PA ty bod pth_not_exu) (exuNeg x e))
  | .comb (.const "~" _) t =>
    let (th1, th2) ← NNF_DCONV cf baseconvs t
    return (th2, ← TRANS (INST [(t, p_tm)] pth_not_not) th1)
  | _ => tryCatch (baseconvs tm) fun _ => return (← REFL tm, ← REFL (mk_neg tm))

mutual
partial def NNF_CONV (cf : Bool) (base1 : TermConv) (base2 : DConv) (tm : Term) :
    HolM Thm := do
  match tm with
  | .comb (.comb (.const "/\\" _) l) r =>
    MK_AND (NNF_CONV cf base1 base2 l) (NNF_CONV cf base1 base2 r)
  | .comb (.comb (.const "\\/" _) l) r =>
    MK_OR (NNF_CONV cf base1 base2 l) (NNF_CONV cf base1 base2 r)
  | .comb (.comb (.const "==>" _) l) r =>
    TRANS (pq l r pth_imp) (MK_OR (NNF_CONV' cf base1 base2 l) (NNF_CONV cf base1 base2 r))
  | .comb (.comb (.const "=" (.fn .bool _)) l) r =>
    let (th_lp, th_ln) ← NNF_DCONV cf base2 l
    let (th_rp, th_rn) ← NNF_DCONV cf base2 r
    if cf then
      TRANS (pq l r pth_eq') (MK_AND (MK_OR th_lp th_rn) (MK_OR th_ln th_rp))
    else
      TRANS (pq l r pth_eq) (MK_OR (MK_AND th_lp th_rp) (MK_AND th_ln th_rn))
  | .comb q@(.const "!" _) (.abs xn ty t) =>
    AP_TERM q (ABS (Term.var xn ty) (NNF_CONV true base1 base2 t))
  | .comb q@(.const "?" _) (.abs xn ty t) =>
    AP_TERM q (ABS (Term.var xn ty) (NNF_CONV cf base1 base2 t))
  | .comb (.const "?!" _) bod@(.abs xn ty t) =>
    let x : Term := .var xn ty
    let (th_p, th_n) ← NNF_DCONV cf base2 t
    TRANS (PA ty bod pth_exu) (exuPos x (← mkExu x t bod th_p th_n base2))
  | .comb (.const "~" _) t => NNF_CONV' cf base1 base2 t
  | _ => tryCatch (base1 tm) fun _ => REFL tm

/-- The same for the negation of the term. -/
partial def NNF_CONV' (cf : Bool) (base1 : TermConv) (base2 : DConv) (tm : Term) :
    HolM Thm := do
  match tm with
  | .comb (.comb (.const "/\\" _) l) r =>
    TRANS (pq l r pth_not_and)
      (MK_OR (NNF_CONV' cf base1 base2 l) (NNF_CONV' cf base1 base2 r))
  | .comb (.comb (.const "\\/" _) l) r =>
    TRANS (pq l r pth_not_or)
      (MK_AND (NNF_CONV' cf base1 base2 l) (NNF_CONV' cf base1 base2 r))
  | .comb (.comb (.const "==>" _) l) r =>
    TRANS (pq l r pth_not_imp)
      (MK_AND (NNF_CONV cf base1 base2 l) (NNF_CONV' cf base1 base2 r))
  | .comb (.comb (.const "=" (.fn .bool _)) l) r =>
    let (th_lp, th_ln) ← NNF_DCONV cf base2 l
    let (th_rp, th_rn) ← NNF_DCONV cf base2 r
    if cf then
      TRANS (pq l r pth_not_eq') (MK_AND (MK_OR th_lp th_rp) (MK_OR th_ln th_rn))
    else
      TRANS (pq l r pth_not_eq) (MK_OR (MK_AND th_lp th_rn) (MK_AND th_ln th_rp))
  | .comb (.const "!" _) bod@(.abs xn ty t) =>
    let x : Term := .var xn ty
    let th2 ← TRANS (MK_NOT (BETA (mk_comb (bod, x)))) (NNF_CONV' cf base1 base2 t)
    TRANS (PA ty bod pth_not_forall) (MK_EXISTS x th2)
  | .comb (.const "?" _) bod@(.abs xn ty t) =>
    let x : Term := .var xn ty
    let th2 ← TRANS (MK_NOT (BETA (mk_comb (bod, x)))) (NNF_CONV' true base1 base2 t)
    TRANS (PA ty bod pth_not_exists) (MK_FORALL x th2)
  | .comb (.const "?!" _) bod@(.abs xn ty t) =>
    let x : Term := .var xn ty
    let (th_p, th_n) ← NNF_DCONV cf base2 t
    TRANS (PA ty bod pth_not_exu) (exuNeg x (← mkExu x t bod th_p th_n base2))
  | .comb (.const "~" _) t =>
    TRANS (INST [(t, p_tm)] pth_not_not) (NNF_CONV cf base1 base2 t)
  | _ =>
    let tm' ← mk_neg tm
    tryCatch (base1 tm') fun _ => REFL tm'
end

end GEN_NNF_CONV

/-- `GEN_NNF_CONV cf (base1, base2)` -/
def GEN_NNF_CONV (cf : Bool) : Conv × GEN_NNF_CONV.DConv → Conv
  | (base1, base2) => return GEN_NNF_CONV.NNF_CONV cf (← base1) base2

/-! Some common special cases. -/

def NNF_CONV : Conv :=
  GEN_NNF_CONV false (ALL_CONV, fun t => return (← REFL t, ← REFL (mk_neg t)))

def NNFC_CONV : Conv :=
  GEN_NNF_CONV true (ALL_CONV, fun t => return (← REFL t, ← REFL (mk_neg t)))

/-! ### Skolemize a term already in NNF (doesn't matter if it's not prenex) -/

hol_step freeze_net "SKOLEM_CONV.1"
   [EXISTS_OR_THM, LEFT_EXISTS_AND_THM, RIGHT_EXISTS_AND_THM,
    FORALL_AND_THM, LEFT_FORALL_OR_THM, RIGHT_FORALL_OR_THM,
    FORALL_SIMP, EXISTS_SIMP]
hol_step freeze_net "SKOLEM_CONV.2"
   [RIGHT_AND_EXISTS_THM,
    LEFT_AND_EXISTS_THM,
    OR_EXISTS_THM,
    RIGHT_OR_EXISTS_THM,
    LEFT_OR_EXISTS_THM,
    SKOLEM_THM]

def SKOLEM_CONV : Conv :=
  FROZEN_REWRITE_CONV "SKOLEM_CONV.1" TOP_DEPTH_CONV THENC
  FROZEN_REWRITE_CONV "SKOLEM_CONV.2" REDEPTH_CONV

/-! ### Put a term already in NNF into prenex form -/

hol_step freeze_net "PRENEX_CONV"
   [AND_FORALL_THM, LEFT_AND_FORALL_THM, RIGHT_AND_FORALL_THM,
    LEFT_OR_FORALL_THM, RIGHT_OR_FORALL_THM,
    OR_EXISTS_THM, LEFT_OR_EXISTS_THM, RIGHT_OR_EXISTS_THM,
    LEFT_AND_EXISTS_THM, RIGHT_AND_EXISTS_THM]

def PRENEX_CONV : Conv := FROZEN_REWRITE_CONV "PRENEX_CONV" REDEPTH_CONV

/-! ### Weak and normal DNF and CNF conversion

The "weak" form gives a disjunction of conjunctions, but has no particular associativity
at either level and may contain duplicates.  The regular forms give canonical
right-associate lists without duplicates, but do not remove subsumed disjuncts.

In both cases the input term is supposed to be in NNF already.  We do go inside
quantifiers and transform their body, but don't move them. -/

hol_thm WEAK_DNF_CONV.pth1 := TAUT hol!`a /\ (b \/ c) <=> a /\ b \/ a /\ c`
hol_thm WEAK_DNF_CONV.pth2 := TAUT hol!`(a \/ b) /\ c <=> a /\ c \/ b /\ c`
hol_thm WEAK_CNF_CONV.pth1 := TAUT hol!`a \/ (b /\ c) <=> (a \/ b) /\ (a \/ c)`
hol_thm WEAK_CNF_CONV.pth2 := TAUT hol!`(a /\ b) \/ c <=> (a \/ c) /\ (b \/ c)`

/-- The two conversions are the same up to exchanging the connectives.  For DNF, `op1`
is `/\` and `op2` is `\/`. -/
private structure Distrib where
  op1 : String
  op2 : String
  pth1 : HolM Thm
  pth2 : HolM Thm
  /-- the canonical form of the result -/
  strengthen : Conv

namespace Distrib

partial def distribute (d : Distrib) (tm : Term) : HolM Thm := do
  match tm with
  | .comb (.comb (.const o _) a) r =>
    if o != d.op1 then REFL tm else
    match a, r with
    | _, .comb (.comb (.const o2 _) b) c =>
      if o2 == d.op2 then rule d.pth1 a b c else left tm a r
    | _, _ => left tm a r
  | _ => REFL tm
where
  rule (pth : HolM Thm) (a b c : Term) : HolM Thm := do
    let th ← INST [(a, a_tm), (b, b_tm), (c, c_tm)] pth
    TRANS th (apply_conv (BINOP_CONV (distribute d)) (rand (concl th)))
  left (tm l c : Term) : HolM Thm := do
    match l with
    | .comb (.comb (.const o2 _) a) b => if o2 == d.op2 then rule d.pth2 a b c else REFL tm
    | _ => REFL tm

partial def weak (d : Distrib) (tm : Term) : HolM Thm := do
  match tm with
  | .comb (.const "!" _) (.abs ..) | .comb (.const "?" _) (.abs ..) =>
    (← BINDER_CONV (weak d)) tm
  | .comb (.comb op@(.const o _) l) r =>
    if o == d.op2 then (← BINOP_CONV (weak d)) tm
    else if o == d.op1 then
      let th ← MK_COMB (AP_TERM op (weak d l), weak d r)
      TRANS th (distribute d (← rand (concl th)))
    else REFL tm
  | _ => REFL tm

mutual
partial def substrong (d : Distrib) (tm : Term) : HolM Thm := do
  match tm with
  | .comb (.const "!" _) (.abs ..) | .comb (.const "?" _) (.abs ..) =>
    (← BINDER_CONV (strong d)) tm
  | .comb (.comb op@(.const o _) l) r =>
    if o == d.op2 then (← BINOP_CONV (substrong d)) tm
    else if o == d.op1 then
      let th ← MK_COMB (AP_TERM op (substrong d l), substrong d r)
      TRANS th (distribute d (← rand (concl th)))
    else REFL tm
  | _ => REFL tm
partial def strong (d : Distrib) (tm : Term) : HolM Thm := do
  let th ← substrong d tm
  TRANS th (apply_conv d.strengthen (rand (concl th)))
end

end Distrib

private def dnf : Distrib where
  op1 := "/\\"
  op2 := "\\/"
  pth1 := WEAK_DNF_CONV.pth1
  pth2 := WEAK_DNF_CONV.pth2
  strengthen := DEPTH_BINOP_CONV or_tm CONJ_CANON_CONV THENC DISJ_CANON_CONV

private def cnf : Distrib where
  op1 := "\\/"
  op2 := "/\\"
  pth1 := WEAK_CNF_CONV.pth1
  pth2 := WEAK_CNF_CONV.pth2
  strengthen := DEPTH_BINOP_CONV and_tm DISJ_CANON_CONV THENC CONJ_CANON_CONV

def WEAK_DNF_CONV : TermConv := dnf.weak
def DNF_CONV : TermConv := dnf.strong
def WEAK_CNF_CONV : TermConv := cnf.weak
def CNF_CONV : TermConv := cnf.strong

/-! ### Simply right-associate w.r.t. a binary operator -/

partial def ASSOC_CONV (th : HolM Thm) : Conv := do
  let th' ← SYM (SPEC_ALL th)
  let (opx, yopz) ← dest_comb (← rhs (concl th'))
  let (op, x) ← dest_comb opx
  let y ← lhand yopz
  let z ← rand yopz
  let rec distrib (tm : Term) : HolM Thm := do
    match tm with
    | .comb (.comb op' (.comb (.comb op'' p) q)) r =>
      if op' == op && op'' == op then
        let th1 ← INST [(p, x), (q, y), (r, z)] th'
        let (l, r') ← dest_comb (← rand (concl th1))
        let th2 ← AP_TERM l (distrib r')
        let th3 ← distrib (← rand (concl th2))
        TRANS th1 (TRANS th2 th3)
      else REFL tm
    | _ => REFL tm
  let rec assoc (tm : Term) : HolM Thm := do
    match tm with
    | .comb l@(.comb op' _) q =>
      if op' == op then
        let th ← AP_TERM l (assoc q)
        TRANS th (distrib (← rand (concl th)))
      else REFL tm
    | _ => REFL tm
  return assoc

/-! ### Eliminate select terms from a goal -/

hol_thm SELECT_ELIM_TAC.pth := prove
 (hol!`(P:A->bool)((@) P) <=> (?) P`,
  REWRITE_TAC [EXISTS_THM] THEN BETA_TAC THEN REFL_TAC)
hol_thm SELECT_ELIM_TAC.pth' := ISPEC hol!`P:A->bool` SELECT_AX

namespace SELECT_ELIM_TAC

private abbrev ptm : Term := .var "P" (.fn aty .bool)

def SELECT_ELIM_THM (tm : Term) : HolM Thm := do
  let (stm, atm) ← dest_comb tm
  let .const "@" _ := stm | failwith "SELECT_ELIM_THM: not a select-term"
  CONV_RULE (LAND_CONV BETA_CONV)
    (PINST [(type_of (← bndvar atm), aty)] [(atm, ptm)] SELECT_ELIM_TAC.pth)

def SELECT_ELIM_CONV : TermConv := fun tm => do
  (← PURE_REWRITE_CONV (← (find_terms is_select tm).mapM SELECT_ELIM_THM)) tm

def SELECT_AX_THM (tm : Term) : HolM Thm := do
  let (stm, atm) ← dest_comb tm
  let .const "@" _ := stm | failwith "SELECT_AX_THM: not a select-term"
  let fvs := frees atm
  let th1 ← PINST [(type_of (← bndvar atm), aty)] [(atm, ptm)] SELECT_ELIM_TAC.pth'
  let th2 ← CONV_RULE (BINDER_CONV (BINOP_CONV BETA_CONV)) th1
  GENL fvs th2

def SELECT_ELIM_ICONV (tm : Term) : HolM Thm := do
  let t ← find_term is_select tm
  let th1 ← SELECT_AX_THM t
  let itm ← mk_imp (concl th1, tm)
  let th2 ← DISCH_ALL (MP (ASSUME itm) th1)
  let fvs := frees t
  let fty := itlist (fun v ty => mk_fun_ty (type_of v) ty) fvs (type_of t)
  let fn := mk_genvar (genvar_index [← lhand (concl th2)], fty)
  let atm ← list_mk_abs (fvs, t)
  let rawdef ← mk_eq (fn, atm)
  let df ← GENL fvs (SYM (RIGHT_BETAS fvs (ASSUME rawdef)))
  let th3 ← (← PURE_REWRITE_CONV [df]) (← lhand (concl th2))
  let gtm ← mk_forall (fn, ← rand (concl th3))
  let th4 ← EQ_MP (SYM th3) (SPEC fn (ASSUME gtm))
  let th5 ← IMP_TRANS (DISCH gtm th4) th2
  MP (INST [(atm, fn)] (DISCH rawdef th5)) (REFL atm)

partial def SELECT_ELIMS_ICONV (tm : Term) : HolM Thm :=
  tryCatch (do
    let th ← SELECT_ELIM_ICONV tm
    let tm' ← lhand (concl th)
    IMP_TRANS (SELECT_ELIMS_ICONV tm') th)
  fun _ => DISCH tm (ASSUME tm)

end SELECT_ELIM_TAC

def SELECT_ELIM_TAC : Tactic :=
  CONV_TAC SELECT_ELIM_TAC.SELECT_ELIM_CONV THEN
  (return fun gl => do (← MATCH_MP_TAC (SELECT_ELIM_TAC.SELECT_ELIMS_ICONV gl.2)) gl)

/-! ### Eliminate all lambda-terms except those part of quantifiers -/

hol_step do
  let pth ← prove
     (hol!`(s = \x. t x) <=> (!x. s x = t x)`,
      REWRITE_TAC [FUN_EQ_THM])
  freeze_net "HALF_MK_ABS_CONV" [pth]

hol_thm LAMBDA_ELIM_CONV.pth := prove
     (hol!`(!a. (a = c) ==> (P = Q a)) ==> (P <=> !a. (a = c) ==> Q a)`,
      SIMP_TAC [LEFT_FORALL_IMP_THM, EXISTS_REFL])

namespace LAMBDA_ELIM_CONV

def HALF_MK_ABS_CONV : List Term → Conv
  | [] => ALL_CONV
  | _ :: vs => FROZEN_REWRITE_CONV "HALF_MK_ABS_CONV" I THENC BINDER_CONV (HALF_MK_ABS_CONV vs)

private def is_quant (tm : Term) : Bool := is_forall tm || is_exists tm || is_uexists tm

/-- The first lambda-term that is not the body of a quantifier. -/
partial def find_lambda? : Term → Option Term
  | tm@(.abs ..) => some tm
  | .var .. | .const .. => none
  | tm@(.comb l r) =>
    match r with
    | .abs _ _ b => if is_quant tm then find_lambda? b else (find_lambda? l).or (some r)
    | _ => (find_lambda? l).or (find_lambda? r)

def find_lambda (tm : Term) : HolM Term := getOrFail "find_lambda" (find_lambda? tm)

partial def ELIM_LAMBDA (conv : TermConv) (tm : Term) : HolM Thm :=
  tryCatch (conv tm) fun _ => do
    if is_abs tm then (← ABS_CONV (ELIM_LAMBDA conv)) tm
    else if is_var tm || is_const tm then REFL tm
    else if is_quant tm then (← BINDER_CONV (ELIM_LAMBDA conv)) tm
    else (← COMB_CONV (ELIM_LAMBDA conv)) tm

def LAMB1_CONV (tm : Term) : HolM Thm := do
  let atm ← find_lambda tm
  let (v, _) ← dest_abs atm
  let vs := frees atm
  let vs' := vs ++ [v]
  let aatm ← list_mk_abs (vs, atm)
  let f := mk_genvar (genvar_index [tm], type_of aatm)
  let eq ← mk_eq (f, aatm)
  let th1 ← SYM (RIGHT_BETAS vs (ASSUME eq))
  let th2 ← ELIM_LAMBDA (← GEN_REWRITE_CONV I [th1]) tm
  let th3 ← MATCH_MP LAMBDA_ELIM_CONV.pth (GEN f (DISCH_ALL th2))
  CONV_RULE (RAND_CONV (BINDER_CONV (LAND_CONV (HALF_MK_ABS_CONV vs')))) th3

end LAMBDA_ELIM_CONV

open LAMBDA_ELIM_CONV in
partial def LAMBDA_ELIM_CONV : TermConv := fun tm => do
  if (find_lambda? tm).isNone then REFL tm else
  tryCatch (do (← LAMB1_CONV THENC LAMBDA_ELIM_CONV) tm) fun _ => REFL tm

/-! ### Eliminate conditionals

`CONDS_ELIM_CONV` aims for disjunctive splitting, for refutation procedures, and
`CONDS_CELIM_CONV` for conjunctive.  Both switch modes "sensibly" when going through a
quantifier. -/

hol_thm CONDS_ELIM_CONV.th_cond := prove
   (hol!`((b <=> F) ==> x = x0) /\ ((b <=> T) ==> x = x1)
     ==> x = (b /\ x1 \/ ~b /\ x0)`,
    BOOL_CASES_TAC hol!`b:bool` THEN ASM_REWRITE_TAC [])
hol_thm CONDS_ELIM_CONV.th_cond' := prove
   (hol!`((b <=> F) ==> x = x0) /\ ((b <=> T) ==> x = x1)
     ==> x = ((~b \/ x1) /\ (b \/ x0))`,
    BOOL_CASES_TAC hol!`b:bool` THEN ASM_REWRITE_TAC [])
-- `propsimps` is the basic net at this point
hol_step modify fun st => { st with
  the_nets := st.the_nets.insert "CONDS_ELIM_CONV" st.the_basic_net }

namespace CONDS_ELIM_CONV

def find_conditional (fvs : List Term) : Term → Option Term
  | tm@(.comb s t) =>
    let ok := match tm with
      | .comb (.comb (.comb (.const "COND" _) p) _) _ => (intersect (frees p) fvs).isEmpty
      | _ => false
    if ok then some tm else (find_conditional fvs s).or (find_conditional fvs t)
  | .abs x ty t => find_conditional (.var x ty :: fvs) t
  | _ => none

partial def conv (dfl : Bool) (tm : Term) : HolM Thm := do
  let elim : HolM Thm := do
    let some t := find_conditional [] tm | failwith "find_conditional"
    let p ← lhand (← rator t)
    let propsimps ← frozen_net "CONDS_ELIM_CONV"
    let th_new ←
      if p == false_tm || p == true_tm then (← DEPTH_CONV (REWRITES_CONV propsimps)) tm else do
        let asm_0 ← mk_eq (p, false_tm)
        let asm_1 ← mk_eq (p, true_tm)
        let simp_0 ← net_of_thm false (ASSUME asm_0) propsimps
        let simp_1 ← net_of_thm false (ASSUME asm_1) propsimps
        let th_0 ← DISCH asm_0 (apply_conv (DEPTH_CONV (REWRITES_CONV simp_0)) tm)
        let th_1 ← DISCH asm_1 (apply_conv (DEPTH_CONV (REWRITES_CONV simp_1)) tm)
        let th_2 ← CONJ th_0 th_1
        let th_3 ← if dfl then MATCH_MP th_cond th_2 else MATCH_MP th_cond' th_2
        let cnv := TRY_CONV (REWRITES_CONV propsimps)
        TRANS th_3 (apply_conv (BINOP_CONV cnv THENC cnv) (rand (concl th_3)))
    CONV_RULE (RAND_CONV (conv dfl)) th_new
  tryCatch elim fun _ => do
    if is_neg tm then (← RAND_CONV (conv !dfl)) tm
    else if is_conj tm || is_disj tm then (← BINOP_CONV (conv dfl)) tm
    else if is_imp tm || is_iff tm then
      (← COMB2_CONV (RAND_CONV (conv !dfl)) (conv dfl)) tm
    else if is_forall tm then (← BINDER_CONV (conv false)) tm
    else if is_exists tm || is_uexists tm then (← BINDER_CONV (conv true)) tm
    else REFL tm

end CONDS_ELIM_CONV

def CONDS_ELIM_CONV : TermConv := CONDS_ELIM_CONV.conv true
def CONDS_CELIM_CONV : TermConv := CONDS_ELIM_CONV.conv false

/-! ### Fix up all head arities to be consistent, in "first order logic" style

Applied to the assumptions (not conclusion) in a goal. -/

hol_thm ASM_FOL_TAC.pth := prove
     (hol!`!(f:A->B) x. f x = I f x`,
      REWRITE_TAC [I_THM])

namespace ASM_FOL_TAC

abbrev Heads := List (Term × Nat)

partial def get_heads (lconsts : List Term) (tm : Term) (sofar : Heads × Heads) :
    Heads × Heads :=
  match dest_binder? "!" tm with
  | some (v, bod) => get_heads (subtract lconsts [v]) bod sofar
  | none =>
  match (dest_binary? "/\\" tm).or (dest_binary? "\\/" tm) with
  | some (l, r) => get_heads lconsts l (get_heads lconsts r sofar)
  | none =>
  match tm with
  | .comb (.const "~" _) tm' => get_heads lconsts tm' sofar
  | _ =>
    let (cheads, vheads) := sofar
    let (hop, args) := strip_comb tm
    let len := args.length
    let newheads :=
      if is_const hop || mem hop lconsts then (insert (hop, len) cheads, vheads)
      else if len > 0 then (cheads, insert (hop, len) vheads) else sofar
    itlist (get_heads lconsts) args newheads

def get_thm_heads (th : Thm) (sofar : Heads × Heads) : Heads × Heads :=
  get_heads (freesl (hyp th)) (concl th) sofar

partial def APP_N_CONV (app : TermConv) (n : Nat) (tm : Term) : HolM Thm := do
  if n ≤ 1 then app tm else (← RATOR_CONV (APP_N_CONV app (n - 1)) THENC app) tm

partial def FOL_CONV (app : TermConv) (hddata : Heads) (tm : Term) : HolM Thm := do
  if is_forall tm then (← BINDER_CONV (FOL_CONV app hddata)) tm
  else if is_conj tm || is_disj tm then (← BINOP_CONV (FOL_CONV app hddata)) tm else
  let (op, args) := strip_comb tm
  let th ← rev_itlistM (fun th' th => MK_COMB (th, th')) (← args.mapM (FOL_CONV app hddata))
    (← REFL op)
  let m := args.length
  -- With variable heads "=" has arity 2 and all other heads arity 0; an "=" with fewer
  -- than two arguments is then treated like the others.
  let n := match assoc? op hddata with
    | some k => if m < k then m else m - k
    | none => 0
  if n = 0 then return th
  else TRANS th (APP_N_CONV app n (← rand (concl th)))

def GEN_FOL_CONV : Heads × Heads → Conv
  | (cheads, vheads) => do
    let hddata : Heads :=
      if vheads.isEmpty then
        (setify compare_term (cheads.map (·.1))).filterMap fun h =>
          let ns := cheads.filterMap fun (k, n) => if k == h then some n else none
          if ns.length < 2 then none else some (h, ns.foldl min (ns.headD 0))
      else
        (setify compare_term ((vheads ++ cheads).map (·.1))).map fun
          | t@(.const "=" _) => (t, 2)
          | t => (t, 0)
    return FOL_CONV (← REWR_CONV ASM_FOL_TAC.pth) hddata

end ASM_FOL_TAC

def ASM_FOL_TAC : Tactic := return fun gl => do
  let headsp := itlist (fun (_, th) => ASM_FOL_TAC.get_thm_heads th) gl.1 ([], [])
  let conv ← ASM_FOL_TAC.GEN_FOL_CONV headsp
  (← RULE_ASSUM_TAC (CONV_RULE conv)) gl

/-! ### Depth conversion to apply at "atomic" formulas in "first-order" term -/

partial def PROP_ATOM_CONV (conv : Conv) : Conv := do
  let conv ← conv
  let rec go (tm : Term) : HolM Thm := do
    match tm with
    | .comb (.const "!" _) (.abs ..) | .comb (.const "?" _) (.abs ..)
    | .comb (.const "?!" _) (.abs ..) => (← BINDER_CONV go) tm
    | .comb (.comb (.const "/\\" _) _) _ | .comb (.comb (.const "\\/" _) _) _
    | .comb (.comb (.const "==>" _) _) _
    | .comb (.comb (.const "=" (.fn .bool _)) _) _ => (← BINOP_CONV go) tm
    | .comb (.const "~" _) _ => (← RAND_CONV go) tm
    | _ => (← TRY_CONV conv) tm
  return go

hol_load loadCanon

end HOL
