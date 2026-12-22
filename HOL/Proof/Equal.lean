import HOL.Proof.Script
import HOL.Kernel.CTerm
import HOL.Syntax.Nets
/-
Basic equality reasoning including conversionals: `equal.ml` of HOL Light
(John Harrison, University of Cambridge Computer Laboratory; copyright University
of Cambridge 1998, John Harrison 1998-2007; see its LICENSE).

A conversion (`Conv`) is a computation that gives a function `Term → HolM Thm`.  Its two
stages are those of an ML expression like `REWR_CONV (SPEC t th)`: first the expression
is evaluated, which may fail, and then the resulting function is applied to terms.  So,
as upstream, theorems that are arguments of a conversion are computed and prepared once
for all terms, and `ORELSEC` catches only failures of the second stage.

Conversions without arguments, like `BETA_CONV`, are just functions; they are coerced to
`Conv` where they are arguments of others.  For a term `tm` write `BETA_CONV tm`, but
`(← REWR_CONV th) tm`, or `apply_conv (REWR_CONV th) tm`.  A conversion given by a lambda
term is `return fun tm => ...`.
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq

/-- An evaluated conversion: a function returning theorems `|- t = t'` for terms `t`. -/
abbrev TermConv := Term → HolM Thm
/-- Conversions. -/
abbrev Conv := HolM TermConv

instance : Coe TermConv Conv := ⟨pure⟩
/-- Rules that prove a term, such as `TAUT`, are conversions too: `CONV_TAC TAUT`. -/
instance : Coe (HolM Term → HolM Thm) Conv := ⟨fun rule => pure fun tm => rule (pure tm)⟩

/-- `conv tm` -/
def apply_conv (conv : Conv) (tm : HolM Term) : HolM Thm := do
  let conv ← conv
  conv (← tm)

/-! ### A bit more syntax -/

def lhand (tm : Term) : HolM Term := do rand (← rator tm)
def lhs (tm : Term) : HolM Term := return (← dest_eq tm).1
def rhs (tm : Term) : HolM Term := return (← dest_eq tm).2

/-- Similar to `variant`, but even avoids constants, and ignores types. -/
def mk_primed_var (avoid : List Term) (v : Term) : HolM Term := do
  let (s, ty) ← dest_var v
  let names := avoid.filterMap fun | .var x _ => some x | _ => none
  return mk_var (← svariant names s, ty)
where
  svariant (avoid : List String) (s : String) : HolM String := do
    let st ← get
    let rec go (n : Nat) (s : String) : String :=
      match n with
      | 0 => s
      | n+1 =>
        if mem s avoid || (st.theory.consts.contains s && !mem s st.hcs) then go n (s ++ "'") else s
    return go (avoid.length + st.theory.size * 2 + 2) s

/-! ### A few very basic derived equality rules -/

/-- General case of beta-conversion. -/
def BETA_CONV : TermConv := fun tm => do
  match tm with
  | .comb f@(.abs x ty _) arg =>
    let v : Term := .var x ty
    if arg == v then BETA tm else INST [(arg, v)] (BETA (Term.comb f v))
  | _ => failwith "BETA_CONV: Not a beta-redex"

def AP_TERM (tm : HolM Term) (th : HolM Thm) : HolM Thm := do
  let rth ← REFL tm
  let th ← th
  withFailure "AP_TERM" do MK_COMB (rth, th)

def AP_THM (th : HolM Thm) (tm : HolM Term) : HolM Thm := do
  let th ← th
  let tm ← tm
  withFailure "AP_THM" do MK_COMB (th, REFL tm)

def SYM (th : HolM Thm) : HolM Thm := do
  let th ← th
  let .comb (.comb (.const "=" _) _) _ := concl th | failwith "dest_eq"
  -- the parts of a theorem are known to be well typed, so `REFL` need not check them
  let (el, _) ← (CTerm.ofConcl th).destComb
  let (e, l) ← el.destComb
  let lth := l.REFL
  EQ_MP (MK_COMB (MK_COMB (e.REFL, th), lth)) lth

def ALPHA (tm1 tm2 : HolM Term) : HolM Thm := do
  let tm1 ← tm1
  let tm2 ← tm2
  withFailure "ALPHA" do TRANS (REFL tm1) (REFL tm2)

def ALPHA_CONV (v : HolM Term) : Conv := do
  let v ← v
  return fun tm => do ALPHA tm (← alpha v tm)

def GEN_ALPHA_CONV (v : HolM Term) : Conv := do
  let conv ← ALPHA_CONV v
  return fun tm => do
    if is_abs tm then conv tm else
    let (b, abs) ← dest_comb tm
    AP_TERM b (conv abs)

def MK_BINOP (op : HolM Term) : HolM Thm × HolM Thm → HolM Thm
  | (lth, rth) => do
    let lth ← AP_TERM op lth
    MK_COMB (lth, rth)

/-! ### Terminal conversion combinators -/

def NO_CONV : TermConv := fun _ => failwith "NO_CONV"
def ALL_CONV : TermConv := fun tm => REFL tm

/-! ### Combinators for sequencing, trying, repeating etc. conversions -/

/-- `conv1 THENC conv2` -/
def thenc_ (conv1 conv2 : Conv) : Conv := do
  let conv1 ← conv1
  let conv2 ← conv2
  return fun t => do
    let th1 ← conv1 t
    let th2 ← conv2 (← rand (concl th1))
    TRANS th1 th2

/-- `conv1 ORELSEC conv2` -/
def orelsec_ (conv1 conv2 : Conv) : Conv := do
  let conv1 ← conv1
  let conv2 ← conv2
  return fun t => tryCatch (conv1 t) fun _ => conv2 t

/- As upstream, the infix operators for conversions, tactics and theorem-tacticals
have the same precedence and associate to the left.  For `o` write `∘`. -/
@[inherit_doc] scoped infixl:26 " THENC " => thenc_
@[inherit_doc] scoped infixl:26 " ORELSEC " => orelsec_

def FIRST_CONV (l : List Conv) : Conv := do
  (← end_itlist (fun c1 c2 => c1 ORELSEC c2) l)

def EVERY_CONV (l : List Conv) : Conv := itlist (fun c1 c2 => c1 THENC c2) l ALL_CONV

partial def REPEATC (conv : Conv) : Conv := do
  let conv ← conv
  let rec go (t : Term) : HolM Thm := do
    let step : HolM Thm := do
      let th1 ← conv t
      let th2 ← go (← rand (concl th1))
      TRANS th1 th2
    tryCatch step fun _ => ALL_CONV t
  return go

def CHANGED_CONV (conv : Conv) : Conv := do
  let conv ← conv
  return fun tm => do
    let th ← conv tm
    let (l, r) ← dest_eq (concl th)
    if aconv l r then failwith "CHANGED_CONV" else return th

def TRY_CONV (conv : Conv) : Conv := conv ORELSEC ALL_CONV

/-! ### Subterm conversions -/

def RATOR_CONV (conv : Conv) : Conv := do
  let conv ← conv
  return fun
    | .comb l r => do AP_THM (conv l) r
    | _ => failwith "RATOR_CONV: Not a combination"

def RAND_CONV (conv : Conv) : Conv := do
  let conv ← conv
  return fun
    | .comb l r => do MK_COMB (REFL l, conv r)
    | _ => failwith "RAND_CONV: Not a combination"

def LAND_CONV (conv : Conv) : Conv := RATOR_CONV (RAND_CONV conv)

def COMB2_CONV (lconv rconv : Conv) : Conv := do
  let lconv ← lconv
  let rconv ← rconv
  return fun
    | .comb l r => do MK_COMB (lconv l, rconv r)
    | _ => failwith "COMB2_CONV: Not a combination"

def COMB_CONV (conv : Conv) : Conv := do
  let conv ← conv
  COMB2_CONV conv conv

/-! Upstream's exception `Abs_abandon` passes through all handlers of `Failure`.  Here
the depth conversions are computations in `QM`, where it is a second kind of result. -/

/-- `Abs_abandon (v, hyps)`: the result has the hypotheses `hyps`, in which the bound
variable `v` is free. -/
structure Abs_abandon where
  v : Term
  hyps : List Term

abbrev QM := ExceptT Abs_abandon HolM

/-- `try x with Failure _ -> y` -/
@[inline] def orFail {α : Type} (x y : QM α) : QM α :=
  ExceptT.mk (tryCatch x.run fun _ => y.run)

/-- Give the bound variables on both sides of `|- (\gv. l) = (\gv. r)` the name of `v`,
or a variant of it. -/
def renameBack (v : Term) (gth : Thm) : HolM Thm := do
  let gtm := concl gth
  let (l, r) ← dest_eq gtm
  let v' := variant (frees gtm) v
  EQ_MP (ALPHA gtm (mk_eq (← alpha v' l, ← alpha v' r))) gth

/-- `ABS_CONV` for a conversion in `QM`.  If `ABS` fails on the result for the body of
`\v. bod`, because `v` is free in a hypothesis, the body is converted again with a
variable `_vn` for `v`, numbered apart from all variables of the body and of those
hypotheses.  If that variable is free in a hypothesis of the new result too, this is
tried once more, apart from those hypotheses as well.  The result is then renamed back
to `v`, or to a variant of `v`. -/
def ABS_QCONV (conv : Term → QM Thm) (tm : Term) : QM Thm := do
  let .abs x ty bod := tm | failwith (α := Thm) "dest_abs: not an abstraction"
  let v : Term := .var x ty
  let th ← conv bod
  orFail (ABS v th) do
    let renamed (avoid : List Term) : QM (Term × Thm) := do
      let gv := mk_genvar (genvar_index avoid, ty)
      let bod' ← vsubst [(gv, v)] bod
      return (gv, ← conv bod')
    let avoid := bod :: hyp th
    let (gv, gth) ← renamed avoid
    let gth ← orFail (ABS gv gth) do
      let (gv', gth') ← renamed (avoid ++ hyp gth)
      ABS gv' gth'
    renameBack v gth

def ABS_CONV (conv : Conv) : Conv := do
  let conv ← conv
  return fun tm => do
    match ← (ABS_QCONV (fun t => ExceptT.lift (conv t)) tm).run with
    | .ok th => return th
    | .error _ => failwith "ABS_CONV"

def BINDER_CONV (conv : Conv) : Conv := do
  let abs_conv ← ABS_CONV conv
  let rand_conv ← RAND_CONV abs_conv
  return fun tm => if is_abs tm then abs_conv tm else rand_conv tm

def SUB_CONV (conv : Conv) : Conv := do
  let conv ← conv
  let comb_conv ← COMB_CONV conv
  let abs_conv ← ABS_CONV conv
  return fun tm =>
    match tm with
    | .comb _ _ => comb_conv tm
    | .abs .. => abs_conv tm
    | _ => REFL tm

def BINOP2_CONV (conv1 conv2 : Conv) : Conv := do
  let conv1 ← conv1
  let conv2 ← conv2
  return fun tm => do
    let (lop, r) ← dest_comb tm
    let (op, l) ← dest_comb lop
    MK_COMB (AP_TERM op (conv1 l), conv2 r)

def BINOP_CONV (conv : Conv) : Conv := do
  let conv ← conv
  BINOP2_CONV conv conv

/-! ### Depth conversions

They use internally a failure-propagating "Boultonized" version to avoid a great deal
of rebuilding of terms. -/

namespace Depth

/-- A conversion that fails if nothing changes. -/
abbrev QConv := Term → QM Thm

def THENQC (conv1 conv2 : QConv) : QConv := fun tm =>
  orFail (do
    let th1 ← conv1 tm
    orFail (do
      let tm' ← rand (concl th1)
      let th2 ← conv2 tm'
      TRANS th1 th2) (pure th1))
    (conv2 tm)

def THENCQC (conv1 conv2 : QConv) : QConv := fun tm => do
  let th1 ← conv1 tm
  orFail (do
    let tm' ← rand (concl th1)
    let th2 ← conv2 tm'
    TRANS th1 th2) (pure th1)

def COMB_QCONV (conv : QConv) : QConv := fun
  | .comb l r =>
    orFail (do
      let th1 ← conv l
      orFail (do
        let th2 ← conv r
        MK_COMB (th1, th2)) (AP_THM th1 r)) (do
      let th2 ← conv r
      AP_TERM l th2)
  | _ => failwith (α := Thm) "COMB_QCONV: Not a combination"

partial def REPEATQC (conv : QConv) : QConv := fun tm => THENCQC conv (REPEATQC conv) tm

/-- `bvs` are the bound variables that the term at hand is under, innermost first.  A
result with a hypothesis in which one of them is free becomes part of the result for
the body of that abstraction, on which `ABS` is then sure to fail, so the pass over
that body is abandoned at once. -/
def CHECKQC (conv : TermConv) (bvs : List Term) : QConv := fun tm => do
  let th ← conv tm
  if (hyp th).isEmpty then return th else
  match bvs.find? fun v => (hyp th).any (vfree_in v) with
  | none => return th
  | some v => throwThe Abs_abandon ⟨v, hyp th⟩

/-- Convert the immediate subterms; an abandoned body is converted with a new variable,
as `ABS_CONV` would do at the end. -/
def SUB_QCONV (conv : List Term → QConv) (bvs : List Term) : QConv := fun tm =>
  match tm with
  | .abs x ty bod => do
    let v : Term := .var x ty
    tryCatchThe Abs_abandon (ABS_QCONV (conv (v :: bvs)) tm) fun e => do
      if e.v == v then
        let gv := mk_genvar (genvar_index (bod :: e.hyps), ty)
        let tm' ← mk_abs (gv, ← vsubst [(gv, v)] bod)
        renameBack v (← ABS_QCONV (conv bvs) tm')
      else throwThe Abs_abandon e
  | _ => COMB_QCONV (conv bvs) tm

/-- The argument `conv` takes the bound variables first. -/
abbrev Strategy := (List Term → QConv) → List Term → QConv

partial def ONCE_DEPTH_QCONV : Strategy := fun conv bvs tm =>
  orFail (conv bvs tm) (SUB_QCONV (ONCE_DEPTH_QCONV conv) bvs tm)
partial def DEPTH_QCONV : Strategy := fun conv bvs tm =>
  THENQC (SUB_QCONV (DEPTH_QCONV conv) bvs) (REPEATQC (conv bvs)) tm
partial def REDEPTH_QCONV : Strategy := fun conv bvs tm =>
  THENQC (SUB_QCONV (REDEPTH_QCONV conv) bvs) (THENCQC (conv bvs) (REDEPTH_QCONV conv bvs)) tm
partial def TOP_DEPTH_QCONV : Strategy := fun conv bvs tm =>
  THENQC (REPEATQC (conv bvs))
    (THENCQC (SUB_QCONV (TOP_DEPTH_QCONV conv) bvs)
      (THENCQC (conv bvs) (TOP_DEPTH_QCONV conv bvs))) tm
partial def TOP_SWEEP_QCONV : Strategy := fun conv bvs tm =>
  THENQC (REPEATQC (conv bvs)) (SUB_QCONV (TOP_SWEEP_QCONV conv) bvs) tm

def DEPTH (qconv : Strategy) (conv : Conv) : Conv := do
  let conv ← conv
  return fun tm => do
    match ← attempt? (qconv (CHECKQC conv) [] tm).run with
    | some (.ok th) => return th
    | _ => REFL tm

end Depth

def ONCE_DEPTH_CONV : Conv → Conv := Depth.DEPTH Depth.ONCE_DEPTH_QCONV
def DEPTH_CONV : Conv → Conv := Depth.DEPTH Depth.DEPTH_QCONV
def REDEPTH_CONV : Conv → Conv := Depth.DEPTH Depth.REDEPTH_QCONV
def TOP_DEPTH_CONV : Conv → Conv := Depth.DEPTH Depth.TOP_DEPTH_QCONV
def TOP_SWEEP_CONV : Conv → Conv := Depth.DEPTH Depth.TOP_SWEEP_QCONV

/-- Apply at leaves of op-tree; any failures at leaves cause failure. -/
def DEPTH_BINOP_CONV (op : HolM Term) (conv : Conv) : Conv := do
  let op ← op
  let conv ← conv
  let rec go (tm : Term) : HolM Thm := do
    match tm with
    | .comb (.comb op' l) r =>
      if op' == op then
        let lth ← go l
        let rth ← go r
        MK_COMB (AP_TERM op' lth, rth)
      else conv tm
    | _ => conv tm
  return go

/-- Follow a path, a string of `l`, `r` and `b`. -/
def PATH_CONV (s : String) (cnv : Conv) : Conv := go s.toList
where
  go : List Char → Conv
    | [] => cnv
    | 'l' :: t => RATOR_CONV (go t)
    | 'r' :: t => RAND_CONV (go t)
    | _ :: t => ABS_CONV (go t)

/-- Follow a pattern: `PAT_CONV (\x. ... x ...) conv` applies `conv` at the places of `x`. -/
def PAT_CONV (pat : HolM Term) (conv : Conv) : Conv := do
  let (xs, pbod) := strip_abs (← pat)
  let conv ← conv
  PCONV xs conv pbod
where
  PCONV (xs : List Term) (conv : TermConv) (pat : Term) : Conv :=
    if mem pat xs then conv
    else if !xs.any (free_in · pat) then ALL_CONV
    else match pat with
      | .comb l r => COMB2_CONV (PCONV xs conv l) (PCONV xs conv r)
      | .abs _ _ b => ABS_CONV (PCONV xs conv b)
      | _ => failwith "body"

/-! ### Rules made from conversions -/

/-- Symmetry conversion. -/
def SYM_CONV : TermConv := fun tm => withFailure "SYM_CONV" do
  let th1 ← SYM (ASSUME tm)
  let th2 ← SYM (ASSUME (concl th1))
  DEDUCT_ANTISYM_RULE th2 th1

/-- Conversion to a rule. -/
def CONV_RULE (conv : Conv) (th : HolM Thm) : HolM Thm := do
  let conv ← conv
  let th ← th
  EQ_MP (conv (concl th)) th

/-- Substitution conversion. -/
def SUBS_CONV (ths : List (HolM Thm)) : Conv := do
  let ths ← runAll ths
  let redconv ← RAND_CONV BETA_CONV THENC LAND_CONV BETA_CONV
  return fun tm => withFailure "SUBS_CONV" do
    if ths.isEmpty then REFL tm else
    let lefts ← ths.mapM fun th => lhand (concl th)
    if ths.all (fun th => is_eq (concl th)) && !lefts.any (free_in · tm) then REFL tm else
    let gvs := genvars (tm :: ths.map concl) (lefts.map type_of)
    let pat ← subst (← zip gvs lefts) tm
    let abs ← list_mk_abs (gvs, pat)
    let th ← rev_itlistM (fun y x => CONV_RULE redconv (MK_COMB (x, y))) ths (← REFL abs)
    if (← rand (concl th)) == tm then REFL tm else return th

def BETA_RULE (th : HolM Thm) : HolM Thm := CONV_RULE (REDEPTH_CONV BETA_CONV) th
def GSYM (th : HolM Thm) : HolM Thm := CONV_RULE (ONCE_DEPTH_CONV SYM_CONV) th
def SUBS (ths : List (HolM Thm)) (th : HolM Thm) : HolM Thm := CONV_RULE (SUBS_CONV ths) th

/-- Report the term (upstream prints it). -/
def PRINT_TERM_CONV : TermConv := fun t => do
  report ("`" ++ (← string_of_term t) ++ "`")
  ALL_CONV t

end HOL
