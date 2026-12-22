import HOL.Proof.Meson
/-
Syntax sugaring; theory of pairing, with a bit of support: `pair.ml` of HOL Light
(John Harrison, University of Cambridge Computer Laboratory; copyright University of
Cambridge 1998, John Harrison 1998-2007, Marco Maggesi 2015; see its LICENSE).

Upstream proves `PAIR_EQ`, `FST`, `SND` and a lemma of `LET_TAC` with `SMT_TAC`, which is
not ported; the proofs here use `MESON_TAC` and rewriting, as older versions of upstream.
-/
namespace HOL
open Drule (new_definition)
attribute [local instance 10000] Ty.fastEq Term.fastEq

/-! ### Constants implementing (or at least tagging) syntactic sugar. -/

hol_thm LET_DEF := new_definition
 hol!`LET (f:A->B) x = f x`

hol_thm LET_END_DEF := new_definition
 hol!`LET_END (t:A) = t`

hol_thm GABS_DEF := new_definition
 hol!`GABS (P:A->bool) = (@) P`

hol_thm GEQ_DEF := new_definition
 hol!`GEQ a b = (a:A = b)`

hol_thm _SEQPATTERN := new_definition
 hol!`_SEQPATTERN = \(r:A->B->bool) s x. if ?y. r x y then r x else s x`

hol_thm _UNGUARDED_PATTERN := new_definition
 hol!`_UNGUARDED_PATTERN = \p r. p /\ r`

hol_thm _GUARDED_PATTERN := new_definition
 hol!`_GUARDED_PATTERN = \p g r. p /\ g /\ r`

hol_thm _MATCH := new_definition
 hol!`_MATCH =  \e (r:A->B->bool). if (?!) (r e) then (@) (r e) else @z. F`

hol_thm _FUNCTION := new_definition
 hol!`_FUNCTION = \(r:A->B->bool) x. if (?!) (r x) then (@) (r x) else @z. F`

/-! ### Pair type. -/

hol_thm mk_pair_def := new_definition
  hol!`mk_pair (x:A) (y:B) = \a b. (a = x) /\ (b = y)`

hol_thm PAIR_EXISTS_THM := prove
 (hol!`?x. ?(a:A) (b:B). x = mk_pair a b`,
  MESON_TAC [])

hol_thm prod_tybij := new_type_definition
  "prod" ("ABS_prod","REP_prod") PAIR_EXISTS_THM

hol_thm REP_ABS_PAIR := prove
 (hol!`!(x:A) (y:B). REP_prod (ABS_prod (mk_pair x y)) = mk_pair x y`,
  MESON_TAC [prod_tybij])

hol_step parse_as_infix (",", (14,"right"))

hol_thm COMMA_DEF := new_definition
 hol!`(x:A),(y:B) = ABS_prod(mk_pair x y)`

hol_thm FST_DEF := new_definition
 hol!`FST (p:A#B) = @x. ?y. p = x,y`

hol_thm SND_DEF := new_definition
 hol!`SND (p:A#B) = @y. ?x. p = x,y`

hol_thm PAIR_EQ := prove
 (hol!`!(x:A) (y:B) a b. (x,y = a,b) <=> (x = a) /\ (y = b)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC [COMMA_DEF] THEN
    DISCH_THEN (MP_TAC ∘ AP_TERM hol!`REP_prod:A#B->A->B->bool`) THEN
    REWRITE_TAC [REP_ABS_PAIR] THEN REWRITE_TAC [mk_pair_def, FUN_EQ_THM],
    ALL_TAC] THEN
  MESON_TAC [])

hol_thm PAIR_SURJECTIVE := prove
 (hol!`!p:A#B. ?x y. p = x,y`,
  GEN_TAC THEN REWRITE_TAC [COMMA_DEF] THEN
  MP_TAC (SPEC hol!`REP_prod p :A->B->bool` (CONJUNCT2 prod_tybij)) THEN
  REWRITE_TAC [CONJUNCT1 prod_tybij] THEN
  DISCH_THEN (X_CHOOSE_THEN hol!`a:A` (X_CHOOSE_THEN hol!`b:B` MP_TAC)) THEN
  DISCH_THEN (MP_TAC ∘ AP_TERM hol!`ABS_prod:(A->B->bool)->A#B`) THEN
  REWRITE_TAC [CONJUNCT1 prod_tybij] THEN DISCH_THEN SUBST1_TAC THEN
  MAP_EVERY EXISTS_TAC [hol!`a:A`, hol!`b:B`] THEN REFL_TAC)

hol_thm FST := prove
 (hol!`!(x:A) (y:B). FST(x,y) = x`,
  REPEAT GEN_TAC THEN REWRITE_TAC [FST_DEF] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN GEN_TAC THEN BETA_TAC THEN
  REWRITE_TAC [PAIR_EQ] THEN EQ_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC [] THEN
  EXISTS_TAC hol!`y:B` THEN ASM_REWRITE_TAC [])

hol_thm SND := prove
 (hol!`!(x:A) (y:B). SND(x,y) = y`,
  REPEAT GEN_TAC THEN REWRITE_TAC [SND_DEF] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN GEN_TAC THEN BETA_TAC THEN
  REWRITE_TAC [PAIR_EQ] THEN EQ_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC [] THEN
  EXISTS_TAC hol!`x:A` THEN ASM_REWRITE_TAC [])

hol_thm PAIR := prove
 (hol!`!x:A#B. FST x,SND x = x`,
  GEN_TAC THEN
  (X_CHOOSE_THEN hol!`a:A` (X_CHOOSE_THEN hol!`b:B` SUBST1_TAC)
     (SPEC hol!`x:A#B` PAIR_SURJECTIVE)) THEN
  REWRITE_TAC [FST, SND])

hol_thm pair_INDUCT := prove
 (hol!`!P:A#B->bool. (!x y. P (x,y)) ==> !p. P p`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM PAIR] THEN
  FIRST_ASSUM MATCH_ACCEPT_TAC)

hol_thm pair_RECURSION := prove
 (hol!`!PAIR'. ?fn:A#B->C. !a0 a1. fn (a0,a1) = PAIR' a0 a1`,
  GEN_TAC THEN EXISTS_TAC hol!`\p. (PAIR':A->B->C) (FST p) (SND p)` THEN
  REWRITE_TAC [FST, SND])

/-! ### Syntax operations. -/

def is_pair (tm : Term) : Bool := is_binary "," tm

def dest_pair (tm : Term) : HolM (Term × Term) := dest_binary "," tm

def mk_pair : Term × Term → HolM Term
  | (l, r) => do
    let ptm ← mk_const (",", [(type_of l, aty), (type_of r, bty)])
    mk_comb (← mk_comb (ptm, l), r)

/-! ### Extend basic rewrites; extend new_definition to allow paired varstructs. -/

hol_step extend_basic_rewrites [FST, SND, PAIR]

/-! ### Extend definitions to paired varstructs with benignity checking.

Upstream's reference `the_definitions` is the field `the_pair_definitions` of the state. -/

hol_step do
  let ths ← runAll
    [SND_DEF, FST_DEF, COMMA_DEF, mk_pair_def, GEQ_DEF, GABS_DEF,
     LET_END_DEF, LET_DEF, one_DEF, I_DEF, o_DEF, COND_DEF, _FALSITY_,
     EXISTS_UNIQUE_DEF, NOT_DEF, F_DEF, OR_DEF, EXISTS_DEF, FORALL_DEF, IMP_DEF,
     AND_DEF, T_DEF]
  modify fun st => { st with the_pair_definitions := ths }

namespace new_definition

partial def depair (gv arg : Term) : HolM (List (Term × Term)) :=
  tryCatch (do
    let (l, r) ← dest_pair arg
    return (← depair (← list_mk_icomb "FST" [gv]) l) ++ (← depair (← list_mk_icomb "SND" [gv]) r))
  fun _ => return [(gv, arg)]

def vars (tm : Term) (acc : List Term) : List Term :=
  match tm with
  | .var .. => tm :: acc
  | .comb s t => vars s (vars t acc)
  | _ => acc

def assign : List Bool → List Term → List Term → List Term
  | true :: orns, _ :: oargs, pv :: pvs => pv :: assign orns oargs pvs
  | false :: orns, a :: oargs, pvs => a :: assign orns oargs pvs
  | _, _, _ => []

end new_definition

open new_definition in
/-- The definition of a constant with tuples of variables as arguments.

The arguments that are variables are used as they are, so that the underlying definition
has the user's variables, and each tuple is replaced by a new variable `p` (or `p0`, `p1`,
...), named apart from all the variables of the definition.  If some variable occurs more
than once in the arguments, all the arguments are replaced, so that the first occurrence
is the one that counts. -/
def new_definition (tm : HolM Term) : HolM Thm := do
  let (avs, df) := strip_forall (← tm)
  let benign : HolM Thm := do
    if !is_const (strip_comb (← lhs df)).1 then fail else
    let (th, th') ← tryfind (fun th => return (th, ← apply_conv (PART_MATCH pure (pure th)) df))
      (← get).the_pair_definitions
    discard <| apply_conv (PART_MATCH pure th') (strip_forall (concl th)).2
    warn true "Benign redefinition"
    GEN_ALL (GENL avs th')
  tryCatch benign fun _ => do
    let (l, r) ← dest_eq df
    let (fn, args) := strip_comb l
    let avs' := itlist vars args []
    let rns := if (setify compare_term avs').length = avs'.length then args.map (!is_var ·)
      else args.map fun _ => true
    let pvs := make_args "p" (variables df)
      (((rns.zip args).filter (·.1)).map fun (_, a) => type_of a)
    let gargs := assign rns args pvs
    let reps := unions (← map2M (fun g a => if g == a then return [] else depair g a) gargs args)
    let l' ← list_mk_comb (fn, gargs)
    let r' ← subst reps r
    let th1 ← Drule.new_definition (mk_eq (l', r'))
    let slist := args.zip gargs
    let th2 ← INST (slist.map fun (a, g) => (pure a, pure g)) (SPEC_ALL th1)
    let xreps ← reps.mapM fun (x, _) => subst slist x
    let threps ← xreps.mapM fun x => SYM (apply_conv (PURE_REWRITE_CONV [FST, SND]) x)
    let th3 ← TRANS th2 (SYM (apply_conv (SUBS_CONV (threps.map pure)) r))
    let th4 ← GEN_ALL (GENL avs th3)
    modify fun st => { st with the_pair_definitions := th4 :: st.the_pair_definitions }
    return th4

/-! ### A few more useful definitions. -/

hol_thm CURRY_DEF := new_definition
 hol!`CURRY(f:A#B->C) x y = f(x,y)`

hol_thm UNCURRY_DEF := new_definition
 hol!`!f x y. UNCURRY(f:A->B->C)(x,y) = f x y`

hol_thm PASSOC_DEF := new_definition
 hol!`!f x y z. PASSOC (f:(A#B)#C->D) (x,y,z) = f ((x,y),z)`

/-! ### Analog of ABS_CONV for generalized abstraction. -/

def GABS_CONV (conv : Conv) : Conv := return fun tm => do
  if is_abs tm then (← ABS_CONV conv) tm else
  let (gabs, bod) ← dest_comb tm
  let (f, qtm) ← dest_abs bod
  let (xs, bod) := strip_forall qtm
  AP_TERM gabs (ABS f (itlistM (fun x th => MK_FORALL x th) xs (← apply_conv (RAND_CONV conv) bod)))

/-! ### General beta-conversion over linear pattern of nested constructors. -/

hol_thm GEN_BETA_CONV.pth := prove
     (hol!`(?) P ==> P (GABS P)`,
      SIMP_TAC [GABS_DEF, SELECT_AX, ETA_AX])
hol_thm GEN_BETA_CONV.GSYM_GEQ_DEF := GSYM GEQ_DEF

namespace GEN_BETA_CONV

/-- The conversional iterated. -/
def nest (n : Nat) (f : Conv → Conv) (c : Conv) : Conv := n.repeat f c

def create_projections (conname : String) : HolM (List Thm) := do
  match assoc? conname (← get).projection_cache with
  | some ths => return ths
  | none =>
  let genty ← get_const_type conname
  let (conty, _) ← dest_type (← repeatM (fun ty => return (← dest_fun_ty ty).2) genty)
  let some (_, _, rth) := assoc? conty (← get).inductive_type_store | failwith "find"
  let sth ← SPEC_ALL rth
  let (evs, bod) := strip_exists (concl sth)
  let cjs := conjuncts bod
  let ourcj ← tryfind (fun cj => do
    let (c, _) ← dest_const (strip_comb (← rand (← lhand (strip_forall cj).2))).1
    if c == conname then return cj else failwith "find") cjs
  let n ← index ourcj cjs
  let (avs, eqn) := strip_forall ourcj
  let (con', args) := strip_comb (← rand eqn)
  let (aargs, zargs) ← chop_list avs.length args
  let gcon :: gargs := genvars [concl sth]
      (itlist (fun a ty => mk_fun_ty (type_of a) ty) avs (type_of (← rand eqn)) :: zargs.map type_of)
    | failwith "create_projections"
  let bth ← INST [(list_mk_abs (aargs ++ gargs, ← list_mk_comb (gcon, avs)), con')] sth
  let cth ← el n (← CONJUNCTS (ASSUME (strip_exists (concl bth)).2))
  let dth ← CONV_RULE (nest avs.length BINDER_CONV (RAND_CONV BETAS_CONV)) cth
  let dbod := (strip_forall (concl dth)).2
  let eth ← SIMPLE_EXISTS (rator (← lhand dbod)) dth
  let fth ← PROVE_HYP bth (itlistM (fun v th => SIMPLE_CHOOSE v th) evs eth)
  let zty := type_of (← rand dbod)
  let mk_projector (a : Term) : HolM Thm := do
    let th ← BETA_RULE (PINST [(type_of a, zty)] [(list_mk_abs (avs, a), gcon)] fth)
    SYM (SPEC_ALL (SELECT_RULE th))
  let ths ← avs.mapM mk_projector
  modify fun st => { st with projection_cache := (conname, ths) :: st.projection_cache }
  return ths

def GEQ_CONV : Conv := REWR_CONV GEN_BETA_CONV.GSYM_GEQ_DEF
def DEGEQ_RULE (th : HolM Thm) : HolM Thm := CONV_RULE (REWR_CONV GEQ_DEF) th
def GABS_RULE (th : HolM Thm) : HolM Thm := MATCH_MP GEN_BETA_CONV.pth th

partial def create_iterated_projections (tm : Term) : HolM (List Thm) := do
  if (frees tm).isEmpty then return []
  else if is_var tm then return [← REFL tm] else
  let (con, _) := strip_comb tm
  let prjths ← create_projections (← dest_const con).1
  let atm ← rand (← rand (concl (← hd prjths)))
  let instn ← term_match [] atm tm
  let arths ← prjths.mapM fun th => INSTANTIATE instn th
  let ths ← arths.mapM fun arth => do
    let sths ← create_iterated_projections (← lhand (concl arth))
    sths.mapM fun sth => CONV_RULE (RAND_CONV (SUBS_CONV [arth])) sth
  return itlist (Meson.unionBy equals_thm) ths []

/-! When the pattern is a tuple of distinct variables, the function used as the witness is
`UNCURRY (\x1. UNCURRY (\x2. ... (\xn-1 xn. bod)))`, with `|- pat (x1,...,xn) = bod`
proved in linearly many steps, instead of a function built with projections for all the
variables, which takes time cubic in their number.  The other steps are the same. -/

/-- The variables of a tuple, or `none` for other patterns. -/
partial def tuple_vars? (tm : Term) : Option (List Term) :=
  if is_var tm then some [tm] else
  match dest_binary? "," tm with
  | some (l, r) => do return (← tuple_vars? l) ++ (← tuple_vars? r)
  | none => none

partial def mk_uncurried (p b : Term) : HolM Term := do
  if is_var p then mk_abs (p, b) else
  let (s, t) ← dest_pair p
  mk_icomb (← mk_const ("UNCURRY", []), ← mk_uncurried s (← mk_uncurried t b))

partial def UNCURRIED_CONV (p w : Term) : HolM Thm := do
  if is_var p then BETA_CONV (← mk_comb (w, p)) else
  let (s, t) ← dest_pair p
  let f ← rand w
  let th1 ← ISPECL [f, s, t] UNCURRY_DEF
  let th2 ← UNCURRIED_CONV s f
  TRANS th1 (TRANS (AP_THM th2 t) (UNCURRIED_CONV t (← rand (concl th2))))

end GEN_BETA_CONV

open GEN_BETA_CONV in
def GEN_BETA_CONV : TermConv := fun tm =>
  tryCatch (BETA_CONV tm) fun _ => do
  let (l, r) ← dest_comb tm
  let (vstr, bod) ← dest_gabs l
  let instn ← term_match [] vstr r
  let vs := (tuple_vars? vstr).getD []
  let (pat, th2) ←
    if !vs.isEmpty && (setify compare_term vs).length = vs.length then do
      let pat ← mk_uncurried vstr bod
      pure (pat, ← UNCURRIED_CONV vstr pat)
    else do
      let prjs ← create_iterated_projections vstr
      let th1 ← apply_conv (SUBS_CONV (prjs.map pure)) bod
      let bod' ← rand (concl th1)
      let gv := mk_genvar (genvar_index [vstr, bod'], type_of vstr)
      let pat ← mk_abs (gv, ← subst [(gv, vstr)] bod')
      pure (pat, ← TRANS (BETA_CONV (← mk_comb (pat, vstr))) (SYM th1))
  let lam ← rand l
  let (avs, _) := strip_forall (← body lam)
  let th3 ← GENL avs th2
  -- The bound variable of the generalized abstraction is used again, so that the
  -- left-hand side of the result is the term itself.
  let f ← bndvar lam
  let efn := if type_of f == type_of pat && !vfree_in f (concl th3) then f
    else mk_genvar (genvar_index [concl th3], type_of pat)
  let th4 ← EXISTS (mk_exists (efn, ← subst [(efn, pat)] (concl th3)), pat) th3
  let th5 ← CONV_RULE (nest (avs.length + 1) BINDER_CONV GEQ_CONV) th4
  let th6 ← CONV_RULE BETA_CONV (GABS_RULE th5)
  INSTANTIATE instn (DEGEQ_RULE (SPEC_ALL th6))

/-! ### Add this to the basic "rewrites" and pairs to the inductive type store. -/

instance : BasicConvs := BasicConvs.extend inferInstance "GEN_BETA_CONV" GEN_BETA_CONV
hol_step extend_basic_convs ("GEN_BETA_CONV", hol!`GABS (\a. b) c`)

hol_step do
  let entry := ("prod", 1, ← pair_INDUCT, ← pair_RECURSION)
  modify fun st => { st with inductive_type_store := entry :: st.inductive_type_store }

/-! ### Convenient rules to eliminate binders over pairs. -/

hol_thm FORALL_PAIR_THM := prove
 (hol!`!P:A#B->bool. (!p. P p) <=> (!p1 p2. P(p1,p2))`,
  MESON_TAC [PAIR])

hol_thm EXISTS_PAIR_THM := prove
 (hol!`!P:A#B->bool. (?p. P p) <=> ?p1 p2. P(p1,p2)`,
  MESON_TAC [PAIR])

hol_thm LAMBDA_PAIR_THM := prove
 (hol!`!t:A#B->C. (\p. t p) = (\(x,y). t(x,y))`,
  REWRITE_TAC [FORALL_PAIR_THM, FUN_EQ_THM])

hol_thm LAMBDA_PAIR := prove
 (hol!`!f:A->B->C. (\(x,y). f x y) = (\p. f (FST p) (SND p))`,
  REWRITE_TAC [LAMBDA_PAIR_THM])

hol_thm LAMBDA_TRIPLE_THM := prove
 (hol!`!f:A#B#C->D. (\t. f t) = (\(x,y,z). f(x,y,z))`,
  REWRITE_TAC [FORALL_PAIR_THM, FUN_EQ_THM])

hol_thm LAMBDA_TRIPLE := prove
 (hol!`!f:A->B->C->D.
   (\(x,y,z). f x y z) = (\t. f (FST t) (FST(SND t)) (SND(SND t)))`,
  REWRITE_TAC [LAMBDA_TRIPLE_THM])

hol_thm PAIRED_ETA_THM := prove
 (hol!`(!f:A#B->C. (\(x,y). f (x,y)) = f) /\
   (!f:A#B#C->D. (\(x,y,z). f (x,y,z)) = f) /\
   (!f:A#B#C#D->E. (\(w,x,y,z). f (w,x,y,z)) = f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC [FUN_EQ_THM, FORALL_PAIR_THM])

hol_thm FORALL_UNCURRY := prove
 (hol!`!P. (!f:A->B->C. P f) <=> (!f. P (\a b. f(a,b)))`,
  GEN_TAC THEN EQ_TAC THEN SIMP_TAC [] THEN DISCH_TAC THEN
  X_GEN_TAC hol!`f:A->B->C` THEN
  FIRST_ASSUM (MP_TAC ∘ SPEC hol!`\(a,b). (f:A->B->C) a b`) THEN SIMP_TAC [ETA_AX])

hol_thm EXISTS_UNCURRY := prove
 (hol!`!P. (?f:A->B->C. P f) <=> (?f. P (\a b. f(a,b)))`,
  ONCE_REWRITE_TAC [MESON [] hol!`(?x. P x) <=> ~(!x. ~P x)`] THEN
  REWRITE_TAC [FORALL_UNCURRY])

hol_thm EXISTS_CURRY := prove
 (hol!`!P:(A#B->C)->bool. (?f. P f) <=> (?f. P (\(a,b). f a b))`,
  REWRITE_TAC [EXISTS_UNCURRY, PAIRED_ETA_THM])

hol_thm FORALL_CURRY := prove
 (hol!`!P:(A#B->C)->bool. (!f. P f) <=> (!f. P (\(a,b). f a b))`,
  REWRITE_TAC [FORALL_UNCURRY, PAIRED_ETA_THM])

hol_thm FORALL_UNPAIR_THM := prove
 (hol!`!P:A->B->bool. (!x y. P x y) <=> !z. P (FST z) (SND z)`,
  REWRITE_TAC [FORALL_PAIR_THM, FST, SND] THEN MESON_TAC [])

hol_thm EXISTS_UNPAIR_THM := prove
 (hol!`!P:A->B->bool. (?x y. P x y) <=> ?z. P (FST z) (SND z)`,
  REWRITE_TAC [EXISTS_PAIR_THM, FST, SND] THEN MESON_TAC [])

hol_thm FORALL_PAIR_FUN_THM := prove
 (hol!`!P. (!f:A->B#C. P f) <=> (!g h. P(\a. g a,h a))`,
  GEN_TAC THEN EQ_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC [] THEN
  GEN_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
  GEN_REWRITE_TAC BINDER_CONV [GSYM PAIR] THEN PURE_ASM_REWRITE_TAC [])

hol_thm EXISTS_PAIR_FUN_THM := prove
 (hol!`!P. (?f:A->B#C. P f) <=> (?g h. P(\a. g a,h a))`,
  REWRITE_TAC [MESON [] hol!`(?x. P x) <=> ~(!x. ~P x)`] THEN
  REWRITE_TAC [FORALL_PAIR_FUN_THM])

hol_thm FORALL_UNPAIR_FUN_THM := prove
 (hol!`!P:(A->B)->(A->C)->bool. (!f g. P f g) <=> (!h. P (FST o h) (SND o h))`,
  REWRITE_TAC [FORALL_PAIR_FUN_THM, o_DEF, ETA_AX])

hol_thm EXISTS_UNPAIR_FUN_THM := prove
 (hol!`!P:(A->B)->(A->C)->bool. (?f g. P f g) <=> (?h. P (FST o h) (SND o h))`,
  REWRITE_TAC [EXISTS_PAIR_FUN_THM, o_DEF, ETA_AX])

hol_thm EXISTS_SWAP_FUN_THM := prove
 (hol!`!P:(A->B->C)->bool. (?f. P f) <=> (?f. P (\a b. f b a))`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN (X_CHOOSE_TAC hol!`f:A->B->C`) THEN
    EXISTS_TAC hol!`\b a. (f:A->B->C) a b`,
    DISCH_THEN (X_CHOOSE_TAC hol!`f:B->A->C`) THEN
    EXISTS_TAC hol!`\b a. (f:B->A->C) a b`] THEN
  ASM_REWRITE_TAC [ETA_AX])

/-! ### Related theorems for explicitly paired quantifiers. -/

hol_thm FORALL_PAIRED_THM := prove
 (hol!`!P:A->B->bool. (!(x,y). P x y) <=> (!x y. P x y)`,
  GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV ∘ RATOR_CONV) [FORALL_DEF] THEN
  REWRITE_TAC [FUN_EQ_THM, FORALL_PAIR_THM])

hol_thm EXISTS_PAIRED_THM := prove
 (hol!`!P:A->B->bool. (?(x,y). P x y) <=> (?x y. P x y)`,
  GEN_TAC THEN MATCH_MP_TAC (TAUT hol!`(~p <=> ~q) ==> (p <=> q)`) THEN
  REWRITE_TAC [REWRITE_RULE [ETA_AX] NOT_EXISTS_THM, FORALL_PAIR_THM])

/-! ### Likewise for tripled quantifiers (could continue with the same proof). -/

hol_thm FORALL_TRIPLED_THM := prove
 (hol!`!P:A->B->C->bool. (!(x,y,z). P x y z) <=> (!x y z. P x y z)`,
  GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV ∘ RATOR_CONV) [FORALL_DEF] THEN
  REWRITE_TAC [FUN_EQ_THM, FORALL_PAIR_THM])

hol_thm EXISTS_TRIPLED_THM := prove
 (hol!`!P:A->B->C->bool. (?(x,y,z). P x y z) <=> (?x y z. P x y z)`,
  GEN_TAC THEN MATCH_MP_TAC (TAUT hol!`(~p <=> ~q) ==> (p <=> q)`) THEN
  REWRITE_TAC [REWRITE_RULE [ETA_AX] NOT_EXISTS_THM, FORALL_PAIR_THM])

/-! ### Similar theorems for the choice operator. -/

hol_thm CHOICE_UNPAIR_THM := prove
 (hol!`!P. (@(x:A,y:B). P x y) = (@p. P (FST p) (SND p))`,
  REWRITE_TAC [LAMBDA_PAIR])

hol_thm CHOICE_PAIRED_THM := prove
 (hol!`!P Q. (?x:A y:B. P x y) /\ (!x y. P x y ==> Q(x,y)) ==> Q (@(x,y). P x y)`,
  INTRO_TAC "!P Q; (@x0 y0. P0) PQ" THEN
  SUBGOAL_THEN hol!`(\ (x:A,y:B). P x y:bool) = (\p. P (FST p) (SND p))`
    SUBST1_TAC THENL
  [REWRITE_TAC [LAMBDA_PAIR_THM], SELECT_ELIM_TAC] THEN
  INTRO_TAC "![c]; c" THEN ONCE_REWRITE_TAC [GSYM PAIR] THEN
  REMOVE_THEN "PQ" MATCH_MP_TAC THEN REMOVE_THEN "c" MATCH_MP_TAC THEN
  REWRITE_TAC [EXISTS_PAIR_THM] THEN ASM_MESON_TAC [])

/-! ### Expansion of a let-term. -/

namespace let_CONV
def let1_CONV : Conv := REWR_CONV LET_DEF THENC GEN_BETA_CONV
def lete_CONV : Conv := REWR_CONV LET_END_DEF
partial def EXPAND_BETAS_CONV (tm : Term) : HolM Thm := do
  let tm' ← rator tm
  tryCatch (do (← let1_CONV) tm) fun _ => do
    let th1 ← AP_THM (EXPAND_BETAS_CONV tm') (rand tm)
    let th2 ← GEN_BETA_CONV (← rand (concl th1))
    TRANS th1 th2
end let_CONV

def let_CONV : TermConv := fun tm => do
  let (ltm, pargs) := strip_comb tm
  match (← dest_const ltm).1, pargs with
  | "LET", abstm :: es =>
    let (vs, _) := strip_gabs abstm
    if vs.length != es.length then failwith "let_CONV" else
    (← let_CONV.EXPAND_BETAS_CONV THENC let_CONV.lete_CONV) tm
  | _, _ => failwith "let_CONV"

hol_thm LET_TAC.pth := prove
     (hol!`((x,y) = a) <=> (x = FST a) /\ (y = SND a)`,
      MESON_TAC [PAIR, PAIR_EQ])

namespace LET_TAC

def is_trivlet (tm : Term) : Bool :=
  match dest_let? tm with
  | some (assigs, _) => assigs.all fun (x, y) => x == y
  | none => false

def PROVE_DEPAIRING_EXISTS (tm : Term) : HolM Thm := do
  let th1 ← apply_conv (GEN_REWRITE_CONV TOP_DEPTH_CONV [LET_TAC.pth]) tm
  let tm1 ← rand (concl th1)
  let cjs := conjuncts tm1
  let vars ← cjs.mapM fun t => lhand t
  let th2 ← EQ_MP (SYM th1) (ASSUME tm1)
  let th3 ← DISCH_ALL (itlistM (fun v th => SIMPLE_EXISTS v th) vars th2)
  let th4 ← INST (cjs.map fun t => (rand t, lhand t)) th3
  MP (GEN_REWRITE_RULE (LAND_CONV ∘ DEPTH_CONV)
    [TAUT hol!`(x = x) <=> T`, TAUT hol!`a /\ T <=> a`] th4) TRUTH

end LET_TAC

open LET_TAC in
def LET_TAC : Tactic := return fun gl => do
  let (asl, w) := gl
  let path ← tryCatch (find_path is_trivlet w) fun _ => find_path is_let w
  let tm ← follow_path path w
  let (assigs, _) ← dest_let tm
  let abbrevs ← mapfilter (fun (x, y) => if x == y then fail else mk_eq (x, y)) assigs
  let lvars := itlist union (← abbrevs.mapM fun e => return frees (← lhs e)) []
  let avoids := itlist (union ∘ thm_frees ∘ Prod.snd) asl (frees w)
  let rename := vsubst ((variants avoids lvars).zip lvars)
  let abbrevs' ← abbrevs.mapM fun eq => do
    let (l, r) ← dest_eq eq
    mk_eq (← rename l, r)
  let deprths ← abbrevs'.mapM PROVE_DEPAIRING_EXISTS
  (← MAP_EVERY (fun dth => REPEAT_TCL CHOOSE_THEN (fun th => do
        let th' ← SYM th
        SUBST_ALL_TAC th' THEN ASSUME_TAC th') (pure dth)) deprths THEN
     return fun gl' => do
       let tm' ← follow_path path gl'.2
       (← CONV_TAC (PATH_CONV path (return fun _ => let_CONV tm'))) gl') gl

/-! ### Apply conversion "conv" to RHS of toplevel let-term -/

def SUBLET_CONV (conv : Conv) : Conv := do
  let conv ← conv
  let rec largconv (tm : Term) : HolM Thm := do
    match tm with
    | .comb (.const "LET" _) _ => REFL tm
    | .comb l r => MK_COMB (largconv l, conv r)
    | _ => failwith "SUBLET_CONV"
  return fun tm => if is_let tm then largconv tm else failwith "SUBLET_CONV"

hol_load loadPair

end HOL
