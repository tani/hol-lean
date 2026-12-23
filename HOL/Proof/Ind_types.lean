import HOL.Proof.DefineTypeRaw
/-
Inductive (or free recursive) types, third part: `ind_types.ml` of HOL Light (John Harrison,
University of Cambridge Computer Laboratory; copyright University of Cambridge 1998, John
Harrison 1998-2007; see its LICENSE), from the definition of the type `sum`.  The beginning of
that file is in `Recspace.lean` and `DefineTypeRaw.lean`.

All theorems of upstream's file are here, with its statements and proofs.
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq
-- names of `metis.ml` are strings with their own ordering
attribute [-instance] Metis_prover.Name.instOrd

/-- `let _,[ty1;ty2] = dest_type ty` -/
private def dest_type2 (ty : Ty) : HolM (Ty × Ty) := do
  match ← dest_type ty with
  | (_, [ty1, ty2]) => return (ty1, ty2)
  | _ => failwith "dest_type2"

/-- `conjuncts(snd(strip_exists(snd(strip_forall tm))))`, the clauses of a recursion theorem -/
private def clausesOf (tm : Term) : List Term := conjuncts (strip_exists (strip_forall tm).2).2

/-- Store a theorem, so that proofs using it only refer to its name. -/
private def keep (name : String) (th : HolM Thm) : HolM Thm := do
  save_thm name (← th)
  thm name

/-! ### Use this temporary version to define the sum type. -/

hol_thm (sum_INDUCT, sum_RECURSION) := do
  define_type_raw.basic (← parse_inductive_type_specification "sum = INL A | INR B")

hol_thm OUTL := new_recursive_definition sum_RECURSION
  hol!`OUTL (INL x :A+B) = x`

hol_thm OUTR := new_recursive_definition sum_RECURSION
  hol!`OUTR (INR y :A+B) = y`

/-- A balanced sum of the types. -/
partial def define_type_raw.mk_sum (tys : List Ty) : HolM Ty := do
  let k := tys.length
  if k = 1 then hd tys else
  let (tys1, tys2) ← chop_list (k / 2) tys
  mk_type ("sum", [← mk_sum tys1, ← mk_sum tys2])

/-! ### Generalize the recursion theorem to multiple domain types.

(We needed to use a single type to justify it via a proforma theorem.)

NB! Before this is called nontrivially (i.e. more than one new type) the type constructor
":sum", used internally, must have been defined. -/

namespace define_type_raw

hol_step freeze_net "define_type_raw.ELIM_OUTCOMBS" [OUTL, OUTR]

def mk_inls (ty : Ty) : HolM (List Term) := do
  let bods ← go ty
  bods.mapM fun t => do mk_abs (← find_term is_var t, t)
where
  go : Ty → HolM (List Term)
    | .app _ [ty1, ty2] => do
      let inls1 ← go ty1
      let inls2 ← go ty2
      let inl ← mk_const ("INL", [(ty1, aty), (ty2, bty)])
      let inr ← mk_const ("INR", [(ty1, aty), (ty2, bty)])
      return (← inls1.mapM fun t => mk_comb (inl, t)) ++ (← inls2.mapM fun t => mk_comb (inr, t))
    | ty => return [mk_var ("x", ty)]

def mk_outls (ty : Ty) : HolM (List Term) := do
  let x := mk_var ("x", ty)
  (← go x ty).mapM fun t => mk_abs (x, t)
where
  go (sof : Term) : Ty → HolM (List Term)
    | .app _ [ty1, ty2] => do
      let outl ← mk_const ("OUTL", [(ty1, aty), (ty2, bty)])
      let outr ← mk_const ("OUTR", [(ty1, aty), (ty2, bty)])
      return (← go (← mk_comb (outl, sof)) ty1) ++ (← go (← mk_comb (outr, sof)) ty2)
    | _ => return [sof]

def mk_newfun (fn outl : Term) : HolM Thm := do
  let (s, ty) ← dest_var fn
  let x := mk_var ("x", ← ty1 ty)
  let (y, bod) ← dest_abs outl
  let r ← mk_abs (x, ← vsubst [(← mk_comb (fn, x), y)] bod)
  let l := mk_var (s, type_of r)
  RIGHT_BETAS [x] (ASSUME (mk_eq (l, r)))

def generalize_recursion_theorem (th : Thm) : HolM Thm := do
  let (evs, bod) := strip_exists (strip_forall (concl th)).2
  let n := evs.length
  if n = 1 then return th else
  let tvs := itlist (union ∘ tyvars ∘ type_of) evs []
  let tys := (List.range n).map fun i => freshTyvar tvs ("Z" ++ toString i)
  let sty ← mk_sum tys
  let inls ← mk_inls sty
  let outls ← mk_outls sty
  let zty := type_of (← rand (strip_forall (← hd (conjuncts bod))).2)
  let ith ← INST_TYPE [(sty, zty)] th
  let (evs, bod) := strip_exists (strip_forall (concl ith)).2
  let fns' ← map2M mk_newfun evs outls
  let fnalist ← zip evs (← fns'.mapM fun th => do rator (← lhs (concl th)))
  let inlalist ← zip evs inls
  let outlalist ← zip evs outls
  let hack_clause (tm : Term) : HolM (Term × Term) := do
    let (_, bod) := strip_forall tm
    let (l, r) ← dest_eq bod
    let (fn, args) := strip_comb r
    let pargs ← map2M (fun a g => do
        if is_var a then return (g, g) else
        let outl ← assoc (← rator a) outlalist
        return (← mk_comb (outl, g), g))
      args (genvars [tm] (args.map type_of))
    let (args', args'') := pargs.unzip
    let inl ← assoc (← rator l) inlalist
    let rty ← ty1 (type_of inl)
    let nty := itlist (fun t ty => mk_fun_ty (type_of t) ty) args' rty
    let fn' := mk_var ((← dest_var fn).1, nty)
    return (← list_mk_abs (args'', ← mk_comb (inl, ← list_mk_comb (fn', args'))), fn)
  let defs ← (conjuncts bod).mapM hack_clause
  let jth ← BETA_RULE (SPECL (defs.map (·.1)) ith)
  let bth ← ASSUME (strip_exists (concl jth)).2
  let finish_clause (th : Thm) : HolM Thm := do
    let (avs, bod) := strip_forall (concl th)
    let outl ← assoc (← rator (← lhand bod)) outlalist
    GENL avs (BETA_RULE (AP_TERM outl (SPECL avs th)))
  let cth ← conjs (← (← CONJUNCTS bth).mapM finish_clause)
  let dth ← CONV_RULE (FROZEN_REWRITE_CONV "define_type_raw.ELIM_OUTCOMBS" TOP_DEPTH_CONV) cth
  let eth ← GEN_REWRITE_RULE ONCE_DEPTH_CONV (fns'.map fun th => SYM th) dth
  let fth ← itlistR (fun v th => SIMPLE_EXISTS v th) (fnalist.map (·.2)) eth
  let dtms ← fns'.mapM fun th => hd (hyp th)
  let gth ← itlistM (fun e th => do
    let (l, r) ← dest_eq e
    MP (INST [(r, l)] (DISCH e th)) (REFL r)) dtms fth
  let hth ← PROVE_HYP jth (itlistR (fun v th => SIMPLE_CHOOSE v th) evs gth)
  let xvs ← (conjuncts (concl eth)).mapM fun t => return head (← rand (strip_forall t).2)
  GENL xvs hth

/-- The second version of `define_type_raw` upstream. -/
def general [BasicConvs] (def_ : TypeSpec) : HolM (Thm × Thm) := do
  let (ith, rth) ← basic def_
  return (ith, ← generalize_recursion_theorem rth)

end define_type_raw

/-! ### Set up options and lists. -/

hol_thm (option_INDUCT, option_RECURSION) := do
  define_type_raw.general (← parse_inductive_type_specification "option = NONE | SOME A")

hol_thm (list_INDUCT, list_RECURSION) := do
  define_type_raw.general (← parse_inductive_type_specification "list = NIL | CONS A list")

hol_thm FORALL_OPTION_THM := prove
 (hol!`!P:A option->bool. (!x. P x) <=> P NONE /\ !a. P(SOME a)`,
  GEN_TAC THEN EQ_TAC THEN REWRITE_TAC [option_INDUCT] THEN SIMP_TAC [])

hol_thm EXISTS_OPTION_THM := prove
 (hol!`!P:A option->bool. (?x. P x) <=> P NONE \/ ?a. P(SOME a)`,
  GEN_TAC THEN REWRITE_TAC [MESON [] hol!`(?x. P x) <=> ~(!x. ~P x)`] THEN
  REWRITE_TAC [FORALL_OPTION_THM] THEN MESON_TAC [])

/-! ### Tools for proving injectivity and distinctness of constructors.

Both use functions defined casewise from the recursion theorem, without recursive calls: a
"selector" for injectivity and a "numbering" for distinctness.  These are obtained by a single
instantiation of the recursion theorem, and the existential quantifiers over them are only
eliminated once (per type, resp. per constructor for the distinctness conversions below), so
no step is quadratic in the number of clauses, except of course the size of the full
distinctness theorem.

The instantiation function takes a list of pairs (k,v), meaning that the k'th clause (counting
from 0) "fn (C x1 .. xn) = f ..." is to become "fn (C x1 .. xn) = v", where v involves only the
x1,...,xn, and returns |- ?fn0 .. fnm. cl0 /\ ... /\ clN with all the clauses, the others still
using the (now free) function variables of the recursion theorem.  If the recursion theorem is
not of the expected form it fails and we fall back on the original method using
"prove_recursive_functions_exist" on each constructor or each type.  For compatibility with
that method, a clause whose constructor name already occurs in an earlier clause (e.g. CONS at
a second list type in a nested type) is not included, nor is a type with such a clause in the
distinctness theorems. -/

namespace constructors
open define_type_raw (head conjs itlistR zipIdx' mk_sum)

/-- `BETAS_CONV n`: reduce a redex with `n` arguments. -/
def BETAS_N_CONV : Nat → Conv
  | 0 => ALL_CONV
  | n+1 => RATOR_CONV (BETAS_N_CONV n) THENC BETA_CONV

/-- A clause `!xs. fn t = f ts` -/
structure Clause where
  xs : List Term
  fn : Term
  f : Term
  ts : List Term
  deriving Inhabited

def dest_clause (cl : Term) : HolM Clause := do
  let (xs, eq) := strip_forall cl
  let (l, r) ← dest_eq eq
  let (f, ts) := strip_comb r
  return ⟨xs, ← rator l, f, ts⟩

def instantiate_recursion (ax : Thm) (vals : List (Nat × Term)) : HolM Thm := do
  let bad {α : Type} : HolM α := failwith "instantiate_recursion"
  let (evs, bod) := strip_exists (strip_forall (concl ax)).2
  let cls := (← (conjuncts bod).mapM dest_clause).toArray
  let n := cls.size
  let tyins : TyInst ← itlistM (fun (k, v) (acc : TyInst) => do
    let (_, rty) ← dest_fun_ty (type_of cls[k]!.fn)
    let ty := type_of v
    match rev_assoc? rty acc with
    | some ty' => if ty' == ty then return acc else bad
    | none =>
      if ty == rty then return acc
      else if is_vartype rty then return (ty, rty) :: acc
      else bad) vals []
  let rtys := tyins.map (·.2)
  for c in cls do
    let (dty, _) ← dest_fun_ty (type_of c.fn)
    if rtys.any fun ty => c.xs.any (fun x => occurs_in ty (type_of x)) || occurs_in ty dty then bad
  let ax' ← INST_TYPE tyins ax
  let th1 ← SPECL (variants (thm_frees ax') (strip_forall (concl ax')).1) ax'
  let cls' := (← (conjuncts (strip_exists (concl th1)).2).mapM dest_clause).toArray
  -- for the clauses that are instantiated, the numbers of arguments and of variables
  let mut nums : Array (Option (Nat × Nat)) := Array.replicate n none
  let mut insts : TmInst := []
  for (k, v) in vals do
    let c := cls'[k]!
    if nums[k]!.isSome then bad (α := Unit)
    let ys := genvars [v] (c.ts.map type_of)
    let tys ← zip c.ts ys
    let theta ← (intersect (frees v) c.xs).mapM fun x => return (← assoc x tys, x)
    nums := nums.set! k (some (c.ts.length, c.xs.length))
    insts := (← list_mk_abs (ys, ← vsubst theta v), c.f) :: insts
  let th2 ← INST insts.reverse th1
  let convs : Array Conv := nums.map fun
    | none => ALL_CONV
    | some (nargs, nvars) => nvars.repeat (BINDER_CONV ·) (RAND_CONV (BETAS_N_CONV nargs))
  let CLAUSES_CONV : Conv := do
    let some last := convs.back? | bad
    convs.pop.foldr (fun c acc => COMB2_CONV (RAND_CONV c) acc) last
  CONV_RULE (evs.length.repeat (BINDER_CONV ·) CLAUSES_CONV) th2

def constructor_head (pat : Term) : Term := if is_numeral pat then pat else head pat
def constructor_args (pat : Term) : List Term := if is_numeral pat then [] else (strip_comb pat).2

/-- Which patterns have a constant that does not occur in an earlier one? -/
def first_occurrences (pats : List Term) : List Bool := firsts [] pats
where
  firsts (seen : List String) : List Term → List Bool
    | [] => []
    | p :: t =>
      let c := match head p with
        | .const c _ => c
        | _ => ""
      (c != "" && !mem c seen) :: firsts (c :: seen) t

hol_step freeze_net "constructors.DEPAIR" [PAIR_EQ]

def DEPAIR (th : HolM Thm) : HolM Thm :=
  CONV_RULE (FROZEN_REWRITE_CONV "constructors.DEPAIR" TOP_SWEEP_CONV) th

def finish_injectivity (atm : Term) (qth : HolM Thm) : HolM Thm := do
  let qth ← qth
  let qtm := concl qth
  let f := head (← lhand atm)
  let rth ← rev_itlistM (fun th acc => MK_COMB (acc, th)) (← CONJUNCTS (ASSUME qtm)) (← REFL f)
  IMP_ANTISYM_RULE (DISCH atm qth) (DISCH qtm rth)

/-- The tuple of the terms -/
def mk_tuple (l : List Term) : HolM Term := end_itlistM (fun a b => mk_pair (a, b)) l

def prove_injectivity_slow (ax : Thm) (pat : Term) : HolM Thm := do
  let (f, args) := strip_comb pat
  let rt ← mk_tuple args
  let ty := mk_fun_ty (type_of pat) (type_of rt)
  let fn := mk_genvar (genvar_index [pat], ty)
  let dtm ← mk_eq (← mk_comb (fn, pat), rt)
  let eth ← prove_recursive_functions_exist ax (list_mk_forall (args, dtm))
  let args' := variants args args
  let atm ← mk_eq (pat, ← list_mk_comb (f, args'))
  let bth ← AP_TERM fn (ASSUME atm)
  let cth1 ← SPECL args (ASSUME (← dest_exists (concl eth)).2)
  let cth2 ← INST (← zip args' args) cth1
  let pth ← TRANS (TRANS (SYM cth1) bth) cth2
  let tth ← finish_injectivity atm (DEPAIR pth)
  let uth ← GENL args (GENL args' tth)
  PROVE_HYP eth (SIMPLE_CHOOSE fn uth)

/-- The injections of the types into their sum -/
partial def mk_injections (tys : List Ty) : HolM (List (Term → HolM Term)) := do
  let k := tys.length
  if k = 1 then return [pure] else
  let (tys1, tys2) ← chop_list (k / 2) tys
  let ty1 ← mk_sum tys1
  let ty2 ← mk_sum tys2
  let inl ← mk_const ("INL", [(ty1, aty), (ty2, bty)])
  let inr ← mk_const ("INR", [(ty1, aty), (ty2, bty)])
  return (← mk_injections tys1).map (fun f t => do mk_comb (inl, ← f t)) ++
    (← mk_injections tys2).map (fun f t => do mk_comb (inr, ← f t))

hol_step freeze_net "constructors.OUT_CONV" [OUTL, OUTR]

def UNSUM_RULE (th : HolM Thm) : HolM Thm := do
  repeatM (fun th => do
    let (cn, cty) ← dest_const (← rator (← lhs (concl th)))
    let dn ← match cn with
      | "INL" => pure "OUTL"
      | "INR" => pure "OUTR"
      | _ => fail
    let (ty1, ty2) ← dest_type2 (← dest_fun_ty cty).2
    let d ← mk_const (dn, [(ty1, aty), (ty2, bty)])
    let th1 ← AP_TERM d th
    let (l, r) ← dest_eq (concl th1)
    let OUT_CONV ← FROZEN_REWRITE_CONV "constructors.OUT_CONV" I
    TRANS (TRANS (SYM (OUT_CONV l)) th1) (OUT_CONV r)) (← th)

/-- For each clause of a recursion theorem the function and the pattern -/
def leftsOf (ax : Thm) : HolM (List (Term × Term)) :=
  (clausesOf (concl ax)).mapM fun cl => do dest_comb (← lhand (strip_forall cl).2)

def prove_injectivity_fast (ax : Thm) : HolM Thm := do
  let lefts ← leftsOf ax
  let klefts := ((first_occurrences (lefts.map (·.2))).zip (zipIdx' lefts)).filterMap
    fun (f, k, l) =>
      let args := constructor_args l.2
      if f && !args.isEmpty && args.all is_var then some (k, l) else none
  let tup (p : Term) : HolM Term := mk_tuple (constructor_args p)
  let mk_vals (fn : Term) : HolM (List (Nat × Term)) := do
    let kps ← (klefts.filter fun (_, (f, _)) => f == fn).mapM fun (k, (_, p)) =>
      return (k, ← tup p)
    let tys := setify compare_type (kps.map fun p => type_of p.2)
    let injs ← zip tys (← mk_injections tys)
    kps.mapM fun (k, t) => do return (k, ← (← assoc (type_of t) injs) t)
  let vals := sort (fun p q => p.1 < q.1)
    (← (setify compare_term (klefts.map (·.2.1))).mapM mk_vals).flatten
  let eth ← instantiate_recursion ax vals
  let (evs, bod) := strip_exists (concl eth)
  let cths := (← CONJUNCTS (ASSUME bod)).toArray
  let prove_injective (kl : Nat × Term × Term) : HolM (Thm × List Term × List Term) := do
    let (k, (_, pat)) := kl
    let args := constructor_args pat
    let args' := variants args args
    let atm ← mk_eq (pat, ← list_mk_comb (head pat, args'))
    let cth1 ← SPECL args cths[k]!
    let cth2 ← SPECL args' cths[k]!
    let fn' ← rator (← lhs (concl cth1))
    let pth ← TRANS (TRANS (SYM cth1) (AP_TERM fn' (ASSUME atm))) cth2
    return (← finish_injectivity atm (DEPAIR (UNSUM_RULE pth)), args, args')
  let tths ← klefts.mapM prove_injective
  let th ← PROVE_HYP eth
    (itlistR (fun v th => SIMPLE_CHOOSE v th) evs (conjs (tths.map (·.1))))
  conjs (← map2M (fun th (_, args, args') => GENL args (GENL args' th)) (← CONJUNCTS th) tths)

def prove_constructors_numbering (ax : Thm) :
    HolM (Thm × List Term × List (List (Term × Thm))) := do
  let bad {α : Type} : HolM α := failwith "prove_constructors_numbering"
  let lefts ← leftsOf ax
  let fns := itlist (insert ∘ Prod.fst) lefts []
  let klefts := (first_occurrences (lefts.map (·.2))).zip (zipIdx' lefts)
  let ok : Bool × Nat × Term × Term → Bool := fun (b, _, _, p) =>
    b && (is_numeral p || (strip_comb p).2.all is_var)
  let groups := fns.filterMap fun f =>
    let g := klefts.filter fun (_, _, f', _) => f' == f
    if g.length < 2 || !g.all ok then none else some (g.map fun (_, k, _, p) => (k, p))
  if groups.isEmpty then bad else
  let vals ← groups.mapM fun g => (zipIdx' g).mapM fun (i, (k, _)) =>
    return (k, ← mk_small_numeral i)
  let vals := sort (fun p q => p.1 < q.1) vals.flatten
  let eth ← instantiate_recursion ax vals
  let (evs, bod) := strip_exists (concl eth)
  let cths := (← CONJUNCTS (ASSUME bod)).toArray
  return (eth, evs, groups.map fun g => g.map fun (k, p) => (p, cths[k]!))

def DISTINCT_RULE (thi thj : Thm) (tm : Term) : HolM Thm := do
  let fn ← rator (← lhs (concl thi))
  let th1 ← TRANS (TRANS (SYM thi) (AP_TERM fn (ASSUME tm))) thj
  NOT_INTRO (DISCH tm (EQ_MP (NUM_EQ_CONV (concl th1)) th1))

hol_thm NEGATE.pth := TAUT hol!`a ==> F <=> ~a`

def prove_distinctness_slow (ax : Thm) (pat : List Term) : HolM (List Thm) := do
  let num_ty ← hol!`:num`
  let NEGATE (th : HolM Thm) : HolM Thm := GEN_ALL (CONV_RULE (REWR_CONV NEGATE.pth) th)
  let rec allopairs : List Term → List Term → HolM (List Term)
    | h :: t, m => do
      let _ :: m' := m | failwith "tl"
      return (← m'.mapM fun q => mk_eq (h, q)) ++ (← allopairs t m')
    | [], _ => return []
  let nums ← (List.range pat.length).mapM mk_small_numeral
  let fn := mk_genvar (genvar_index pat, mk_fun_ty (type_of (← hd pat)) num_ty)
  let ls ← pat.mapM fun p => mk_comb (fn, p)
  let defs ← map2M (fun l r => do list_mk_forall (frees (← rand l), ← mk_eq (l, r))) ls nums
  let eth ← prove_recursive_functions_exist ax (list_mk_conj defs)
  let (ev, bod) ← dest_exists (concl eth)
  let REWRITE ← GEN_REWRITE_CONV ONCE_DEPTH_CONV (← CONJUNCTS (ASSUME bod))
  let pat' ← pat.mapM fun t => do
    let (f, args) := if is_numeral t then (t, []) else strip_comb t
    list_mk_comb (f, variants args args)
  let pairs ← allopairs pat pat'
  let nths ← pairs.mapM fun t => CONV_RULE REWRITE (AP_TERM fn (ASSUME t))
  let fths ← map2M (fun t th => NEGATE (DISCH t (CONV_RULE NUM_EQ_CONV th))) pairs nths
  CONJUNCTS (PROVE_HYP eth (SIMPLE_CHOOSE ev (conjs fths)))

def prove_distinctness_fast (ax : Thm) : HolM Thm := do
  let (eth, evs, groups) ← prove_constructors_numbering ax
  let prove_group (g : List (Term × Thm)) : HolM (List Thm) := do
    let g' ← g.mapM fun (p, th) => do
      let args := constructor_args p
      let args' := variants args args
      return (← SPECL args th, ← SPECL args' th, p, ← list_mk_comb (constructor_head p, args'))
    let rec pairs : List (Thm × Thm × Term × Term) → HolM (List Thm)
      | (thi, _, p, _) :: t => do
        return (← t.mapM fun (_, thj, _, q) => do DISTINCT_RULE thi thj (← mk_eq (p, q))) ++
          (← pairs t)
      | [] => return []
    pairs g'
  let ths := (← groups.mapM prove_group).flatten
  let th ← PROVE_HYP eth (itlistR (fun v th => SIMPLE_CHOOSE v th) evs (conjs ths))
  conjs (← (← CONJUNCTS th).mapM fun th => GEN_ALL th)

/-- The data for the conversions of `constructors_distinct_convs`.  With a name, the theorem on
which all of them depend is stored under this name. -/
def distinct_groups (ax : Thm) (name : Option String := none) : HolM (List DistinctGroup) := do
  let (eth, evs, groups) ← prove_constructors_numbering ax
  let eth ← match name with
    | some n => keep n eth
    | none => pure eth
  groups.mapM fun g => do
    let heads := g.map fun (p, _) => constructor_head p
    let (nums, cons) := (heads.zip (List.range g.length)).partition fun (h, _) => is_numeral h
    let ctab ← itlistM (fun (c, i) (tab : Std.TreeMap String Nat) =>
      return tab.insert (← dest_const c).1 i) cons {}
    return { eth, evs, ty := type_of (← hd g).1, pats := (g.map (·.1)).toArray
             cths := (g.map (·.2)).toArray, nums, ctab }

/-- The theorems that the constructor number `i` differs from the others -/
def distinct_row (g : DistinctGroup) (i : Nat) : HolM (Array Thm) := do
  let n := g.pats.size
  let p := g.pats[i]!
  let args := constructor_args p
  let thi ← SPECL args g.cths[i]!
  let js := (List.range n).filter (· != i)
  let rec fresh (avoid : List Term) : List Term → HolM (List Term)
    | [] => return []
    | v :: t => do
      let ty := type_of v
      let v' := variant (← avoid.mapM fun u => return mk_var ((← dest_var u).1, ty)) v
      return v' :: (← fresh (v' :: avoid) t)
  let ths ← js.mapM fun j => do
    let q := g.pats[j]!
    let args' ← fresh args (constructor_args q)
    let thj : Thm := g.cths[j]!
    DISTINCT_RULE thi (← SPECL args' thj)
      (← mk_eq (p, ← list_mk_comb (constructor_head q, args')))
  let th ← PROVE_HYP g.eth (itlistR (fun v th => SIMPLE_CHOOSE v th) g.evs (conjs ths))
  let mut r := Array.replicate n (← TRUTH)
  for (j, th) in js.zip (← CONJUNCTS th) do
    r := r.set! j (← EQF_INTRO th)
  return r

/-- The conversion for a group, with a function that gives the rows of theorems -/
def distinct_conv (g : DistinctGroup) (row : Nat → HolM (Array Thm)) : TermConv := fun tm => do
  let index (tm : Term) : HolM Nat := do
    if is_numeral tm then assoc tm g.nums
    else getOrFail "apply" g.ctab[(← dest_const (head tm)).1]?
  let (i, j) ← withFailure "constructors_distinct_convs" do
    let (l, r) ← dest_eq tm
    let i ← index l
    let j ← index r
    if i = j || (type_match? g.ty (type_of l) []).isNone then fail else return (i, j)
  (← REWR_CONV (← row i)[j]!) tm

/-- The patterns for the conversion of a group -/
def distinct_pats (g : DistinctGroup) : HolM (List Term) :=
  g.pats.toList.mapM fun p => do
    match genvars [] (g.ty :: (constructor_args p).map type_of) with
    | [] => fail
    | gv :: gvs => mk_eq (← list_mk_comb (constructor_head p, gvs), gv)

end constructors

open constructors in
def prove_constructors_injective (ax : HolM Thm) : HolM Thm := do
  let ax ← ax
  let pats := (← leftsOf ax).map (·.2)
  if pats.all fun p => (constructor_args p).isEmpty then
    failwith "prove_constructors_injective"
  else tryCatch (prove_injectivity_fast ax) fun _ => do
    define_type_raw.conjs (← mapfilter (prove_injectivity_slow ax) pats)

open constructors in
def prove_constructors_distinct (ax : HolM Thm) : HolM Thm := do
  let ax ← ax
  let lefts ← leftsOf ax
  let fns := itlist (insert ∘ Prod.fst) lefts []
  let pats := fns.map fun f => (lefts.filter fun p => p.1 == f).map (·.2)
  if pats.all fun l => l.length < 2 then failwith "prove_constructors_distinct"
  else tryCatch (prove_distinctness_fast ax) fun _ => do
    let ths ← end_itlist (· ++ ·) (← mapfilter (prove_distinctness_slow ax) pats)
    define_type_raw.conjs ths

open constructors in
/-- Patterns and conversions.  The ones made for the types of `inductive_type_store` remember
the theorems they have proved; these do not. -/
def constructors_distinct_convs (ax : HolM Thm) : HolM (List (Term × TermConv)) := do
  let l ← (← distinct_groups (← ax)).mapM fun g => do
    return (← distinct_pats g).map fun p => (p, distinct_conv g (distinct_row g))
  return l.flatten

/-! ### Automatically prove the case analysis theorems. -/

namespace prove_cases_thm
open define_type_raw (head conjs itlistR)

def mk_exclauses (x : Term) (rpats : List Term) : HolM Term := do
  let xts ← rpats.mapM fun t => do list_mk_exists (frees t, ← mk_eq (x, t))
  mk_abs (x, ← list_mk_disj xts)

def mk_exclauses_apart (avoid : List Term) (x : Term) (rpats : List Term) : HolM Term := do
  let mk_xt (t : Term) : HolM Term := do
    let fvs := frees t
    let fvs' := variants avoid fvs
    list_mk_exists (fvs', ← mk_eq (x, ← vsubst (← zip fvs' fvs) t))
  mk_abs (x, ← list_mk_disj (← rpats.mapM mk_xt))

def prove_triv (tm : Term) : HolM Thm := do
  let (_, bod) := strip_exists tm
  let (l, r) ← dest_eq bod
  if l == r then REFL l else
  let (lf, largs) := strip_comb l
  let (rf, rargs) := strip_comb r
  if lf == rf then
    let ths : List Thm ← (← zip rargs largs).mapM fun p => ASSUME (mk_eq p)
    let th1 ← rev_itlistM (fun th acc => MK_COMB (acc, th)) ths (← REFL lf)
    itlistR (fun (t : Term) th => EXISTS_EQUATION t th) (ths.map concl) (SYM th1)
  else failwith "prove_triv"

partial def prove_disj (tm : Term) : HolM Thm := do
  match dest_binary? "\\/" tm with
  | some (l, r) =>
    match ← attempt? (do DISJ1 (← prove_triv l) r) with
    | some th => return th
    | none => DISJ2 l (← prove_disj r)
  | none => prove_triv tm

def prove_eclause (tm : Term) : HolM Thm := do
  let (avs, bod) := strip_forall tm
  match dest_binary? "==>" bod with
  | some (a, ctm) => GENL avs (DISCH a (prove_disj ctm))
  | none => GENL avs (prove_disj bod)

end prove_cases_thm

open prove_cases_thm define_type_raw in
def prove_cases_thm (th : HolM Thm) : HolM Thm := do
  let th ← th
  let (_, bod) := strip_forall (concl th)
  let cls := (conjuncts (← lhand bod)).map fun t => (strip_forall t).2
  let pats ← cls.mapM fun t => if is_imp t then rand t else pure t
  let spats ← pats.mapM dest_comb
  let preds := itlist (insert ∘ Prod.fst) spats []
  let rpatlist := preds.map fun pr => (spats.filter fun p => p.1 == pr).map (·.2)
  let xs := make_args "x" (freesl pats) (← rpatlist.mapM fun l => return type_of (← hd l))
  let xpreds ← map2M mk_exclauses xs rpatlist
  let sth ← SPEC_ALL th
  -- The beta-reductions in the antecedent would substitute C a0 .. an under the binders a0 .. an
  -- of the instance, which is exponential in n, so they are done with the existential variables
  -- named apart and the result converted back to the original consequent.
  let xpreds' ← map2M (mk_exclauses_apart (xs ++ variables (concl sth))) xs rpatlist
  let ith ← BETA_RULE (INST (← zip xpreds' preds) sth)
  let eclauses := conjuncts (← dest_imp (concl ith)).1
  let th1 ← MP ith (conjs (← eclauses.mapM prove_eclause))
  let ctm ← vsubst (← zip xpreds preds) (← rand (concl sth))
  let tm ← rand (concl (← apply_conv (REDEPTH_CONV BETA_CONV) ctm))
  EQ_MP (ALPHA (concl th1) tm) th1

/-! ### Now deal with nested recursion.  Need a store of previous theorems. -/

hol_step do
  let l := [("list", 2, ← list_INDUCT, ← list_RECURSION),
    ("option", 2, ← option_INDUCT, ← option_RECURSION),
    ("sum", 2, ← sum_INDUCT, ← sum_RECURSION)]
  modify fun st => { st with inductive_type_store := l ++ st.inductive_type_store }

/-! ### Also add cached rewrites for injectivity and conversions for distinctness of
constructors to a net.

Since there can be quadratically many distinctness clauses, there is instead one entry
"C x1 .. xn = y" for each constructor C, with a conversion that proves (C .. = D ..) <=> F for the
other constructors D of its type (see constructors_distinct_convs).  They are also put in their
own net, for CONSTRUCTORS_DISTINCT_CONV.  The full distinctness theorem is only proved when it
is first asked for: the store holds what is needed for that (`Distinctness`).

The stores are fields of the state, and so are the data of the conversions and the theorems
that these have proved.  The nets contain the numbers of the conversions. -/

/-- The conversions with the numbers used in the two nets -/
def distinct_convs : HolM (Array TermConv) := do
  let st ← get
  return st.distinct_groups.mapIdx fun k g => constructors.distinct_conv g fun i => do
    match (← get).distinct_rows[(k, i)]? with
    | some r => return r
    | none =>
      let r ← constructors.distinct_row g i
      modify fun st => { st with distinct_rows := st.distinct_rows.insert (k, i) r }
      return r

def basic_rectype_net : HolM ConvNet :=
  return { net := (← get).the_rectype_net, convs := ← distinct_convs }
def constructors_distinct_net : HolM ConvNet :=
  return { net := (← get).the_distinct_net, convs := ← distinct_convs }

hol_step do
  let th ← keep "distinctness:bool" (TAUT hol!`(T <=> F) <=> F`)
  modify fun st => { st with distinctness_store := [("bool", .proved th)] }

def extend_rectype_net (tyname : String) (rth : Thm) : HolM Unit := do
  let ths ← match ← attempt? (prove_constructors_injective rth) with
    | some th => pure [← keep ("injectivity:" ++ tyname) th]
    | none => pure []
  let groups := (← attempt? (constructors.distinct_groups rth ("numbering:" ++ tyname))).getD []
  let dths ← if !groups.isEmpty then pure [] else
    match ← attempt? (prove_constructors_distinct rth) with
    | some th => pure [← keep ("distinctness:" ++ tyname) th]
    | none => pure []
  let canon_thl ← itlistM (fun th l => mk_rewrites false th l) (dths ++ ths) []
  let first := (← get).distinct_groups.size
  let pats ← (define_type_raw.zipIdx' groups).mapM fun (k, g) => do
    return (← constructors.distinct_pats g).map fun p => (p, first + k)
  let add_convs := itlist (fun (tm, k) => enterGconv [] (tm, (2, .loc k))) pats.flatten
  let rectype_net ← itlistM (fun th net => net_of_thm true th net) canon_thl
    (add_convs { net := (← get).the_rectype_net })
  let entry : List (String × Distinctness) := match groups, dths with
    | [], [] => []
    | _, th :: _ => [(tyname, .proved th)]
    | _, [] => [(tyname, .delayed first rth)]
  modify fun st => { st with
    distinct_groups := st.distinct_groups ++ groups.toArray
    distinctness_store := entry ++ st.distinctness_store
    injectivity_store := ths.map (fun th => (tyname, th)) ++ st.injectivity_store
    the_distinct_net := (add_convs { net := st.the_distinct_net }).net
    the_rectype_net := rectype_net.net }

hol_step do
  (← get).inductive_type_store.forM fun (s, _, _, rth) => extend_rectype_net s rth

/-! ### Return distinctness and injectivity for a type by simple lookup. -/

def distinctness (ty : String) : HolM Thm := do
  match ← assoc ty (← get).distinctness_store with
  | .proved th => return th
  | .delayed key rth =>
    match assoc? key (← get).distinctness_cache with
    | some th => return th
    | none =>
      let th ← prove_constructors_distinct rth
      modify fun st => { st with distinctness_cache := (key, th) :: st.distinctness_cache }
      return th

def injectivity (ty : String) : HolM Thm := do assoc ty (← get).injectivity_store

/-! ### Prove |- (C x1 .. xm = D y1 .. yn) <=> F for different constructors C, D. -/

def CONSTRUCTORS_DISTINCT_CONV : TermConv := fun tm =>
  withFailure "CONSTRUCTORS_DISTINCT_CONV" do REWRITES_CONV (← constructors_distinct_net) tm

def cases (ty : String) : HolM Thm := do
  if ty == "num" then num_CASES else
  let (_, ith, _) ← assoc ty (← get).inductive_type_store
  prove_cases_thm ith

hol_thm option_DISTINCT := prove
 (hol!`!a:A. ~(SOME a = NONE)`,
  REWRITE_TAC [distinctness "option"])

hol_thm option_INJ := prove
 (hol!`!a b:A. SOME a = SOME b <=> a = b`,
  REWRITE_TAC [injectivity "option"])

/-! ### Convenient definitions for type isomorphism. -/

hol_thm ISO := new_definition
  hol!`ISO (f:A->B) (g:B->A) <=> (!x. f(g x) = x) /\ (!y. g(f y) = y)`

hol_thm ISO_REFL := prove
 (hol!`ISO (\x:A. x) (\x. x)`,
  REWRITE_TAC [ISO])

hol_thm ISO_FUN := prove
 (hol!`ISO (f:A->A') f' /\ ISO (g:B->B') g'
   ==> ISO (\h a'. g(h(f' a'))) (\h a. g'(h(f a)))`,
  REWRITE_TAC [ISO, FUN_EQ_THM] THEN MESON_TAC [])

hol_thm ISO_USAGE := prove
 (hol!`ISO f g
   ==> (!P. (!x. P x) <=> (!x. P(g x))) /\
       (!P. (?x. P x) <=> (?x. P(g x))) /\
       (!(a:A) (b:B). (a = g b) <=> (f a = b))`,
  REWRITE_TAC [ISO, FUN_EQ_THM] THEN MESON_TAC [])

/-! ### Hence extend type definition to nested types. -/

namespace define_type_raw

/-- Dispose of trivial antecedent. -/
def TRIV_ANTE_RULE (th : HolM Thm) : HolM Thm := do
  let th ← th
  let TRIV_IMP_CONV (tm : Term) : HolM Thm := do
    let (avs, bod) := strip_forall tm
    let bth ← if is_eq bod then REFL (rand bod) else do
      let (ant, con) ← dest_imp bod
      let ith ← (← SUBS_CONV (← CONJUNCTS (ASSUME ant))) (← lhs con)
      DISCH ant ith
    GENL avs bth
  let tm := concl th
  if is_imp tm then
    let (ant, _) ← dest_imp tm
    MP th (conjs (← (conjuncts ant).mapM TRIV_IMP_CONV))
  else return th

/-! ### Lift type bijections to "arbitrary" (well, free rec or function) type. -/

partial def lift_type_bijections (iths : List Thm) (cty : Ty) : HolM Thm := do
  let itys ← iths.mapM fun th => do ty1 (type_of (← lhand (concl th)))
  if let some th := assoc? cty (itys.zip iths) then return th
  if !itys.any (occurs_in · cty) then INST_TYPE [(cty, aty)] ISO_REFL else
  let (tycon, isotys) ← dest_type cty
  if tycon == "fun" then
    MATCH_MP ISO_FUN (conjs (← isotys.mapM (lift_type_bijections iths)))
  else failwith ("lift_type_bijections: Unexpected type operator \"" ++ tycon ++ "\"")

/-! ### Prove isomorphism of nested types where former is the smaller. -/

hol_thm DE_EXISTENTIALIZE_RULE.pth := prove
 (hol!`(?) P ==> (c = (@)P) ==> P c`,
  GEN_REWRITE_TAC (LAND_CONV ∘ RAND_CONV) [GSYM ETA_AX] THEN
  DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SELECT_AX THEN POP_ASSUM ACCEPT_TAC)

/-- The new variables are numbered from an index that is fresh for the theorem; each later
theorem only adds the earlier ones to it. -/
def DE_EXISTENTIALIZE_RULE (th : Thm) : HolM (List Term × Thm) := do
  let USE_PTH ← MATCH_MP' DE_EXISTENTIALIZE_RULE.pth
  let mut n := genvar_index (concl th :: hyp th)
  let mut gvs := []
  let mut th := th
  repeat
    if !is_exists (concl th) then break
    let th1 ← USE_PTH th
    let v1 ← rand (← rand (concl th1))
    let gv := mk_genvar (n, type_of v1)
    th ← CONV_RULE BETA_CONV (UNDISCH (INST [(gv, v1)] th1))
    gvs := gv :: gvs
    n := n + 1
  return (gvs.reverse, th)

def grab_type (tm : Term) : HolM Ty := return type_of (← rand (← lhand (strip_forall tm).2))

/-- The constructor of a clause, and the domain and range of the function -/
def clause_type (cl : Term) : HolM (String × Ty × Ty) := do
  let (f, ctm) ← dest_comb (← lhs cl)
  return ((← dest_const (head ctm)).1, ← dest_fun_ty (type_of f))

def clause_corresponds (cl0 : Term) : HolM (Term → HolM Bool) := do
  let (c0, dty0, rty0) ← clause_type cl0
  return fun cl1 => do
    let (c1, dty1, rty1) ← clause_type cl1
    return c0 == c1 && dty0 == rty1 && rty0 == dty1

def prove_inductive_types_isomorphic [BasicConvs] (n k : Nat) (ith0 rth0 ith1 rth1 : Thm) :
    HolM (Thm × Thm) := do
  -- For the big recursion theorem rth1, which is closed and has distinct bound variables, SPECL
  -- of them is what SPEC_ALL would do.
  let sth0 ← SPEC_ALL rth0
  let fvs1 := (strip_forall (concl rth1)).1
  let sth1 ← SPECL fvs1 rth1
  let t_tm := concl (← TRUTH)
  let (pevs0, pbod0) := strip_exists (concl sth0)
  let (pevs1, pbod1) := strip_exists (concl sth1)
  let (pcjs0, _) ← chop_list k (conjuncts pbod0)
  let (pcjs1, _) ← chop_list k (← chop_list n (conjuncts pbod1)).2
  let tyal0 : TyInst := setify (fun p q => (compare_type p.1 q.1).then (compare_type p.2 q.2))
    (← zip (← pcjs1.mapM grab_type) (← pcjs0.mapM grab_type))
  let tyal1 : TyInst := tyal0.map fun (a, b) => (b, a)
  let tyins (tyal : TyInst) (pevs : List Term) : HolM TyInst := pevs.mapM fun f => do
    let (domty, ranty) ← dest_fun_ty (type_of f)
    return (tysubst tyal domty, ranty)
  let tyins0 ← tyins tyal0 pevs0
  let tyins1 ← tyins tyal1 pevs1
  let tth0 ← INST_TYPE tyins0 sth0
  let tth1 ← INST_TYPE tyins1 sth1
  let bod0 := (strip_exists (concl tth0)).2
  let bod1 := (strip_exists (concl tth1)).2
  let unquant := List.map fun t => (strip_forall t).2
  let (lcjs0, rcjs0) ← chop_list k (unquant (conjuncts bod0))
  let (lcjs1, rcjsx) ← chop_list k (unquant (← chop_list n (conjuncts bod1)).2)
  let rcjs1 ← rcjs0.mapM fun t => do findM (← clause_corresponds t) rcjsx
  let proc_clause (tm0 tm1 : Term) : HolM ((Term × Term) × (Term × Term)) := do
    let (l0, r0) ← dest_eq tm0
    let (l1, r1) ← dest_eq tm1
    -- is it the function applied to the argument `a`?
    let applied (a : Term) : Term → Bool
      | .comb _ x => x == a
      | _ => false
    let (vc0, wargs0) := strip_comb r0
    let (_, vargs0) := strip_comb (← rand l0)
    let gargs0 := genvars [tm0] (wargs0.map type_of)
    let nestf0 := vargs0.map fun a => wargs0.any (applied a)
    let targs0 ← map2M (fun a (f : Bool) => if f then find (applied a) wargs0 else pure a)
      vargs0 nestf0
    let gvlist0 ← zip wargs0 gargs0
    let xargs ← targs0.mapM fun v => assoc v gvlist0
    let inst0 ← list_mk_abs (gargs0, ← list_mk_comb (head (← rand l1), xargs))
    let (vc1, wargs1) := strip_comb r1
    let (_, vargs1) := strip_comb (← rand l1)
    let gargs1 := genvars [tm1] (wargs1.map type_of)
    let targs1 ← map2M (fun a (f : Bool) => if f then find (applied a) wargs1 else pure a)
      vargs1 nestf0
    let gvlist1 ← zip wargs1 gargs1
    let xargs ← targs1.mapM fun v => assoc v gvlist1
    let inst1 ← list_mk_abs (gargs1, ← list_mk_comb (head (← rand l0), xargs))
    return ((inst0, vc0), (inst1, vc1))
  let (insts0, insts1) := (← map2M proc_clause (lcjs0 ++ rcjs0) (lcjs1 ++ rcjs1)).unzip
  -- The function variables of rth1 for other clauses are instantiated to arbitrary closed terms,
  -- so that the definitions of the isomorphisms below (hypotheses until scrubbed) do not have
  -- them free.
  let others := subtract (fvs1.map (inst tyins1)) (insts1.map (·.2))
  let insts1 := insts1 ++
    (← others.mapM fun v => return (← mk_select (mk_var ("v", type_of v), t_tm), v))
  let uth0 ← BETA_RULE (INST insts0 tth0)
  let uth1 ← BETA_RULE (INST insts1 tth1)
  let (efvs0, sth0) ← DE_EXISTENTIALIZE_RULE uth0
  let (efvs1, sth1) ← DE_EXISTENTIALIZE_RULE uth1
  let efvs2 ← efvs0.mapM fun t1 => do
    let ty ← ty2 (type_of t1)
    findM (fun t2 => return ty == (← ty1 (type_of t2))) efvs1
  -- Only the clauses for the isomorphisms are used for rewriting.
  let sth1 ← conjs (← (← CONJUNCTS sth1).filterM fun th =>
    return mem (head (← lhand (strip_forall (concl th)).2)) efvs2)
  let isotms ← map2M (fun ff gg => list_mk_icomb "ISO" [ff, gg]) efvs0 efvs2
  let ctm ← list_mk_conj isotms
  let cth1 ← apply_conv (PURE_ONCE_REWRITE_CONV [ISO]) ctm
  let ctm1 ← rand (concl cth1)
  let (cjs1, cjs2) := (zipIdx' (conjuncts ctm1)).partition fun (i, _) => i % 2 = 0
  let cjs1 := conjuncts (← list_mk_conj (cjs1.map (·.2)))
  let cjs2 := conjuncts (← list_mk_conj (cjs2.map (·.2)))
  -- Rewrite with assumed clauses, to keep the hypotheses small.
  let CLAUSES_CONV ← REWRITE_CONV [ASSUME (concl sth0), ASSUME (concl sth1)]
  let DETRIV_RULE (th : HolM Thm) : HolM Thm :=
    TRIV_ANTE_RULE (PROVE_HYP sth0 (PROVE_HYP sth1 (CONV_RULE CLAUSES_CONV th)))
  let instance_of (ith : Thm) (cjs : List Term) : HolM Thm := do
    let itha ← SPEC_ALL ith
    let icjs := conjuncts (← rand (concl itha))
    let cinsts ← cjs.mapM fun tm => tryfind (fun vtm => term_match [] vtm tm) icjs
    let tvs := subtract (strip_forall (concl ith)).1
      (itlist (fun (i : Instantiation) => union (i.2.1.map (·.2))) cinsts [])
    let ctvs : TmInst ← tvs.mapM fun p => do
      return (← mk_abs (mk_var ("x", ← ty1 (type_of p)), t_tm), p)
    DETRIV_RULE (INST ctvs (itlistR (fun i th => INSTANTIATE i th) cinsts itha))
  let jth0 ← instance_of ith0 cjs2
  let jth1 ← instance_of ith1 cjs1
  let cths4 ← map2M (fun a b => CONJ a b) (← CONJUNCTS jth0) (← CONJUNCTS jth1)
  let ISO_CONV ← PURE_ONCE_REWRITE_CONV [GSYM ISO]
  let cths5 ← cths4.mapM fun th => CONV_RULE ISO_CONV th
  return (← conjs cths5, ← CONJ sth0 sth1)

/-! ### Define nested type by doing a 1-level unwinding. -/

def SCRUB_ASSUMPTION (th : Thm) : HolM Thm := do
  let hyps := hyp th
  let eqn ← findM (fun t => do
    let x ← lhs t
    return !(← hyps.anyM fun u => return free_in x (← rand u))) hyps
  let (l, r) ← dest_eq eqn
  MP (INST [(r, l)] (DISCH eqn th)) (REFL r)

/-- The internal names are derived from the names in the definition: the names s, s', s'', ...
are tried until one is neither a constant nor one of the names given (e.g. those of the
constructors of the definition). -/
partial def fresh_const_name (avoid : List String) (s : String) : HolM String := do
  if mem s avoid || (← get).theory.consts.contains s then fresh_const_name avoid (s ++ "'")
  else return s

def constructor_names (def_ : TypeSpec) : List String := def_.flatMap fun (_, l) => l.map (·.1)

/-- The pseudo-constructors that the basic function defines for the constructors C1, ..., Cn of
the (expanded) definition are named _C1, ..., _Cn, apart from the constants and the names of the
constructors. -/
def define_type_basecase [BasicConvs] (def_ : TypeSpec) : HolM (Thm × Thm) := do
  let cnames := constructor_names def_
  let rec rename (avoid : List String) : List String → HolM (List (String × String))
    | [] => return []
    | s :: t => do
      let s' ← fresh_const_name avoid ("_" ++ s)
      return (s, s') :: (← rename (s' :: avoid) t)
  let tbl ← rename cnames cnames
  let def' ← def_.mapM fun (ty, l) => return (ty, ← l.mapM fun (s, tys) => return (← assoc s tbl, tys))
  general def'

/-! The net of `REWRITE_FUN_EQ_RULE` has the basic rewrites of this moment. -/
hol_step do
  let ths ← mk_rewrites false FUN_EQ_THM []
  let net ← itlistM (fun th net => net_of_thm false th net) ths (← basic_net)
  modify fun st => { st with the_nets := st.the_nets.insert "define_type_raw.FUN_EQ" net.net }

def REWRITE_FUN_EQ_RULE [b : BasicConvs] (thl : List (HolM Thm)) (th : HolM Thm) : HolM Thm :=
  let net : HolM ConvNet := return { ← frozen_net "define_type_raw.FUN_EQ" with basic := b }
  CONV_RULE (GENERAL_REWRITE_CONV true TOP_DEPTH_CONV net thl) th

def is_nested (vs : List Ty) (ty : Ty) : Bool :=
  !is_vartype ty && !(intersect (tyvars ty) vs).isEmpty

/-! `modify_type alist` is `tysubst alist`. -/

def modify_clause (alist : TyInst) : Ty × List (String × List Ty) → Ty × List (String × List Ty)
  | (l, lis) => (l, lis.map fun (s, l) => (s, l.map (tysubst alist)))

/-! The auxiliary types for a nested type, say (tree)list, and their constructors get names with
a suffix made from the level of nesting (1 for the outermost) and the type arguments, as in
list_1_tree and CONS_1_tree, with primes added to the suffix until the names of the types are not
those of types or type variables in use and those of the constructors are not those of the
definition (cnames).  A constructor whose name is not alphanumeric, like "," of the pairs, gives
the name of its type instead, as in prod_1_tree_num.  Since the level comes first, auxiliary types
with the same type constructor sort in the order of their creation, as they did when they were
numbered by genvar, so the order of the functions in the recursion theorem is unchanged. -/

def recover_clause (id : String) (tm : Term) : HolM (String × List Ty) := do
  let (con, args) := strip_comb tm
  let (s, _) ← dest_const con
  let s' ← if s.toList.all CharClass.isalnum then pure s
    else pure (← dest_type (type_of tm)).1
  return (s' ++ id, args.map type_of)

partial def suffix_of_type : Ty → HolM String
  | .var v => return v
  | ty => do
    let (c, args) ← dest_type ty
    return "_".intercalate ((← args.mapM suffix_of_type) ++ [c])

partial def fresh_suffix (ok : String → HolM Bool) (id : String) : HolM String := do
  if ← ok id then return id else fresh_suffix ok (id ++ "'")

def create_auxiliary_clauses (level : Nat) (avoid : List Ty) (cnames : List String) (nty : Ty) :
    HolM (Nat × TyInst × TypeSpec × Thm × Thm) := do
  let (tycon, tyargs) ← dest_type nty
  let some (k, ith, rth) := assoc? tycon (← get).inductive_type_store
    | failwith ("Can't find definition for nested type: " ++ tycon)
  let (evs, bod) := strip_exists (strip_forall (concl rth)).2
  let cjs ← (conjuncts bod).mapM fun t => lhand (strip_forall t).2
  let rtys ← evs.mapM fun v => ty1 (type_of v)
  let tyins0 ← tryfind (fun vty => type_match vty nty []) rtys
  -- Rename the other type variables of the recursion theorem, i.e. its range types, if they are
  -- among those of the definition (avoid).
  let rtvs := itlist (union ∘ tyvars ∘ type_of) evs []
  let clash (v : Ty) : Bool := mem v avoid && !tyins0.any (·.2 == v)
  let tyins : TyInst ← itlistM (fun v acc => do
      return (freshTyvar (acc.map (·.1) ++ union avoid rtvs) (← dest_vartype v), v) :: acc)
    (rtvs.filter clash) tyins0
  let cjs' ← (← chop_list k cjs).1.mapM fun t => return inst tyins (← rand t)
  let mtys := itlist (insert ∘ type_of) cjs' []
  let pcons := mtys.map fun ty => cjs'.filter fun t => type_of t == ty
  let ok (id : String) : HolM Bool := do
    let st ← get
    let used (s : String) : Bool := st.theory.consts.contains s
    let good ← mtys.allM fun ty => do
      let s := (← dest_type ty).1 ++ id
      return !mem (mk_vartype s) avoid && (st.theory.arity? s).isNone &&
        !used ("_mk_" ++ s) && !used ("_dest_" ++ s)
    if !good then return false else
    pcons.flatten.allM fun t => return !mem (← recover_clause id t).1 cnames
  let id ← fresh_suffix ok
    ("_" ++ "_".intercalate (toString level :: (← tyargs.mapM suffix_of_type)))
  let cls' : List (Ty × List (String × List Ty)) := mtys.zip
    (← pcons.mapM fun l => l.mapM (recover_clause id))
  let tyal ← mtys.mapM fun ty => return (mk_vartype ((← dest_type ty).1 ++ id), ty)
  let cls'' := cls'.map fun (ty, l) => (tysubst tyal ty, (modify_clause tyal (ty, l)).2)
  return (k, tyal, cls'', ← INST_TYPE tyins ith, ← INST_TYPE tyins rth)

partial def define_type_nested [BasicConvs] (level : Nat) (def_ : TypeSpec) :
    HolM (Nat × Thm × Thm) := do
  let n := (constructor_names def_).length
  let newtys := def_.map (·.1)
  let utys := unions (itlist (fun d => union (d.2.map (·.2))) def_ [])
  let rectys := utys.filter (is_nested newtys)
  if rectys.isEmpty then
    let (th1, th2) ← define_type_basecase def_
    return (n, th1, th2)
  let nty ← hd (sort (fun t1 t2 => occurs_in t2 t1) rectys)
  let (k, tyal, ncls, ith, rth) ← create_auxiliary_clauses level
    (itlist (union ∘ tyvars) utys newtys) (constructor_names def_) nty
  let cls := def_.map (modify_clause tyal) ++ ncls
  let (_, ith1, rth1) ← define_type_nested (level + 1) cls
  let xnewtys ← (strip_exists (strip_forall (concl rth1)).2).1.mapM fun v => ty1 (type_of v)
  let xtyal : TyInst ← cls.mapM fun (ty, _) => do
    let s ← dest_vartype ty
    return (← findM (fun t => return (← dest_type t).1 == s) xnewtys, ty)
  let ith0 ← INST_TYPE xtyal ith
  let rth0 ← INST_TYPE xtyal rth
  let (isoth, rclauses) ← prove_inductive_types_isomorphic n k ith0 rth0 ith1 rth1
  let irth3 ← CONJ ith1 rth1
  let vtylist := itlist (insert ∘ type_of) (variables (concl irth3)) []
  let isoths ← CONJUNCTS isoth
  let isotys ← isoths.mapM fun th => do ty1 (type_of (← lhand (concl th)))
  let concerned (ty : Ty) : Bool := isotys.any (occurs_in · ty)
  let ctylist := vtylist.filter concerned
  let atylist ← itlistM (fun ty l => return union (← striplist dest_fun_ty ty) l) ctylist []
  let isoths' ← (atylist.filter concerned).mapM (lift_type_bijections isoths)
  let cisoths ← ctylist.mapM fun ty => BETA_RULE (lift_type_bijections isoths' ty)
  let ISO_USAGE_RULE ← MATCH_MP' ISO_USAGE
  let uisoths ← cisoths.mapM fun th => ISO_USAGE_RULE th
  let visoths ← uisoths.mapM fun th => ASSUME (concl th)
  let expanded ← isoths'.mapM fun th => CONV_RULE (REWR_CONV ISO) th
  let REWRITE_ISOS (th : HolM Thm) : HolM Thm := do
    let th1 ← itlistR (fun a b => PROVE_HYP a b) uisoths (REWRITE_FUN_EQ_RULE visoths th)
    PROVE_HYP rclauses (REWRITE_RULE (ASSUME (concl rclauses) :: expanded.map pure) th1)
  -- The outer quantifiers !f. P f of the recursion theorem, one for each constructor, would just
  -- become !f'. P(g f') for those whose type is that of an isomorphism; doing that by
  -- instantiation spares rewriting through the long quantifier prefix, which is quadratic or
  -- worse.
  let irth5 ← do
    let gmap ← cisoths.mapM fun th => do
      let f ← lhand (concl th)
      return ((← dest_fun_ty (type_of f)).1, ← rand (concl th))
    let avs := (strip_forall (concl rth1)).1
    let reps ← avs.mapM fun v => do
      match assoc? (type_of v) gmap with
      | none => return (v, v)
      | some g =>
        let v' := mk_var ((← dest_var v).1, (← dest_fun_ty (type_of g)).1)
        return (← mk_comb (g, v'), v')
    CONJ (REWRITE_ISOS ith1)
      (GENL (reps.map (·.2)) (REWRITE_ISOS (SPECL (reps.map (·.1)) rth1)))
  let irth6 ← repeatM SCRUB_ASSUMPTION irth5
  let ncjs ← (clausesOf (← rand (concl irth6))).filterM fun t => do
    return (strip_comb (← rand (← lhs (strip_forall t).2))).2.any fun v => !is_var v
  -- The new constructors are named after the old ones, with a prime.
  let mk_newcon (tm : Term) : HolM Thm := do
    let (vs, bod) := strip_forall tm
    let rdeb ← rand (← lhs bod)
    let rdef ← list_mk_abs (vs, rdeb)
    let newname ← fresh_const_name (constructor_names def_)
      ((← dest_const (head rdeb)).1 ++ "'")
    let dth ← new_definition (mk_eq (mk_var (newname, type_of rdef), rdef))
    GSYM (PURE_REWRITE_RULE [BETA_THM, FUN_EQ_THM] dth)
  let dths ← ncjs.mapM mk_newcon
  let (ith6, rth6) ← CONJ_PAIR (PURE_REWRITE_RULE dths irth6)
  return (n, ith6, rth6)

/-- SUBS for theorems |- c = d with constants c, in a single traversal of the theorem (SUBS_CONV
does one beta-reduction of all of it for each). -/
def SUBS_CONSTANTS (ths : List Thm) (th : HolM Thm) : HolM Thm := do
  let tbl : Std.TreeMap String (Term × Thm) ← itlistM (fun th tbl => do
    let c ← lhs (concl th)
    return tbl.insert (← dest_const c).1 (c, th)) ths {}
  let rec conv : Term → HolM (Option Thm)
    | tm@(.const s _) => return match tbl[s]? with
      | some (c, th) => if c == tm then some th else none
      | none => none
    | .comb l r => do
      match ← conv l, ← conv r with
      | some lth, some rth => return some (← MK_COMB (lth, rth))
      | some lth, none => return some (← AP_THM lth r)
      | none, some rth => return some (← AP_TERM l rth)
      | none, none => return none
    | .abs x ty b => do
      match ← conv b with
      | some th => return some (← ABS (Term.var x ty) th)
      | none => return none
    | _ => return none
  CONV_RULE (return fun (tm : Term) => do
    match ← conv tm with
    | some th => return th
    | none => REFL tm) th

end define_type_raw

open define_type_raw in
/-- Define types, given by a parsed specification; returns the induction and the recursion
theorem. -/
def define_type_raw [BasicConvs] (def_ : TypeSpec) : HolM (Thm × Thm) := do
  let newtys := def_.map (·.1)
  let truecons := constructor_names def_
  let (p, ith0, rth0) ← define_type_nested 1 def_
  let (avs, etm) := strip_forall (concl rth0)
  let (relcls, _) ← chop_list truecons.length (conjuncts (strip_exists etm).2)
  let gencons ← relcls.mapM fun t => return head (← rand (← lhand (strip_forall t).2))
  let cdefs ← map2M (fun s r => SYM (new_definition (mk_eq (mk_var (s, type_of r), r))))
    truecons gencons
  let tavs := make_args "f" [] (avs.map type_of)
  let ith1 ← SUBS_CONSTANTS cdefs ith0
  let rth1 ← GENL tavs (SUBS_CONSTANTS cdefs (INST (← zip tavs avs) (SPECL avs rth0)))
  let names ← newtys.mapM dest_vartype
  let first ← hd names
  -- The theorems are stored, and what is returned refers to them.
  let ith1 ← keep ("define_type:" ++ first ++ ":INDUCT") ith1
  let rth1 ← keep ("define_type:" ++ first ++ ":RECURSION") rth1
  modify fun st => { st with
    inductive_type_store := names.map (fun s => (s, p, ith1, rth1)) ++ st.inductive_type_store }
  extend_rectype_net first rth1
  let share {α : Type} (store : List (String × α)) : List (String × α) :=
    match assoc? first store with
    | some x => names.tail.reverse.map (fun s => (s, x)) ++ store
    | none => store
  modify fun st => { st with
    distinctness_store := share st.distinctness_store
    injectivity_store := share st.injectivity_store }
  return (ith1, rth1)

/-! ### The overall function, with rather crude string-based benignity. -/

hol_step do
  let l := [("list = NIL | CONS A list", ← list_INDUCT, ← list_RECURSION),
    ("option = NONE | SOME A", ← option_INDUCT, ← option_RECURSION),
    ("sum = INL A | INR B", ← sum_INDUCT, ← sum_RECURSION)]
  modify fun st => { st with the_inductive_types := l }

def define_type [BasicConvs] (s : String) : HolM (Thm × Thm) := do
  if let some retval := assoc? s (← get).the_inductive_types then
    warn true "Benign redefinition of inductive type"
    return retval
  let defspec ← parse_inductive_type_specification s
  let newtypes ← defspec.mapM fun d => dest_vartype d.1
  let constructors := defspec.flatMap fun d => d.2.map (·.1)
  let T := (← get).theory
  if newtypes.eraseDups.length != newtypes.length then
    failwith "define_type: multiple definitions of a type"
  else if constructors.eraseDups.length != constructors.length then
    failwith "define_type: multiple instances of a constructor"
  else if let some t := newtypes.find? fun t => (T.arity? t).isSome then
    failwith ("define_type: type :" ++ t ++ " already defined")
  else if let some t := constructors.find? T.consts.contains then
    failwith ("define_type: constant " ++ t ++ " already defined")
  else
    let (ith, rth) ← define_type_raw defspec
    modify fun st => { st with the_inductive_types := (s, ith, rth) :: st.the_inductive_types }
    return (ith, rth)

/-! ### Unwinding, and application of patterns.  Add easy cases to default net. -/

hol_thm MATCH_CONV.pth_0 := prove
 (hol!`(if ?!x. x = a /\ p then @x. x = a /\ p else @x. F) =
   (if p then a else @x. F)`,
  BOOL_CASES_TAC hol!`p:bool` THEN ASM_REWRITE_TAC [COND_ID] THEN
  MESON_TAC [])
hol_thm MATCH_CONV.pth_1 := prove
 (hol!`_MATCH x (_SEQPATTERN r s) =
   (if ?y. r x y then _MATCH x r else _MATCH x s) /\
  _FUNCTION (_SEQPATTERN r s) x =
   (if ?y. r x y then _FUNCTION r x else _FUNCTION s x)`,
  REWRITE_TAC [_MATCH, _SEQPATTERN, _FUNCTION] THEN
  MESON_TAC [])
hol_thm MATCH_CONV.pth_2 := prove
 (hol!`((?y. _UNGUARDED_PATTERN (GEQ s t) (GEQ u y)) <=> s = t) /\
   ((?y. _GUARDED_PATTERN (GEQ s t) p (GEQ u y)) <=> s = t /\ p)`,
  REWRITE_TAC [_UNGUARDED_PATTERN, _GUARDED_PATTERN, GEQ_DEF] THEN
  MESON_TAC [])
hol_thm MATCH_CONV.pth_3 := prove
 (hol!`(_MATCH x (\y z. P y z) = if ?!z. P x z then @z. P x z else @x. F) /\
   (_FUNCTION (\y z. P y z) x = if ?!z. P x z then @z. P x z else @x. F)`,
  REWRITE_TAC [_MATCH, _FUNCTION])
hol_thm MATCH_CONV.pth_4 := prove
 (hol!`(_UNGUARDED_PATTERN (GEQ s t) (GEQ u y) <=> y = u /\ s = t) /\
   (_GUARDED_PATTERN (GEQ s t) p (GEQ u y) <=> y = u /\ s = t /\ p)`,
  REWRITE_TAC [_UNGUARDED_PATTERN, _GUARDED_PATTERN, GEQ_DEF] THEN
  MESON_TAC [])
hol_thm MATCH_CONV.pth_5 := prove
 (hol!`(if ?!z. z = k then @z. z = k else @x. F) = k`,
  MESON_TAC [])

hol_step do
  freeze_net "MATCH_CONV.pth_0" [MATCH_CONV.pth_0, MATCH_CONV.pth_5]
  freeze_net "MATCH_CONV.pth_1" [MATCH_CONV.pth_1]
  freeze_net "MATCH_CONV.pth_2" [MATCH_CONV.pth_2]
  freeze_net "MATCH_CONV.pth_3" [MATCH_CONV.pth_3]
  freeze_net "MATCH_CONV.pth_4" [MATCH_CONV.pth_4]
  freeze_net "MATCH_CONV.pth_5" [MATCH_CONV.pth_5]
  freeze_net "MATCH_CONV.clauses" [AND_CLAUSES, OR_CLAUSES]
  freeze_net "MATCH_CONV.refl" [EQT_INTRO (SPEC_ALL EQ_REFL), AND_CLAUSES]
  freeze_net "MATCH_CONV.exists" [EXISTS_SIMP]
  freeze_net "MATCH_CONV.cond" [COND_CLAUSES]
  freeze_net "UNWIND_CONV" [UNWIND_THM1, UNWIND_THM2,
    EQT_INTRO (SPEC_ALL EXISTS_REFL),
    EQT_INTRO (GSYM (SPEC_ALL EXISTS_REFL))]

namespace MATCH_CONV

partial def INSIDE_EXISTS_CONV (conv : Conv) : Conv := do
  let conv ← conv
  let rec go (tm : Term) : HolM Thm := do
    if is_exists tm then (← BINDER_CONV go) tm else conv tm
  return go

/-- Move the quantifier in front inwards as far as possible, by the theorem `swap`. -/
partial def PUSH_CONV (swap : HolM Thm) (bc : Conv) : Conv := do
  let econv ← REWR_CONV swap
  let bc ← bc
  let rec conv (tm : Term) : HolM Thm :=
    tryCatch (do (← econv THENC BINDER_CONV conv) tm) fun _ => bc tm
  return conv

def PUSH_EXISTS_CONV : Conv → Conv := PUSH_CONV SWAP_EXISTS_THM
def PUSH_FORALL_CONV : Conv → Conv := PUSH_CONV SWAP_FORALL_THM

def BREAK_CONS_CONV : TermConv := fun tm => do
  let conv0 := TOP_SWEEP_CONV (REWRITES_CONV (← basic_rectype_net))
  let conv1 := if is_conj tm then LAND_CONV conv0 else conv0
  let conv2 := FROZEN_REWRITE_CONV "MATCH_CONV.clauses" DEPTH_CONV THENC ASSOC_CONV CONJ_ASSOC
  (← conv1 THENC conv2) tm

/-- An equation for one of the variables, and that variable -/
def find_eq (vs eqs : List Term) : HolM (Term × Term) := do
  tryfind (fun eq => do
    let (l, r) ← dest_eq eq
    if mem l vs && !free_in l r then return (eq, l)
    else if mem r vs && !free_in r l then return (eq, r)
    else fail) eqs

end MATCH_CONV

open MATCH_CONV

partial def UNWIND_CONV.conv (tm : Term) : HolM Thm := do
  let (evs, bod) := strip_exists tm
  let eqs := conjuncts bod
  tryCatch (do
    let (eq, v) ← find_eq evs eqs
    let cjs' := eq :: subtract eqs [eq]
    let n := evs.length - (1 + (← index v evs.reverse))
    let th1 ← CONJ_ACI_RULE (mk_eq (bod, ← list_mk_conj cjs'))
    let th2 ← itlistM (fun v th => MK_EXISTS v th) evs th1
    let th3 ← apply_conv
      (n.repeat BINDER_CONV (PUSH_EXISTS_CONV (FROZEN_REWRITE_CONV "UNWIND_CONV" I)))
      (rand (concl th2))
    CONV_RULE (RAND_CONV UNWIND_CONV.conv) (TRANS th2 th3)) fun _ => REFL tm

namespace MATCH_CONV

/-- `GEN_REWRITE_CONV DEPTH_CONV [EQT_INTRO(SPEC_ALL EQ_REFL); AND_CLAUSES] THENC
GEN_REWRITE_CONV DEPTH_CONV [EXISTS_SIMP]` -/
def REFL_CONV : Conv :=
  FROZEN_REWRITE_CONV "MATCH_CONV.refl" DEPTH_CONV THENC
  FROZEN_REWRITE_CONV "MATCH_CONV.exists" DEPTH_CONV

def MATCH_SEQPATTERN_CONV : Conv :=
  FROZEN_REWRITE_CONV "MATCH_CONV.pth_1" I THENC
  RATOR_CONV (LAND_CONV
   (BINDER_CONV (RATOR_CONV BETA_CONV THENC BETA_CONV) THENC
    PUSH_EXISTS_CONV (FROZEN_REWRITE_CONV "MATCH_CONV.pth_2" I THENC BREAK_CONS_CONV) THENC
    UNWIND_CONV.conv THENC
    REFL_CONV))

def MATCH_ONEPATTERN_CONV : TermConv := fun tm => do
  let th1 ← apply_conv (FROZEN_REWRITE_CONV "MATCH_CONV.pth_3" I) tm
  let tm' ← body (← rand (← lhand (← rand (concl th1))))
  let th2 ← apply_conv
    (INSIDE_EXISTS_CONV
      (FROZEN_REWRITE_CONV "MATCH_CONV.pth_4" I THENC
       RAND_CONV BREAK_CONS_CONV) THENC
     UNWIND_CONV.conv THENC
     REFL_CONV) tm'
  let l ← lhand (concl th2)
  let conv : TermConv := fun tm => if tm == l then return th2 else fail
  CONV_RULE
    (RAND_CONV (RATOR_CONV
      (COMB2_CONV (RAND_CONV (BINDER_CONV conv)) (BINDER_CONV conv)))) th1

def MATCH_SEQPATTERN_CONV_TRIV : Conv :=
  MATCH_SEQPATTERN_CONV THENC FROZEN_REWRITE_CONV "MATCH_CONV.cond" I
def MATCH_SEQPATTERN_CONV_GEN : Conv :=
  MATCH_SEQPATTERN_CONV THENC FROZEN_REWRITE_CONV "MATCH_CONV.cond" TRY_CONV
def MATCH_ONEPATTERN_CONV_TRIV : Conv :=
  MATCH_ONEPATTERN_CONV THENC FROZEN_REWRITE_CONV "MATCH_CONV.pth_5" I
def MATCH_ONEPATTERN_CONV_GEN : Conv :=
  MATCH_ONEPATTERN_CONV THENC FROZEN_REWRITE_CONV "MATCH_CONV.pth_0" TRY_CONV

end MATCH_CONV

def UNWIND_CONV : Conv := CHANGED_CONV UNWIND_CONV.conv
def MATCH_CONV : Conv := MATCH_SEQPATTERN_CONV_GEN ORELSEC MATCH_ONEPATTERN_CONV_GEN

instance : BasicConvs :=
  ((((inferInstance : BasicConvs).extend "MATCH_SEQPATTERN_CONV" MATCH_SEQPATTERN_CONV_TRIV).extend
    "FUN_SEQPATTERN_CONV" MATCH_SEQPATTERN_CONV_TRIV).extend
    "MATCH_ONEPATTERN_CONV" MATCH_ONEPATTERN_CONV_TRIV).extend
    "FUN_ONEPATTERN_CONV" MATCH_ONEPATTERN_CONV_TRIV

hol_step do
  extend_basic_convs ("MATCH_SEQPATTERN_CONV", hol!`_MATCH x (_SEQPATTERN r s)`)
  extend_basic_convs ("FUN_SEQPATTERN_CONV", hol!`_FUNCTION (_SEQPATTERN r s) x`)
  extend_basic_convs ("MATCH_ONEPATTERN_CONV", hol!`_MATCH x (\y z. P y z)`)
  extend_basic_convs ("FUN_ONEPATTERN_CONV", hol!`_FUNCTION (\y z. P y z) x`)

hol_step freeze_net "FORALL_UNWIND_CONV"
   [MESON [] hol!`(!x. x = a /\ p x ==> q x) <=> (p a ==> q a)`,
    MESON [] hol!`(!x. a = x /\ p x ==> q x) <=> (p a ==> q a)`,
    MESON [] hol!`(!x. x = a ==> q x) <=> q a`,
    MESON [] hol!`(!x. a = x ==> q x) <=> q a`]

partial def FORALL_UNWIND_CONV : TermConv := fun tm => do
  tryCatch (do
    let (avs, bod) := strip_forall tm
    let (ant, con) ← dest_imp bod
    let eqs := conjuncts ant
    let (eq, v) ← find_eq avs eqs
    let cjs' := eq :: subtract eqs [eq]
    let n := avs.length - (1 + (← index v avs.reverse))
    let th1 ← CONJ_ACI_RULE (mk_eq (ant, ← list_mk_conj cjs'))
    let th2 ← AP_THM (AP_TERM (do rator (← rator bod)) th1) con
    let th3 ← itlistM (fun v th => MK_FORALL v th) avs th2
    let th4 ← apply_conv
      (n.repeat BINDER_CONV (PUSH_FORALL_CONV (FROZEN_REWRITE_CONV "FORALL_UNWIND_CONV" I)))
      (rand (concl th3))
    CONV_RULE (RAND_CONV FORALL_UNWIND_CONV) (TRANS th3 th4)) fun _ => REFL tm

/-! ### A theory solver for the SMT rule, for the constructors of recursive types (and pairs)

If two terms built by constructors are in the same congruence class, then either the
constructors differ, which is a contradiction, or their arguments must be equal too.  This uses
the stored distinctness and injectivity theorems. -/

namespace SMT_CONSTRUCTORS

/-- The constructors, read off from the recursion theorems of the types -/
def constructors : HolM (List String) := do
  let st ← get
  let tys := st.inductive_type_store.filter fun p => p.1 != "bool"
  let (n, cs) := st.smt_constructors
  if n = tys.length then return cs else
  let cs ← itlistM (fun (_, _, _, rth) acc =>
    itlistM (fun cl acc => do
      match headOf (← rand (← lhand (strip_forall cl).2)) with
      | .const c _ => return insert c acc
      | _ => return acc) (clausesOf (concl rth)) acc) tys [","]
  modify fun st => { st with smt_constructors := (tys.length, cs) }
  return cs

/-- Add the subterms with a constructor at the head. -/
partial def terms (cs : List String) (tm : Term) (acc : List Term) : List Term :=
  match tm with
  | .comb _ _ =>
    let (h, args) := strip_comb tm
    let acc' := itlist (terms cs) args acc
    match h with
    | .const c _ => if mem c cs then insert tm acc' else acc'
    | _ => acc'
  | .const c _ => if mem c cs then insert tm acc else acc
  | _ => acc

end SMT_CONSTRUCTORS

hol_step freeze_net "SMT_CONSTRUCTORS" [PAIR_EQ]

open SMT_CONSTRUCTORS in
def SMT_CONSTRUCTORS (rep : Term → Term) (lits : List Term) : HolM (List Thm) := do
  let cs ← constructors
  let net ← basic_rectype_net
  let conv ← REWRITES_CONV net ORELSEC FROZEN_REWRITE_CONV "SMT_CONSTRUCTORS" I
  let classes := itlist (fun tm (acc : List (Term × List Term)) =>
    let r := rep tm
    match assoc? r acc with
    | some l => (r, tm :: l) :: acc.filter fun p => p.1 != r
    | none => (r, [tm]) :: acc) (itlist (terms cs) lits []) []
  let rec pairs (l : List Term) (acc : List Thm) : HolM (List Thm) := do
    match l with
    | [] => return acc
    | u :: rest =>
      pairs rest (← itlistM (fun v acc => tryCatch (do
        let eq ← mk_eq (u, v)
        let th ← EQ_MP (conv eq) (ASSUME eq)
        if is_eq (concl th) || is_conj (concl th) then
          let ths ← (← CONJUNCTS th).filterM fun th => do
            let (l, r) ← dest_eq (concl th)
            return rep l != rep r
          return ths ++ acc
        else return th :: acc) fun _ => return acc) rest acc)
  let ths ← itlistM (fun (_, l) acc => pairs l acc) classes []
  match ths.find? fun th => !is_eq (concl th) with
  | some th => return [th]
  | none => return ths

instance : BasicConvs := BasicConvs.extendTheory inferInstance "constructors" SMT_CONSTRUCTORS
hol_step extend_smt_theories "constructors"

hol_load loadIndTypesMl

/-- Load everything up to `ind_types.ml`. -/
def loadIndTypes : HolM Unit := do
  loadGrobner
  loadRecspace
  loadDefineTypeRaw
  loadIndTypesMl

end HOL
