import HOL.Proof.Bool
/-
More sophisticated derived rules including definitions and rewriting: `drule.ml` of
HOL Light (John Harrison, University of Cambridge Computer Laboratory; copyright
University of Cambridge 1998, John Harrison 1998-2007, Michael Faerber 2018; see its
LICENSE).

Upstream often applies `MATCH_MP ith` once and uses the resulting function for many
theorems; this function is computed by `MATCH_MP' ith`.
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq

/-- Type of instantiations, with terms, types and higher-order data. -/
abbrev Instantiation := List (Nat × Term) × TmInst × TyInst

/-- The last recourse when all else fails!  This adds an axiom, after which
`Decls.standard` does not hold any more. -/
def mk_thm : List Term × Term → HolM Thm
  | (asl, c) => do
    let ax ← new_axiom (itlistM (fun p q => mk_imp (p, q)) asl.reverse c)
    rev_itlistM (fun t th => MP th (ASSUME t)) asl.reverse ax

/-! ### Derived congruence rules; very useful things! -/

def MK_CONJ (eq1 eq2 : HolM Thm) : HolM Thm :=
  MK_COMB (AP_TERM (mk_const ("/\\", [])) eq1, eq2)
def MK_DISJ (eq1 eq2 : HolM Thm) : HolM Thm :=
  MK_COMB (AP_TERM (mk_const ("\\/", [])) eq1, eq2)
def MK_FORALL (v : HolM Term) (th : HolM Thm) : HolM Thm := do
  let v ← v
  AP_TERM (mk_const ("!", [(type_of v, aty)])) (ABS v th)
def MK_EXISTS (v : HolM Term) (th : HolM Thm) : HolM Thm := do
  let v ← v
  AP_TERM (mk_const ("?", [(type_of v, aty)])) (ABS v th)

/-- Eliminate the antecedent of a theorem using a conversion/proof rule. -/
def MP_CONV (cnv : Conv) (th : HolM Thm) : HolM Thm := do
  let th ← th
  let (l, _) ← dest_imp (concl th)
  let ath ← (← cnv) l
  tryCatch (MP th (EQT_ELIM ath)) fun _ => MP th ath

/-- Multiple beta-reduction. -/
partial def BETAS_CONV : TermConv := fun tm => do
  match tm with
  | .comb (.abs ..) _ => BETA_CONV tm
  | .comb (.comb ..) _ => (← RATOR_CONV BETAS_CONV THENC BETA_CONV) tm
  | _ => failwith "BETAS_CONV"

/-! ### Instantiators -/

/-- `instantiate i tm` -/
partial def instantiate : Instantiation → Term → HolM Term
  | (bcs, tmin, tyin), tm => do
    let itm := if tyin.isEmpty then tm else inst tyin tm
    if tmin.isEmpty then return itm else
    let ttm ← vsubst tmin itm
    if bcs.isEmpty then return ttm else
    tryCatch (ho_betas bcs itm ttm) fun _ => return ttm
where
  betas (n : Nat) (tm : Term) : HolM Term := do
    let (args, lam) ← funpowM n
      (fun (l, t) => return ((← rand t) :: l, ← rator t)) (([] : List Term), tm)
    rev_itlistM (fun a l => do let (v, b) ← dest_abs l; vsubst [(a, v)] b) args lam
  ho_betas (bcs : List (Nat × Term)) (pat tm : Term) : HolM Term := do
    if is_var pat || is_const pat then fail else
    match pat, tm with
    | .abs _ _ pbod, .abs x ty bod => return .abs x ty (← ho_betas bcs pbod bod)
    | _, _ =>
      let (hop, args) := strip_comb pat
      let headBeta : HolM Term := do
        if args.length = (← rev_assoc hop bcs) then betas args.length tm else fail
      tryCatch headBeta fun _ => do
        let .comb lpat rpat := pat | fail
        let .comb ltm rtm := tm | fail
        match ← attempt? (ho_betas bcs lpat ltm) with
        | some lth =>
          match ← attempt? (ho_betas bcs rpat rtm) with
          | some rth => mk_comb (lth, rth)
          | none => mk_comb (lth, rtm)
        | none => mk_comb (ltm, ← ho_betas bcs rpat rtm)

partial def INSTANTIATE : Instantiation → HolM Thm → HolM Thm
  | (bcs, tmin, tyin), th => do
    let th ← th
    let ith ← if tyin.isEmpty then pure th else INST_TYPE tyin th
    if tmin.isEmpty then return ith else
    let tth ← INST tmin ith
    if hyp tth == hyp th then
      if bcs.isEmpty then return tth else
      tryCatch (EQ_MP (HO_BETAS bcs (concl ith) (concl tth)) tth) fun _ => return tth
    else failwith "INSTANTIATE: term or type var free in assumptions"
where
  BETAS_CONV : Nat → Conv
    | 0 | 1 => TRY_CONV BETA_CONV
    | n+1 => RATOR_CONV (BETAS_CONV n) THENC TRY_CONV BETA_CONV
  HO_BETAS (bcs : List (Nat × Term)) (pat tm : Term) : HolM Thm := do
    if is_var pat || is_const pat then fail else
    match pat, tm with
    | .abs _ _ pbod, .abs x ty bod => ABS (Term.var x ty) (HO_BETAS bcs pbod bod)
    | _, _ =>
      let (hop, args) := strip_comb pat
      let headBeta : HolM Thm := do
        if args.length = (← rev_assoc hop bcs) then (← BETAS_CONV args.length) tm else fail
      tryCatch headBeta fun _ => do
        let .comb lpat rpat := pat | fail
        let .comb ltm rtm := tm | fail
        match ← attempt? (HO_BETAS bcs lpat ltm) with
        | some lth =>
          match ← attempt? (HO_BETAS bcs rpat rtm) with
          | some rth => MK_COMB (lth, rth)
          | none => AP_THM lth rtm
        | none =>
          let rth ← HO_BETAS bcs rpat rtm
          AP_TERM ltm rth

def INSTANTIATE_ALL (i : Instantiation) (th : HolM Thm) : HolM Thm := do
  let th ← th
  let (_, tmin, tyin) := i
  if tmin.isEmpty && tyin.isEmpty then return th else
  let hyps := hyp th
  if hyps.isEmpty then INSTANTIATE i th else
  let (tyrel, tyirrel) :=
    if tyin.isEmpty then ([], hyps) else
    let tvs := itlist (fun p => union (tyvars p.2)) tyin []
    hyps.partition fun tm => !(intersect tvs (type_vars_in_term tm)).isEmpty
  let (tmrel, _) :=
    if tmin.isEmpty then ([], tyirrel) else
    let vs := itlist (fun p => union (frees p.2)) tmin []
    tyirrel.partition fun tm => !(intersect vs (frees tm)).isEmpty
  let rhyps := union tyrel tmrel
  let th1 ← rev_itlistM (fun h th => DISCH h th) rhyps th
  let th2 ← INSTANTIATE i th1
  funpowM rhyps.length (fun th => UNDISCH th) th2

/-! ### Higher order matching of terms

In the event of spillover patterns, this may return false results; but there is usually
an implicit check outside that the match worked anyway. -/

/-- The operator of an iterated application. -/
def headOf : Term → Term
  | .comb l _ => headOf l
  | tm => tm

/-- `term_match lconsts vtm ctm` -/
partial def term_match (lconsts : List Term) (vtm ctm : Term) : HolM Instantiation := do
  let pinsts_homs ← term_pmatch lconsts [] vtm ctm ([], [])
  let tyins ← get_type_insts pinsts_homs.1 []
  let insts ← term_homatch lconsts tyins pinsts_homs
  separate_insts insts
where
  /-- For each application of a higher order variable: environment, instance, pattern. -/
  safe_inserta (n : Term × Term) (l : TmInst) : HolM TmInst :=
    match rev_assoc? n.2 l with
    | some z => if aconv n.1 z then return l else failwith "safe_inserta"
    | none => return n :: l
  safe_insert {α β : Type} [BEq α] [BEq β] (n : α × β) (l : List (α × β)) :
      HolM (List (α × β)) :=
    match rev_assoc? n.2 l with
    | some z => if n.1 == z then return l else failwith "safe_insert"
    | none => return n :: l
  /-- The pairs of dummy variables record the matchings of types; the empty name, which
  no pattern variable has, keeps them apart from the others. -/
  mk_dummy (ty : Ty) : Term := .var "" ty
  term_pmatch (lconsts : List Term) (env : TmInst) (vtm ctm : Term)
      (sofar : TmInst × List (TmInst × Term × Term)) :
      HolM (TmInst × List (TmInst × Term × Term)) := do
    let (insts, homs) := sofar
    match vtm, ctm with
    | .var .., _ =>
      match rev_assoc? vtm env with
      | some ctm' => if ctm' == ctm then return sofar else failwith "term_pmatch"
      | none =>
        if mem vtm lconsts then
          if ctm == vtm then return sofar
          else failwith "term_pmatch: can't instantiate local constant"
        else return (← safe_inserta (ctm, vtm) insts, homs)
    | .const vname vty, .const cname cty =>
      if vname == cname then
        if vty == cty then return sofar
        else return (← safe_insert (mk_dummy cty, mk_dummy vty) insts, homs)
      else failwith "term_pmatch"
    | .abs vx vty vbod, .abs cx cty cbod =>
      let sofar' ← safe_insert (mk_dummy cty, mk_dummy vty) insts
      term_pmatch lconsts ((.var cx cty, .var vx vty) :: env) vbod cbod (sofar', homs)
    | _, _ =>
      let vhop := headOf vtm
      if is_var vhop && !mem vhop lconsts && (rev_assoc? vhop env).isNone then
        let vty := type_of vtm
        let cty := type_of ctm
        let insts' ← if cty == vty then pure insts
          else safe_insert (mk_dummy cty, mk_dummy vty) insts
        return (insts', (env, ctm, vtm) :: homs)
      else
        let (lv, rv) ← dest_comb vtm
        let (lc, rc) ← dest_comb ctm
        let sofar' ← term_pmatch lconsts env lv lc sofar
        term_pmatch lconsts env rv rc sofar'
  get_type_insts (insts : TmInst) (tyins : TyInst) : HolM TyInst :=
    -- as upstream, this fails if there is already a match for a higher order pattern
    itlistM (fun (t, x) tyins => do type_match (← dest_var x).2 (type_of t) tyins) insts tyins
  separate_insts (insts : TmInst) : HolM Instantiation := do
    let (realinsts, patterns) := insts.partition fun p => is_var p.2
    let betacounts ← itlistM (fun (_, p) sof => do
      let (hop, args) := strip_comb p
      tryCatch (safe_insert (args.length, hop) sof) fun _ => do
        warn true "Inconsistent patterning in higher order match"
        return sof) patterns []
    let tyins ← get_type_insts realinsts []
    return (betacounts, realinsts.filterMap fun (t, x) =>
      match x with
      | .var xn xty =>
        let x' := .var xn (type_subst tyins xty)
        if t == x' then none else some (t, x')
      | _ => none, tyins)
  term_homatch (lconsts : List Term) (tyins : TyInst)
      (sofar : TmInst × List (TmInst × Term × Term)) : HolM TmInst := do
    let (insts, homs) := sofar
    match homs with
    | [] => return insts
    | (env, ctm, vtm) :: homs' =>
    if is_var vtm then
      if ctm == vtm then term_homatch lconsts tyins (insts, homs') else
      let newtyins ← safe_insert (type_of ctm, type_of vtm) tyins
      term_homatch lconsts newtyins ((ctm, vtm) :: insts, homs')
    else
    let (vhop, vargs) := strip_comb vtm
    let afvs := freesl vargs
    let inst_fn := inst tyins
    let direct : HolM TmInst := do
      let tmins ← afvs.mapM fun a => do
        let a' ← match rev_assoc? a env with
          | some x => pure x
          | none => match rev_assoc? a insts with
            | some x => pure x
            | none => if mem a lconsts then pure a else fail
        return (a', inst_fn a)
      let pats ← vargs.mapM fun a => vsubst tmins (inst_fn a)
      let vhop' := inst_fn vhop
      let (chop, cargs) := strip_comb ctm
      let ni ←
        if cargs == pats then
          if chop == vhop then pure insts else safe_inserta (chop, vhop) insts
        else do
          let ginsts :=
            if pats.all is_var then pats.map fun p => (p, p)
            else mk (genvar_index (ctm :: pats)) pats
          let ctm' ← subst ginsts ctm
          let gvs := ginsts.map Prod.fst
          let abstm ← list_mk_abs (gvs, ctm')
          let vinsts ← safe_inserta (abstm, vhop) insts
          pure ((ctm', ← list_mk_comb (vhop', gvs)) :: vinsts)
      term_homatch lconsts tyins (ni, homs')
    tryCatch direct fun _ => do
      let (lc, rc) ← dest_comb ctm
      let (lv, rv) ← dest_comb vtm
      let pinsts_homs' ← term_pmatch lconsts env rv rc (insts, (env, lc, lv) :: homs')
      let tyins' ← get_type_insts pinsts_homs'.1 []
      term_homatch lconsts tyins' pinsts_homs'
  /-- New variables for the arguments that are not variables. -/
  mk (n : Nat) : List Term → TmInst
    | [] => []
    | p :: ops =>
      if is_var p then (p, p) :: mk n ops else (mk_genvar (n, type_of p), p) :: mk (n + 1) ops

/-! ### Unification -/

private def augment1 (msg : String) (sofar : TmInst) : Term × Term → HolM (Term × Term)
  | (s, x) => do
    let s' ← subst sofar s
    if vfree_in x s' && s != x then failwith msg else return (s', x)

/-- First order unification of terms of the same type. -/
partial def term_unify (vars : List Term) (tm1 tm2 : Term) : HolM Instantiation :=
  return ([], ← unify vars tm1 tm2 [], [])
where
  augment_insts : Term × Term → TmInst → HolM TmInst
    | (t, v), insts => do
      let t' ← vsubst insts t
      if t' == v then return insts
      else if vfree_in v t' then failwith "augment_insts"
      else return (t', v) :: (← insts.mapM (augment1 "term_unify: augment1" [(t', v)]))
  unify (vars : List Term) (tm1 tm2 : Term) (sofar : TmInst) : HolM TmInst := do
    if tm1 == tm2 then return sofar
    else if is_var tm1 && mem tm1 vars then
      match rev_assoc? tm1 sofar with
      | some tm1' => unify vars tm1' tm2 sofar
      | none => augment_insts (tm2, tm1) sofar
    else if is_var tm2 && mem tm2 vars then
      match rev_assoc? tm2 sofar with
      | some tm2' => unify vars tm1 tm2' sofar
      | none => augment_insts (tm1, tm2) sofar
    else if is_abs tm1 then
      let tm2' ← subst [(← bndvar tm1, ← bndvar tm2)] (← body tm2)
      unify vars (← body tm1) tm2' sofar
    else
      let (l1, r1) ← dest_comb tm1
      let (l2, r2) ← dest_comb tm2
      unify vars l1 l2 (← unify vars r1 r2 sofar)

/-- Unification of types. -/
partial def type_unify (ty1 ty2 : Ty) (sofar : TyInst) : HolM TyInst := do
  if ty1 == ty2 then return sofar
  else if is_vartype ty1 then
    match rev_assoc? ty1 sofar with
    | some ty1' => type_unify ty1' ty2 sofar
    | none => augment_insts (ty2, ty1) sofar
  else if is_vartype ty2 then
    match rev_assoc? ty2 sofar with
    | some ty2' => type_unify ty1 ty2' sofar
    | none => augment_insts (ty1, ty2) sofar
  else
    let (l1, r1) ← dest_type ty1
    let (l2, r2) ← dest_type ty2
    if l1 == l2 then itlist2M type_unify r1 r2 sofar else failwith "unify_type"
where
  augment1 (sofar : TyInst) : Ty × Ty → HolM (Ty × Ty)
    | (s, x) => do
      let s' := type_subst sofar s
      if occurs_in x s' && s != x then failwith "type_unify: augment1" else return (s', x)
  augment_insts : Ty × Ty → TyInst → HolM TyInst
    | (ty, v), insts => do
      let ty' := type_subst insts ty
      if ty' == v then return insts
      else if occurs_in v ty' then failwith "type_unify: augment_insts"
      else return (ty', v) :: (← insts.mapM (augment1 [(ty', v)]))

/-- Unification of terms and their types together. -/
partial def term_type_unify (tm1 tm2 : Term) : Instantiation → HolM Instantiation
  | (it, tminsts, tyinsts) => do
    let (tminsts', tyinsts') ← unify tm1 tm2 (tminsts, tyinsts)
    return (it, tminsts', tyinsts')
where
  augment_tyinsts (s t : Term) (tyinsts : TyInst) : HolM TyInst := do
    let tyinsts' ← type_unify (type_of (inst tyinsts s)) (type_of (inst tyinsts t)) []
    return tyinsts' ++ tyinsts.map fun (ty, v) => (type_subst tyinsts' ty, v)
  augment_insts : Term × Term → TmInst × TyInst → HolM (TmInst × TyInst)
    | (t, v), (tminsts, tyinsts) => do
      let tminsts' := tminsts.map fun (t, v) => (inst tyinsts t, inst tyinsts v)
      let t' := inst tyinsts (← vsubst tminsts' t)
      let v' := inst tyinsts v
      if t' == v' then return (tminsts', tyinsts)
      else if vfree_in v' t' then failwith "term_unify: augment_insts"
      else return ((t', v') :: (← tminsts'.mapM (augment1 "term_unify: augment1" [(t', v')])),
        tyinsts)
  unify (tm1 tm2 : Term) (sofar : TmInst × TyInst) : HolM (TmInst × TyInst) := do
    let (tminsts, tyinsts) := sofar
    if tm1 == tm2 then return sofar
    else if is_var tm1 then
      match rev_assoc? tm1 tminsts with
      | some tm1' => unify tm1' tm2 sofar
      | none => augment_insts (tm2, tm1) (tminsts, ← augment_tyinsts tm1 tm2 tyinsts)
    else if is_var tm2 then
      match rev_assoc? tm2 tminsts with
      | some tm2' => unify tm1 tm2' sofar
      | none => augment_insts (tm1, tm2) (tminsts, ← augment_tyinsts tm1 tm2 tyinsts)
    else match tm1, tm2 with
      | .abs .., _ =>
        let tm2' ← subst [(← bndvar tm1, ← bndvar tm2)] (← body tm2)
        unify (← body tm1) tm2' sofar
      | .const c _, .const d _ =>
        if c != d then failwith "term_unify"
        else return (tminsts, ← augment_tyinsts tm1 tm2 tyinsts)
      | .const .., _ => failwith "name_of"
      | _, _ =>
        let (l1, r1) ← dest_comb tm1
        let (l2, r2) ← dest_comb tm2
        unify l1 l2 (← unify r1 r2 sofar)

/-! ### Instantiation of a theorem by matching part of it to a term -/

/-- Modify bound variable names at depth; `env` has pairs `(new, old)`. -/
partial def deep_alpha (env : List (String × String)) (tm : Term) : HolM Term := do
  if env.isEmpty then return tm else
  match tm with
  | .abs vn vty bod =>
    match env.find? (·.2 == vn) with
    | some (vn', _) =>
      let (iv, ib) ← dest_abs (← tryalpha (.var vn' vty) tm)
      mk_abs (iv, ← deep_alpha (env.eraseP (·.2 == vn)) ib)
    | none => return .abs vn vty (← deep_alpha env bod)
  | .comb l r => return .comb (← deep_alpha env l) (← deep_alpha env r)
  | _ => return tm
where
  tryalpha (v tm : Term) : HolM Term :=
    tryCatch (alpha v tm) fun _ =>
    tryCatch (alpha (variant (frees tm) v) tm) fun _ => return tm

/-- The bound variables at the same places of two terms with different names. -/
def match_bvs : Term → Term → List (String × String) → List (String × String)
  | .abs n1 _ b1, .abs n2 _ b2, acc =>
    match_bvs b1 b2 (if n1 == n2 then acc else insert (n1, n2) acc)
  | .comb l1 r1, .comb l2 r2, acc => match_bvs l1 l2 (match_bvs r1 r2 acc)
  | _, _, acc => acc

/-- The part of `PART_MATCH` and `GEN_PART_MATCH` that does not depend on the term. -/
def prepMatch (gen : Bool) (partfn : Term → HolM Term) (th : HolM Thm) : HolM PreMatch := do
  let th ← th
  let sth ← SPEC_ALL th
  let bod := concl sth
  let pbod ← partfn bod
  let lconsts := if (hyp th).isEmpty then []
    else intersect (frees (concl th)) (freesl (hyp th))
  let fvs := if gen then subtract (subtract (frees bod) (frees pbod)) lconsts else []
  return { gen, sth, pbod, lconsts, fvs }

/-- `PART_MATCH` or `GEN_PART_MATCH` for a prepared theorem; `partfn` is the function that it
was prepared with. -/
def runMatch (partfn : Term → HolM Term) (m : PreMatch) : TermConv := fun tm => do
  let sth ← m.sth.lift (← get).theory
  let bod := concl sth
  let bvms := match_bvs tm m.pbod []
  let (abod, ath) ←
    if bvms.isEmpty then pure (bod, sth) else do
      let abod ← deep_alpha bvms bod
      pure (abod, ← EQ_MP (ALPHA bod abod) sth)
  let insts ← term_match m.lconsts (← partfn abod) tm
  let fth : Thm ←
    if m.gen then do
      let eth ← INSTANTIATE insts (GENL m.fvs ath)
      itlistM (fun _ th => return (← SPEC_VAR th).2) m.fvs eth
    else INSTANTIATE insts ath
  if hyp fth != hyp ath then failwith "PART_MATCH: instantiated hyps" else
  let tm' ← partfn (concl fth)
  if tm' == tm then return fth else
  withFailure "PART_MATCH: Sanity check failure" do SUBS [ALPHA tm' tm] fth

/-- Instantiate a theorem by matching part of it to a term. -/
def PART_MATCH (partfn : Term → HolM Term) (th : HolM Thm) : Conv := do
  return runMatch partfn (← prepMatch false partfn th)
/-- `PART_MATCH`, but free variables are renamed to avoid clashes. -/
def GEN_PART_MATCH (partfn : Term → HolM Term) (th : HolM Thm) : Conv := do
  return runMatch partfn (← prepMatch true partfn th)

/-- `MATCH_MP`, returning a function for the use with many theorems. -/
def MATCH_MP' (ith : HolM Thm) : HolM (HolM Thm → HolM Thm) := do
  let ith ← ith
  let sth ← withFailure "MATCH_MP: Not an implication" do
    let tm := concl ith
    let (avs, bod) := strip_forall tm
    let (ant, _) ← dest_imp bod
    let (svs, pvs) := avs.partition (vfree_in · ant)
    if pvs.isEmpty then pure ith else
    let th1 ← SPECL avs (ASSUME tm)
    let th2 ← GENL svs (DISCH ant (GENL pvs (UNDISCH th1)))
    MP (DISCH tm th2) ith
  let match_fun ← PART_MATCH (fun tm => return (← dest_imp tm).1) sth
  return fun th => do
    let th ← th
    withFailure "MATCH_MP: No match" do MP (match_fun (concl th)) th

/-- Matching modus ponens. -/
def MATCH_MP (ith th : HolM Thm) : HolM Thm := do (← MATCH_MP' ith) th

/-- OCaml's polymorphic `compare` on types. -/
partial def compare_type : Ty → Ty → Ordering
  | .var a, .var b => compare a b
  | .var _, _ => .lt
  | _, .var _ => .gt
  | a, b => (compare (name a) (name b)).then (list a.args b.args)
where
  name : Ty → String
    | .app c _ => c
    | .bool => "bool"
    | _ => "fun"
  list : List Ty → List Ty → Ordering
    | [], [] => .eq
    | [], _ => .lt
    | _, [] => .gt
    | a :: l, b :: m => (compare_type a b).then (list l m)

/-- OCaml's polymorphic `compare` on terms, which determines the order of the results
of `lookup` in nets. -/
def compare_term : Term → Term → Ordering
  | .var a t, .var b u | .const a t, .const b u => (compare a b).then (compare_type t u)
  | .var .., _ => .lt
  | _, .var .. => .gt
  | .const .., _ => .lt
  | _, .const .. => .gt
  | .comb s t, .comb s' t' => (compare_term s s').then (compare_term t t')
  | .comb .., _ => .lt
  | _, .comb .. => .gt
  | .abs a t b, .abs a' t' b' =>
    ((compare a a').then (compare_type t t')).then (compare_term b b')

/-- Useful instance of more general higher order matching. -/
def HIGHER_REWRITE_CONV (ths : List (HolM Thm)) (top : Bool) : Conv := do
  let thl ← ths.mapM fun th => GINST (SPEC_ALL th)
  let concs := thl.map concl
  let predpats ← concs.mapM fun c => do dest_comb (← lhs c)
  let beta_fns ← map2M (fun (pred, _) c => free_beta pred c) predpats concs
  let ass_list := (predpats.zip (thl.zip beta_fns)).map
    fun ((pred, pat), (th, beta_fn)) => (pat, pred, th, beta_fn)
  let mnet := itlist (fun (_, p) n => enter compare_term [] (p, p) n) predpats empty_net
  return fun tm => do
    let st ← get
    let look_fn (t : Term) : List Term :=
      (lookup t mnet).filter fun p => (term_match [] p t).eval st matches .ok _
    let pred (t : Term) : Bool := !(look_fn t).isEmpty && free_in t tm
    let stm ← if top then find_term pred tm else hd (sort free_in (find_terms pred tm))
    let pat ← hd (look_fn stm)
    let (_, tmin, _) ← term_match [] pat stm
    let (pred, th, beta_fn) ← assoc pat ass_list
    let gv := mk_genvar (genvar_index [tm], type_of stm)
    let abs ← mk_abs (gv, ← subst [(gv, stm)] tm)
    let (_, tmin0, tyin0) ← term_match [] pred abs
    let theta : TmInst := tmin0 ++ tmin
    CONV_RULE beta_fn (INST theta (INST_TYPE tyin0 th))
where
  BETA_CONVS : Nat → Conv
    | 0 | 1 => TRY_CONV BETA_CONV
    | n+1 => RATOR_CONV (BETA_CONVS n) THENC TRY_CONV BETA_CONV
  /-- The conversion that beta-reduces the applications of `v` in `tm`. -/
  free_beta (v : Term) : Term → Conv
    | .abs x ty bod => do
      if v == .var x ty then failwith "unchanged" else
      ABS_CONV (free_beta v bod)
    | tm => do
      let (op, args) := strip_comb tm
      if args.isEmpty then failwith "unchanged" else
      if op == v then BETA_CONVS args.length else
      match tm with
      | .comb l r =>
        match ← attempt? (free_beta v l) with
        | some lconv =>
          match ← attempt? (free_beta v r) with
          | some rconv => COMB2_CONV lconv rconv
          | none => RATOR_CONV lconv
        | none => RAND_CONV (free_beta v r)
      | _ => failwith "unchanged"
  /-- The free variables of each theorem are renamed to variables `_vn` that are
  numbered apart from its other variables. -/
  GINST (th : HolM Thm) : HolM Thm := do
    let th ← th
    let fvs := subtract (frees (concl th)) (freesl (hyp th))
    let gvs := genvars (concl th :: hyp th) (fvs.map type_of)
    INST (← zip gvs fvs) th

/-! ### Definitions -/

/-- Derived principle of definition justifying `|- c x1 .. xn = t[x1,..,xn]`.

`pair.ml` replaces it by a version for paired arguments, `HOL.new_definition`.  The files
before that one say `open Drule (new_definition)`. -/
def Drule.new_definition (tm : HolM Term) : HolM Thm := do
  let (avs, bod) := strip_forall (← tm)
  let (l, r) ← withFailure "new_definition: Not an equation" do dest_eq bod
  let (lv, largs) := strip_comb l
  let rtm ← withFailure "new_definition: Non-variable in LHS pattern" do list_mk_abs (largs, r)
  let th1 ← new_basic_definition (mk_eq (lv, rtm))
  let th2 ← rev_itlistM (fun tm th => do
    let ith ← AP_THM th tm
    TRANS ith (BETA_CONV (← rand (concl ith)))) largs th1
  let rvs := largs.filter fun v => !mem v avs
  GENL rvs (GENL avs th2)

end HOL
