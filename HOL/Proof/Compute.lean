import HOL.Proof.Pair
/-
Call-by-value reduction of terms similar to ML computation: `compute.ml` of HOL Light,
translated from computeLib of HOL4 (Alexey Solovyev 2018, Bruno Barras 2000, distributed under
the same license as HOL Light).

Upstream's `compset` is a mutable table.  Here a `Compset` is a value: the functions that
change one return the new one.  Conversions in it are given by names, as for
`extend_basic_convs`.  The global one is a field of the state, and `save_compset` keeps
others there under names, so that they are not computed for each use.
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq
namespace Compute

def RIGHT_BETA (th : Thm) : HolM Thm :=
  withFailure "RIGHT_BETA" do TRANS th (apply_conv BETA_CONV (rhs (concl th)))

def RIGHT_ETA (thm : Thm) : HolM Thm :=
  withFailure "RIGHT_ETA" do TRANS thm (apply_conv ETA_CONV (rhs (concl thm)))

partial def BODY_CONJUNCTS (th : Thm) : HolM (List Thm) := do
  if is_forall (concl th) then BODY_CONJUNCTS (← SPEC_ALL th)
  else if is_conj (concl th) then
    return (← BODY_CONJUNCTS (← CONJUNCT1 th)) ++ (← BODY_CONJUNCTS (← CONJUNCT2 th))
  else return [th]

def try_eta (thm : Thm) : HolM Thm := do return (← attempt? (RIGHT_ETA thm)).getD thm

/-! ### Conversions between `|- (c t_1 .. t_n x) = M` and `|- (c t_1 .. t_n) = \x. M` -/

def FUNIFY (thm : Thm) : HolM Thm := withFailure "FUNIFY" do
  let x ← rand (← lhs (concl thm))
  CONV_RULE (RATOR_CONV (RAND_CONV (CHANGED_CONV (PURE_REWRITE_CONV [ETA_AX])))) (ABS x thm)

/-- In this direction, we must avoid choosing an `x` that appears free in `t_1..t_n`. -/
def UNFUNIFY (thm : Thm) : HolM Thm := withFailure "UNFUNIFY" do
  let (l, r) ← dest_eq (concl thm)
  let x := variant (frees l) (← dest_abs r).1
  CONV_RULE (RAND_CONV BETA_CONV) (AP_THM thm x)

partial def repeat_on_conj (f : Thm → HolM Thm) (thm : Thm) : HolM Thm := do
  let rec iter (th : Thm) : HolM Thm := do
    match ← attempt? (f th) with
    | some th' => iter th'
    | none => return th
  end_itlistM (fun a b => CONJ a b) (← (← BODY_CONJUNCTS thm).mapM iter)

def lazyfy_thm (th : HolM Thm) : HolM Thm := do repeat_on_conj FUNIFY (← th)
def strictify_thm (th : HolM Thm) : HolM Thm := do repeat_on_conj UNFUNIFY (← th)

/-- Ensures a theorem is an equality. -/
def eq_intro (thm : Thm) : HolM Thm :=
  if is_eq (concl thm) then return thm
  else if is_neg (concl thm) then EQF_INTRO thm
  else EQT_INTRO thm

/-! ### Rewrites -/

/-- Checking that a given thm is a reduction rule we can handle, `(c p1...pn) = rhs` with
`p1...pn` either a const applied to patterns or a free variable: the variables, the
constant and the patterns. -/
def check_arg_form (trm : Term) : HolM (List Term × Term × List Pattern) := do
  let rec chk (t : Term) (stk : List Pattern) (free : List Term) :
      HolM (List Term × Pattern) := do
    match t with
    | .comb rator rand =>
      let (free', pat1) ← chk rand [] free
      chk rator (pat1 :: stk) free'
    | .var x _ =>
      if stk.isEmpty then
        let newi := free.length
        match free.findIdx? (· == t) with
        | some i => return (free, .pvar (newi - i - 1))
        | none => return (t :: free, .pvar newi)
      else failwith ("check_arg_form: " ++ x ++ " occurs as a variable on lhs")
    | .const .. => return (free, .papp t stk.reverse)
    | .abs .. =>
      failwith ("check_arg_form: lambda abstraction not allowed on lhs: `"
        ++ (← string_of_term trm) ++ "`")
  match ← chk trm [] [] with
  | (fv, .papp head args) => return (fv.reverse, head, args)
  | _ => failwith "check_arg_form: ill-formed lhs"

/-- Type variable instantiation in a `DTerm`. -/
partial def inst_type_dterm (tysub : TyInst) (t : DTerm) : DTerm :=
  let rec go : DTerm → DTerm
    | .cst c db => .cst (inst tysub c) db
    | .app h l => .app (go h) (l.map go)
    | .abs v => .abs (go v)
    | v => v
  if tysub.isEmpty then t else go t

def add_in_db (n : Nat) (cst : Term) (act : Action) (db : Db) : Db :=
  match n, act, db with
  | n, _, .endDb => n.repeat .needArg (.try_ cst act .endDb)
  | 0, .rewrite nrws, .try_ hcst rw@(.rewrite rws) tail =>
    if cst == hcst then .try_ hcst (.rewrite (nrws ++ rws)) tail
    else .try_ hcst rw (add_in_db 0 cst act tail)
  | n, _, .try_ hcst rws tail => .try_ hcst rws (add_in_db n cst act tail)
  | 0, _, db => .try_ cst act db
  | n + 1, _, .needArg tail => .needArg (add_in_db n cst act tail)

/-- The number for the rewrites of a constant, which is added if it is new. -/
def assoc_clause (rws : Compset) (cst : String) : Compset × Nat :=
  match rws.names[cst]? with
  | some i => (rws, i)
  | none =>
    let i := rws.dbs.size
    ({ names := rws.names.insert cst i, dbs := rws.dbs.push (.endDb, none) }, i)

def add_in_db_upd (rws : Compset) (name : String) (arity : Nat) (hcst : Term) (act : Action) :
    Compset :=
  let (rws, i) := assoc_clause rws name
  { rws with dbs := rws.dbs.modify i fun (db, sk) => (add_in_db arity hcst act db, sk) }

def scrub_const (rws : Compset) (c : HolM Term) : HolM Compset := do
  return { rws with names := rws.names.erase (← dest_const (← c)).1 }

/-- Translate a term, with `f` giving the numbers of constants. -/
@[specialize] def from_term {σ : Type} (f : σ → String → σ × Option Nat) (env : List Term)
    (t : Term) (s : σ) : DTerm × σ :=
  match t with
  | .var .. => ((env.findIdx? (· == t)).elim .fv .bv, s)
  | .const name _ => let (s, i) := f s name; (.cst t i, s)
  | .comb rator rand =>
    let (dr, s) := from_term f env rator s
    let (da, s) := from_term f env rand s
    (match dr with
      | .app a l => .app a (da :: l)
      | t => .app t [da], s)
  | .abs x ty body => let (b, s) := from_term f (.var x ty :: env) body s; (.abs b, s)

/-- Translate a term that is to be reduced. -/
def translate (rws : Compset) (t : Term) : DTerm :=
  (from_term (fun (_ : Unit) name => ((), rws.names[name]?)) [] t ()).1

def mk_rewrite (rws : Compset) (eq_thm : Thm) : HolM (Rewrite × Compset) := do
  let (lhs, rhs) ← dest_eq (concl eq_thm)
  let (fv, cst, pats) ← check_arg_form lhs
  let gen_thm ← itlistM (fun v th => GEN v th) fv eq_thm
  let (rhsc, rws) := from_term
    (fun s name => let (s, i) := assoc_clause s name; (s, some i)) fv.reverse rhs rws
  return ({ cst, lhs := pats, rhs := rhsc, npv := fv.length, thm := gen_thm }, rws)

def unsuitable (th : Thm) : HolM Bool := do
  let (l, r) ← dest_eq (concl th)
  can (term_match [] l r)

def enter_thm (rws : Compset) (thm0 : Thm) : HolM Compset := do
  let thm ← eq_intro thm0
  if ← unsuitable thm then return rws else
  let (rw, rws) ← mk_rewrite rws thm
  let (name, _) ← dest_const rw.cst
  return add_in_db_upd rws name rw.lhs.length rw.cst (.rewrite [rw])

def add_thms (lthm : List (HolM Thm)) (rws : Compset) : HolM Compset := do
  (← runAll lthm).foldlM (init := rws) fun rws th => do
    (← BODY_CONJUNCTS th).foldlM enter_thm rws

def new_compset (lthm : List (HolM Thm)) : HolM Compset := do
  add_thms lthm (← add_thms [REFL_CLAUSE] {})

def scrub_thms (lthm : List (HolM Thm)) (rws : Compset) : HolM Compset := do
  let clist ← (← runAll lthm).mapM fun th => do
    let th ← hd (← BODY_CONJUNCTS th)
    return (strip_comb (← lhs (strip_forall (concl th)).2)).1
  clist.foldlM (fun rws c => scrub_const rws (return c)) rws

/-! ### Support for analysis of compsets -/

inductive Transform where
  /-- a conversion, by its name -/
  | conversion (name : String)
  | rrules (ths : List Thm)

/-- The "attachments" for each element of the compset, in the order in which the constants
were added (upstream: in the order of a hash table, and with the constants of all terms
reduced so far). -/
def listItems (rws : Compset) : List (String × List Transform) :=
  let l := rws.names.toList.mergeSort fun a b => a.2 ≤ b.2
  l.map fun (s, i) => (s, actions rws.dbs[i]!.1)
where
  actions : Db → List Transform
    | .endDb => []
    | .needArg db => actions db
    | .try_ _ (.rewrite rws) tail => .rrules (rws.map (·.thm)) :: actions tail
    | .try_ _ (.conv name) tail => .conversion name :: actions tail

/-! ### The first order matching functions

We do not consider general non-linear patterns.  In these, `none` is upstream's exception
`No_match`. -/

/-- The terms for the pattern variables, and types for the type variables -/
abbrev Bindings := Array (Option (Term × Fterm)) × TyInst

mutual
def match_list (bds : Bindings) : List Pattern → List (Term × Fterm) → Option Bindings
  | pat :: pats, arg :: args => do match_list (← match_solve bds pat arg) pats args
  | [], [] => some bds
  | _, _ => none
def match_solve (bds : Bindings) : Pattern → Term × Fterm → Option Bindings
  -- We do not need to match types, because pattern variables appear as argument of a
  -- constant which has already been matched successfully.
  | .pvar var, arg =>
    match bds.1[var]! with
    | some (tm, _) => if aconv tm arg.1 then some bds else none
    | none => some (bds.1.set! var (some arg), bds.2)
  | .papp (.const name ty) pargs, (_, .const (.const name' ty') args _ _) =>
    if pargs.length = args.length && name == name' then do
      match_list (bds.1, ← type_match? ty ty' bds.2) pargs args
    else none
  | _, _ => none
end

/-- Try a sequence of rewrite rules. -/
def try_rwn (ibds : TyInst) (lt : List (Term × Fterm)) : List Rewrite → Option (Rewrite × Bindings)
  | [] => none
  | rw :: rwn =>
    match match_list (Array.replicate rw.npv none, ibds) rw.lhs lt with
    | some b => some (rw, b)
    | none => try_rwn ibds lt rwn

/-! ### Instantiating the rule according to the output of the matching -/

/-- `Dead_code` of upstream -/
private def dead {α : Type} (s : String) : HolM α := failwith ("Dead_code " ++ s)

def mk_clos (rws : Compset) (env : List Fterm) (t : DTerm) : Fterm :=
  match t with
  | .cst hc (some i) => let (db, b) := rws.dbs[i]!; .const hc [] db b
  | .cst hc none => .const hc [] .endDb none
  | .bv i => env[i]!
  | .fv => .neutr
  | _ => .clos env t

def inst_rw (rws : Compset) (th : Thm) (monitoring : Bool) (rule : Rewrite) (b : Bindings) :
    HolM (Thm × Fterm) := do
  let (bds, tysub) := b
  let tirhs := inst_type_dterm tysub rule.rhs
  let tithm ← INST_TYPE tysub rule.thm
  let (spec_thm, venv) ← bds.foldlM (init := (tithm, [])) fun (thm, lv) b => do
    match b with
    | some (tm, v) => return (← SPEC tm thm, v :: lv)
    | none => dead "inst_rw"
  if monitoring then report (← string_of_term (concl spec_thm))
  return (← TRANS th spec_thm, mk_clos rws venv tirhs)

/-- Is the constant one of those with these names? -/
def OR (l : List String) (tm : Term) : Bool := match tm with
  | .const c _ => l.elem c
  | _ => false

/-- The arguments of the functions below that do not change -/
structure Ctx where
  rws : Compset
  basic : BasicConvs
  monitoring : Option (List String)
  stoppers : Option (List String)

/-- Reducing a constant: whether it could be, and the result -/
def reduce_cst (c : Ctx) (th : Thm) (head : Term) (args : List (Term × Fterm)) (rws : Db)
    (skip : Option Nat) : HolM (Bool × Thm × Fterm) := do
  match rws with
  | .try_ hcst (.rewrite rls) tail =>
    let r? ←
      if c.stoppers.any (OR · head) then pure none else
      match ← attempt? (term_match [] hcst head) with
      | none => pure none
      | some i => pure (try_rwn i.2.2 args rls)
    match r? with
    | some (rule, b) => return (true, ← inst_rw c.rws th (c.monitoring.any (OR · head)) rule b)
    | none => reduce_cst c th head args tail skip
  | .try_ _ (.conv name) tail =>
    let r? ← attempt? do
      let some conv := c.basic.find? name | failwith s!"no conversion {name}"
      let thm ← (← conv) (← rand (concl th))
      let r ← rhs (concl thm)
      return (← TRANS th thm, mk_clos c.rws [] (translate c.rws r))
    match r? with
    | some p => return (true, p)
    | none => reduce_cst c th head args tail skip
  | _ => return (false, th, .const head args rws skip)

/-! ### Reduction

The context of a term being reduced is a stack.  Where upstream has functions that rebuild
the theorem from those for the parts of a term, the entries have the theorem `|- M = a b` or
`|- M = \x. b` to which the parts belong. -/

inductive Stack where
  | top
  /-- the theorem for the combination, and the argument, still to be reduced -/
  | rator (base thb : Thm) (cl : Fterm) (stk : Stack)
  /-- The theorem for the combination, and the other part, which is the function; or if
  `skipped` the argument, that is to stay as it is.  `strong` tells whether the present part
  is to be strongly reduced. -/
  | rand (base : Thm) (skipped strong : Bool) (th : Thm) (cl : Fterm) (stk : Stack)
  /-- the theorem for the abstraction, and the bound variable -/
  | abs (base : Thm) (bvar : Term) (stk : Stack)

private def mka (base th1 th2 : Thm) : HolM Thm := do TRANS base (MK_COMB (th1, th2))
private def mkRand (base : Thm) (skipped : Bool) (th thb : Thm) : HolM Thm :=
  if skipped then mka base thb th else mka base th thb
private def mkl (base : Thm) (bvar : Term) (th : Thm) : HolM Thm := do
  try_eta (← TRANS base (ABS bvar th))

/-- The theorem for a combination, split: `|- a = a` and `|- b = b` -/
private def MK_comb (th : Thm) : HolM (Thm × Thm) := do
  let (rator, rand) ← dest_comb (← rhs (concl th))
  return (← REFL rator, ← REFL rand)

def stack_out (th : Thm) : Stack → HolM Thm
  | .top => return th
  | .rator base thb _ ctx => do stack_out (← mka base th thb) ctx
  | .rand base sk _ tha _ ctx => do stack_out (← mkRand base sk tha th) ctx
  | .abs base v ctx => do stack_out (← mkl base v th) ctx

def is_skip : Fterm → Bool
  | .const _ args _ (some n) => n ≤ args.length
  | _ => false

mutual
/-- Put the closure `cl` (useful information about the rhs of `th`) in head normal form (weak
reduction).  It returns either a closure which term is an abstraction, in a context other
than `rator`, a variable applied to strongly reduced arguments, or a constant applied to
weakly reduced arguments which does not match any rewriting rule.
- Substitution is propagated through applications.
- If the rhs is an abstraction and there is one arg on the stack, this means we found a beta
  redex.
- For an applied constant, we look for a rewrite matching it.  If we found one, then we apply
  the instantiated rule, and go on.  Otherwise, we try to rebuild the thm.
- For an already strongly normalized term or an unapplied abstraction, we try to rebuild the
  thm. -/
partial def cbv_wk (c : Ctx) (th : Thm) (cl : Fterm) (stk : Stack) : HolM (Thm × Fterm × Stack) := do
  match cl, stk with
  | .clos env (.app a args), stk =>
    let (tha, stka) ← args.foldlM (init := (th, stk)) fun (th, stk) arg => do
      let (tha, thb) ← MK_comb th
      return (tha, .rator th thb (mk_clos c.rws env arg) stk)
    cbv_wk c tha (mk_clos c.rws env a) stka
  | .clos env (.abs body), .rator base thb cl s' =>
    cbv_wk c (← RIGHT_BETA (← mka base th thb)) (mk_clos c.rws (cl :: env) body) s'
  | .const head args rws skip, stk =>
    let (reduced, th, cl) ← reduce_cst c th head args rws skip
    if reduced then cbv_wk c th cl stk else cbv_up c th cl stk
  | cl, stk => cbv_up c th cl stk

/-- Tries to rebuild the thm, knowing that the closure has been weakly normalized, until it
finds term still to reduce, or if a strong reduction may be required.
- If we are done with a rator, we start reducing the rand.
- If we are done with the rand of a const, we rebuild the application and look if it created
  a redex.
- An application to a `neutr` can be rebuilt only if the argument has been strongly reduced,
  which we now for sure only if itself is a `neutr`. -/
partial def cbv_up (c : Ctx) (th : Thm) (cl : Fterm) (stk : Stack) : HolM (Thm × Fterm × Stack) := do
  match cl, stk with
  | cl, .rator base thb cl' ctx =>
    let stk' := .rand base false false th cl ctx
    if is_skip cl then cbv_up c thb cl' stk' else cbv_wk c thb cl' stk'
  | v, .rand base sk false tha (.const head args rws skip) stk =>
    let arg := (← rand (concl th), v)
    let rws ← match rws with
      | .needArg tail => pure tail
      | .endDb => pure .endDb
      | .try_ .. => dead "comb_ct: yet rules to try"
    cbv_wk c (← mkRand base sk tha th) (.const head (arg :: args) rws skip) stk
  | .neutr, .rand base sk false tha .neutr stk =>
    cbv_up c (← mkRand base sk tha th) .neutr stk
  | cl, stk => return (th, cl, stk)
end

def partition_skip (skip : Option Nat) (args : List (Term × Fterm)) :
    List (Term × Fterm) × List (Term × Fterm) :=
  match skip with
  | some n => if n ≤ args.length then args.splitAt (args.length - n) else ([], args)
  | none => ([], args)

mutual
/-- Continues the reduction of a term in head normal form under abstractions, and in the
arguments of non reduced constant.  Precondition: the closure should be the output of
`cbv_wk`. -/
partial def strong (c : Ctx) (th : Thm) (cl : Fterm) (stk : Stack) : HolM Thm := do
  match cl with
  | .clos env (.abs t) =>
    let (bvar, bod) ← dest_abs (← rhs (concl th))
    let (th, cl, stk) ← cbv_wk c (← REFL bod) (mk_clos c.rws (.neutr :: env) t) (.abs th bvar stk)
    strong c th cl stk
  | .clos .. => dead "strong"
  | .const _ args _ skip =>
    let (argssk, argsrd) := partition_skip skip args
    let (th, stk) ← argssk.foldlM (init := (th, stk)) fun (th, stk) arg => do
      let (tha, thb) ← MK_comb th
      return (tha, .rand th true true thb arg.2 stk)
    let (th, stk) ← argsrd.foldlM (init := (th, stk)) fun (th, stk) arg => do
      let (tha, thb) ← MK_comb th
      return (tha, .rator th thb arg.2 stk)
    strong_up c th stk
  | .neutr => strong_up c th stk

partial def strong_up (c : Ctx) (th : Thm) (stk : Stack) : HolM Thm := do
  match stk with
  | .top => return th
  | .rand base sk false tha .neutr ctx =>
    let (th, cl, stk) ← cbv_wk c (← mkRand base sk tha th) .neutr ctx
    strong c th cl stk
  | .rand _ _ false _ _ _ => dead "strong_up"
  | .rator base thb cl ctx =>
    let (th, cl, stk) ← cbv_wk c thb cl (.rand base false true th .neutr ctx)
    strong c th cl stk
  | .rand base sk true tha _ ctx => strong_up c (← mkRand base sk tha th) ctx
  | .abs base v ctx => strong_up c (← mkl base v th) ctx
end

private def start [b : BasicConvs] (rws : Compset) (t : Term) : HolM (Ctx × Thm × Fterm × Stack) := do
  let st ← get
  let c : Ctx :=
    { rws, basic := b, monitoring := st.compute_monitoring, stoppers := st.compute_stoppers }
  return (c, ← cbv_wk c (← REFL t) (mk_clos rws [] (translate rws t)) .top)

/-- The full normalization of a term, using the given rewrites. -/
def CBV_CONV [BasicConvs] (rws : Compset) : TermConv := fun t => do
  let (c, th, cl, stk) ← start rws t
  strong c th cl stk

/-- The same as `CBV_CONV` except that it does not reduce under abstractions, and reduces
weakly the arguments of constants. -/
def WEAK_CBV_CONV [BasicConvs] (rws : Compset) : TermConv := fun t => do
  let (_, th, _, stk) ← start rws t
  stack_out th stk

/-- Add a conversion, by its name in the current instance of `BasicConvs`, for a constant
applied to the given number of arguments. -/
def add_conv [BasicConvs] : HolM Term × Nat × String → Compset → HolM Compset
  | (cst, arity, name), rws => do
    let cst ← cst
    check_conv name
    return add_in_db_upd rws (← dest_const cst).1 arity cst (.conv name)

def set_skip (rws : Compset) (c : HolM Term) (opt : Option Nat) : HolM Compset :=
  withFailure "set_skip" do
    let (rws, i) := assoc_clause rws (← dest_const (← c)).1
    return { rws with dbs := rws.dbs.modify i fun (db, _) => (db, opt) }

/-! ### Support for a global compset -/

def bool_compset : HolM Compset := do
  let base ← new_compset (strictify_thm LET_DEF ::
    [COND_CLAUSES, COND_ID, NOT_CLAUSES,
     AND_CLAUSES, OR_CLAUSES, IMP_CLAUSES, EQ_CLAUSES].map lazyfy_thm)
  -- Invoke set_skip again with last parameter set to some 1 to stop CBV_CONV looking at
  -- conditionals' branches before the guard is fully true or false
  set_skip base hol!`COND: bool -> A -> A -> A` none

instance : BasicConvs := BasicConvs.extend inferInstance "let_CONV" let_CONV

def basic_compset [BasicConvs] : HolM Compset := do
  let basic_rws0 ← basic_rewrites
  -- Remove rewrite rules that cause the "lambda abstraction not allowed in lhs" error.
  let lhs_lambda_rules ← runAll ([SELECT_REFL, FORALL_SIMP, EXISTS_SIMP].map fun th => SPEC_ALL th)
  let basic_rws := basic_rws0.filter fun th =>
    !lhs_lambda_rules.any fun th' => concl th == concl th' && hyp th == hyp th'
  let cs ← new_compset (basic_rws.map fun th => lazyfy_thm (return th))
  let cs ← (← basic_convs).foldlM (init := cs) fun cs (name, pat) =>
    let (cst, args) := strip_comb pat
    add_conv (return cst, args.length, name) cs
  let cs ← add_conv (hol!`LET:(A->B)->A->B`, 2, "let_CONV") cs
  set_skip cs hol!`COND: bool -> A -> A -> A` none

def the_compset : HolM Compset := return (← get).the_compset
def set_the_compset (cs : Compset) : HolM Unit := modify fun st => { st with the_compset := cs }

hol_step do set_the_compset (← bool_compset)

/-- Keep a compset in the state, under a name. -/
def save_compset (name : String) (cs : HolM Compset) : HolM Unit := do
  let cs ← cs
  modify fun st => { st with compsets := (name, cs) :: st.compsets.filter (·.1 != name) }
def saved_compset (name : String) : HolM Compset := do
  match (← get).compsets.lookup name with
  | some cs => return cs
  | none => failwith s!"there is no compset {name}"

def add_funs (lthm : List (HolM Thm)) : HolM Unit := do
  set_the_compset (← add_thms lthm (← the_compset))
def add_convs [BasicConvs] (l : List (HolM Term × Nat × String)) : HolM Unit := do
  set_the_compset (← l.foldlM (fun cs c => add_conv c cs) (← the_compset))

def del_consts (l : List (HolM Term)) : HolM Unit := do
  set_the_compset (← l.foldlM scrub_const (← the_compset))
def del_funs (lthm : List (HolM Thm)) : HolM Unit := do
  set_the_compset (← scrub_thms lthm (← the_compset))

def EVAL_CONV [BasicConvs] : TermConv := fun tm => do CBV_CONV (← the_compset) tm
def EVAL_RULE [BasicConvs] (th : HolM Thm) : HolM Thm := CONV_RULE EVAL_CONV th
def EVAL_TAC [BasicConvs] : Tactic := CONV_TAC EVAL_CONV

/-- The constants in the list are not reduced by rewrites. -/
def RESTR_EVAL_CONV [BasicConvs] (clist : List (HolM Term)) : TermConv := fun tm => do
  let names ← (← runAll clist).mapM fun c => return (← dest_const c).1
  let old := (← get).compute_stoppers
  modify fun st => { st with compute_stoppers := some names }
  let restore := modify fun st => { st with compute_stoppers := old }
  let th ← tryCatch (EVAL_CONV tm) fun e => do
    restore
    throw e
  restore
  return th
def RESTR_EVAL_TAC [BasicConvs] (clist : List (HolM Term)) : Tactic :=
  CONV_TAC (RESTR_EVAL_CONV clist)
def RESTR_EVAL_RULE [BasicConvs] (clist : List (HolM Term)) (th : HolM Thm) : HolM Thm :=
  CONV_RULE (RESTR_EVAL_CONV clist) th

end Compute

hol_load loadCompute

end HOL
