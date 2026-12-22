import HOL.Proof.Nums
/-
Definition by primitive recursion and other tools for inductive types: `recursion.ml` of
HOL Light
(John Harrison, University of Cambridge Computer Laboratory; copyright University of
Cambridge 1998, John Harrison 1998-2007; see its LICENSE).
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq

/-! ### Prove existence of recursive function

The inner "raw" version requires exact correspondence with recursion theorem; "canon"
requires the PR argument to come first in the arg list; the outer one is more general. -/

namespace prove_recursive_functions_exist

/-- The body of a clause without its quantifiers. -/
private def specl (cl : Term) : Term := (strip_forall cl).2
/-- For each clause the function and its arguments. -/
private def patterns (tm : Term) : HolM (List (Term × List Term)) :=
  (conjuncts tm).mapM fun cl => return strip_comb (← lhand (specl cl))
private def functions (lpats : List (Term × List Term)) : List Term :=
  itlist (fun p => insert p.1) lpats []
private partial def head (tm : Term) : Term :=
  match tm with
  | .comb f _ => head f
  | _ => tm

def prove_raw_recursive_functions_exist (ax : Thm) (tm : Term) : HolM Thm := do
  let rawcls := conjuncts tm
  let lpats ← patterns tm
  let ufns := functions lpats
  let axth ← SPEC_ALL ax
  let (exvs, axbody) := strip_exists (concl axth)
  let axcls := conjuncts axbody
  -- the name of the constructor in a clause of the axiom
  let f (t : Term) : HolM String := do
    return (← dest_const (head (← rand (← lhand (specl t))))).1
  let table ← axcls.mapM fun t => return (← f t, t)
  let raxs ← lpats.mapM fun (_, args) => do
    assoc (← dest_const (head (← hd args))).1 table
  let axfns ← raxs.mapM fun t => return head (← lhand (specl t))
  let cmp (p q : Term × Term) := (compare_term p.1 q.1).then (compare_term p.2 q.2)
  let fns := setify cmp (axfns.zip (lpats.map (·.1)))
  let urfns := exvs.map fun v => (assoc? v fns).getD v
  let axtm ← list_mk_exists (exvs, ← list_mk_conj raxs)
  let urtm ← list_mk_exists (urfns, tm)
  let insts ← term_match [] axtm urtm
  let ixth ← INSTANTIATE insts axth
  let (ixvs, ixbody) := strip_exists (concl ixth)
  let ixtm ← subst (urfns.zip ixvs) ixbody
  let ixths ← CONJUNCTS (ASSUME ixtm)
  let rixths ← rawcls.mapM fun t => getOrFail "find" (ixths.find? fun th => aconv t (concl th))
  let rixth ← itlistM (fun v th => SIMPLE_EXISTS v th) ufns
    (← end_itlistM (fun a b => CONJ a b) rixths)
  PROVE_HYP ixth (itlistM (fun v th => SIMPLE_CHOOSE v th) urfns rixth)

def canonize (t : Term) : HolM Thm := do
  let (avs, bod) := strip_forall t
  let (l, r) ← dest_eq bod
  let (fn, args) := strip_comb l
  let rarg :: vargs := args | failwith "hd"
  let l' ← mk_comb (fn, rarg)
  let r' ← list_mk_abs (vargs, r)
  let fvs := frees rarg
  let df ← ASSUME (list_mk_forall (fvs, ← mk_eq (l', r')))
  GENL avs (RIGHT_BETAS vargs (SPECL (fvs.map pure) df))

def prove_canon_recursive_functions_exist (ax : Thm) (tm : Term) : HolM Thm := do
  let ths ← (conjuncts tm).mapM canonize
  let atm ← list_mk_conj (← ths.mapM fun th => hd (hyp th))
  let aths ← CONJUNCTS (ASSUME atm)
  let rth ← end_itlistM (fun a b => CONJ a b) (← map2M (fun a th => PROVE_HYP a th) aths ths)
  let eth ← prove_raw_recursive_functions_exist ax atm
  let (evs, _) := strip_exists (concl eth)
  PROVE_HYP eth (itlistM (fun v th => SIMPLE_CHOOSE v th) evs
    (← itlistM (fun v th => SIMPLE_EXISTS v th) evs rth))

/-- Add an assumption that defines the function `fn` by one with the arguments that are
not variables in front, if necessary. -/
def reshuffle (tm : Term) (fn : Term) (args : List Term) (acc : List Thm) : HolM (List Thm) := do
  let (vs, nvs) := args.partition is_var
  let args' := nvs ++ vs
  if args == args' then return acc else
  let cod ← funpowM args.length (fun ty => return (← dest_fun_ty ty).2) (type_of fn)
  let lty := itlist (fun a ty => mk_fun_ty (type_of a) ty) args' cod
  -- The new function variable is fresh for the clauses and for those of the earlier
  -- reshuffles, and the bound ones are distinct from it.
  let fn' :: gvs := genvars (tm :: acc.map concl) (lty :: args.map type_of) | failwith "reshuffle"
  let gvs' ← args'.mapM fun a => assoc a (args.zip gvs)
  let df ← mk_eq (fn, ← list_mk_abs (gvs, ← list_mk_comb (fn', gvs')))
  return (← ASSUME df) :: acc

def scrub_def (t : Term) (th : Thm) : HolM Thm := do
  let (l, r) ← dest_eq t
  MP (INST [(r, l)] (DISCH t th)) (REFL r)

end prove_recursive_functions_exist

open prove_recursive_functions_exist in
def prove_recursive_functions_exist (ax : HolM Thm) (tm : HolM Term) : HolM Thm := do
  let ax ← ax
  let tm ← tm
  let lpats ← patterns tm
  let ufns := functions lpats
  let uxargs ← ufns.mapM fun f => assoc f lpats
  let trths ← itlist2M (reshuffle tm) ufns uxargs []
  let tth ← apply_conv (GEN_REWRITE_CONV REDEPTH_CONV (BETA_THM :: trths.map pure)) tm
  let eth ← prove_canon_recursive_functions_exist ax (← rand (concl tth))
  let (evs, ebod) := strip_exists (concl eth)
  let fth ← itlistM (fun v th => SIMPLE_EXISTS v th) ufns (← EQ_MP (SYM tth) (ASSUME ebod))
  let gth ← itlistM scrub_def (trths.map concl) fth
  PROVE_HYP eth (itlistM (fun v th => SIMPLE_CHOOSE v th) evs gth)

/-! ### Version that defines function(s)

`the_recursive_definitions` is a field of the state. -/

open prove_recursive_functions_exist in
def new_recursive_definition (ax : HolM Thm) (tm : HolM Term) : HolM Thm := do
  let ax ← ax
  let tm ← tm
  let redefinition : HolM Thm := do
    let cl := specl (← hd (conjuncts tm))
    if !is_const (head (← lhand cl)) then fail else
    let th ← tryfind (fun th => do
      let th' ← apply_conv (PART_MATCH pure (pure th)) tm
      discard <| apply_conv (PART_MATCH pure (pure th')) (concl th)
      return th') (← get).the_recursive_definitions
    warn true "Benign redefinition of recursive function"
    return th
  tryCatch redefinition fun _ => do
    let rawcls := conjuncts tm
    let ufns := functions (← patterns tm)
    let fvs := rawcls.map fun t => subtract (frees t) ufns
    let gcls ← map2M (fun vs cl => list_mk_forall (vs, cl)) fvs rawcls
    let eth ← prove_recursive_functions_exist ax (list_mk_conj gcls)
    let (evs, _) := strip_exists (concl eth)
    let dth ← new_specification (← evs.mapM fun v => return (← dest_var v).1) eth
    let dths ← map2M (fun vs th => SPECL (vs.map pure) th) fvs (← CONJUNCTS dth)
    let th ← end_itlistM (fun a b => CONJ a b) dths
    modify fun st => { st with
      the_recursive_definitions := th :: st.the_recursive_definitions }
    return th

end HOL
