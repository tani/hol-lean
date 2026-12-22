/-- Add the statistics of the search to the result or to the message of the failure. -/
def with_stats (x : HolM String) : HolM String := do
  modify fun st => { st with sat_stats := [] }
  let r ← tryCatch x fun s => return "failure " ++ s
  return r ++ " " ++ toString (← get).sat_stats
def smt [BasicConvs] (ths : List (HolM Thm)) (tm : HolM Term) : HolM String := do
  let tm ← tm
  with_stats (sthm (SMT ths tm))
def smtl [BasicConvs] (n : Nat) (ths : List (HolM Thm)) (tm : HolM Term) : HolM String := do
  let tm ← tm
  with_stats (sthm (GEN_SMT n ths tm))
def smtd [BasicConvs] (n : Nat) (ths : List (HolM Thm)) (tm : HolM Term) : HolM String := do
  let d := (← get).smt_depth
  modify fun st => { st with smt_depth := n }
  let r ← smt ths tm
  modify fun st => { st with smt_depth := d }
  return r
def sat (tm : HolM Term) : HolM String := do
  modify fun st => { st with sat_stats := [] }
  let s ← sthm (SAT_RULE tm)
  let l := (← get).sat_stats
  return s ++ if l.isEmpty then "" else " " ++ toString l
def pr (x : HolM (Thm × Thm)) : HolM String := do
  let (a, b) ← x
  return (← string_of_thm a) ++ " ## " ++ (← string_of_thm b)
def genvars : HolM String := do
  let st ← get
  let f (l : List String) := ", ".intercalate (l.mergeSort fun a b => a ≤ b)
  return s!"{st.smt_lemma_index} {", ".intercalate st.smt_interpreted} {f st.smt_simp_heads} # {f st.smt_simp_ops}"
def lemmas : HolM String := do
  return " ## ".intercalate (← (← get).smt_lemmas.mapM fun q => do
    let f (l : List Term) := return "; ".intercalate (← l.mapM fun tm => string_of_term tm)
    return (← stmt q.qthm) ++ " # " ++ (← f q.qpats) ++ " # " ++ (← f q.qfuns))
def seq (a b : HolM String) : HolM String := do return (← a) ++ " ## " ++ (← b)
def simpat (l : List (HolM Term)) : Conv := do SMT_SIMP_AT_CONV (← runAll l)
/-- Theorems kept from one case to another -/
def th (n : String) : HolM Thm := thm n
def save (n : String) (x : HolM Thm) : HolM String := do
  let x ← x
  save_thm n x
  stmt x
def save2 (n : String) (x : HolM (Thm × Thm)) : HolM String := do
  let (a, b) ← x
  save_thm (n ++ "_1") a
  save_thm (n ++ "_2") b
  return (← stmt a) ++ " ## " ++ (← stmt b)
def quotient (ty a b : String) (r : HolM Term) : HolM (Thm × Thm) := define_quotient_type ty (a, b) r
def lift_fn (ty : String) (refl trans : HolM Thm) (n : String) (wth : HolM Thm) : HolM (Thm × Thm) :=
  lift_function (th (ty ++ "_2")) (refl, trans) n wth
def lift_thm (ty : String) (refl sym trans : HolM Thm) (trths : List (HolM Thm)) (x : HolM Thm) :
    HolM Thm :=
  lift_theorem (th (ty ++ "_1"), th (ty ++ "_2")) (refl, sym, trans) trths x
open Compute (EVAL_CONV EVAL_RULE EVAL_TAC RESTR_EVAL_CONV RESTR_EVAL_RULE RESTR_EVAL_TAC lazyfy_thm
  strictify_thm Compset)
instance : BasicConvs := BasicConvs.extend inferInstance "TEST_CONV" (GEN_REWRITE_CONV I [MULT_CLAUSES])
def cbvWith (cs : HolM Compset) : Conv := do
  let cs ← cs
  return fun tm => Compute.CBV_CONV cs tm
def wcbvWith (cs : HolM Compset) : Conv := do
  let cs ← cs
  return fun tm => Compute.WEAK_CBV_CONV cs tm
def cbv (ths : List (HolM Thm)) : Conv := cbvWith (Compute.new_compset ths)
def wcbv (ths : List (HolM Thm)) : Conv := wcbvWith (Compute.new_compset ths)
def boolset (ths : List (HolM Thm)) : HolM Compset := do Compute.add_thms ths (← Compute.bool_compset)
def basicset (ths : List (HolM Thm)) : HolM Compset := do Compute.add_thms ths (← Compute.basic_compset)
def cbvb (ths : List (HolM Thm)) : Conv := cbvWith (boolset ths)
def wcbvb (ths : List (HolM Thm)) : Conv := wcbvWith (boolset ths)
def cbvr (ths : List (HolM Thm)) : Conv := cbvWith (basicset ths)
def wcbvr (ths : List (HolM Thm)) : Conv := wcbvWith (basicset ths)
def skip (c : HolM Term) (n : Nat) (ths : List (HolM Thm)) : HolM Compset := do
  Compute.set_skip (← boolset ths) c (some n)
def cbvs (c : HolM Term) (n : Nat) (ths : List (HolM Thm)) : Conv := cbvWith (skip c n ths)
def wcbvs (c : HolM Term) (n : Nat) (ths : List (HolM Thm)) : Conv := wcbvWith (skip c n ths)
def withconv (c : HolM Term) (n : Nat) (ths : List (HolM Thm)) : Conv :=
  wcbvWith do Compute.add_conv (c, n, "TEST_CONV") (← boolset ths)
def scrubbed (c : HolM Term) (ths ths' : List (HolM Thm)) : Conv :=
  cbvWith do Compute.add_thms ths' (← Compute.scrub_const (← boolset ths) c)
def scrubbed_thms (ths ths' : List (HolM Thm)) : Conv :=
  cbvWith do Compute.scrub_thms ths' (← boolset ths)
def items (cs : HolM Compset) : HolM String := do
  let l := (Compute.listItems (← cs)).filter fun (_, l) => !l.isEmpty
  let l := l.mergeSort fun a b => a.1 ≤ b.1
  return " ## ".intercalate (← l.mapM fun (s, l) => do
    return s ++ ": " ++ " # ".intercalate (← l.mapM fun
      | .conversion _ => return "conversion"
      | .rrules l => sths l))
def boolitems (ths : List (HolM Thm)) : HolM String := items (boolset ths)
def basicitems (ths : List (HolM Thm)) : HolM String := items (basicset ths)
def addfuns (ths : List (HolM Thm)) : HolM String := do Compute.add_funs ths; items Compute.the_compset
def delconsts (l : List (HolM Term)) : HolM String := do Compute.del_consts l; items Compute.the_compset
def delfuns (l : List (HolM Thm)) : HolM String := do Compute.del_funs l; items Compute.the_compset
def order (rep : Term → Term) (lits : List Term) : HolM (List Thm) := do
  let lts := lits.filterMap fun
    | l@(.comb (.comb (.const "<" _) a) b) => some (l, a, b)
    | _ => none
  if lits.any fun l => (find_term? (fun | .const "ODD" _ => true | _ => false) l).isSome then
    failwith "odd" else
  let lt ← hol!`(<)`
  return (← lts.mapM fun (l1, _, b) => mapfilter (fun (l2, c, d) => do
    if rep b != rep c then fail else
    let th ← if b == c then ASSUME l2 else
      EQ_MP (SYM (AP_THM (AP_TERM lt (ASSUME (mk_eq (b, c)))) d)) (ASSUME l2)
    MATCH_MP LT_TRANS (CONJ (ASSUME l1) th)) lts).flatten
instance : BasicConvs := BasicConvs.extend inferInstance "ADD0_CONV" (GEN_REWRITE_CONV I [ADD_0])
instance : BasicConvs := BasicConvs.extendValue inferInstance "is_num"
  fun | .comb (.const "NUMERAL" _) _ => true | _ => false
instance : BasicConvs := BasicConvs.extendTheory inferInstance "order" order
def hooks : HolM String := do
  extend_smt_values "is_num" [("ADD0_CONV", hol!`m + n:num`)]
  extend_smt_theories "order"
  modify fun st => { st with
    smt_interpreted := "<" :: st.smt_interpreted, smt_commutative := "+" :: st.smt_commutative }
  extend_smt_lemmas [LT_REFL, ADD_ASSOC]
  genvars
