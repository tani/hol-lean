import HOL.Proof.Firstorder
import HOL.Proof.Metis.Resolution
/-
Metis first-order theorem proving derived rule/tactic for HOL Light.  This is the second part
of `metis.ml` of HOL Light, the integration of the prover with HOL and the reconstruction of
its proofs, written by Michael Faerber and Cezary Kaliszyk (copyright Joe Hurd 2001, Joe
Leslie-Hurd 2004, Michael Faerber and Cezary Kaliszyk 2014-2018; distributed under the same
license as HOL Light).  The prover itself is in the directory `Metis`.

The search makes the same inferences in the same order as upstream.  The references `metisverb`
and `split_limit` and the counters of the prover are fields of `HolState`.  The assertions of
upstream are failures here.
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq
open Metis_prover (Literal Name)

namespace Metis_mapping
open Metis_prover

/-! ### Preterms (module `Preterm`) -/

def mk_negp (pt : Preterm) : Preterm := .Combp (preterm_of_term (.const "~" (.fn .bool .bool))) pt
def mk_eqp (ps pt : Preterm) : Preterm := .Combp (.Combp (.Constp "=" dpty) ps) pt
private def bool2 : Ty := .fn .bool (.fn .bool .bool)
def mk_conjp (ps pt : Preterm) : Preterm :=
  .Combp (.Combp (preterm_of_term (.const "/\\" bool2)) ps) pt
def mk_disjp (ps pt : Preterm) : Preterm :=
  .Combp (.Combp (preterm_of_term (.const "\\/" bool2)) ps) pt
def list_mk_combp (h : Preterm) (t : List Preterm) : Preterm := t.foldl .Combp h
/-- As upstream, the first preterm comes last. -/
def list_mk_disjp : List Preterm → Preterm
  | [] => preterm_of_term (.const "F" .bool)
  | h :: t => itlist mk_disjp t h

/-- Typechecking a preterm with constants fails, therefore we convert constants to variables
before type checking.  Type checking converts the variables back to the corresponding
constants. -/
def unconst_preterm : Preterm → HolM Preterm
  | .Varp s pty | .Constp s pty => return .Varp s pty
  | .Combp l r => return .Combp (← unconst_preterm l) (← unconst_preterm r)
  | .Typing ptm pty => return .Typing (← unconst_preterm ptm) pty
  | .Absp .. => failwith "unconst_preterm"
def env_of_preterm : Preterm → HolM (List (String × Pretype))
  | .Varp s pty => return [(s, pty)]
  | .Constp .. => return []
  | .Combp l r => return (← env_of_preterm l) ++ (← env_of_preterm r)
  | .Typing ptm _ => env_of_preterm ptm
  | .Absp .. => failwith "env_of_preterm"
def env_of_th (th : Thm) : HolM (List (String × Pretype)) :=
  env_of_preterm (preterm_of_term (concl th))
def env_of_ths (ths : List Thm) : HolM (List (String × Pretype)) :=
  return (← ths.mapM env_of_th).flatten

/-! ### From terms of Metis to HOL

The names of constants are their codes. -/

def hol_of_const (codes : Meson.Codes) (f : Name) : HolM Term := do
  Meson.hol_of_const codes (← getOrFail "int_of_string" f.toNat?)
def «prefix» (s : String) : String := "__" ++ s

section
variable (codes : Meson.Codes)

partial def preterm_of_fol_term : Metis_prover.Term → HolM Preterm
  | .Var x => return .Varp («prefix» x) dpty
  | .Fn f args => do
    let pf := preterm_of_term (← hol_of_const codes f)
    return list_mk_combp pf (← args.mapM preterm_of_fol_term)
def preterm_of_predicate (p : Name) : HolM Preterm :=
  if p == "=" then return .Constp "=" dpty else return preterm_of_term (← hol_of_const codes p)
def preterm_of_atom (atm : Atom) : HolM Preterm := do
  let pp ← preterm_of_predicate codes atm.1
  let pargs ← atm.2.mapM (preterm_of_fol_term codes)
  return .Typing (list_mk_combp pp pargs) (pretype_of_type .bool)
def preterm_of_literal (lit : Literal) : HolM Preterm := do
  let pat ← preterm_of_atom codes lit.2
  return if lit.1 then pat else mk_negp pat
def preterm_of_eq (s t : Metis_prover.Term) : HolM Preterm := do
  return mk_eqp (← preterm_of_fol_term codes s) (← preterm_of_fol_term codes t)

abbrev Env := List (String × Pretype)

def typecheck (env : Env) (ptm : Preterm) : HolM Term := do
  term_of_preterm (← retypecheck env (← unconst_preterm ptm))
def typecheckl (env : Env) : List Preterm → HolM (List Term)
  | [] => return []
  | xs => return disjuncts (← typecheck env (list_mk_disjp xs))

def hol_of_term (env : Env) (tm : Metis_prover.Term) : HolM Term := do
  typecheck env (← preterm_of_fol_term codes tm)
def hol_of_atom (env : Env) (atm : Atom) : HolM Term := do
  typecheck env (← preterm_of_atom codes atm)
def hol_of_literal (env : Env) (lit : Literal) : HolM Term := do
  typecheck env (← preterm_of_literal codes lit)
def hol_of_clause (env : Env) (cl : List Literal) : HolM Term := do
  typecheck env (list_mk_disjp (← cl.mapM (preterm_of_literal codes)))
def hol_of_substitution (env : Env) (l : List (Metis_prover.Term × Metis_prover.Term)) :
    HolM (List (Term × Term)) := do
  (← typecheckl env (← l.mapM fun (s, t) => preterm_of_eq codes s t)).mapM dest_eq
end

end Metis_mapping

namespace Metis_path

/-- The term `f 1 2 3` is encoded in HOL Light as follows:
```
         @
        / \
       @  3
      / \
     @  2
    / \
   f  1
``` -/
def hol_of_term_path : Metis_prover.Term → Metis_prover.Term.Path → HolM (Metis_prover.Term × String)
  | tm, [] => return (tm, "")
  | .Fn _ args, i :: is => do
    let arg ← getOrFail "hol_of_term_path" args[i]?
    let (tm', path') ← hol_of_term_path arg is
    return (tm', "".pushn 'l' (args.length - i - 1) ++ "r" ++ path')
  | .Var _, _ :: _ => failwith "hol_of_term_path"
def hol_of_atom_path (atm : Metis_prover.Atom) : Metis_prover.Term.Path → HolM (Metis_prover.Term × String) :=
  hol_of_term_path (.Fn atm.1 atm.2)
def hol_of_literal_path (lit : Literal) (path : Metis_prover.Term.Path) :
    HolM (Metis_prover.Term × String) := do
  let (s, path) ← hol_of_atom_path lit.2 path
  return (s, if lit.1 then path else "r" ++ path)

end Metis_path

namespace Metis_unify

/-- The exception `Unify` is `none`; a failure passes through the matching of clauses. -/
abbrev UnifyM := OptionT HolM

abbrev Inst := List (Name × Term)

private def failure' {α : Type} (s : String) : UnifyM α := liftM (m := HolM) (failwith s)

/-- `itlist2`: from the last elements to the first -/
private def args {α β : Type} (f : α → β → Inst → UnifyM Inst) (l1 : List α) (l2 : List β) (m : Inst) :
    UnifyM Inst :=
  if l1.length ≠ l2.length then failure' "itlist2"
  else (l1.zip l2).foldrM (fun (a, b) m => f a b m) m

/-- Matching of a first-order term with a HOL term; the variables `vars` are constants. -/
partial def unify_fo_ho_term (codes : Meson.Codes) (vars : List Term) (fat : Metis_prover.Term)
    (tm : Term) (m : Inst) : UnifyM Inst := do
  match fat with
  | .Var v => match m.lookup v with
    | some tm' => if tm == tm' then return m else failure
    | none => if is_var tm && !mem tm vars then return (v, tm) :: m else failure
  | .Fn f fargs =>
    let (hf, hargs) := strip_comb tm
    unless is_const hf || is_var hf do failure' "unify_fo_ho_term"
    if hf == (← liftM (Metis_mapping.hol_of_const codes f)) then
      args (unify_fo_ho_term codes vars) fargs hargs m
    else failure
def unify_fo_ho_atom (codes : Meson.Codes) (vars : List Term) (atm : Metis_prover.Atom) (htm : Term)
    (m : Inst) : UnifyM Inst := do
  let (p, fargs) := atm
  if p == "=" then
    let r : Option (Option Inst) ← liftM (m := HolM) (attempt? do
      let (hl, hr) ← dest_eq htm
      (args (unify_fo_ho_term codes vars) fargs [hl, hr] m).run)
    match r with
    | some (some m) => return m
    | _ => failure
  else unify_fo_ho_term codes vars (.Fn p fargs) htm m
def unify_fo_ho_literal (codes : Meson.Codes) (vars : List Term) (lit : Literal) (htm : Term)
    (m : Inst) : UnifyM Inst := do
  if lit.1 then unify_fo_ho_atom codes vars lit.2 htm m else
  match htm with
  | .comb (.const "~" _) htm' => unify_fo_ho_atom codes vars lit.2 htm' m
  | _ => failure

end Metis_unify

hol_thm Metis_rules.RESOLVE_1 := TAUT hol!`!a. a ==> ~a ==> F`
hol_thm Metis_rules.RESOLVE_2L := TAUT hol!`!a b. a \/ b ==> ~a ==> b`
hol_thm Metis_rules.RESOLVE_2R := TAUT hol!`!a c. a ==> ~a \/ c ==> c`
hol_thm Metis_rules.RESOLVE_3 := TAUT hol!`!a b c. a \/ b ==> ~a \/ c ==> b \/ c`
hol_thm Metis_rules.IMPL_NOT_L := TAUT hol!`!a b. ~a ==> b <=>  a \/ b`
hol_thm Metis_rules.IMPL_NOT_R := TAUT hol!`!a b.  a ==> b <=> ~a \/ b`

namespace Metis_rules

/-- Move a literal in the proof of a disjunction to the first position; may not preserve the
order of the other literals.  (Upstream rewrites with the equation of the disjunctions.) -/
def FRONT (lit : Term) (thm : Thm) : HolM (Thm × List Term) := do
  let conc := concl thm
  let disj := disjuncts conc
  let rest := disj.filter (· != lit)
  if rest.length = disj.length then failwith "FRONT: literal not in disjunction" else
  let conc' ← list_mk_disj (lit :: rest)
  let eq ← DISJ_ACI_RULE (mk_eq (conc, conc'))
  return (← EQ_MP eq thm, rest)

/-- Resolve two clauses, where atom has to appear at the first position of both clauses:
positive in the first and negative in the second clause. -/
def RESOLVE_N (atom : Term) : List Term × List Term → HolM Thm
  | ([], []) => SPEC atom RESOLVE_1
  | (r1, []) => do SPECL [atom, ← list_mk_disj r1] RESOLVE_2L
  | ([], r2) => do SPECL [atom, ← list_mk_disj r2] RESOLVE_2R
  | (r1, r2) => do SPECL [atom, ← list_mk_disj r1, ← list_mk_disj r2] RESOLVE_3

/-- Resolve two clauses `th1` and `th2`, where atom appears somewhere positive in `th1` and
negative in `th2`. -/
def RESOLVE (atom : Term) (th1 th2 : HolM Thm) : HolM Thm := do
  let th1 ← th1
  let th2 ← th2
  withFailure "resolve" do
    let (th1', r1) ← FRONT atom th1
    let (th2', r2) ← FRONT (← mk_neg atom) th2
    MP (MP (RESOLVE_N atom (r1, r2)) th1') th2'

/-- Given `A,  tm |- C`, prove `A |- ~tm \/ C` or given `A, ~tm |- C`, prove `A |-  tm \/ C`. -/
def DISCH_DISJ (tm : Term) (th : Thm) : HolM Thm := do
  let impl ← DISCH tm th
  let eq ← match tm with
    | .comb (.const "~" _) tm' => SPECL [tm', concl th] IMPL_NOT_L
    | _ => SPECL [tm, concl th] IMPL_NOT_R
  EQ_MP eq impl
def DISCH_DISJS (tms : List Term) (th : HolM Thm) : HolM Thm := do itlistM DISCH_DISJ tms (← th)

end Metis_rules

namespace Metis_reconstruct2
open Metis_prover (Proof.thmToInference)

/-- The type instantiation that makes two terms equal, if there is one that extends
`tyinsts` -/
def term_eq_mod_type (t1 t2 : Term) (tyinsts : TyInst) : HolM (Option TyInst) := do
  match ← attempt? (term_type_unify t1 t2 ([], [], tyinsts)) with
  | some (_, [], tyinsts) => return some tyinsts
  | _ => return none

/-- All matchings of the elements of a list with different elements of another one -/
def match_elems {α β γ : Type} (f : α → β → γ → HolM (Option γ)) (m : γ) :
    List α → List β → HolM (List γ)
  | [], [] => return [m]
  | [], _ => return []
  | x :: xs, ys => do
    let ms ← ys.zipIdx.mapM fun (y, i) => do
      match ← f x y m with
      | some m' => match_elems f m' xs (ys.eraseIdx i)
      | none => return []
    return ms.flatten

def match_fo_ho_clause (codes : Meson.Codes) (vars : List Term) :
    List Literal → List Term → HolM (List Metis_unify.Inst) :=
  match_elems (fun ft ht m => (Metis_unify.unify_fo_ho_literal codes vars ft ht m).run) []

def reorient_tysubst (vars : List Ty) (sub : TyInst) : TyInst :=
  let sub' := sub.map fun (ty, v) => if vars.contains v && is_vartype ty then (v, ty) else (ty, v)
  sub'.map fun (ty, v) => (tysubst sub' ty, v)

/-- The HOL theorem for a theorem of Metis: the same inferences, with the types found by type
inference and unification -/
partial def hol_of_thm (codes : Meson.Codes) (axioms : List Thm) (fth : Metis_prover.Thm) : HolM Thm := do
  let env ← Metis_mapping.env_of_ths axioms
  let hth : Thm ← match Proof.thmToInference fth with
    | .error e => failwith (α := Thm) e
    | .ok inf => match inf with
      | .Axiom clause => do
        let clausel := clause.toList
        let maxs ← axioms.mapM fun ax => do
          let disjs ← striplist dest_disj (concl ax)
          let ms ← match_fo_ho_clause codes (freesl (hyp ax)) clausel disjs
          return ms.map (·, ax)
        let some (m, ax) := maxs.flatten.head? | failwith (α := Thm) "hol_of_thm: no axiom"
        INST (m.map fun (v, tm) => (pure (.var (Metis_mapping.prefix v) (type_of tm)), pure tm)) ax
      -- Caution: the substitution can contain elements such as "x -> f(x)"
      | .Subst fsub fth1 => do
        let th1 ← hol_of_thm codes axioms fth1
        let hsub ← Metis_mapping.hol_of_substitution codes env
          (fsub.toList.map fun (v, t) => (t, .Var v))
        let vars := frees (concl th1)
        let tyinst ← itlistM (fun (_, v) m => do
          let name := name_of v
          let some v' := vars.find? fun
              | .var x _ => x == name
              | _ => false
            | failwith (α := TyInst) "find"
          type_unify (type_of v) (type_of v') m) hsub []
        let tminst := hsub.map fun (t, v) => (inst tyinst t, inst tyinst v)
        INSTANTIATE ([], tminst, tyinst) th1
      | .Resolve atom fth1 fth2 => do
        let th1 ← hol_of_thm codes axioms fth1
        let th2 ← hol_of_thm codes axioms fth2
        let env := (← Metis_mapping.env_of_ths [th1, th2]) ++ env
        let tm1 := (← striplist dest_disj (concl th1)).filter (!is_neg ·)
        let tm2 := (← striplist dest_disj (concl th2)).filterMap fun
          | .comb (.const "~" _) t => some t
          | _ => none
        let hatom ← Metis_mapping.hol_of_atom codes env atom
        let cands ← tm1.mapM fun x => do
          match ← term_eq_mod_type hatom x [] with
          | none => return []
          | some m => return (← tm2.mapM fun y => term_eq_mod_type hatom y m).filterMap id
        let tyinsts :: cands := cands.flatten | failwith (α := Thm) "hol_of_thm: no candidates"
        unless cands.all (· == tyinsts) do failwith "hol_of_thm: several candidates"
        let tyvars := (axioms.flatMap hyp).flatMap type_vars_in_term
        let tyinsts := reorient_tysubst tyvars tyinsts
        Metis_rules.RESOLVE (inst tyinsts hatom) (INST_TYPE tyinsts th1) (INST_TYPE tyinsts th2)
      | .Refl term => do REFL (← Metis_mapping.hol_of_term codes env term)
      | .Assume atom => do SPEC (Metis_mapping.hol_of_atom codes env atom) EXCLUDED_MIDDLE
      | .Equality flit fpath ft => do
        let hlit ← Metis_mapping.hol_of_literal codes env flit
        let (_, hpath) ← Metis_path.hol_of_literal_path flit fpath
        let hs ← follow_path hpath hlit
        let ht ← Metis_mapping.hol_of_term codes env ft
        let m ← type_unify (type_of ht) (type_of hs) []
        let hlit := inst m hlit
        let hs := inst m hs
        let ht := inst m ht
        let heq ← mk_eq (hs, ht)
        let conv := PATH_CONV hpath (PURE_ONCE_REWRITE_CONV [ASSUME heq])
        let hlit' ← CONV_RULE conv (ASSUME hlit)
        if hs != ht && concl hlit' == hlit then failwith "hol_of_thm: nothing replaced"
        withFailure "equality" (Metis_rules.DISCH_DISJS [heq, hlit] hlit')
  -- eliminate duplicates in clause
  let hth ← CONV_RULE (return DISJ_CANON_CONV) hth
  if (← get).metisverb then
    let hth' ← Metis_mapping.hol_of_clause codes env fth.clause.toList
    report s!"hol_of_thm returned:\n{← string_of_term (concl hth)}\n for\n{← string_of_term hth'}"
  return hth

end Metis_reconstruct2

namespace Metis_generate
open Metis_prover

/-- The variables `consts` are treated as constants.  (Upstream has another argument, the list
of the variables bound in the formula around the term, which is always empty.) -/
partial def metis_of_term (consts : List HOL.Term) (tm : HOL.Term) : Meson.CodeM Metis_prover.Term := do
  if is_var tm && !mem tm consts then return .Var (toString (← Meson.fol_of_var tm)) else
  let (f, args) := strip_comb tm
  let ff ← Meson.fol_of_const f
  return .Fn (toString ff) (← args.mapM (metis_of_term consts))
def metis_of_atom (consts : List HOL.Term) (tm : HOL.Term) : Meson.CodeM Atom := do
  match tm with
  | .comb (.comb (.const "=" _) l) r =>
    let l' ← metis_of_term consts l
    let r' ← metis_of_term consts r
    return Atom.mkEq (l', r')
  | _ =>
    let (f, args) := strip_comb tm
    let ff ← Meson.fol_of_const f
    return (toString ff, ← args.mapM (metis_of_term consts))
def metis_of_literal (consts : List HOL.Term) : HOL.Term → Meson.CodeM Literal
  | .comb (.const "~" _) tm' => return (false, ← metis_of_atom consts tm')
  | tm => return (true, ← metis_of_atom consts tm)
def metis_of_clause (th : HOL.Thm) : Meson.CodeM Metis_prover.Thm := do
  let lconsts := freesl (hyp th)
  let flits ← (disjuncts (concl th)).mapM (metis_of_literal lconsts)
  return .axiom (.fromList flits)
def metis_of_clauses (ths : List HOL.Thm) : Meson.CodeM (List Metis_prover.Thm) :=
  ths.mapM metis_of_clause

end Metis_generate

namespace Metis

def FOL_PREPARE_TAC (ths : List (HolM Thm)) : Tactic :=
  -- We start with a single goal: P.
  REFUTE_THEN ASSUME_TAC THEN
  Meson.POLY_ASSUME_TAC (ths.map GEN_ALL) THEN
  (return fun gl => do (← MAP_EVERY (fun p => UNDISCH_TAC (concl p.2)) gl.1) gl) THEN
  -- `~P ==> th1 ==> ... ==> thn ==> F`
  SELECT_ELIM_TAC THEN
  -- eliminate "select terms", e.g. Hilbert operators
  (return fun gl => do (← MAP_EVERY (fun v => SPEC_TAC (v, v)) (frees gl.2)) gl) THEN
  -- all-quantify all free variables in the goal
  CONV_TAC (PRESIMP_CONV THENC
           TOP_DEPTH_CONV BETA_CONV THENC
           LAMBDA_ELIM_CONV THENC
           CONDS_CELIM_CONV THENC
           Meson.QUANT_BOOL_CONV) THEN
  REPEAT (GEN_TAC ORELSE DISCH_TAC) THEN
  -- remove outermost all-quantifiers and implications, moving them into assumptions
  REFUTE_THEN ASSUME_TAC THEN
  -- move conclusion negated into assumptions, replace goal by `F`
  RULE_ASSUM_TAC (CONV_RULE (NNF_CONV THENC SKOLEM_CONV)) THEN
  -- transform assumptions to NNF and skolemize
  REPEAT (FIRST_X_ASSUM CHOOSE_TAC) THEN
  -- remove existentials at the front
  ASM_FOL_TAC THEN
  -- fix function arities, e.g. f(x) and f(x,y) become I f x and I (I f x) y
  (do Meson.SPLIT_TAC (← get).metis_split_limit) THEN
  RULE_ASSUM_TAC (CONV_RULE (PRENEX_CONV THENC WEAK_CNF_CONV)) THEN
  Meson.SPEC_ASSUMS_TAC THEN
  -- destroy all-quantifiers and replace quantified variables by fresh ones
  REPEAT (FIRST_X_ASSUM (Meson.CONJUNCTS_THEN' ASSUME_TAC)) THEN
  -- make every conjunction a separate assumption
  RULE_ASSUM_TAC (CONV_RULE (ASSOC_CONV DISJ_ASSOC))
  -- associate disjunctions to the right

/-- Run a function without warnings about invented types. -/
def without_warnings {α : Type} (f : HolM α) : HolM α := do
  let tiv := (← get).type_invention_warning
  let reset : HolM Unit := modify fun st => { st with type_invention_warning := tiv }
  modify fun st => { st with type_invention_warning := false }
  tryCatch (do let y ← f; reset; return y) fun e => do reset; throw e

/-- `Loop.run`, with the counters of the state.  The random numbers start anew at each call. -/
def run (rules : List Metis_prover.Thm) : HolM Metis_prover.Thm := do
  let st ← get
  let result := runEST fun σ => do
    let ctx : Metis_prover.Ctx σ :=
      { generator := ← ST.mkRef st.metis_generator
        clauseId := ← ST.mkRef st.metis_clause_id
        random := ← ST.mkRef .init0 }
    -- a step of this prover is much more work than an inference of MESON
    let limit := st.search_limit.map (· / 100)
    let r : Option Metis_prover.Thm ⊕ Metis_prover.Exn ←
      tryCatch (.inl <$> (Metis_prover.Loop.run limit rules).run ctx) fun e => return .inr e
    return (r, ← ctx.generator.get, ← ctx.clauseId.get)
  match result with
  | .error (.Failure s) | .error (.Bug s) => failwith s -- cannot happen
  | .ok (r, generator, clauseId) =>
  set { st with metis_generator := generator, metis_clause_id := clauseId }
  match r with
  | .inl (some th) => return th
  | .inl none =>
    modify fun st => { st with search_limited := true }
    failwith "metis: too many steps"
  | .inr (.Failure s) | .inr (.Bug s) => failwith s

/-- Refute the clauses `ths`: `|- F` with their hypotheses. -/
def SIMPLE_METIS_REFUTE (ths : List Thm) : HolM Thm := do
  let (rules, codes) ← (Metis_generate.metis_of_clauses ths).run {}
  let verb := (← get).metisverb
  if verb then
    report "Original ths:"
    for th in ths do report (← string_of_thm th)
  let res ← run rules
  if verb then report res.print_proof
  let ths ← ths.mapM fun th => CONV_RULE (return DISJ_CANON_CONV) th
  let proof ← without_warnings (Metis_reconstruct2.hol_of_thm codes ths res)
  if verb then
    report "ths:"
    for th in ths do report (← string_of_thm th)
    report "Metis theorem:"
    report (← string_of_thm proof)
    report "Metis end."
  unless subset (hyp proof) (ths.flatMap hyp) do failwith "SIMPLE_METIS_REFUTE: hypotheses"
  unless concl proof == .const "F" .bool do failwith "SIMPLE_METIS_REFUTE: conclusion"
  return proof

def PURE_METIS_TAC : Tactic :=
  FIRST_ASSUM CONTR_TAC ORELSE
  return fun gl => do (← ACCEPT_TAC (SIMPLE_METIS_REFUTE (gl.1.map (·.2)))) gl

def GEN_METIS_TAC (ths : List (HolM Thm)) : Tactic := FOL_PREPARE_TAC ths THEN PURE_METIS_TAC

end Metis

def ASM_METIS_TAC : List (HolM Thm) → Tactic := Metis.GEN_METIS_TAC
def METIS_TAC (ths : List (HolM Thm)) : Tactic :=
  POP_ASSUM_LIST (fun _ => ALL_TAC) THEN ASM_METIS_TAC ths
def METIS (ths : List (HolM Thm)) (tm : HolM Term) : HolM Thm := prove (tm, METIS_TAC ths)

hol_load loadMetis

end HOL
