import HOL.Proof.Monad
/-
Syntax operations on types and terms: the syntax part of `fusion.ml`, and
`basics.ml`, of HOL Light (John Harrison, Andrea Gabrielli, Marco Maggesi).

Names, argument order and tupling are those of upstream, so `mk_comb(f,x)` can be
copied.  As upstream, the variable of an abstraction and the variables of a
substitution are terms, and instantiations are lists of pairs `(new, old)`.
Operations that may fail are in `HolM`, the others are pure.
-/
namespace HOL
open Kernel (freesU vfreeIn aconv)

/-! ### Types (`fusion.ml`) -/

abbrev bool_ty : Ty := .bool
abbrev aty : Ty := .var "A"
abbrev bty : Ty := .var "B"
abbrev mk_vartype (s : String) : Ty := .var s
def mk_fun_ty (a b : Ty) : Ty := .fn a b

/-- `Tyapp(c,args)`, without any check. -/
def tyapp : String → List Ty → Ty
  | "bool", [] => .bool
  | "fun", [a, b] => .fn a b
  | c, args => .app c args

/-- `types()`, newest first -/
def types : HolM (List (String × Nat)) :=
  return (← get).theory.decls.tyConsts ++ [("bool", 0), ("fun", 2)]
def get_type_arity (s : String) : HolM Nat := do getOrFail "find" ((← get).theory.arity? s)
def mk_type : String × List Ty → HolM Ty
  | (tyop, args) => do
    match (← get).theory.arity? tyop with
    | none => failwith s!"mk_type: type {tyop} has not been defined"
    | some n =>
      if n = args.length then return tyapp tyop args
      else failwith s!"mk_type: wrong number of arguments to {tyop}"

def is_vartype : Ty → Bool
  | .var _ => true
  | _ => false
def is_type (ty : Ty) : Bool := !is_vartype ty

def dest_type : Ty → HolM (String × List Ty)
  | .bool => return ("bool", [])
  | .fn a b => return ("fun", [a, b])
  | .app c l => return (c, l)
  | .var _ => failwith "dest_type: type variable not a constructor"
def dest_vartype : Ty → HolM String
  | .var s => return s
  | _ => failwith "dest_vartype: type constructor not a variable"
def dest_fun_ty : Ty → HolM (Ty × Ty)
  | .fn a b => return (a, b)
  | _ => failwith "dest_fun_ty"

/-- The arguments of a type constructor. -/
def Ty.args : Ty → List Ty
  | .fn a b => [a, b]
  | .app _ l => l
  | _ => []

/-- `tyvars` -/
partial def tyvars : Ty → List Ty
  | .var v => [.var v]
  | ty => itlist (union ∘ tyvars) ty.args []

/-- Type instantiations with pairs `(new, old)`, as upstream. -/
abbrev TyInst := List (Ty × Ty)
/-- Term instantiations with pairs `(new, old)`, as upstream. -/
abbrev TmInst := List (Term × Term)

/-- The kernel's form of an instantiation; as upstream, pairs whose second
component is not a type variable are ignored. -/
def TyInst.toSubst (i : TyInst) : TySubst := i.filterMap fun
  | (t, .var v) => some (t, v)
  | _ => none
def type_subst (i : TyInst) (ty : Ty) : Ty := Kernel.tySubst i.toSubst ty

/-! ### Terms (`fusion.ml`) -/

/-- `constants()`, newest first -/
def constants : HolM (List (String × Ty)) := return (← get).theory.decls.tmConsts
def get_const_type (s : String) : HolM Ty := do getOrFail "find" (← get).theory.consts[s]?

abbrev type_of (tm : Term) : Ty := tm.typeOf

def is_var : Term → Bool | .var .. => true | _ => false
def is_const : Term → Bool | .const .. => true | _ => false
def is_abs : Term → Bool | .abs .. => true | _ => false
def is_comb : Term → Bool | .comb .. => true | _ => false

abbrev mk_var : String × Ty → Term
  | (x, ty) => .var x ty
def mk_const : String × TyInst → HolM Term
  | (name, theta) => do
    match (← get).theory.consts[name]? with
    | none => failwith "mk_const: not a constant name"
    | some uty => return .const name (type_subst theta uty)
def mk_abs : Term × Term → HolM Term
  | (.var x ty, bod) => return .abs x ty bod
  | _ => failwith "mk_abs: not a variable"
def mk_comb : Term × Term → HolM Term
  | (f, a) => match f.typeOf with
    | .fn ty _ =>
      if @decide _ (Ty.fastEq ty a.typeOf) then return .comb f a
      else failwith "mk_comb: types do not agree"
    | _ => failwith "mk_comb: types do not agree"

def dest_var : Term → HolM (String × Ty)
  | .var s ty => return (s, ty)
  | _ => failwith "dest_var: not a variable"
def dest_const : Term → HolM (String × Ty)
  | .const s ty => return (s, ty)
  | _ => failwith "dest_const: not a constant"
def dest_comb : Term → HolM (Term × Term)
  | .comb f x => return (f, x)
  | _ => failwith "dest_comb: not a combination"
def dest_abs : Term → HolM (Term × Term)
  | .abs x ty b => return (.var x ty, b)
  | _ => failwith "dest_abs: not an abstraction"

abbrev aconv (s t : Term) : Bool := Kernel.aconv s t
abbrev alphaorder (s t : Term) : Ordering := Kernel.alphaorder s t

/-- `frees` -/
def frees (tm : Term) : List Term := (freesU tm).map mk_var
/-- `freesl` -/
def freesl (tml : List Term) : List Term := itlist (union ∘ frees) tml []
/-- `freesin` -/
def freesin (acc : List Term) (tm : Term) : Bool :=
  Kernel.freesin (acc.filterMap fun | .var x ty => some (x, ty) | _ => none) tm
/-- `vfree_in`; the first argument may be a constant. -/
def vfree_in : Term → Term → Bool
  | .var x ty, tm => vfreeIn (x, ty) tm
  | v, tm => go v tm
where
  go (v : Term) : Term → Bool
    | .comb s t => go v s || go v t
    | .abs _ _ t => go v t
    | tm => tm == v
/-- `type_vars_in_term` -/
def type_vars_in_term : Term → List Ty
  | .var _ ty | .const _ ty => tyvars ty
  | .comb s t => union (type_vars_in_term s) (type_vars_in_term t)
  | .abs _ ty t => union (tyvars ty) (type_vars_in_term t)

/-- `variant avoid v`: prime the variable until it is not free in `avoid`. -/
partial def variant (avoid : List Term) (v : Term) : Term :=
  match v with
  | .var s ty =>
    if avoid.any (vfreeIn (s, ty)) then variant avoid (.var (s ++ "'") ty) else v
  | _ => v

/-- The kernel's form of a substitution. -/
def TmInst.toSubst (theta : TmInst) : HolM TmSubst := theta.mapM fun
  | (t, .var x ty) =>
    if @decide _ (Ty.fastEq t.typeOf ty) then return (t, (x, ty))
    else failwith "vsubst: Bad substitution list"
  | _ => failwith "vsubst: Bad substitution list"
/-- `vsubst` -/
def vsubst (theta : TmInst) (tm : Term) : HolM Term := do
  if theta.isEmpty then return tm
  return (Kernel.vsubst? (← theta.toSubst) tm).getD tm
/-- `inst` -/
def inst (tyin : TyInst) (tm : Term) : Term :=
  match Kernel.inst tyin.toSubst tm with
  | .new t => t
  | _ => tm

def rator : Term → HolM Term
  | .comb l _ => return l
  | _ => failwith "rator: Not a combination"
def rand : Term → HolM Term
  | .comb _ r => return r
  | _ => failwith "rand: Not a combination"

def is_eq : Term → Bool
  | .comb (.comb (.const "=" _) _) _ => true
  | _ => false
def dest_eq : Term → HolM (Term × Term)
  | .comb (.comb (.const "=" _) l) r => return (l, r)
  | _ => failwith "dest_eq"
/-- `mk_eq` -/
def mk_eq : Term × Term → HolM Term
  | (l, r) =>
    if @decide _ (Ty.fastEq l.typeOf r.typeOf) then return .mkEq l r else failwith "mk_eq"

def dest_thm (th : Thm) : List Term × Term := (th.hyps, th.concl)
abbrev hyp (th : Thm) : List Term := th.hyps
abbrev concl (th : Thm) : Term := th.concl

/-! ### Fresh variables (`basics.ml`) -/

/-- Create a probably fresh variable. -/
def genvar (ty : Ty) : HolM Term := modifyGet fun st =>
  (.var s!"_{st.gcounter}" ty, { st with gcounter := st.gcounter + 1 })

def mk_genvar : Nat × Ty → Term
  | (n, ty) => .var s!"_v{n}" ty

/-- The least `n ≥ 1` such that no variable `_vk` with `k ≥ n` occurs in the terms. -/
def genvar_index (tms : List Term) : Nat := itlist (fun tm k => scan k tm) tms 1
where
  index (s : String) : Option Nat :=
    match s.toList with
    | ['_', 'v', '0'] => some 0
    | '_' :: 'v' :: '0' :: _ => none
    | '_' :: 'v' :: d :: ds =>
      if (d :: ds).all Char.isDigit then
        some ((d :: ds).foldl (fun n c => 10 * n + (c.toNat - 48)) 0) else none
    | _ => none
  name (s : String) (k : Nat) : Nat :=
    match index s with
    | some i => if i < k then k else i + 1
    | none => k
  scan (k : Nat) : Term → Nat
    | .var s _ => name s k
    | .const _ _ => k
    | .comb l r => scan (scan k l) r
    | .abs s _ b => scan (name s k) b

/-- Variables of the given types that do not occur in the given terms. -/
def genvars (tms : List Term) (tys : List Ty) : List Term :=
  if tys.isEmpty then [] else tys.zipIdx (genvar_index tms) |>.map fun (ty, n) => mk_genvar (n, ty)

def genvar_index_goal : List (String × Thm) × Term → Nat
  | (asl, w) => itlist (fun (_, th) n => max n (genvar_index (concl th :: hyp th))) asl
      (genvar_index [w])

/-! ### `basics.ml` -/

partial def occurs_in (ty bigty : Ty) : Bool := bigty == ty || bigty.args.any (occurs_in ty)

/-- Replace arbitrary types by types. -/
partial def tysubst (alist : TyInst) (ty : Ty) : Ty :=
  match rev_assoc? ty alist with
  | some t => t
  | none => match ty with
    | .fn a b => .fn (tysubst alist a) (tysubst alist b)
    | .app c l => .app c (l.map (tysubst alist))
    | _ => ty

def bndvar : Term → HolM Term
  | .abs x ty _ => return .var x ty
  | _ => failwith "bndvar: Not an abstraction"
def body : Term → HolM Term
  | .abs _ _ b => return b
  | _ => failwith "body: Not an abstraction"

def list_mk_comb : Term × List Term → HolM Term
  | (h, t) => t.foldlM (fun f x => mk_comb (f, x)) h
def list_mk_abs : List Term × Term → HolM Term
  | (vs, bod) => vs.foldrM (fun v b => mk_abs (v, b)) bod
def strip_comb (tm : Term) : Term × List Term := go tm []
where
  go : Term → List Term → Term × List Term
    | .comb l r, acc => go l (r :: acc)
    | tm, acc => (tm, acc)
def strip_abs : Term → List Term × Term
  | .abs x ty b => let (vs, t) := strip_abs b; (.var x ty :: vs, t)
  | tm => ([], tm)

def is_binary (s : String) : Term → Bool
  | .comb (.comb (.const s' _) _) _ => s' == s
  | _ => false
/-- `dest_binary`, without exceptions -/
def dest_binary? (s : String) : Term → Option (Term × Term)
  | .comb (.comb (.const s' _) l) r => if s' == s then some (l, r) else none
  | _ => none
def dest_binary (s : String) (tm : Term) : HolM (Term × Term) :=
  getOrFail "dest_binary" (dest_binary? s tm)
def mk_binary (s : String) : Term × Term → HolM Term
  | (l, r) => do
    let c ← mk_const (s, [])
    withFailure "mk_binary" do mk_comb (← mk_comb (c, l), r)

def variants (av : List Term) : List Term → List Term
  | [] => []
  | v :: vs => let vh := variant av v; vh :: variants (vh :: av) vs

/-- All variables, free or bound, most recently found first. -/
def variables (tm : Term) : List Term := vars [] tm
where
  add (v : Term) (acc : List Term) : List Term := if acc.contains v then acc else v :: acc
  vars (acc : List Term) : Term → List Term
    | .var x ty => add (.var x ty) acc
    | .const _ _ => acc
    | .abs x ty b => vars (add (.var x ty) acc) b
    | .comb l r => vars (vars acc l) r

/-- General substitution, for any free expression. -/
def subst (ilist : TmInst) (tm : Term) : HolM Term := do
  let theta := ilist.filter fun (s, t) => s != t
  if theta.isEmpty then return tm
  let gs := genvars [tm] (theta.map fun p => type_of p.2)
  match ssubst (gs.zip (theta.map Prod.snd)) tm with
  | none => return tm
  | some tm' => vsubst ((theta.map Prod.fst).zip gs) tm'
where
  /-- `none` if nothing changes -/
  ssubst (ilist : TmInst) (tm : Term) : Option Term :=
    if ilist.isEmpty then none else
    match ilist.find? fun p => aconv tm p.2 with
    | some p => some p.1
    | none => match tm with
      | .comb f x => match ssubst ilist f, ssubst ilist x with
        | none, none => none
        | f', x' => some (.comb (f'.getD f) (x'.getD x))
      | .abs x ty b =>
        (ssubst (ilist.filter fun p => !vfreeIn (x, ty) p.2) b).map (.abs x ty)
      | _ => none

/-- `alpha v tm`: change the bound variable of an abstraction. -/
def alpha : Term → Term → HolM Term
  | v, tm@(.abs x ty bod) => do
    if v == .var x ty then return tm
    if type_of v == ty && !vfree_in v bod then
      mk_abs (v, ← vsubst [(v, .var x ty)] bod)
    else failwith "alpha: Invalid new variable"
  | _, _ => failwith "alpha: Not an abstraction"

mutual
/-- `type_match`, without exceptions -/
def type_match? : Ty → Ty → TyInst → Option TyInst
  | .var v, cty, sofar => match rev_assoc? (.var v) sofar with
    | some t => if @decide _ (Ty.fastEq t cty) then some sofar else none
    | none => some ((cty, .var v) :: sofar)
  | .bool, .bool, sofar => some sofar
  | .fn a b, .fn c d, sofar => (type_match? b d sofar).bind (type_match? a c)
  | .app c l, .app d m, sofar => if c == d then type_matchList? l m sofar else none
  | _, _, _ => none
def type_matchList? : List Ty → List Ty → TyInst → Option TyInst
  | [], [], sofar => some sofar
  | a :: l, b :: m, sofar => (type_matchList? l m sofar).bind (type_match? a b)
  | _, _, _ => none
end
/-- The message with which `type_match` fails: the type is taken apart before the comparison. -/
partial def type_match_error (vty cty : Ty) (sofar : TyInst) : Except String TyInst :=
  let args : Ty → List Ty
    | .fn a b => [a, b]
    | .app _ l => l
    | _ => []
  match vty, cty with
  | .var _, _ => match type_match? vty cty sofar with
    | some i => .ok i
    | none => .error "type_match"
  | _, .var _ => .error "dest_type: type variable not a constructor"
  | _, _ =>
    let same : Bool := match vty, cty with
      | .bool, .bool | .fn .., .fn .. => true
      | .app c _, .app d _ => c == d
      | _, _ => false
    if same then ((args vty).zip (args cty)).foldrM (fun (a, b) s => type_match_error a b s) sofar
    else .error "type_match"
/-- `type_match vty cty sofar`: extend `sofar` so that it maps `vty` to `cty`. -/
def type_match (vty cty : Ty) (sofar : TyInst) : HolM TyInst :=
  match type_match? vty cty sofar with
  | some i => return i
  | none => type_match_error vty cty sofar

/-- Conventional matching version of `mk_const`. -/
def mk_mconst : String × Ty → HolM Term
  | (c, ty) => do
    let err := "mk_const: generic type cannot be instantiated"
    let some uty := (← get).theory.consts[c]? | failwith err
    let some _ := type_match? uty ty [] | failwith err
    return .const c ty

/-- Like `mk_comb`, but instantiates type variables in the operator if necessary. -/
def mk_icomb : Term × Term → HolM Term
  | (tm1, tm2) => do
    let (ty, _) ← dest_fun_ty (type_of tm1)
    let tyins ← type_match ty (type_of tm2) []
    mk_comb (inst tyins tm1, tm2)

/-- Instantiate types for the constant and iteratively make combinations. -/
def list_mk_icomb (cname : String) (args : List Term) : HolM Term := do
  let (atys, _) ← nsplit dest_fun_ty args (← get_const_type cname)
  let tyin ← itlist2M (fun g a => type_match g (type_of a)) atys args []
  list_mk_comb (← mk_const (cname, tyin), args)

def thm_frees (th : Thm) : List Term := itlist (union ∘ frees) (hyp th) (frees (concl th))

/-- Is the first term free in the second? -/
def free_in (tm1 tm2 : Term) : Bool :=
  aconv tm1 tm2 || match tm2 with
    | .comb l r => free_in tm1 l || free_in tm1 r
    | .abs x ty b => !vfreeIn (x, ty) tm1 && free_in tm1 b
    | _ => false

/-- `find_term`, without exceptions -/
def find_term? (p : Term → Bool) (tm : Term) : Option Term :=
  if p tm then some tm else
  match tm with
  | .abs _ _ b => find_term? p b
  | .comb l r => (find_term? p l).orElse fun _ => find_term? p r
  | _ => none
def find_term (p : Term → Bool) (tm : Term) : HolM Term := getOrFail "find_term" (find_term? p tm)
def find_terms (p : Term → Bool) (tm : Term) : List Term := accum [] tm
where
  accum (tl : List Term) (tm : Term) : List Term :=
    let tl' := if p tm then insert tm tl else tl
    match tm with
    | .abs _ _ b => accum tl' b
    | .comb l r => accum (accum tl' l) r
    | _ => tl'

/-! ### Binders and binary operators -/

def is_binder (s : String) : Term → Bool
  | .comb (.const s' _) (.abs ..) => s' == s
  | _ => false
/-- `dest_binder`, without exceptions -/
def dest_binder? (s : String) : Term → Option (Term × Term)
  | .comb (.const s' _) (.abs x ty t) => if s' == s then some (.var x ty, t) else none
  | _ => none
def dest_binder (s : String) (tm : Term) : HolM (Term × Term) :=
  getOrFail "dest_binder" (dest_binder? s tm)
/-- `mk_binder`; the generic type of the constant must have the domain `A`. -/
def mk_binder (op : String) : Term × Term → HolM Term
  | (v, tm) => do
    let c ← mk_const (op, [(type_of v, aty)])
    mk_comb (c, ← mk_abs (v, tm))

def is_binop (op : Term) : Term → Bool
  | .comb (.comb op' _) _ => op' == op
  | _ => false
def dest_binop (op : Term) : Term → HolM (Term × Term)
  | .comb (.comb op' l) r => if op' == op then return (l, r) else failwith "dest_binop"
  | _ => failwith "dest_binop"
def mk_binop (op tm1 tm2 : Term) : HolM Term := do mk_comb (← mk_comb (op, tm1), tm2)
def list_mk_binop (op : Term) : List Term → HolM Term := end_itlistM (mk_binop op)
def binops (op : Term) : Term → HolM (List Term) := striplist (dest_binop op)

/-- Split a term at a right associative binary constant. -/
def stripBinary (s : String) (tm : Term) : List Term := go tm []
where
  go (tm : Term) (acc : List Term) : List Term :=
    match tm with
    | .comb (.comb (.const s' _) l) r => if s' == s then go l (go r acc) else tm :: acc
    | _ => tm :: acc
/-- Split off a sequence of quantifiers. -/
def stripBinder (s : String) : Term → List Term × Term
  | tm@(.comb (.const s' _) (.abs x ty t)) =>
    if s' == s then let (vs, b) := stripBinder s t; (.var x ty :: vs, b) else ([], tm)
  | tm => ([], tm)

def is_conj := is_binary "/\\"
def dest_conj := dest_binary "/\\"
def conjuncts := stripBinary "/\\"
def is_imp := is_binary "==>"
def dest_imp := dest_binary "==>"
def is_forall := is_binder "!"
def dest_forall := dest_binder "!"
def strip_forall := stripBinder "!"
def is_exists := is_binder "?"
def dest_exists := dest_binder "?"
def strip_exists := stripBinder "?"
def is_disj := is_binary "\\/"
def dest_disj := dest_binary "\\/"
def disjuncts := stripBinary "\\/"
def is_neg : Term → Bool
  | .comb (.const "~" _) _ => true
  | _ => false
def dest_neg : Term → HolM Term
  | .comb (.const "~" _) p => return p
  | _ => failwith "dest_neg"
def is_uexists := is_binder "?!"
def dest_uexists := dest_binder "?!"

def dest_cons := dest_binary "CONS"
def is_cons := is_binary "CONS"
/-- `dest_list`, without exceptions -/
def dest_list? : Term → Option (List Term)
  | .const "NIL" _ => some []
  | .comb (.comb (.const "CONS" _) h) t => (dest_list? t).map (h :: ·)
  | _ => none
def dest_list (tm : Term) : HolM (List Term) := getOrFail "dest_list" (dest_list? tm)
def is_list (tm : Term) : Bool := (dest_list? tm).isSome

/-- `dest_numeral`, without exceptions -/
def dest_numeral? : Term → Option Nat
  | .comb (.const "NUMERAL" _) r => num r
  | _ => none
where
  num : Term → Option Nat
    | .const "_0" _ => some 0
    | .comb (.const c _) r => (num r).bind fun n =>
      if c == "BIT0" then some (2 * n) else if c == "BIT1" then some (2 * n + 1) else none
    | _ => none
def dest_numeral (tm : Term) : HolM Nat := getOrFail "dest_numeral" (dest_numeral? tm)

/-! ### Generalized abstractions and `let` -/

/-- `dest_gabs`, without exceptions -/
def dest_gabs? : Term → Option (Term × Term)
  | .abs x ty b => some (.var x ty, b)
  | .comb (.const "GABS" _) (.abs _ _ b) =>
    match dest_binary? "GEQ" (strip_forall b).2 with
    | some (.comb _ v, r) => some (v, r)
    | _ => none
  | _ => none
def dest_gabs (tm : Term) : HolM (Term × Term) :=
  getOrFail "dest_gabs: Not a generalized abstraction" (dest_gabs? tm)
def is_gabs (tm : Term) : Bool := (dest_gabs? tm).isSome
def mk_gabs : Term × Term → HolM Term
  | (tm1, tm2) => do
    if is_var tm1 then return ← mk_abs (tm1, tm2)
    let fvs := frees tm1
    let fty := mk_fun_ty (type_of tm1) (type_of tm2)
    let f := variant (fvs ++ frees tm2) (.var "f" fty)
    let geq ← mk_const ("GEQ", [(type_of tm2, aty)])
    let eqn ← mk_comb (← mk_comb (geq, ← mk_comb (f, tm1)), tm2)
    let bod ← mk_abs (f, ← itlistM (fun v t => mk_binder "!" (v, t)) fvs eqn)
    mk_comb (← mk_const ("GABS", [(fty, aty)]), bod)
def list_mk_gabs : List Term × Term → HolM Term
  | (vs, bod) => vs.foldrM (fun v b => mk_gabs (v, b)) bod
partial def strip_gabs (tm : Term) : List Term × Term :=
  match dest_gabs? tm with
  | some (v, b) => let (vs, t) := strip_gabs b; (v :: vs, t)
  | none => ([], tm)

/-- `dest_let`, without exceptions -/
def dest_let? (tm : Term) : Option (List (Term × Term) × Term) :=
  match strip_comb tm with
  | (.const "LET" _, l :: args) =>
    match strip_gabs l with
    | (vars, .comb (.const "LET_END" _) bod) =>
      if vars.length = args.length then some (vars.zip args, bod) else none
    | _ => none
  | _ => none
def dest_let (tm : Term) : HolM (List (Term × Term) × Term) :=
  getOrFail "dest_let: not a let-term" (dest_let? tm)
def is_let (tm : Term) : Bool := (dest_let? tm).isSome
def mk_let : List (Term × Term) × Term → HolM Term
  | (assigs, bod) => do
    let lend ← mk_comb (← mk_const ("LET_END", [(type_of bod, aty)]), bod)
    let lbod ← list_mk_gabs (assigs.map Prod.fst, lend)
    let (ty1, ty2) ← dest_fun_ty (type_of lbod)
    let ltm ← mk_const ("LET", [(ty1, aty), (ty2, bty)])
    list_mk_comb (ltm, lbod :: assigs.map Prod.snd)

/-! ### Finite types, and the rest of `basics.ml` -/

/-- `finty n`, for `n ≥ 1` -/
partial def finty (n : Nat) : Ty :=
  if n ≤ 1 then .app "1" []
  else .app (if n % 2 = 0 then "tybit0" else "tybit1") [finty (n / 2)]
def mk_finty (n : Nat) : HolM Ty := if n < 1 then failwith "mk_finty" else return finty n
/-- `dest_finty`, without exceptions -/
def dest_finty? : Ty → Option Nat
  | .app "1" _ => some 1
  | .app "tybit0" [ty] => (dest_finty? ty).map (2 * ·)
  | .app "tybit1" [ty] => (dest_finty? ty).map (2 * · + 1)
  | _ => none
def dest_finty (ty : Ty) : HolM Nat := getOrFail "dest_finty" (dest_finty? ty)

/-- Stylized arguments using numbers. -/
def make_args (s : String) (avoid : List Term) (tys : List Ty) : List Term :=
  match tys with
  | [ty] => [variant avoid (.var s ty)]
  | _ => margs 0 avoid tys
where
  margs (n : Nat) (avoid : List Term) : List Ty → List Term
    | [] => []
    | ty :: tys =>
      let v := variant avoid (.var (s ++ toString n) ty)
      v :: margs (n + 1) (v :: avoid) tys

/-- The path to a subterm, searched from the right, as a string of `l`, `r`, `b`. -/
def find_path (p : Term → Bool) (tm : Term) : HolM String :=
  getOrFail "find_path" ((go tm).map String.ofList)
where
  go (tm : Term) : Option (List Char) :=
    if p tm then some [] else
    match tm with
    | .abs _ _ b => (go b).map ('b' :: ·)
    | .comb l r => ((go r).map ('r' :: ·)).orElse fun _ => (go l).map ('l' :: ·)
    | _ => none
def follow_path (s : String) (tm : Term) : HolM Term := go s.toList tm
where
  go : List Char → Term → HolM Term
    | [], tm => return tm
    | 'l' :: t, tm => do go t (← rator tm)
    | 'r' :: t, tm => do go t (← rand tm)
    | _ :: t, tm => do go t (← body tm)

/-- The atoms of a propositional formula, last one first.  (Upstream's order
depends on hash values.) -/
def atoms (tm : Term) : HolM (List Term) :=
  if type_of tm != .bool then failwith "atoms: not Boolean" else return go [] tm
where
  go (acc : List Term) (tm : Term) : List Term :=
    match tm with
    | .comb (.comb (.const "/\\" _) l) r | .comb (.comb (.const "\\/" _) l) r
    | .comb (.comb (.const "==>" _) l) r | .comb (.comb (.const "=" (.fn .bool _)) l) r =>
      go (go acc l) r
    | .comb (.const "~" _) l => go acc l
    | _ => insert tm acc

end HOL
