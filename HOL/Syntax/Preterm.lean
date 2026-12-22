import HOL.Syntax.Printer
/-
Preterms and pretypes; type inference; translation to types and terms.  This is
`preterm.ml` of HOL Light (John Harrison, Marco Maggesi, Vincent Aravantinos).

Differences: messages of type errors that upstream fails to print (since it
applies `mk_comb` to untyped terms, or looks up the type of an overloaded symbol)
are printed here; "Warning:" messages go to `HolState.messages`.
-/
namespace HOL

/-! ### Implicit types, overloading and interface mapping -/

/-- `the_implicit_types := l` -/
def set_implicit_types (l : List (String × Ty)) : HolM Unit :=
  modify fun st => { st with the_implicit_types := l }

def make_overloadable (s : String) (gty : Ty) : HolM Unit := do
  match assoc? s (← get).the_overload_skeletons with
  | some gty' =>
    if gty' != gty then failwith "make_overloadable: differs from existing skeleton"
  | none => modify fun st =>
    { st with the_overload_skeletons := (s, gty) :: st.the_overload_skeletons }

def remove_interface (sym : String) : HolM Unit :=
  modify fun st => { st with the_interface := st.the_interface.filter (·.1 != sym) }

/-- The name and type of a constant or variable. -/
def dest_cv : Term → HolM (String × Ty)
  | .const n ty | .var n ty => return (n, ty)
  | _ => failwith "dest_var: not a variable"

def reduce_interface : String × Term → HolM Unit
  | (sym, tm) => do
    let namty ← dest_cv tm
    modify fun st => { st with the_interface := st.the_interface.filter (· != (sym, namty)) }

def override_interface : String × Term → HolM Unit
  | (sym, tm) => do
    let namty ← dest_cv tm
    modify fun st =>
      { st with the_interface := (sym, namty) :: st.the_interface.filter (·.1 != sym) }

def overload_interface : String × Term → HolM Unit
  | (sym, tm) => do
    let some gty := assoc? sym (← get).the_overload_skeletons
      | failwith s!"symbol \"{sym}\" is not overloadable"
    let namty ← dest_cv tm
    if (type_match? gty namty.2 []).isNone then failwith "Not an instance of type skeleton"
    modify fun st =>
      { st with the_interface := (sym, namty) :: st.the_interface.filter (· != (sym, namty)) }

def prioritize_overload (ty : Ty) : HolM Unit := do
  for (s, gty) in (← get).the_overload_skeletons do
    let hit := (← get).the_interface.find? fun (s', _, t) =>
      s' == s && match type_match? gty t [] with
        | some i => mem ty (i.map Prod.fst)
        | none => false
    if let some (_, n, t) := hit then overload_interface (s, .var n t)

/-! ### Type abbreviations and hiding of constants -/

def remove_type_abbrev (s : String) : HolM Unit := modify fun st =>
  { st with the_type_abbreviations := st.the_type_abbreviations.filter (·.1 != s) }
def new_type_abbrev : String × Ty → HolM Unit
  | (s, ty) => do
    remove_type_abbrev s
    modify fun st =>
      let l := st.the_type_abbreviations
      { st with the_type_abbreviations :=
          l.takeWhile (·.1 < s) ++ (s, ty) :: l.dropWhile (·.1 < s) }
def type_abbrevs : HolM (List (String × Ty)) := return (← get).the_type_abbreviations

def hide_constant (c : String) : HolM Unit := modify fun st => { st with hcs := union [c] st.hcs }
def unhide_constant (c : String) : HolM Unit :=
  modify fun st => { st with hcs := subtract st.hcs [c] }
def is_hidden (c : String) : HolM Bool := return mem c (← get).hcs

/-! ### Pretypes and preterms -/

inductive Pretype where
  /-- user type variable -/
  | Utv (v : String)
  /-- type constructor -/
  | Ptycon (c : String) (args : List Pretype)
  /-- system type variable -/
  | Stv (n : Nat)
  deriving Repr, Inhabited, BEq

inductive Preterm where
  /-- variable -/
  | Varp (v : String) (ty : Pretype)
  /-- constant -/
  | Constp (c : String) (ty : Pretype)
  /-- combination -/
  | Combp (f x : Preterm)
  /-- abstraction; the first component is a varstruct -/
  | Absp (v bod : Preterm)
  /-- type constraint -/
  | Typing (tm : Preterm) (ty : Pretype)
  deriving Repr, Inhabited, BEq

open Pretype Preterm

/-- Dummy pretype for the parser to stick in before a proper typing pass. -/
def dpty : Pretype := Ptycon "" []

partial def pretype_of_type : Ty → Pretype
  | .var s => Utv s
  | .bool => Ptycon "bool" []
  | .fn a b => Ptycon "fun" [pretype_of_type a, pretype_of_type b]
  | .app con args => Ptycon con (args.map pretype_of_type)

def preterm_of_term : Term → Preterm
  | .var n ty => Varp n (pretype_of_type ty)
  | .const n ty => Constp n (pretype_of_type ty)
  | .abs x ty b => Absp (Varp x (pretype_of_type ty)) (preterm_of_term b)
  | .comb l r => Combp (preterm_of_term l) (preterm_of_term r)

/-- Unifications of system type variables. -/
abbrev Uenv := Std.TreeMap Nat Pretype
/-- Pretypes of the bound variables in scope. -/
abbrev Venv := List (String × Pretype)

namespace Typing

def new_type_var : HolM Pretype :=
  modifyGet fun st => (Stv st.tyv_num, { st with tyv_num := st.tyv_num + 1 })

def pmk_cv (s : String) (pty : Pretype) : HolM Preterm := do
  if (← get).theory.consts[s]?.isSome then return Constp s pty else return Varp s pty

def num_pty : Pretype := Ptycon "num" []
def pmk_numeral (n : Nat) : Preterm := Combp (op "NUMERAL") (go n)
where
  op (s : String) : Preterm := Constp s (Ptycon "fun" [num_pty, num_pty])
  go (n : Nat) : Preterm :=
    if h : n = 0 then Constp "_0" num_pty
    else Combp (op (if n % 2 = 0 then "BIT0" else "BIT1")) (go (n / 2))
  termination_by n

partial def pretype_subst (th : List (Pretype × String)) : Pretype → Pretype
  | Ptycon c args => Ptycon c (args.map (pretype_subst th))
  | Utv v => rev_assocd v th (Utv v)
  | ty => ty

/-- Convert a type to a pretype with new system variables for its type variables. -/
def pretype_instance (ty : Ty) : HolM Pretype := do
  match tyvars ty with
  | [] => return pretype_of_type ty
  | tvs =>
    let subs ← tvs.filterMapM fun
      | .var v => return some (← new_type_var, v)
      | _ => return none
    return pretype_subst subs (pretype_of_type ty)

/-- The generic type of a constant, modulo the interface map. -/
def get_generic_type? (cname : String) : HolM (Option Ty) := do
  let st ← get
  match st.the_interface.filter (·.1 == cname) with
  | [(_, _, ty)] => return some ty
  | _ :: _ :: _ => return assoc? cname st.the_overload_skeletons
  | [] => return st.theory.consts[cname]?

/-- Unravel unifications and apply them to a type. -/
partial def solve (env : Uenv) (pty : Pretype) : Pretype :=
  match pty with
  | Ptycon f args => Ptycon f (args.map (solve env))
  | Stv i => match env[i]? with
    | some t => solve env t
    | none => pty
  | _ => pty

/-! #### Messages -/

partial def free_stvs : Pretype → List Nat
  | Stv n => [n]
  | Utv _ => []
  | Ptycon _ args => args.flatMap free_stvs

partial def string_of_pretype (stvs : List Nat) (pty : Pretype) : String := string_of_type (go pty)
where
  go : Pretype → Ty
    | Stv n => .var (if mem n stvs then s!"?{n}" else "_")
    | Utv v => .var v
    | Ptycon con args => tyapp con (args.map go)

/-- The term is only built for printing, and is not well typed. -/
def string_of_preterm (ptm : Preterm) : HolM String := do string_of_term (← go ptm)
where
  go : Preterm → HolM Term
    | Varp s _ => return .var s aty
    | Constp s _ => return match (← get).theory.consts[s]? with
      | some ty => .const s ty
      | none => .var s aty
    | Combp l r => return .comb (← go l) (← go r)
    | Absp v bod => do
      let v ← go v
      let bod ← go bod
      mk_gabs (v, bod) <|> return .abs (← string_of_term v) aty bod
    | Typing ptm _ => go ptm

/-- What is being typed, with the two types to be unified. -/
abbrev Context := Option (Preterm × Pretype × Pretype)

def ty_error {α : Type} (env : Uenv) : Context → HolM α
  | none => failwith "unify: types cannot be unified"
  | some (t, ty1, ty2) => do
    let ty1 := solve env ty1
    let ty2 := solve env ty2
    let sty1 := string_of_pretype (free_stvs ty2) ty1
    let sty2 := string_of_pretype (free_stvs ty1) ty2
    let default_msg (s : String) : HolM α :=
      failwith s!" {s} cannot have type {sty1} and {sty2} simultaneously"
    match t with
    | Constp s _ => match ← get_generic_type? s with
      | some ty =>
        failwith s!" {s} has type {string_of_type ty}, it cannot be used with type {sty2}"
      | none => default_msg s
    | Varp s _ => default_msg s
    | t => default_msg (← string_of_preterm t)

/-! #### Unification -/

/-- Is the binding of `x` to the type trivial?  Fails if it is cyclic. -/
partial def istrivial (ptm : Context) (env : Uenv) (x : Nat) : Pretype → HolM Bool
  | Stv y =>
    if y = x then return true else
    match env[y]? with
    | some t => istrivial ptm env x t
    | none => return false
  | Ptycon _ args => do
    for t in args do
      if ← istrivial ptm env x t then ty_error env ptm
    return false
  | Utv _ => return false

partial def unify (ptm : Option Preterm) (env : Uenv) (ty1 ty2 : Pretype) : HolM Uenv :=
  go env [(ty1, ty2)]
where
  ctxt : Context := ptm.map (·, ty1, ty2)
  go (env : Uenv) : List (Pretype × Pretype) → HolM Uenv
    | [] => return env
    | (ty1, ty2) :: oth => do
      if ty1 == ty2 then go env oth else
      match ty1, ty2 with
      | Ptycon f fargs, Ptycon g gargs =>
        if f == g && fargs.length == gargs.length then go env (fargs.zip gargs ++ oth)
        else ty_error env ctxt
      | Stv x, t | t, Stv x => match env[x]? with
        | some t' => go env ((t', t) :: oth)
        | none => go (if ← istrivial ctxt env x t then env else env.insert x t) oth
      | _, _ => ty_error env ctxt

/-! #### Type inference -/

/-- Names in a varstruct that `typify` would otherwise read as constants. -/
def varstruct_consts : Preterm → HolM (List String)
  | Varp s _ => do
    if !(← is_hidden s) && (← get_generic_type? s).isSome then return [s] else return []
  | Typing t _ => varstruct_consts t
  | Combp (Combp (Varp "," _) l) r => return union (← varstruct_consts l) (← varstruct_consts r)
  | _ => return []

/-- Attach a type to a preterm, performing unifications.  `venv` has the types of
the bound variables in scope, and `uenv` the unifications so far; the returned
environment of variables has only the new bindings. -/
def typify (ty : Pretype) (ptm : Preterm) (venv : Venv) (uenv : Uenv) :
    HolM (Preterm × Venv × Uenv) := do
  match ptm with
  | Varp s _ =>
    if let some ty' := assoc? s venv then
      return (Varp s ty', [], ← unify (some ptm) uenv ty' ty)
    if let some n := num_of_string s then
      return (pmk_numeral n, [], ← unify (some ptm) uenv num_pty ty)
    warn (isnum s) "Non-numeral begins with a digit"
    if !(← is_hidden s) then
      if let some gty ← get_generic_type? s then
        let pty ← pretype_instance gty
        let ptm := Constp s pty
        return (ptm, [], ← unify (some ptm) uenv pty ty)
    let ptm := Varp s ty
    match assoc? s (← get).the_implicit_types with
    | none => return (ptm, [(s, ty)], uenv)
    | some vty =>
      let pty ← pretype_instance vty
      return (ptm, [(s, ty)], ← unify (some ptm) uenv pty ty)
  | Combp f x =>
    let ty'' ← new_type_var
    let ty' := Ptycon "fun" [ty'', ty]
    let (f', venv1, uenv1) ← typify ty' f venv uenv
    let (x', venv2, uenv2) ← typify ty'' x (venv1 ++ venv) uenv1
    return (Combp f' x', venv1 ++ venv2, uenv2)
  | Typing tm pty => typify ty tm venv (← unify (some tm) uenv ty pty)
  | Absp v bod =>
    let (ty', ty'') ← match ty with
      | Ptycon "fun" [ty', ty''] => pure (ty', ty'')
      | _ => pure (← new_type_var, ← new_type_var)
    let uenv0 ← unify (some ptm) uenv (Ptycon "fun" [ty', ty'']) ty
    -- bind the names of constants in the varstruct first, so that they are variables
    let cs ← if (← get).ignore_constant_varstruct then varstruct_consts v else pure []
    let cseed ← cs.mapM fun s => return (s, ← new_type_var)
    let (v', venv1, uenv1) ← typify ty' v cseed uenv0
    let (bod', venv2, uenv2) ← typify ty'' bod (cseed ++ venv1 ++ venv) uenv1
    return (Absp v' bod', venv2, uenv2)
  | Constp .. => failwith "typify: unexpected constant at this stage"

/-- Further specialize type constraints by resolving overloadings, with backtracking. -/
def resolve_interface (ptm : Preterm) (cont : Uenv → HolM Uenv) (env : Uenv) : HolM Uenv :=
  match ptm with
  | Combp f x => resolve_interface f (resolve_interface x cont) env
  | Absp v bod => resolve_interface v (resolve_interface bod cont) env
  | Varp .. | Typing .. => cont env
  | Constp s ty => do
    match (← get).the_interface.filter (·.1 == s) with
    | [] => cont env
    | maps => tryfind (fun (_, _, ty') => do
        cont (← unify (some ptm) env (← pretype_instance ty') ty)) maps

/-- Apply the unifications throughout a preterm. -/
def solve_preterm (env : Uenv) : Preterm → HolM Preterm
  | Varp s ty => return Varp s (solve env ty)
  | Combp f x => return Combp (← solve_preterm env f) (← solve_preterm env x)
  | Absp v bod => return Absp (← solve_preterm env v) (← solve_preterm env bod)
  | Typing tm _ => solve_preterm env tm
  | Constp s ty => do
    let tys := solve env ty
    let maps := (← get).the_interface.filter (·.1 == s)
    if maps.isEmpty then return Constp s tys
    match ← attempt? <| findM (fun (_, _, ty') => do
        can (unify none env (← pretype_instance ty') ty)) maps with
    | some (_, c', _) => pmk_cv c' tys
    | none => return Constp s tys

end Typing
open Typing

/-- Pretype to type; the flag says whether a system type variable occurred. -/
partial def type_of_pretype_base : Pretype → HolM (Ty × Bool)
  | Stv n => return (.var s!"?{n}", true)
  | Utv v => return (.var v, false)
  | Ptycon con args => do
    let l ← args.mapM type_of_pretype_base
    return (← mk_type (con, l.map Prod.fst), l.any Prod.snd)
def type_of_pretype (pty : Pretype) : HolM Ty := Prod.fst <$> type_of_pretype_base pty

/-- Map a preterm, all of whose pretypes are solved, to a term. -/
def term_of_preterm (ptm : Preterm) : HolM Term := do
  let (tm, invented) ← (go ptm).run []
  unless invented.isEmpty do
    let st ← get
    if st.type_invention_error then
      failwith ("typechecking error (cannot infer type of variables): " ++
        ", ".intercalate invented)
    else warn st.type_invention_warning "inventing type variables"
  return tm
where
  go : Preterm → StateT (List String) HolM Term
    | Varp s pty => return .var s (← base s pty)
    | Constp s pty => do mk_mconst (s, ← base s pty)
    | Combp l r => do mk_comb (← go l, ← go r)
    | Absp v bod => do mk_gabs (← go v, ← go bod)
    | Typing ptm _ => go ptm
  base (s : String) (pty : Pretype) : StateT (List String) HolM Ty := do
    let (ty, translated) ← type_of_pretype_base pty
    if translated then modify (insert s)
    return ty

/-- The type checker: initial type assignment and resolution of overloading. -/
def retypecheck (venv : Venv) (ptm : Preterm) : HolM Preterm := do
  let ty ← new_type_var
  let (ptm', _, env) ← tryCatch (typify ty ptm venv {}) fun e =>
    failwith ("typechecking error (initial type assignment):" ++ e)
  let env' ← withFailure "typechecking error (overload resolution)" <|
    resolve_interface ptm' pure env
  solve_preterm env' ptm'

end HOL
