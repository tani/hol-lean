import HOL.Proof.Meson
/-
General facilities for manipulating first-order shadow terms.  This is `firstorder.ml` of
HOL Light (copyright Michael Faerber and Cezary Kaliszyk 2014-2018; see its LICENSE).

The translation is that of `meson.ml`; the main change is that creating HOL versions of
fresh variables requires HOL types, which are arguments of the translation back into HOL.
`copverb` is a field of `HolState`.
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq

/-! ### Misc utility functions

Those that can fail return an `Option`. -/

namespace Utils

variable {α β γ : Type}

def Pair.mapn (f : α → β) : α × α → β × β
  | (x, y) => (f x, f y)

namespace List

def cons (x : α) (l : List α) : List α := x :: l

/-- Each element with the elements before it, in reverse order, and those after it. -/
def list_rest (l : List α) : List (α × List α × List α) := go [] l
where
  go (acc : List α) : List α → List (α × List α × List α)
    | x :: xs => (x, acc, xs) :: go (x :: acc) xs
    | [] => []

/-- The n-th element of a list, as well as the elements before and after (in order) -/
def nth_rest (n : Nat) (l : List α) : Option (α × List α × List α) := go [] n l
where
  go (acc : List α) : Nat → List α → Option (α × List α × List α)
    | i + 1, x :: xs => go (x :: acc) i xs
    | 0, x :: xs => some (x, acc.reverse, xs)
    | _, [] => none

def insert_at (i : Nat) (elem : α) (l : List α) : Option (List α) := go [] i l
where
  go (acc : List α) : Nat → List α → Option (List α)
    | 0, xs => some (acc.reverseAux (elem :: xs))
    | _ + 1, [] => none
    | n + 1, x :: xs => go (x :: acc) n xs

def take_drop (n : Nat) (l : List α) : Option (List α × List α) :=
  if n ≤ l.length then some (l.splitAt n) else none
def take (n : Nat) (l : List α) : Option (List α) := (take_drop n l).map (·.1)

def findi (p : Nat → α → Bool) (l : List α) : Option (Nat × α) :=
  (l.zipIdx.find? fun (h, n) => p n h).map fun (h, n) => (n, h)

def concat_map (f : α → List β) (l : List α) : List β := l.flatMap f

def fsum (l : List Float) : Float := l.foldl (· + ·) 0.0

def last (l : List α) : Option α := l.getLast?

variable [BEq α]

def union1 : List α → List α → List α
  | [], y => y
  | h :: t, y => if y.contains h then union1 t y else h :: union1 t y
/-- Reverses the first argument, as far as the first element that is in the second one: as
upstream, it goes on with `union1` then. -/
def union2 : List α → List α → List α
  | [], y => y
  | h :: t, y => if y.contains h then union1 t y else union2 t (h :: y)

omit [BEq α]

def fold_right1 (f : α → α → α) : List α → Option α
  | [] => none
  | [x] => some x
  | x :: xs => (fold_right1 f xs).map (f x)

def fold_left_map (f : γ → α → γ × β) (acc : γ) (l : List α) : γ × List β :=
  l.foldl (fun (acc, ys) x => let (acc', y) := f acc x; (acc', y :: ys)) (acc, [])
def fold_right_map (f : γ → α → γ × β) (acc : γ) (xs : List α) : γ × List β :=
  xs.foldr (fun x (acc, ys) => let (acc', y) := f acc x; (acc', y :: ys)) (acc, [])
def fold_map (f : γ → α → γ × β) (sf : γ) (l : List α) : γ × List β :=
  let (sf, rev) := fold_left_map f sf l
  (sf, rev.reverse)

def filter_map (f : α → Option β) (l : List α) : List β := l.filterMap f

def exists_unique (p : α → Bool) (l : List α) : Bool := go false l
where
  go (acc : Bool) : List α → Bool
    | [] => acc
    | x :: xs => if p x then (if acc then false else go true xs) else go acc xs

end List

end Utils

/-- `fol_form` of `meson.ml` -/
inductive FolForm where
  | Atom (a : FolAtom)
  | Conj (p q : FolForm)
  | Disj (p q : FolForm)
  | Forallq (v : Nat) (p : FolForm)
  deriving Inhabited

namespace Mapping

/-- The codes of variables and constants are those of `Meson.Codes`.  They are kept when a
translation fails, as in the references of upstream. -/
abbrev MapM := ExceptT String Meson.CodeM

/-- As `Meson.fol_of_var`, but without a limit for the number of variables -/
def fol_of_var (v : Term) : Meson.CodeM Nat := do
  let s ← get
  match s.vtable[v]? with
  | some n => return n
  | none =>
    let n := s.vars.size
    if (← getThe HolState).copverb then
      report s!"fol_of_var: {← string_of_term v} (ty = {string_of_type (type_of v)}) <- {n}"
    set { s with vars := s.vars.push v, vtable := s.vtable.insert v n }
    return n

/-- The variables for translating back a proof, and the number of the next one, when known -/
structure HolOfVar where
  next : Option Nat := none
  store : List (Term × Nat) := []

/-- Make a map from shadow variables to HOL variables for translating back a proof from the
clauses `ths`.  Each shadow variable becomes a new variable, the same one each time, numbered
upwards from the `genvar_index` of the clauses (conclusions and hypotheses).  The proof is
built from those clauses, so the new variables are distinct from all the variables it involves
and from each other. -/
def hol_of_var (ths : List Thm) (v : Nat) (ty : Ty) : StateT HolOfVar HolM Term := do
  let s ← get
  match rev_assoc? v s.store with
  | some gv => return gv
  | none =>
    let n := s.next.getD (ths.foldr (fun th n => max n (genvar_index (concl th :: hyp th))) 1)
    let gv := mk_genvar (n, ty)
    set { next := some (n + 1), store := (gv, v) :: s.store : HolOfVar }
    return gv

def fol_of_const (c : Term) : MapM Nat := liftM (Meson.fol_of_const c)

/-- `env` are the variables bound around the term; `consts` are variables that are treated as
constants. -/
partial def fol_of_term (env consts : List Term) (tm : Term) : MapM FolTerm := do
  if is_var tm && !mem tm consts then return .fvar (← liftM (fol_of_var tm)) else
  let (f, args) := strip_comb tm
  if mem f env then throw "fol_of_term: higher order" else
  let ff ← fol_of_const f
  return .fnapp ff (← args.mapM (fol_of_term env consts))

def fol_of_atom (env consts : List Term) (tm : Term) : MapM FolAtom := do
  let (f, args) := strip_comb tm
  if mem f env then throw "fol_of_atom: higher order" else
  let ff ← fol_of_const f
  return (ff, ← args.mapM (fol_of_term env consts))

def fol_of_literal (env consts : List Term) (tm : Term) : MapM FolAtom :=
  match tm with
  | .comb (.const "~" _) tm' =>
    tryCatch (return Meson.mk_negated (← fol_of_atom env consts tm')) fun _ =>
      fol_of_atom env consts tm
  | _ => fol_of_atom env consts tm

partial def fol_of_form (env consts : List Term) (tm : Term) : MapM FolForm := do
  let atom : MapM FolForm := return .Atom (← fol_of_literal env consts tm)
  match tm with
  | .comb (.const "!" _) (.abs ..) =>
    tryCatch (do
      let (v, bod) ← liftM (m := Meson.CodeM) (liftM (m := HolM) (dest_forall tm))
      let fv ← liftM (fol_of_var v)
      return .Forallq fv (← fol_of_form (v :: env) (subtract consts [v]) bod)) fun _ => atom
  | .comb (.comb (.const "/\\" _) l) r =>
    tryCatch (return .Conj (← fol_of_form env consts l) (← fol_of_form env consts r)) fun _ => atom
  | .comb (.comb (.const "\\/" _) l) r =>
    tryCatch (return .Disj (← fol_of_form env consts l) (← fol_of_form env consts r)) fun _ => atom
  | _ => atom

/-! ### Further translation functions for HOL formulas

The function `hv` maps shadow variables and their types to HOL variables. -/

section
variable {m : Type → Type} [Monad m] [MonadLiftT HolM m] (s : Meson.Codes) (hv : Nat → Ty → m Term)

mutual
partial def hol_of_term [Inhabited (m Term)] (ty : Ty) : FolTerm → m Term
  | .fvar v => hv v ty
  | .fnapp f args => hol_of_atom (f, args)
partial def hol_of_atom [Inhabited (m Term)] : FolAtom → m Term
  | (f, args) => do
    let f' ← liftM (Meson.hol_of_const s f.toNat)
    let (tys, _) ← liftM (splitlist dest_fun_ty (type_of f'))
    -- Functions can be translated to FOF without the full number of its arguments (due to
    -- partial application).  Therefore obtain only as many types of arguments as present in
    -- the FO term.
    let _ ← liftM (m := HolM) (unless args.length ≤ tys.length do failwith "hol_of_atom")
    let args' ← (tys.zip args).mapM fun (ty, tm) => hol_of_term ty tm
    liftM (list_mk_comb (f', args'))
end

def hol_of_literal [Inhabited (m Term)] : FolAtom → m Term
  | (p, args) => do
    if p < 0 then liftM (mk_neg (← hol_of_atom s hv (-p, args))) else hol_of_atom s hv (p, args)
end

/-! ### Creation of tagged contrapositives from a HOL clause

This includes any possible support clauses (1 = falsity).  The rules are partitioned into
association lists. -/

def fol_of_hol_clause (th : Thm) : MapM (List MesonRule) := do
  let flits ← (disjuncts (concl th)).mapM (fol_of_literal [] (freesl (hyp th)))
  let k := flits.length - 1
  let rec mk_contraposes (n : Nat) (used : List FolAtom) :
      List FolAtom → List MesonRule → List MesonRule
    | [], sofar => sofar
    | h :: t, sofar =>
      mk_contraposes (n + 1) (used ++ [h]) t
        (⟨(used ++ t).map Meson.mk_negated, k, h, (n, th)⟩ :: sofar)
  let basics := mk_contraposes 0 [] flits []
  if flits.all (·.1 < 0) then
    return ⟨flits.map Meson.mk_negated, k + 1, (1, []), (-1, th)⟩ :: basics
  else return basics

def fol_of_hol_clauses (thms : List Thm) : MapM (List (Int × List MesonRule)) := do
  let rawrules ← thms.foldrM (init := []) fun th acc =>
    return Meson.unionBy Meson.ruleEq (← fol_of_hol_clause th) acc
  let prs := setify compare (rawrules.map (·.conc.1))
  let prules := prs.map fun t => (t, rawrules.filter (·.conc.1 == t))
  return sort (fun a b => a.1.natAbs ≤ b.1.natAbs) prules

end Mapping

end HOL
