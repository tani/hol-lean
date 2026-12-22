/-
Raw syntax of HOL Light types and terms, following `fusion.ml`.

`bool` and `fun` are dedicated constructors rather than `Tyapp "bool" []` and
`Tyapp "fun" [a, b]`, so that their interpretations as `Prop` and `→` hold
definitionally.  The two names are reserved in every theory, which makes the
representation isomorphic to the upstream one on well-formed types.
-/
namespace HOL

inductive Ty where
  | var  : String → Ty
  | bool : Ty
  | fn   : Ty → Ty → Ty
  | app  : String → List Ty → Ty
  deriving Repr, Inhabited

namespace Ty
mutual
def decEq : (a b : Ty) → Decidable (a = b)
  | .var v, .var w => if h : v = w then isTrue (h ▸ rfl) else isFalse (by simp [h])
  | .bool, .bool => isTrue rfl
  | .fn a b, .fn a' b' => match decEq a a' with
    | isFalse h => isFalse (by simp [h])
    | isTrue h => match decEq b b' with
      | isFalse h' => isFalse (by simp [h'])
      | isTrue h' => isTrue (h ▸ h' ▸ rfl)
  | .app c l, .app d m => if h : c = d then match decEqList l m with
      | isFalse h' => isFalse (by simp [h'])
      | isTrue h' => isTrue (h ▸ h' ▸ rfl)
    else isFalse (by simp [h])
  | .var _, .bool | .var _, .fn _ _ | .var _, .app _ _
  | .bool, .var _ | .bool, .fn _ _ | .bool, .app _ _
  | .fn _ _, .var _ | .fn _ _, .bool | .fn _ _, .app _ _
  | .app _ _, .var _ | .app _ _, .bool | .app _ _, .fn _ _ => isFalse (by simp)
def decEqList : (a b : List Ty) → Decidable (a = b)
  | [], [] => isTrue rfl
  | a :: l, b :: m => match decEq a b with
    | isFalse h => isFalse (by simp [h])
    | isTrue h => match decEqList l m with
      | isFalse h' => isFalse (by simp [h'])
      | isTrue h' => isTrue (h ▸ h' ▸ rfl)
  | [], _ :: _ | _ :: _, [] => isFalse (by simp)
end
instance : DecidableEq Ty := decEq
end Ty

inductive Term where
  | var   : String → Ty → Term
  | const : String → Ty → Term
  | comb  : Term → Term → Term
  | abs   : String → Ty → Term → Term
  deriving Repr, Inhabited, DecidableEq

/-- A type substitution.  Upstream writes the pairs as `(new, old)`; so do we. -/
abbrev TySubst := List (Ty × String)
/-- A term substitution `[(t, (x, ty)), …]`: replace the variable by `t`. -/
abbrev TmSubst := List (Term × (String × Ty))

namespace Ty

/-- `rev_assocd (Tyvar v) i (Tyvar v)` -/
def lookup (i : TySubst) (v : String) : Ty :=
  match i with
  | [] => .var v
  | (t, w) :: i => if w = v then t else lookup i v

mutual
/-- `type_subst` -/
def subst (i : TySubst) : Ty → Ty
  | .var v => lookup i v
  | .bool => .bool
  | .fn a b => .fn (subst i a) (subst i b)
  | .app c args => .app c (substList i args)
def substList (i : TySubst) : List Ty → List Ty
  | [] => []
  | t :: ts => subst i t :: substList i ts
end

mutual
/-- `tyvars`, as a list of names (possibly with repetitions). -/
def vars : Ty → List String
  | .var v => [v]
  | .bool => []
  | .fn a b => vars a ++ vars b
  | .app _ args => varsList args
def varsList : List Ty → List String
  | [] => []
  | t :: ts => vars t ++ varsList ts
end

end Ty

namespace Term

/-- `type_of`; junk value `bool` on ill-typed applications. -/
def typeOf : Term → Ty
  | .var _ ty => ty
  | .const _ ty => ty
  | .comb s _ => match typeOf s with
    | .fn _ b => b
    | _ => .bool
  | .abs _ a t => .fn a (typeOf t)

/-- `vfree_in`, for variables: `(x, ty)` occurs free in the term. -/
def freeIn (v : String × Ty) : Term → Bool
  | .var x ty => decide ((x, ty) = v)
  | .const _ _ => false
  | .comb s t => freeIn v s || freeIn v t
  | .abs x ty t => !decide ((x, ty) = v) && freeIn v t

/-- `frees` (possibly with repetitions). -/
def frees : Term → List (String × Ty)
  | .var x ty => [(x, ty)]
  | .const _ _ => []
  | .comb s t => frees s ++ frees t
  | .abs x ty t => (frees t).filter (fun v => decide (v ≠ (x, ty)))

/-- `type_vars_in_term` (possibly with repetitions). -/
def tyvars : Term → List String
  | .var _ ty => ty.vars
  | .const _ ty => ty.vars
  | .comb s t => tyvars s ++ tyvars t
  | .abs _ ty t => ty.vars ++ tyvars t

/-- Total length of the variable names occurring in a term: fuel for `variant`. -/
def nameBound : Term → Nat
  | .var x _ => x.length + 1
  | .const _ _ => 0
  | .comb s t => nameBound s + nameBound t
  | .abs _ _ t => nameBound t

/-- `variant`, priming the name until it is not free in `avoid`.  The fuel
`nameBound avoid` always suffices (see `variant_not_free`). -/
def variantAux (avoid : Term) (ty : Ty) : Nat → String → String
  | 0, x => x
  | n+1, x => if freeIn (x, ty) avoid then variantAux avoid ty n (x ++ "'") else x

def variant (avoid : Term) (x : String) (ty : Ty) : String :=
  variantAux avoid ty (nameBound avoid + 1) x

/-- `rev_assocd` on a term substitution. -/
def lookup (i : TmSubst) (x : String) (ty : Ty) : Term :=
  match i with
  | [] => .var x ty
  | (t, v) :: i => if v = (x, ty) then t else lookup i x ty

/-- `vsubst`: simultaneous capture-avoiding substitution. -/
def vsubst (i : TmSubst) : Term → Term
  | .var x ty => lookup i x ty
  | .const c ty => .const c ty
  | .comb s t => .comb (vsubst i s) (vsubst i t)
  | .abs x ty s =>
    let i' := i.filter (fun p => decide (p.2 ≠ (x, ty)))
    match i' with
    | [] => .abs x ty s
    | _ :: _ =>
      let s' := vsubst i' s
      if i'.any (fun p => freeIn (x, ty) p.1 && freeIn p.2 s) then
        let x' := variant s' x ty
        .abs x' ty (vsubst ((.var x' ty, (x, ty)) :: i') s)
      else .abs x ty s'

/-- Number of constructors. -/
def size : Term → Nat
  | .var _ _ => 1
  | .const _ _ => 1
  | .comb s t => size s + size t + 1
  | .abs _ _ t => size t + 1

/-- Result of `inst`: upstream signals `Clash` with an exception. -/
inductive InstResult where
  | ok (t : Term)
  | clash (x : String) (ty : Ty)
  deriving Repr, Inhabited, DecidableEq

/-- Environment of `inst`: pairs `(original, instantiated)` of binders. -/
abbrev InstEnv := List ((String × Ty) × (String × Ty))

/-- `rev_assocd tm' env tm`. -/
def InstEnv.lookup (env : InstEnv) (v' v : String × Ty) : String × Ty :=
  match env with
  | [] => v
  | (o, n) :: env => if n = v' then o else InstEnv.lookup env v' v

/-- Rename free occurrences of a variable by a name occurring nowhere else. -/
def renameFree (v : String × Ty) (z : String) (t : Term) : Term :=
  vsubst [(.var z v.2, v)] t

/-- `inst`, with recursion bounded by fuel; `size t` suffices, since renaming
preserves size.  On a clash with the current binder upstream renames it and
restarts on the abstraction; the retry below is that restart with its first step
(re-entering the binder) unfolded. -/
def instAux (i : TySubst) : Nat → InstEnv → Term → InstResult
  | 0, _, _ => .clash "" .bool
  | _+1, env, .var x ty =>
    let v' := (x, ty.subst i)
    if env.lookup v' (x, ty) = (x, ty) then .ok (.var x (ty.subst i))
    else .clash v'.1 v'.2
  | _+1, _, .const c ty => .ok (.const c (ty.subst i))
  | n+1, env, .comb f x =>
    match instAux i n env f with
    | .clash a b => .clash a b
    | .ok f' => match instAux i n env x with
      | .clash a b => .clash a b
      | .ok x' => .ok (.comb f' x')
  | n+1, env, .abs y ty t =>
    let ty' := ty.subst i
    match instAux i n (((y, ty), (y, ty')) :: env) t with
    | .ok t' => .ok (.abs y ty' t')
    | .clash w wty =>
      if (w, wty) ≠ (y, ty') then .clash w wty else
      let z := freshFor (t.frees.map fun v => (v.1, v.2.subst i)) ty' y
      match instAux i n (((z, ty), (z, ty')) :: env) (renameFree (y, ty) z t) with
      | .ok t' => .ok (.abs z ty' t')
      | .clash a b => .clash a b
where
  /-- `variant ifrees y'`. -/
  freshFor (vs : List (String × Ty)) (ty : Ty) (y : String) : String :=
    variant (vs.foldl (fun t v => .comb t (.var v.1 v.2)) (.const "" .bool)) y ty

def inst (i : TySubst) (t : Term) : InstResult :=
  match i with
  | [] => .ok t
  | _ => instAux i t.size [] t

def instList (i : TySubst) : List Term → Option (List Term)
  | [] => some []
  | t :: ts => match inst i t, instList i ts with
    | .ok t', some ts' => some (t' :: ts')
    | _, _ => none

/-- `safe_mk_eq` -/
def eqConst (ty : Ty) : Term := .const "=" (.fn ty (.fn ty .bool))
def mkEq (l r : Term) : Term := .comb (.comb (eqConst l.typeOf) l) r

/-- α-equivalence, relative to a list of pairs of corresponding binders. -/
inductive AlphaVar : List ((String × Ty) × (String × Ty)) → (String × Ty) → (String × Ty) → Prop
  | nil v : AlphaVar [] v v
  | hit v w env : AlphaVar ((v, w) :: env) v w
  | skip {v w v' w' env} : v ≠ v' → w ≠ w' → AlphaVar env v w → AlphaVar ((v', w') :: env) v w

inductive AlphaEnv : List ((String × Ty) × (String × Ty)) → Term → Term → Prop
  | var {env x y a b} : AlphaVar env (x, a) (y, b) → AlphaEnv env (.var x a) (.var y b)
  | const {env} c ty : AlphaEnv env (.const c ty) (.const c ty)
  | comb {env s s' t t'} : AlphaEnv env s s' → AlphaEnv env t t' →
      AlphaEnv env (.comb s t) (.comb s' t')
  | abs {env x y ty s t} : AlphaEnv (((x, ty), (y, ty)) :: env) s t →
      AlphaEnv env (.abs x ty s) (.abs y ty t)

/-- α-equivalence of terms. -/
def Alpha (s t : Term) : Prop := AlphaEnv [] s t

end Term
end HOL
