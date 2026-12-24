import HOL.Frontend.Commands
import HOL.Export.Num
import HOL.Frontend.Port
/-
The tactic `hol_light`: prove a Lean goal with tactics of HOL Light.

    example (p q : Prop) : p ∧ q → q ∧ p := by hol_light "MESON_TAC[]"

The goal is translated to a HOL goal, the HOL tactic proves it, and the HOL proof is
translated back to a Lean proof (`HOL/Export`), which Lean's kernel checks.

What is translated.  Types: `Prop`, `Nat`, functions, and the counterparts of the types of HOL that are
registered with `hol_map_type` in the imported modules, such as `α × β`, `List α`, `Option α`,
`α ⊕ β`, `Int`; any other type in `Type`, such as a variable `α : Type` or `Array Nat`, becomes a type
variable.  As HOL types are not empty, `Nonempty α` must be derivable by instances or
from a local variable of the type.  Terms: the logical connectives, `=`, `↔`, `∀`,
`∃`, `if`, literals and the arithmetic of `Nat` and `Int`, λ-terms, applications and the counterparts
of the constants of HOL that are registered with `hol_map_const`: `l ++ m`, `x ∈ l`, `l.map f`,
`a ∣ b`, `HOL.Set.union s t` and so on.  Any other term becomes a variable, applied to the bound
variables it contains.  With `HOL.Library.Export` imported, all counterparts of
`HOL/Library/Counterparts` are known.

A goal can have several translations.  The tactic is run on them in turn until it succeeds, at first with a limit
for searches such as that of `MESON_TAC` (`searchLimit`), and then without:

* If `HOL/Port/Real.lean` is imported, a goal about a type of reals with a `HOL.RealPort` is translated to one about
  the reals of HOL, and only then with this type as a type variable.
* `Int.natAbs`, `Int.gcd` and `Int.lcm` have values in `Nat`, their counterparts `abs`, `gcd` and `lcm` of integers do
  not.  First `x.natAbs` is a variable of type `num`, unless it is cast to `Int`.  This is all that proofs about
  `Nat` need.  Then `x.natAbs + 1 ≤ n` becomes `abs x + &1 <= &n`; in other places `x.natAbs` is
  `num_of_int (abs x)`, and `Int.gcd a b = 1` is `coprime(a,b)`.
* An equation `x % n = y % n` is first translated as it is, and then to `(x == y) (mod n)`, whose counterpart
  it is as well.  `INTEGER_TAC` and `NUMBER_TAC` need this.

Variables keep their names, except for names that HOL would not read as those of variables: `x!` becomes `x_`,
and `T` becomes `T'`.

Hypotheses are used only if they are given after `using`; they become assumptions of the
HOL goal, so use tactics that look at assumptions, such as `ASM_MESON_TAC`.
-/
namespace HOL.Frontend
open Lean Meta Elab

namespace ToHol

/-- A Lean expression that is a variable for HOL. -/
structure Atom where
  /-- closed up to the local variables of the goal -/
  value : Expr
  name : String
  /-- for terms, the HOL type; unused for types -/
  ty : Ty := .bool
  /-- for types, the proof that it is nonempty -/
  inst : Expr := default

structure State where
  types : Array Atom := #[]
  terms : Array Atom := #[]
  /-- names of bound variables -/
  bound : List String := []

/-- What `hol_map_type` or `hol_map_const` registered for the type or constant `name` of HOL -/
structure Template where
  name : String
  /-- abstracted over the type variables, each followed by the proof that it is nonempty -/
  value : Expr
  /-- number of constants in it; larger templates are tried first -/
  size : Nat

structure Context where
  /-- bound variables in scope -/
  vars : List (FVarId × String × Ty) := []
  /-- names of the local variables of the goal -/
  reserved : List String
  /-- templates by the constant at their head, `arrow` for function types -/
  consts : Std.HashMap Name (Array Template) := {}
  types : Std.HashMap Name (Array Template) := {}
  /-- identifiers of HOL that are no names for variables, and no names for type variables -/
  taken : String → Bool := fun _ => false
  takenTypes : String → Bool := fun _ => false
  /-- `Int.gcd a b = 1` is the counterpart of a constant of HOL. -/
  coprime : Bool := false
  /-- Translate `x % n = y % n` to `(x == y) (mod n)`. -/
  congruences : Bool := false
  /-- The term is the function in an application that no template matches: it is not η-expanded, as this would
  give the same application again. -/
  isHead : Bool := false

abbrev M := ReaderT Context (StateRefT State MetaM)

def outOfScope {α : Type} (msg : MessageData) : M α :=
  throwError m!"hol_light: out of scope: {msg}"

/-- `base`, with as many primes as are necessary for a name that is not used and not taken by HOL -/
partial def freshName (base : String) (used : List String) (taken : String → Bool) : String :=
  if used.contains base || taken base then freshName (base ++ "'") used taken else base

/-- A name for the variable that HOL reads as an identifier -/
def baseName (n : Name) (taken : String → Bool) : String := Id.run do
  let s := n.eraseMacroScopes.toString (escape := false)
  if s.isEmpty || n.isAnonymous then return "x"
  let mut s := s.map fun c => if CharClass.isalnum c || CharClass.isunicode c then c else '_'
  if s.front?.any (·.isDigit) then s := "_" ++ s
  return freshName s [] taken

/-- The name of a local variable, or the given one for other terms. -/
def localName (e : Expr) (other : String) (taken : String → Bool) : MetaM String := do
  match Port.variable? e with
  | .fvar id => return baseName (← id.getUserName) taken
  | _ => return other

/-- The constant at the head of a template or term, by which templates are found -/
def headKey (e : Expr) : Option Name :=
  match e with
  | .forallE .. => some `arrow
  | e => e.getAppFn.constName?

/-- Templates by their heads.  Those with a logical connective or a variable at the head are
left out. -/
def Template.table (l : List (String × Expr)) : Std.HashMap Name (Array Template) :=
  let m := l.foldl (init := {}) fun (m : Std.HashMap Name (Array Template)) (name, value) =>
    let b := body value
    match headKey b with
    | some c =>
      if [``Eq, ``And, ``Exists, ``Export.All, ``Export.NUMERAL].contains c || omitted.contains name then m
      else m.insert c ((m.getD c #[]).push { name, value, size := size b })
    | none => m
  m.map fun _ a => a.qsort fun s t => s.size > t.size || s.size == t.size && s.name < t.name
where
  body : Expr → Expr
    | .lam _ _ b _ => body b
    | e => e
  size (e : Expr) : Nat := match e with
    | .app f a => size f + size a
    | .const .. => 1
    | .forallE _ a b _ => size a + size b
    | _ => 0
  /-- `x ∈ l` is `MEM x l`, not `set_of_list l x`. -/
  omitted : List String := ["set_of_list"]

/-- Match `e` with a template: the types and the terms for its variables, and the arguments
of `e` that are left. -/
def Template.match? (t : Template) (e : Expr) : MetaM (Option (Array Expr × Array Expr × Array Expr)) := do
  let mut v := t.value
  let mut tys := #[]
  repeat
    let .lam _ (.sort _) (.lam _ i b _) _ := v | break
    let A ← mkFreshExprMVar (some (.sort 1))
    let inst ← mkFreshExprMVar (some (i.instantiate1 A))
    tys := tys.push A
    v := b.instantiateRev #[A, inst]
  let mut ms := #[]
  repeat
    let .lam _ a b _ := v | break
    -- for a pair `p`, the template has `p.1` and `p.2`
    let m ← match a with
      | .app (.app (.const ``Prod us) A) B =>
        pure <| mkApp4 (.const ``Prod.mk us) A B (← mkFreshExprMVar (some A)) (← mkFreshExprMVar (some B))
      | _ => mkFreshExprMVar (some a)
    ms := ms.push m
    v := b.instantiate1 m
  let pattern ← Core.transform v (post := fun
    | .proj _ i (.app (.app _ a) b) => return .done (if i = 0 then a else b)
    | .app (.app (.app (.const ``Prod.fst _) _) _) (.app (.app (.app (.app (.const ``Prod.mk _) _) _) a) _) =>
      return .done a
    | .app (.app (.app (.const ``Prod.snd _) _) _) (.app (.app (.app (.app (.const ``Prod.mk _) _) _) _) b) =>
      return .done b
    | e => return .done e)
  let args := e.getAppArgs
  let k := pattern.getAppNumArgs
  if args.size < k then return none
  let e' := if e.isForall then e else mkAppN e.getAppFn (args.extract 0 k)
  unless ← withReducibleAndInstances (isDefEq pattern e') do return none
  let terms ← ms.mapM instantiateMVars
  let types ← tys.mapM instantiateMVars
  if (terms ++ types).any (·.hasExprMVar) then return none
  return some (types, terms, args.extract k args.size)

/-- The first template that matches, with its name -/
def findTemplate (table : Std.HashMap Name (Array Template)) (e : Expr) :
    MetaM (Option (String × Array Expr × Array Expr × Array Expr)) := do
  let some c := headKey e | return none
  for t in table.getD c #[] do
    let s ← saveState
    if let some r ← try t.match? e catch _ => pure none then return some (t.name, r)
    s.restore
  return none

/-- A proof that the type `t` is nonempty. -/
def nonempty (t : Expr) : M Expr := do
  let goal := mkApp (.const ``Nonempty [1]) t
  if let some i ← synthInstance? goal then return i
  for d in ← getLCtx do
    unless d.isImplementationDetail || (← read).vars.any (·.1 == d.fvarId) do
      if ← withReducible (isDefEq d.type t) then
        return mkApp2 (.const ``Nonempty.intro [1]) t d.toExpr
  outOfScope m!"HOL types are not empty, but no instance of{indentExpr goal}\nwas found"

def hasBound (e : Expr) : M Bool := do
  let vars := (← read).vars
  return e.hasAnyFVar fun id => vars.any (·.1 == id)

partial def type (t : Expr) : M Ty := do
  let t := (← instantiateMVars t).consumeMData
  let t ← if t.isApp || t.isConst then whnfR t else pure t
  match t with
  | .sort .zero => return .bool
  | .const ``Nat _ => return .app "num" []
  | _ => if let some (n, args, _) ← findTemplate (← read).types t then
      return .app n (← args.toList.mapM type)
  match t with
  | .forallE _ a b _ =>
    unless b.hasLooseBVars do
      if (← inferType a).isSort && (← inferType b).isSort && !(← isProp b) && !(← isProp a) then
        return .fn (← type a) (← type b)
    outOfScope m!"the type{indentExpr t}"
  | _ =>
    let s ← whnf (← inferType t)
    unless s == .sort 1 do
      outOfScope m!"only types in `Type` are supported, but {t} is in {s}"
    if ← hasBound t then outOfScope m!"the type {t} depends on a bound variable"
    for a in (← get).types do
      if ← withReducible (isDefEq a.value t) then return .var a.name
    let inst ← nonempty t
    let base ← localName t "A" (← read).takenTypes
    let name := freshName base ((← get).types.toList.map (·.name)) (← read).takenTypes
    modify fun s => { s with types := s.types.push { value := t, name, inst } }
    return .var name

/-- A term outside of the logic. -/
def opaque_ (e : Expr) : M HOL.Term := do
  let vars := (← read).vars.reverse.filter fun (id, _) => e.containsFVar id
  let value ← mkLambdaFVars (vars.toArray.map (.fvar ·.1)) e
  let ty := vars.foldr (fun (_, _, a) b => .fn a b) (← type (← inferType e))
  let applied (n : String) (ty : Ty) : HOL.Term :=
    vars.foldl (fun f (_, x, a) => .comb f (.var x a)) (.var n ty)
  for a in (← get).terms do
    if a.ty = ty then if ← withReducible (isDefEq a.value value) then return applied a.name ty
  let base ← localName e "t" (← read).taken
  let used := (← get).terms.toList.map (·.name) ++ (← get).bound
  -- the names of local variables are kept for them
  let reserved := (← read).reserved
  let used := if (Port.variable? e).isFVar then used else used ++ reserved
  let name := freshName base used (← read).taken
  modify fun s => { s with terms := s.terms.push { value, name, ty } }
  return applied name ty

/-- The type of a constant of the current theory, at the given instance. -/
def const (c : String) (ty : Ty) : M HOL.Term := return .const c ty

def bool₂ : Ty := .fn .bool (.fn .bool .bool)
def num : Ty := .app "num" []
def int : Ty := .app "int" []

/-- Counterparts of functions of `Nat`: names and whether the value is a proposition. -/
def natOps : List (Name × String × Bool) := [
  (``HAdd.hAdd, "+", false), (``HMul.hMul, "*", false), (``HSub.hSub, "-", false),
  (``HPow.hPow, "EXP", false), (``HDiv.hDiv, "DIV", false), (``HMod.hMod, "MOD", false),
  (``LE.le, "<=", true), (``LT.lt, "<", true), (``GE.ge, ">=", true), (``GT.gt, ">", true),
  (``Max.max, "MAX", false), (``Min.min, "MIN", false),
  (``Nat.add, "+", false), (``Nat.mul, "*", false), (``Nat.sub, "-", false),
  (``Nat.pow, "EXP", false), (``Nat.div, "DIV", false), (``Nat.mod, "MOD", false),
  (``Nat.le, "<=", true), (``Nat.lt, "<", true)]

/-- The operations of `HOL/Library/Counterparts` whose values are sets, with their numbers of arguments.  With
one more argument they are translated to an application of `IN`: `HOL.Set.union s t x` is `x IN s UNION t`. -/
def setOps : List (Name × Nat) := [
  (`HOL.Set.empty, 0), (`HOL.Set.univ, 0), (`HOL.Set.insert, 2), (`HOL.Set.delete, 2), (`HOL.Set.union, 2),
  (`HOL.Set.inter, 2), (`HOL.Set.diff, 2), (`HOL.Set.unions, 1), (`HOL.Set.inters, 1), (`HOL.Set.image, 2),
  (`HOL.Set.prod, 2), (`HOL.Set.segment, 2)]

partial def numeral (n : Nat) : HOL.Term :=
  .comb (.const "NUMERAL" (.fn num num)) (go n)
where
  go : Nat → HOL.Term
    | 0 => .const "_0" num
    | n => .comb (.const (if n % 2 = 0 then "BIT0" else "BIT1") (.fn num num)) (go (n / 2))

partial def term (e : Expr) : M HOL.Term := do
  let isHead := (← read).isHead
  withReader ({ · with isHead := false }) do
  let e ← instantiateMVars e
  match e with
  | .mdata _ e => term e
  | .letE _ _ v b _ => term (b.instantiate1 v)
  | .fvar id =>
    match (← read).vars.find? (·.1 == id) with
    | some (_, x, ty) => return .var x ty
    | none => match ← id.getValue? with
      | some v => term v
      | none => opaque_ e
  | .lit (.natVal n) => return numeral n
  | .lam x a b _ => do
    let ty ← type a
    binder x a b fun x b => return .abs x ty b
  | .forallE x a b _ =>
    unless ← isProp e do outOfScope m!"{e} is not a term"
    if ← isProp a then
      if b.hasLooseBVars then return ← opaque_ e
      return .comb (.comb (.const "==>" bool₂) (← term a)) (← term b)
    let ty ← type a
    binder x a b fun x b => return .comb (.const "!" (.fn (.fn ty .bool) .bool)) (.abs x ty b)
  | _ =>
    let f := e.getAppFn
    let args := e.getAppArgs
    if f.isLambda then return ← term e.headBeta
    -- a number of another type of reals, see `HOL/Frontend/Port.lean`
    if (Port.isTo? e).isSome then return ← opaque_ e
    let .const c _ := f | return ← app e
    match c, args with
    | ``And, #[a, b] => bin "/\\" a b
    | ``Or, #[a, b] => bin "\\/" a b
    | ``Not, #[a] => return .comb (.const "~" (.fn .bool .bool)) (← term a)
    | ``True, #[] => return .const "T" .bool
    | ``False, #[] => return .const "F" .bool
    | ``Iff, #[a, b] => eq .bool a b
    | ``Eq, #[.const ``Nat _, .app (.app (.const ``Int.gcd _) a) b, .app (.app (.app (.const ``OfNat.ofNat _) _) (.lit (.natVal 1))) _] =>
      if (← read).coprime then
        let p : Ty := .app "prod" [int, int]
        let pair : HOL.Term := .comb (.comb (.const "," (.fn int (.fn int p))) (← term a)) (← term b)
        return .comb (.const "int_coprime" (.fn p .bool)) pair
      eq num args[1]! args[2]!
    | ``Eq, #[t, a, b] =>
      if let some r ← congruence t a b then return r
      -- equations between proofs or types are no terms of HOL
      eq (← type t) a b
    | ``Ne, #[t, a, b] => return .comb (.const "~" (.fn .bool .bool)) (← eq (← type t) a b)
    | ``Exists, #[t, p] =>
      let ty ← type t
      return .comb (.const "?" (.fn (.fn ty .bool) .bool)) (← etaExpanded t ty p)
    | ``Export.Cond, #[t, c, a, b] =>
      let ty ← type t
      return .comb (.comb (.comb (.const "COND" (.fn .bool (.fn ty (.fn ty ty)))) (← term c))
        (← term a)) (← term b)
    | ``Nat.succ, #[a] => return .comb (.const "SUC" (.fn num num)) (← term a)
    | ``Nat.zero, #[] => return numeral 0
    | ``OfNat.ofNat, #[.const ``Nat _, .lit (.natVal n), _] => return numeral n
    | ``OfNat.ofNat, #[.const ``Int _, .lit (.natVal n), _] =>
      return .comb (.const "int_of_num" (.fn num (.app "int" []))) (numeral n)
    | ``OfNat.ofNat, #[.const `HOL.Types.real _, .lit (.natVal n), _] =>
      return .comb (.const "real_of_num" (.fn num (.app "real" []))) (numeral n)
    | _, _ =>
      if let some (h, prop) := natOps.lookup c then
        let k := args.size
        if k ≥ 2 && (← isNat args[k - 1]!) && (← isNat args[k - 2]!) then
          let s : Ty := if prop then .bool else num
          if prop || (← isNat e) then
            return .comb (.comb (.const h (.fn num (.fn num s))) (← term args[k - 2]!))
              (← term args[k - 1]!)
      if let some (h, _, ms, rest) ← findTemplate (← read).consts e then
        let domains ← ms.mapM fun a => do type (← inferType a)
        let codomain ← type (← inferType (mkAppN f (args.extract 0 (args.size - rest.size))))
        let g : HOL.Term := .const h (domains.foldr .fn codomain)
        let all := ms ++ rest
        let apply (g : HOL.Term) (args : Array Expr) : M HOL.Term :=
          args.foldlM (init := g) fun g a => do return .comb g (← term a)
        if setOps.lookup c == some (all.size - 1) && all.size > 0 then
          -- an element and a set
          let x := all.back!
          let ty ← type (← inferType x)
          return .comb (.comb (.const "IN" (.fn ty (.fn (.fn ty .bool) .bool))) (← term x)) (← apply g all.pop)
        return ← apply g all
      if !isHead && (← read).consts.contains c then
        -- a function without all of its arguments
        if let .forallE x a b _ ← whnfR (← inferType e) then
          if !b.hasLooseBVars && !(← isType e) && !(← isProp a) then
            return ← term (.lam x a (.app e (.bvar 0)) .default)
      -- other reducible definitions are unfolded
      if let some e' ← withReducible (unfoldDefinition? e) then return ← term e'
      app e
where
  isNat (e : Expr) : M Bool := do return (← whnfR (← inferType e)).isConstOf ``Nat
  binder (x : Name) (a b : Expr) (k : String → HOL.Term → M HOL.Term) : M HOL.Term := do
    let ty ← type a
    let scope := (← read).vars.map (·.2.1)
    let used := scope ++ (← read).reserved ++ (← get).terms.toList.map (·.name)
    let taken := (← read).taken
    let x' := freshName (baseName x taken) used taken
    modify fun s => { s with bound := x' :: s.bound }
    withLocalDeclD x a fun v =>
      withReader (fun c => { c with vars := (v.fvarId!, x', ty) :: c.vars }) do
        k x' (← term (b.instantiate1 v))
  etaExpanded (t : Expr) (_ty : Ty) (p : Expr) : M HOL.Term := do
    if p.isLambda then term p else term (.lam `x t (.app p (.bvar 0)) .default)
  bin (c : String) (a b : Expr) : M HOL.Term :=
    return .comb (.comb (.const c bool₂) (← term a)) (← term b)
  eq (ty : Ty) (a b : Expr) : M HOL.Term :=
    return .comb (.comb (.const "=" (.fn ty (.fn ty .bool))) (← term a)) (← term b)
  /-- `(x == y) (mod n)` for `x % n = y % n`, if this is wanted -/
  congruence (t a b : Expr) : M (Option HOL.Term) := do
    unless (← read).congruences do return none
    let some (ty, c) := (match t with
      | .const ``Nat _ => some (num, "num_mod")
      | .const ``Int _ => some (int, "int_mod")
      | _ => none) | return none
    let_expr HMod.hMod _ _ _ _ x m := a | return none
    let_expr HMod.hMod _ _ _ _ y n := b | return none
    unless m == n do return none
    let rel : Ty := .fn ty (.fn ty .bool)
    let f : HOL.Term := .const "==" (.fn ty (.fn ty (.fn rel .bool)))
    return some (.comb (.comb (.comb f (← term x)) (← term y)) (.comb (.const c (.fn ty rel)) (← term n)))
  /-- An application of a function that is not known. -/
  app (e : Expr) : M HOL.Term := do
    let .app f a := e | opaque_ e
    match (← whnfR (← inferType f)) with
    | .forallE _ d b .default =>
      if b.hasLooseBVars || (← isProp d) || (← whnf d).isSort && !(← whnf d).isProp then opaque_ e
      else if (← isProof e) || (← isType e) && !(← isProp e) then opaque_ e
      else
        -- some function types of Lean are the counterparts of types that are none in HOL
        let .fn _ _ ← type (← inferType f) | opaque_ e
        let s ← get
        try return .comb (← withReader ({ · with isHead := true }) (term f)) (← term a)
        catch _ => set s; opaque_ e
    | _ => opaque_ e

end ToHol

theorem iff_eq (p q : Prop) : (p ↔ q) = (p = q) := (Export.eq_iff p q).symm
theorem ite_eq_cond {A : Type} (c : Prop) [h : Decidable c] (a b : A) :
    ite c a b = Export.Cond c a b := by
  unfold Export.Cond; by_cases hc : c <;> simp [hc]

theorem filter_eq {A : Type} (p : A → Bool) (l : List A) :
    l.filter p = Export.filter (fun x => p x = true) l := by
  unfold Export.filter; congr; funext x; cases h : p x <;> simp [h]

/-! ### `Int.natAbs`, `Int.gcd` and `Int.lcm`

The counterparts of the functions `abs`, `gcd` and `lcm` of HOL are these with a cast to `Int`. -/

namespace NatInt

theorem eq (a b : Nat) : (a = b) = ((a : Int) = b) := propext Int.ofNat_inj.symm
theorem le (a b : Nat) : (a ≤ b) = ((a : Int) ≤ b) := propext Int.ofNat_le.symm
theorem lt (a b : Nat) : (a < b) = ((a : Int) < b) := propext Int.ofNat_lt.symm
theorem ge (a b : Nat) : (a ≥ b) = ((a : Int) ≥ b) := le b a
theorem gt (a b : Nat) : (a > b) = ((a : Int) > b) := lt b a
theorem dvd (a b : Nat) : (a ∣ b) = ((a : Int) ∣ b) := propext Int.ofNat_dvd.symm

/-- the relations that are lifted from `Nat` to `Int` -/
def relations : List (Name × Name) := [
  (``Eq, ``eq), (``LE.le, ``le), (``LT.lt, ``lt), (``GE.ge, ``ge), (``GT.gt, ``gt), (``Dvd.dvd, ``dvd)]

theorem add (a b : Nat) (x y : Int) (h : (a : Int) = x) (h' : (b : Int) = y) : ((a + b : Nat) : Int) = x + y := by
  rw [Int.natCast_add, h, h']
theorem mul (a b : Nat) (x y : Int) (h : (a : Int) = x) (h' : (b : Int) = y) : ((a * b : Nat) : Int) = x * y := by
  rw [Int.natCast_mul, h, h']
theorem div (a b : Nat) (x y : Int) (h : (a : Int) = x) (h' : (b : Int) = y) : ((a / b : Nat) : Int) = x / y := by
  rw [Int.natCast_ediv, h, h']
theorem mod (a b : Nat) (x y : Int) (h : (a : Int) = x) (h' : (b : Int) = y) : ((a % b : Nat) : Int) = x % y := by
  rw [Int.natCast_emod, h, h']
theorem pow (a b : Nat) (x : Int) (h : (a : Int) = x) : ((a ^ b : Nat) : Int) = x ^ b := by
  rw [Int.natCast_pow, h]

/-- the operations through which a cast is moved -/
def operations : List (Name × Name) := [
  (``HAdd.hAdd, ``add), (``HMul.hMul, ``mul), (``HDiv.hDiv, ``div), (``HMod.hMod, ``mod)]

def isFunction (e : Expr) : Bool :=
  e.isAppOfArity ``Int.natAbs 1 || e.isAppOfArity ``Int.gcd 2 || e.isAppOfArity ``Int.lcm 2

/-- The term of type `Nat` has one of the functions where a cast can be moved to it. -/
partial def exposed (e : Expr) : Bool :=
  let e := e.consumeMData
  isFunction e ||
    (match e.getAppFn.constName?, e.getAppArgs with
    | some c, #[_, _, _, _, a, b] =>
      if (operations.lookup c).isSome then exposed a || exposed b else c == ``HPow.hPow && exposed a
    | _, _ => false)

def cast (e : Expr) : MetaM Expr := mkAppOptM ``Nat.cast #[mkConst ``Int, none, e]

/-- An integer `x` and a proof of `(e : Int) = x`, with the casts moved inwards -/
partial def push (e : Expr) : MetaM (Expr × Expr) := do
  let e := e.consumeMData
  let same : MetaM (Expr × Expr) := do let x ← cast e; return (x, ← mkEqRefl x)
  if let some n := e.nat? then
    let x := mkIntLit n
    return (x, ← mkExpectedTypeHint (← mkEqRefl x) (← mkEq (← cast e) x))
  let args := e.getAppArgs
  if args.size != 6 then return ← same
  let a := args[4]!
  let b := args[5]!
  let (x, h) ← push a
  let r ← if e.isAppOf ``HPow.hPow then mkAppM ``pow #[a, b, x, h] else
    let some thm := operations.lookup e.getAppFn.constName! | return ← same
    let (y, h') ← push b
    mkAppM thm #[a, b, x, y, h, h']
  let some (_, l, x) := (← inferType r).eq? | return ← same
  -- the operations might be others than usual
  unless ← withReducibleAndInstances (isDefEq l (← cast e)) do return ← same
  return (x, r)

/-- Apply `f` to simplified arguments; the result is not simplified further. -/
def congr (f : Expr) (args : Array Expr) : SimpM Simp.Result := do
  let mut r : Simp.Result := { expr := f }
  for a in args do r ← Simp.mkCongr r (← Simp.simp a)
  return r

/-- `(Int.gcd a b : Int)` stays, relations with `Int.gcd a b` are written for integers, except for
`Int.gcd a b = 1`, and in other places it is `num_of_int (Int.gcd a b : Int)`. -/
def liftToInt : Simp.Simproc := fun e => do
  let some (c, k) := (match e.getAppFn with | .const c _ => some (c, e.getAppNumArgs) | _ => none)
    | return .continue
  let args := e.getAppArgs
  if c == ``Nat.cast && k == 3 && args[0]!.isConstOf ``Int then
    let a := args[2]!.consumeMData
    unless isFunction a do return .continue
    return .done (← Simp.mkCongr { expr := e.appFn! } (← congr a.getAppFn a.getAppArgs))
  if isFunction e then
    let r ← congr e.getAppFn args
    let h ← mkEqSymm (← mkAppM `HOL.Export.Itg.num_of_int #[r.expr])
    let some (_, _, e') := (← inferType h).eq? | return .continue
    return .done (← r.mkEqTrans { expr := e', proof? := some h })
  if c == ``Ne && k == 3 && args[0]!.isConstOf ``Nat && (exposed args[1]! || exposed args[2]!) then
    return .visit { expr := mkNot (← mkEq args[1]! args[2]!) }
  let some thm := relations.lookup c | return .continue
  if k < 3 || !args[0]!.isConstOf ``Nat then return .continue
  let a := args[k - 2]!.consumeMData
  let b := args[k - 1]!.consumeMData
  unless exposed a || exposed b do return .continue
  if c == ``Eq && a.isAppOf ``Int.gcd && b.nat? == some 1 then
    let r ← congr a.getAppFn a.getAppArgs
    return .done (← Simp.mkCongr (← Simp.mkCongr { expr := e.appFn!.appFn! } r) { expr := b })
  let h ← mkAppM thm #[a, b]
  let some (_, l, r) := (← inferType h).eq? | return .continue
  unless ← withReducibleAndInstances (isDefEq l e) do return .continue
  let (x, h₁) ← push a
  let (y, h₂) ← push b
  -- replace the two casts
  let f := r.appFn!.appFn!
  let h' ← mkCongr (← mkCongrArg f h₁) h₂
  return .visit { expr := mkApp2 f x y, proof? := some (← mkEqTrans h h') }

end NatInt

/-- Write `=` for `↔`, `Cond` for `if`, and predicates for functions to `Bool`, and with `lift` move `Int.gcd` etc. to
the integers, and with `port` other reals to those of HOL; the result and, if it differs, a proof of `e = result`. -/
def prepare (port lift : Bool) (e : Expr) : MetaM Simp.Result := do
  let thms ← [``iff_eq, ``ite_eq_cond, ``filter_eq, ``decide_eq_true_eq, ``List.all_eq_true, ``List.any_eq_true,
    ``Bool.and_eq_true, ``Bool.or_eq_true, ``Bool.not_eq_true', ``decide_eq_false_iff_not].foldlM
      (fun s n => s.addConst n) ({} : SimpTheorems)
  let config : Simp.Config :=
    { failIfUnchanged := false, beta := false, eta := false, iota := false, zeta := false, letToHave := false }
  let sets := #[thms, ← Export.holLightSimpExt.getTheorems]
  let sets ← if port then pure (sets.push (← Export.holPortExt.getTheorems)) else pure sets
  let ctx ← Simp.mkContext (config := config)
    (simpTheorems := sets) (congrTheorems := ← getSimpCongrTheorems)
  let methods := Simp.mkDefaultMethodsCore #[]
  -- the function `num_of_int` is known after `HOL/Library/Counterparts/Ints.lean`
  let methods := if lift && (← getEnv).contains `HOL.Export.Itg.num_of_int then
      { methods with pre := NatInt.liftToInt >> methods.pre }
    else methods
  let methods := if port then { methods with pre := Port.toHolPre >> methods.pre } else methods
  -- annotations of types, as in that of `Int.natAbs`, would hide numerals
  let e ← Core.transform (← instantiateMVars e) (post := fun
    | .mdata _ e => return .done e
    | e => return .done e)
  return (← Simp.main e ctx (methods := methods)).1

/-- Print a goal, for messages. -/
def goalText (st : HolState) (g : Goal) : String :=
  match (string_of_goal g).eval st with
  | .ok s => s.trimAsciiEnd.toString
  | .error e => e

/-- A HOL proof of `hyps ⊢ goal`, turned into a Lean proof. -/
def transport (st : HolState) (th : Thm) (s : ToHol.State) (hyps : List (HOL.Term × Expr)) :
    MetaM Expr := do
  let stored := st.stored?
  let name ← mkAuxDeclName `_hol_light
  let (rawName, args) ← Export.runTrans th.thy stored (fun n => stored (Export.tyWitnessName n)) name do
    modify fun s => { s with localPrefix? := some (name ++ `thm) }
    let (_, xs) ← Export.exportRaw th name
    let mut hs := th.hyps
    let mut args := #[]
    for x in xs do
      let i ← Export.varInfo x.fvarId!
      let find (l : Array ToHol.Atom) : Export.TransM ToHol.Atom :=
        match l.find? (·.name == i.name) with
        | some a => return a
        | none => throwError "hol_light: the variable {i.name} is not in the goal"
      match i.kind with
      | .tyvar => args := args.push (← find s.types).value
      | .tyinst => args := args.push (← find s.types).inst
      | .term => args := args.push (← find s.terms).value
      | .hyp =>
        let h :: rest := hs | throwError "hol_light: hypotheses"
        hs := rest
        let some (_, p) := hyps.find? fun (t, _) => aconv t h
          | throwError "hol_light: the theorem has an unknown hypothesis"
        args := args.push p
    return (name, args)
  Export.checkAxioms [rawName]
  return mkAppN (mkConst rawName) args

/-- A translation of the goal to HOL -/
structure Attempt where
  /-- the proposition that is translated, equal to that of the goal -/
  r : Simp.Result
  /-- Equality proofs generated while preparing the hypotheses. -/
  hypBridges : Array Expr
  tm : HOL.Term
  /-- names, statements and proofs of the hypotheses -/
  asl : List (String × HOL.Term × Expr)
  s : ToHol.State
  g : Goal

/-- If a goal has several translations, searches of `MESON_TAC` etc. are first limited to so many steps, about a
second, for each of them.  So a search in a translation without a proof does not keep others from being tried. -/
def searchLimit : Nat := 20000

/-- Run the HOL tactic on the main goal, whose first `n` premises are to become assumptions.
If the tactic knows its positions, `start` and `stop` are its own. -/
def holLightCore (n start stop : Nat) (hasPos : Bool) (tac : HOL.Tactic) :
    Lean.Elab.Tactic.TacticM Unit := do
  let ref := posRef start stop
  let (hyps, goal) ← (← Lean.Elab.Tactic.getMainGoal).introNP n
  goal.withContext do
  let target ← goal.getType
  unless ← isProp target do throwError "hol_light: the goal is not a proposition"
  let st ← getHol
  let maps ← Export.getMaps
  let mut reserved := []
  let keyword (s : String) := st.reswords.contains s
  let taken (s : String) : Bool := keyword s || (st.theory.consts.contains s) || st.binder_list.contains s ||
    st.prefix_list.contains s || st.infix_list.any (·.1 == s) || st.the_interface.any (·.1 == s)
  let takenTypes (s : String) : Bool := keyword s || (st.theory.arity? s).isSome ||
    st.the_type_abbreviations.any (·.1 == s)
  for d in ← getLCtx do reserved := ToHol.baseName d.userName taken :: reserved
  let ctx : ToHol.Context := {
    reserved, taken, takenTypes
    consts := ToHol.Template.table (maps.consts.toList.map fun (n, m) => (n, m.value))
    types := ToHol.Template.table (maps.types.toList.map fun (n, m) => (n, m.type)) }
  -- a translation of the goal, see the beginning of this file
  let attempt (port lift congruences : Bool) : MetaM Attempt := do
    let r ← prepare port lift target
    let main : ToHol.M (HOL.Term × List (String × HOL.Term × Expr) × Array Expr) := do
      let prepared ← hyps.mapM fun h => do
        let r ← prepare port lift (← h.getType)
        let proof ← match r.proof? with
          | some e => mkEqMP e (.fvar h)
          | none => pure (.fvar h)
        return (((← h.getUserName).eraseMacroScopes.toString (escape := false), ← ToHol.term r.expr, proof),
          r.proof?)
      return (← ToHol.term r.expr, (prepared.map Prod.fst).toList, prepared.filterMap Prod.snd)
    let coprime := lift && maps.consts.contains "int_coprime"
    let ((tm, asl, hypBridges), s) ← (main.run { ctx with congruences, coprime }).run {}
    let mkGoal : HolM Goal := do
      return ((← asl.mapM fun (l, t, _) => return (l, ← ASSUME t)).reverse, tm)
    return { r, hypBridges, tm, asl, s, g := ← runAt ref mkGoal }
  let prove (limit : Option Nat) (a : Attempt) := (TAC_PROOF (a.g, tac)).run
    { st with messages := [], failed_goal := none, search_limit := limit, search_limited := false }
  -- with a port, goals about other reals are first translated to the reals of HOL
  let ported ← if Port.available (← getEnv) then observing? (attempt true false false) else pure none
  let first ← match ported with
    | some a => pure a
    | none => attempt false false false
  let mut attempts := #[first]
  let ways := [(false, false), (false, true), (true, false), (true, true)]
  let remaining := if ported.isSome then
    (ways.drop 1).map (true, ·) ++ ways.map (false, ·)
  else
    (ways.drop 1).map (false, ·)
  for (port, lift, congruences) in remaining do
    if let some a ← observing? (attempt port lift congruences) then
      unless attempts.any (equals_goal a.g ·.g) do attempts := attempts.push a
  let mut best := first
  let mut result := prove (if attempts.size > 1 then some searchLimit else st.search_limit) best
  if attempts.size > 1 then
    -- the translations for which the search has to go on
    let mut limited := #[]
    for (a, i) in attempts.zipIdx do
      let result' := if i = 0 then result else prove (some searchLimit) a
      match result' with
      | .ok .. => (best, result) := (a, result'); break
      | .error _ st' => if st'.search_limited then limited := limited.push (a, i)
    unless result matches .ok .. do
      for (a, i) in limited do
        let result' := prove st.search_limit a
        -- a failure is reported for the first translation
        if i = 0 || result' matches .ok .. then (best, result) := (a, result')
        if result' matches .ok .. then break
  let { r, hypBridges, tm, asl, s, g } := best
  match result with
  | .error e st' =>
    let (pos?, msg) := splitError e
    let ref := match pos? with
      | some (a, b) => if hasPos then posRef a b else ref
      | none => ref
    let msg := if msg.isEmpty then "the tactic failed" else msg
    let mut text := s!"hol_light: {msg}\nThe HOL goal is{goalText st g}"
    if msg == "TAC_PROOF: Unsolved goals" then
      if let .ok (_, gs, _) := (do (← by_ tac) (← mk_goalstate g)).eval st then
        text := s!"hol_light: unsolved HOL goals ({gs.length}){
          "\n".intercalate (gs.map (goalText st))}"
    else if let some g' := st'.failed_goal then
      let text' := goalText st g'
      if text' != goalText st g then text := text ++ s!"\nThe tactic failed at the goal{text'}"
    for a in attempts[1:] do text := text ++ s!"\nThe tactic also failed for the goal{goalText st a.g}"
    throwErrorAt ref text
  | .ok th st' =>
    logHolWarnings ref st'
    if st'.theory.size != st.theory.size then
      throwErrorAt ref "hol_light: the proof makes declarations"
    unless aconv th.concl tm do throwErrorAt ref "hol_light: the tactic proved another theorem"
    Export.restoringEnv do
      let proof ← transport st th s (asl.map (·.2))
      -- Audit generated bridges separately, not the caller's hypothesis proofs.
      for e in hypBridges ++ r.proof?.toArray ++ s.types.map (·.inst) do
        for c in (← instantiateMVars e).getUsedConstants do
          for ax in ← collectAxioms c do
            unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
              throwErrorAt ref "hol_light: bridge depends on the Lean axiom '{ax}'"
      let type ← inferType proof
      unless ← isDefEq type r.expr do
        throwErrorAt ref "hol_light: the theorem proved in HOL{indentExpr (← Core.betaReduce type)}\ndoes not agree {
          ""}with the goal{indentExpr r.expr}\nDoes the goal use unusual instances?"
      goal.assign (← r.mkEqMPR (← mkExpectedTypeHint proof r.expr))
    Lean.Elab.Tactic.replaceMainGoal []

/-- `hol_light "MESON_TAC[]"` or `hol_light MESON_TAC[]` proves the goal with a tactic of HOL
Light.  Hypotheses given with `using h₁, h₂` become assumptions of the HOL goal.
See the beginning of `HOL/Frontend/Tactic.lean` for the goals that can be translated. -/
syntax (name := holLight) "hol_light " (str <|> holBlock) (" using " term,+)? : tactic

/-- Parse the text of a string literal as a HOL block.  The positions are those in the file if the
literal has no escapes; the second component says so. -/
def parseBlock (lit : StrLit) : CoreM (Syntax × Bool) := do
  let text := lit.getString
  let env ← getEnv
  let ictx := Parser.mkInputContext text "<hol_light>"
  let pctx : Parser.ParserModuleContext := {
    env, options := ← getOptions, currNamespace := ← getCurrNamespace, openDecls := ← getOpenDecls }
  let s := (Parser.andthenFn Parser.whitespace holBlock.fn).run ictx pctx (Parser.getTokenTable env)
    (Parser.mkParserState text)
  let raw := (lit.raw.isLit? strLitKind).getD ""
  let offset? := lit.raw.getPos?.bind fun p =>
    if raw == "\"" ++ text ++ "\"" then some (p.byteIdx + 1)
    else if raw == "r\"" ++ text ++ "\"" then some (p.byteIdx + 2) else none
  let failAt (pos : Nat) (msg : String) : CoreM (Syntax × Bool) :=
    match offset? with
    | some o => throwErrorAt (posRef (o + pos) (o + pos + 1)) msg
    | none => throwErrorAt lit msg
  if let some e := s.errorMsg then return ← failAt s.pos.byteIdx (toString e)
  unless s.pos.byteIdx ≥ text.rawEndPos.byteIdx do
    return ← failAt s.pos.byteIdx "unexpected text after the tactic"
  let shift : SourceInfo → SourceInfo := fun i => match offset?, i.getPos?, i.getTailPos? with
    | some o, some p, some q => .synthetic ⟨o + p.byteIdx⟩ ⟨o + q.byteIdx⟩ true
    | _, _, _ => SourceInfo.fromRef lit true
  return (setInfo shift s.stxStack.back, offset?.isSome)
where
  setInfo (shift : SourceInfo → SourceInfo) : Syntax → Syntax
    | .atom i v => .atom (shift i) v
    | .ident i r v p => .ident (shift i) r v p
    | .node .none k args => .node .none k (args.map (setInfo shift))
    | .node i k args => .node (shift i) k (args.map (setInfo shift))
    | .missing => .missing

@[tactic holLight] def evalHolLight : Lean.Elab.Tactic.Tactic := fun stx =>
  Lean.Elab.Tactic.withMainContext do
    let arg := stx[1]
    let (block, hasPos) ← match arg.isStrLit? with
      | some _ => parseBlock ⟨arg⟩
      | none => pure (arg, true)
    let r := arg.getRange?.getD ⟨0, 0⟩
    let tac ← elabBlock (← liftMacroM (expandTactic block)) (mkConst ``HOL.Tactic)
    checkAxioms arg tac
    -- hypotheses become premises of the goal, in their order
    let hyps := stx[2][1].getSepArgs
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for h in hyps.reverse do
      let p ← Lean.Elab.Tactic.elabTerm h none
      let type ← instantiateMVars (← inferType p)
      unless ← isProp type do throwErrorAt h "hol_light: a proof is expected after `using`"
      let name ← match p with
        | .fvar id => id.getUserName
        | _ => pure `h
      goal ← goal.assert name type p
    Lean.Elab.Tactic.replaceMainGoal [goal]
    evalAction <| mkAppN (mkConst ``holLightCore) #[toExpr hyps.size, toExpr r.start.byteIdx,
      toExpr r.stop.byteIdx, toExpr hasPos, tac]

end HOL.Frontend
