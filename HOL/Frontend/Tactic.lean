import HOL.Frontend.Commands
/-
The tactic `hol_light`: prove a Lean goal with tactics of HOL Light.

    example (p q : Prop) : p ∧ q → q ∧ p := by hol_light "MESON_TAC[]"

The goal is translated to a HOL goal, the HOL tactic proves it, and the HOL proof is
translated back to a Lean proof (`HOL/Export`), which Lean's kernel checks.

What is translated.  Types: `Prop`, `Nat`, `α × β`, `Unit`, functions, counterparts of types defined in
HOL; any other type in `Type`, such as a variable `α : Type` or `List Nat`, becomes a type
variable.  As HOL types are not empty, `Nonempty α` must be derivable by instances or
from a local variable of the type.  Terms: the logical connectives, `=`, `↔`, `∀`,
`∃`, `if`, literals and the arithmetic of `Nat`, pairs, λ-terms, applications and the counterparts
of constants defined in HOL.  Any other term becomes a variable, applied to the bound
variables it contains.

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

structure Context where
  /-- bound variables in scope -/
  vars : List (FVarId × String × Ty) := []
  /-- names of the local variables of the goal -/
  reserved : List String
  /-- HOL constants by the Lean constant that is their automatically defined counterpart -/
  consts : Std.HashMap Name String
  types : Std.HashMap Name String

abbrev M := ReaderT Context (StateRefT State MetaM)

def outOfScope {α : Type} (msg : MessageData) : M α :=
  throwError m!"hol_light: out of scope: {msg}"

def freshName (base : String) (used : List String) : String := Id.run do
  let mut n := base
  for _ in [0:used.length] do
    if used.contains n then n := n ++ "'"
  return n

def baseName (n : Name) : String :=
  let s := n.eraseMacroScopes.toString (escape := false)
  if s.isEmpty || n.isAnonymous then "x" else s

/-- The name of a local variable, or the given one for other terms. -/
def localName (e : Expr) (other : String) : MetaM String := do
  match e with
  | .fvar id => return baseName (← id.getUserName)
  | _ => return other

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
  | .const ``Unit _ | .const ``PUnit _ => return .app "1" []
  | .app (.app (.const ``Prod _) a) b => return .app "prod" [← type a, ← type b]
  | .forallE _ a b _ =>
    unless b.hasLooseBVars do
      if (← inferType a).isSort && (← inferType b).isSort && !(← isProp b) && !(← isProp a) then
        return .fn (← type a) (← type b)
    outOfScope m!"the type{indentExpr t}"
  | _ =>
    if let .const c _ := t.getAppFn then
      if let some n := (← read).types[c]? then
        let args := t.getAppArgs
        return .app n (← (List.range (args.size / 2)).mapM fun i => type args[2 * i]!)
    let s ← whnf (← inferType t)
    unless s == .sort 1 do
      outOfScope m!"only types in `Type` are supported, but {t} is in {s}"
    if ← hasBound t then outOfScope m!"the type {t} depends on a bound variable"
    for a in (← get).types do
      if ← withReducible (isDefEq a.value t) then return .var a.name
    let inst ← nonempty t
    let base ← localName t "A"
    let name := freshName base ((← get).types.toList.map (·.name))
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
  let base ← localName e "t"
  let used := (← get).terms.toList.map (·.name) ++ (← get).bound
  -- the names of local variables are kept for them
  let reserved := (← read).reserved
  let used := if e.isFVar then used else used ++ reserved
  let name := freshName base used
  modify fun s => { s with terms := s.terms.push { value, name, ty } }
  return applied name ty

/-- The type of a constant of the current theory, at the given instance. -/
def const (c : String) (ty : Ty) : M HOL.Term := return .const c ty

def bool₂ : Ty := .fn .bool (.fn .bool .bool)
def num : Ty := .app "num" []

/-- Counterparts of functions of `Nat`: names and whether the value is a proposition. -/
def natOps : List (Name × String × Bool) := [
  (``HAdd.hAdd, "+", false), (``HMul.hMul, "*", false), (``HSub.hSub, "-", false),
  (``HPow.hPow, "EXP", false), (``HDiv.hDiv, "DIV", false), (``HMod.hMod, "MOD", false),
  (``LE.le, "<=", true), (``LT.lt, "<", true), (``GE.ge, ">=", true), (``GT.gt, ">", true),
  (``Max.max, "MAX", false), (``Min.min, "MIN", false),
  (``Nat.add, "+", false), (``Nat.mul, "*", false), (``Nat.sub, "-", false),
  (``Nat.pow, "EXP", false), (``Nat.div, "DIV", false), (``Nat.mod, "MOD", false),
  (``Nat.le, "<=", true), (``Nat.lt, "<", true)]

partial def numeral (n : Nat) : HOL.Term :=
  .comb (.const "NUMERAL" (.fn num num)) (go n)
where
  go : Nat → HOL.Term
    | 0 => .const "_0" num
    | n => .comb (.const (if n % 2 = 0 then "BIT0" else "BIT1") (.fn num num)) (go (n / 2))

partial def term (e : Expr) : M HOL.Term := do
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
    let .const c _ := f | return ← app e
    match c, args with
    | ``And, #[a, b] => bin "/\\" a b
    | ``Or, #[a, b] => bin "\\/" a b
    | ``Not, #[a] => return .comb (.const "~" (.fn .bool .bool)) (← term a)
    | ``True, #[] => return .const "T" .bool
    | ``False, #[] => return .const "F" .bool
    | ``Iff, #[a, b] => eq .bool a b
    | ``Eq, #[t, a, b] =>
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
    | ``Prod.mk, #[t, u, a, b] =>
      let t ← type t
      let u ← type u
      return .comb (.comb (.const "," (.fn t (.fn u (.app "prod" [t, u])))) (← term a)) (← term b)
    | ``Prod.fst, #[t, u, p] => proj "FST" t u p true
    | ``Prod.snd, #[t, u, p] => proj "SND" t u p false
    | ``Nat.succ, #[a] => return .comb (.const "SUC" (.fn num num)) (← term a)
    | ``Nat.zero, #[] => return numeral 0
    | ``OfNat.ofNat, #[.const ``Nat _, .lit (.natVal n), _] => return numeral n
    | _, _ =>
      if let some (h, prop) := natOps.lookup c then
        let k := args.size
        if k ≥ 2 && (← isNat args[k - 1]!) && (← isNat args[k - 2]!) then
          let s : Ty := if prop then .bool else num
          if prop || (← isNat e) then
            return .comb (.comb (.const h (.fn num (.fn num s))) (← term args[k - 2]!))
              (← term args[k - 1]!)
      if let some h := (← read).consts[c]? then
        -- type variables and their instances come first
        let k ← typeArgs args
        let g := mkAppN f (args.extract 0 k)
        let ty ← type (← inferType g)
        return ← (args.extract k args.size).foldlM (init := .const h ty) fun g a => do
          return .comb g (← term a)
      app e
where
  isNat (e : Expr) : M Bool := do return (← whnfR (← inferType e)).isConstOf ``Nat
  typeArgs (args : Array Expr) : M Nat := do
    let mut k := 0
    while k + 1 < args.size do
      unless (← inferType args[k]!).isSort && !(← isProp args[k]!) do break
      k := k + 2
    return k
  binder (x : Name) (a b : Expr) (k : String → HOL.Term → M HOL.Term) : M HOL.Term := do
    let ty ← type a
    let scope := (← read).vars.map (·.2.1)
    let x' := freshName (baseName x) (scope ++ (← read).reserved ++ (← get).terms.toList.map (·.name))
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
  proj (c : String) (t u p : Expr) (fst : Bool) : M HOL.Term := do
    let t ← type t
    let u ← type u
    return .comb (.const c (.fn (.app "prod" [t, u]) (if fst then t else u))) (← term p)
  /-- An application of a function that is not known. -/
  app (e : Expr) : M HOL.Term := do
    let .app f a := e | opaque_ e
    match (← whnfR (← inferType f)) with
    | .forallE _ d b .default =>
      if b.hasLooseBVars || (← isProp d) || (← whnf d).isSort && !(← whnf d).isProp then opaque_ e
      else if (← isProof e) || (← isType e) && !(← isProp e) then opaque_ e
      else
        let s ← get
        try return .comb (← term f) (← term a)
        catch _ => set s; opaque_ e
    | _ => opaque_ e

end ToHol

theorem iff_eq (p q : Prop) : (p ↔ q) = (p = q) := (Export.eq_iff p q).symm
theorem ite_eq_cond {A : Type} (c : Prop) [h : Decidable c] (a b : A) :
    ite c a b = Export.Cond c a b := by
  unfold Export.Cond; by_cases hc : c <;> simp [hc]

/-- Write `=` for `↔` and `Cond` for `if`; the result and, if it differs, a proof of `e = result`. -/
def prepare (e : Expr) : MetaM Simp.Result := do
  let thms ← ({} : SimpTheorems).addConst ``iff_eq
  let thms ← thms.addConst ``ite_eq_cond
  let config : Simp.Config :=
    { failIfUnchanged := false, beta := false, eta := false, iota := false, zeta := false, letToHave := false }
  let ctx ← Simp.mkContext (config := config)
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  return (← simp (← instantiateMVars e) ctx).1

/-- Print a goal, for messages. -/
def goalText (st : HolState) (g : Goal) : String :=
  match (string_of_goal g).eval st with
  | .ok s => s.trimAsciiEnd.toString
  | .error e => e

/-- A HOL proof of `hyps ⊢ goal`, turned into a Lean proof. -/
def transport (st : HolState) (th : Thm) (s : ToHol.State) (hyps : List (HOL.Term × Expr)) :
    MetaM Expr := do
  let stored := fun n : String => st.theorems[n]?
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

/-- Counterparts of HOL constants or types that were defined for this purpose. -/
def reverseMap (l : List (String × Expr)) : Std.HashMap Name String :=
  l.foldl (init := {}) fun m (n, e) => match (body e).getAppFn with
    | .const c _ =>
      if [`HOL.Const, `HOL.Types, `HOL.Export].any (·.isPrefixOf c) then m.insert c n else m
    | _ => m
where
  body : Expr → Expr
    | .lam _ _ b _ => body b
    | e => e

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
  for d in ← getLCtx do reserved := ToHol.baseName d.userName :: reserved
  let ctx : ToHol.Context := {
    reserved
    consts := reverseMap (maps.consts.toList.map fun (n, m) => (n, m.value))
    types := reverseMap (maps.types.toList.map fun (n, m) => (n, m.type)) }
  let r ← prepare target
  let main : ToHol.M (HOL.Term × List (String × HOL.Term × Expr)) := do
    let asl ← hyps.mapM fun h => do
      let r ← prepare (← h.getType)
      let proof ← match r.proof? with
        | some e => mkEqMP e (.fvar h)
        | none => pure (.fvar h)
      return (ToHol.baseName (← h.getUserName), ← ToHol.term r.expr, proof)
    return (← ToHol.term r.expr, asl.toList)
  let ((tm, asl), s) ← (main.run ctx).run {}
  -- the HOL proof
  let mkGoal : HolM Goal := do
    return ((← asl.mapM fun (l, t, _) => return (l, ← ASSUME t)).reverse, tm)
  let g ← runAt ref mkGoal
  match (TAC_PROOF (g, tac)).run { st with messages := [], failed_goal := none } with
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
    throwErrorAt ref text
  | .ok th st' =>
    logHolWarnings ref st'
    if st'.theory.size != st.theory.size then
      throwErrorAt ref "hol_light: the proof makes declarations"
    unless aconv th.concl tm do throwErrorAt ref "hol_light: the tactic proved another theorem"
    Export.restoringEnv do
      let proof ← transport st th s (asl.map (·.2))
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
