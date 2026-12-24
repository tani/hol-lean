import HOL.Port.Real
import HOL.Frontend.Tactic
/-
The command `hol_transfer`: theorems of HOL Light for other reals.

    hol_transfer ℝ : REAL_LE_MUL REAL_COMPLETE

takes `HOL.Native.REAL_LE_MUL` etc., which are about the reals of HOL Light, and proves the same theorems for the type
`ℝ`, which needs a `HOL.RealPort`, under the names `REAL_LE_MUL` etc. in the current namespace.  `hol_transfer ℝ : *` does so
for all imported theorems about reals.

Constants of HOL that have no counterpart for `R` stay: `HOL.Const.sqrt (toHol x)`.  Counterparts are declared
with theorems tagged `hol_port`, see `HOL/Port/Real.lean`.
-/
namespace HOL.Frontend.Port
open Lean Meta Elab Command

/-- The type with `R` in the place of the reals of HOL, and the instance of `HOL.Transfer`, if `B` has reals of HOL -/
def transferBack? (R B : Expr) : MetaM (Option (Expr × Expr)) := do
  if B.hasLooseBVars || (B.find? (·.isConstOf `HOL.Types.real)).isNone then return none
  unless (← withReducible (whnf (← inferType B))) == .sort 1 do return none
  let A := B.replace fun e => if e.isConstOf `HOL.Types.real then some R else none
  let some (B', inst) ← transfer? A | return none
  unless B' == B do return none
  return some (A, inst)

theorem ite_eq {A B : Type} (t : Transfer A B) (c : Prop) [Decidable c] (a b : A) :
    (if c then t.to a else t.to b) = t.to (if c then a else b) := by split <;> rfl

theorem ite_cond {A : Type} (c c' : Prop) [Decidable c] [Decidable c'] (h : c = c') (a b : A) :
    (if c then a else b) = if c' then a else b := by subst h; congr

/-- One step from the reals of HOL to `R`, before the subterms -/
def ofHolPre (R : Expr) : Simp.Simproc := fun e => do
  match e with
  | .forallE x B b _ =>
    if !(← isProp e) || (← isProp B) then return .continue
    let some (A, t) ← transferBack? R B | return .continue
    let e' := .forallE x A ((b.liftLooseBVars 1 1).instantiate1 (convert true A B t (.bvar 0))) .default
    by_ e e' (mkApp4 (.const ``Transfer.forall_eq' []) A B t (.lam x B b .default))
  | .app .. =>
    if let (``Exists, #[B, P]) := e.getAppFnArgs then
      let some (A, t) ← transferBack? R B | return .continue
      let n := if let .lam n .. := P then n else `x
      let e' := mkApp2 (.const ``Exists [1]) A (.lam n A (P.beta #[convert true A B t (.bvar 0)]) .default)
      return ← by_ e e' (mkApp4 (.const ``Transfer.exists_eq' []) A B t P)
    -- `simp` changes a condition only if it finds an instance that the new one is decidable
    if let (``ite, #[A, c, d, a, b]) := e.getAppFnArgs then
      let r ← Simp.simp c
      if r.expr == c then return .continue
      let d' ← match ← synthInstance? (mkApp (.const ``Decidable []) r.expr) with
        | some d' => pure d'
        | none => pure (mkApp (.const ``Classical.propDecidable []) r.expr)
      let e' := mkAppN e.getAppFn #[A, r.expr, d', a, b]
      return ← by_ e e' (mkAppN (.const ``ite_cond []) #[A, c, r.expr, d, d', ← r.getProof, a, b])
    return .continue
  | _ => return .continue

/-- One step after the subterms: `toHol x = toHol y` is `x = y`, and `to f (toHol x)` is `toHol (f x)`. -/
def ofHolPost : Simp.Simproc := fun e => do
  if let some (_, a, b) := e.eq? then
    let some (A, B, t, a) := isTo? a | return .continue
    let some (A', B', t', b) := isTo? b | return .continue
    unless ← isDefEq A A' do return .continue
    unless ← isDefEq B B' do return .continue
    unless ← isDefEq t t' do return .continue
    return ← by_ e (mkApp3 (.const ``Eq [1]) A a b) (← mkEqSymm (mkAppN (.const ``Transfer.eq_eq []) #[A, B, t, a, b]))
  if e.isAppOfArity ``ite 5 then
    let some (A, B, t, a) := isTo? e.appFn!.appArg! | return .continue
    let some (A', B', t', b) := isTo? e.appArg! | return .continue
    unless ← isDefEq A A' do return .continue
    unless ← isDefEq B B' do return .continue
    unless ← isDefEq t t' do return .continue
    let #[_, c, d, _, _] := e.getAppArgs | return .continue
    return ← by_ e (convert true A B t (mkAppN (.const ``ite [1]) #[A, c, d, a, b]))
      (mkAppN (.const ``ite_eq []) #[A, B, t, c, d, a, b])
  for (rel, thm) in [(``GE.ge, ``RealPort.ge), (``GT.gt, ``RealPort.gt)] do
    if e.isAppOfArity rel 4 then
      let some (A, B, t, a) := isTo? e.appFn!.appArg! | return .continue
      let some (A', B', t', b) := isTo? e.appArg! | return .continue
      unless ← isDefEq A A' do return .continue
      unless ← isDefEq B B' do return .continue
      unless ← isDefEq t t' do return .continue
      let h ← try mkEqSymm (← mkAppM thm #[a, b]) catch _ => return .continue
      let some (_, lhs, r) := (← inferType h).eq? | return .continue
      unless ← isDefEq lhs e do return .continue
      return ← by_ e r h
  -- `to f a₁ … aₙ`; the first argument is moved inside
  unless e.isAppOf ``Transfer.to && e.getAppNumArgs > 4 do return .continue
  let args := e.getAppArgs
  let f := args[3]!
  let a := args[4]!
  let #[A, B, C, D, s, t] := args[2]!.getAppArgs | return .continue
  -- `a` is `s.to a'`, or anything if there are no reals in its type
  let a' ← if s.isAppOf ``Transfer.same then pure a else
    match isTo? a with
    | some (A', B', s', a') =>
      if ← isDefEq A A' then
        if ← isDefEq B B' then
          if ← isDefEq s s' then pure a'
          else pure (convert false A B s a)
        else pure (convert false A B s a)
      else pure (convert false A B s a)
    | none => pure (convert false A B s a)
  let r := convert true C D t (.app f a')
  let rest := args.extract 5 args.size
  if convert true A B s a' == a then
    let mut h ← mkEqSymm (mkAppN (.const ``Transfer.app_eq []) #[A, B, C, D, s, t, f, a'])
    h ← mkExpectedTypeHint h (← mkEq (mkAppN e.getAppFn (args.extract 0 5)) r)
    for x in rest do h ← mkCongrFun h x
    by_ e (mkAppN r rest) h
  -- `s.to (s.of a) = a` holds up to reduction inside of the function
  else return .visit { expr := mkAppN r rest }

/-- Only use rules whose port applications refer to the selected port. -/
partial def usesPort (R inst : Expr) (e : Expr) : MetaM (Bool × Bool) := do
  let mut found := false
  let mut valid := true
  if e.isAppOfArity ``RealPort.toHol 3 || e.isAppOfArity ``RealPort.ofHol 3 then
    let args := e.getAppArgs
    found := true
    valid ← isDefEq args[0]! R <&&> isDefEq args[1]! inst
  e.foldlM (fun (found, valid) child => do
    let (found', valid') ← usesPort R inst child
    return (found || found', valid && valid')) (found, valid)

/-- The theorems tagged `hol_port` for the type `R`, from right to left -/
def reversed (R : Expr) : MetaM SimpTheorems := do
  let inst ← synthInstance (mkApp (.const ``RealPort []) R)
  let mut thms : SimpTheorems := {}
  for origin in (← Export.holPortExt.getTheorems).lemmaNames.toList do
    let .decl n .. := origin | continue
    -- the last two are in `ofHolPost`; their right sides are `≤` and `<` for `simp`
    if [``RealPort.toHol_ofHol, ``RealPort.ofHol_toHol, ``RealPort.ge, ``RealPort.gt].contains n then continue
    let some proof ← (observing? <| withNewMCtxDepth do
      let c ← mkConstWithFreshMVarLevels n
      let (args, bis, _) ← forallMetaTelescope (← inferType c)
      for a in args do
        if (← whnf (← inferType a)) == .sort 1 then a.mvarId!.assign R
      for a in args, bi in bis do
        if bi.isInstImplicit then
          let type ← instantiateMVars (← inferType a)
          unless type.hasExprMVar do a.mvarId!.assign (← synthInstance type)
      let proof ← instantiateMVars (mkAppN c args)
      let (found, valid) ← usesPort R inst (← instantiateMVars (← inferType proof))
      unless found && valid do failure
      let r ← abstractMVars proof
      return r.expr) | continue
    thms ← thms.add (.other n) #[] proof (inv := true)
  return thms

/-- The theorem with the statement `type` for the reals `R` instead of those of HOL, and a proof -/
def portTheorem (thms : SimpTheorems) (R type proof : Expr) : MetaM (Expr × Expr) := do
  -- type variables and their instances
  let rec prefix_ : Expr → Nat
    | .forallE _ (.sort _) b _ => prefix_ b + 1
    | .forallE _ _ b .instImplicit => prefix_ b + 1
    | _ => 0
  forallBoundedTelescope type (some (prefix_ type)) fun xs body => do
    let config : Simp.Config := { failIfUnchanged := false, beta := true, eta := false, iota := false, zeta := false }
    let ctx ← Simp.mkContext (config := config) (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    let methods := Simp.mkDefaultMethodsCore #[]
    let methods := { methods with pre := ofHolPre R >> methods.pre, post := ofHolPost >> methods.post }
    let (r, _) ← Simp.main body ctx (methods := methods)
    let pf := mkAppN proof xs
    let pf ← match r.proof? with
      | some h => mkEqMP h pf
      | none => pure pf
    return (← mkForallFVars xs r.expr, ← mkLambdaFVars xs pf)

/-- Theorems of HOL Light for a type of reals with a `HOL.RealPort`; see `HOL/Port/Command.lean`. -/
syntax (name := holTransfer) "hol_transfer " term " : " ("*" <|> (ppSpace ident)+) : command

@[command_elab holTransfer] def elabHolTransfer : CommandElab := fun stx => do
  let ns ← getCurrNamespace
  liftTermElabM do
    let R ← instantiateMVars (← Term.elabType stx[1])
    if (← synthInstance? (mkApp (.const ``RealPort []) R)).isNone then
      throwErrorAt stx[1] "hol_transfer: no instance of `HOL.RealPort` for {R}"
    let thms ← reversed R
    let names : Array (Syntax × Name) ← if stx[3].isOfKind nullKind then pure (stx[3].getArgs.map fun s => (s, s.getId)) else do
      let env ← getEnv
      let l := env.constants.fold (init := #[]) fun l n i =>
        if n.getPrefix == `HOL.Native && (i.type.find? (·.isConstOf `HOL.Types.real)).isSome then
          l.push (n.replacePrefix `HOL.Native .anonymous) else l
      pure ((l.qsort Name.lt).map (stx[3], ·))
    let mut found := #[]
    for (ref, n) in names do
      let full := `HOL.Native ++ n
      match (← getEnv).find? full with
      | some info => found := found.push (ref, n, info)
      | none => logErrorAt ref m!"hol_transfer: there is no theorem {full}"
    if found.size < names.size then return
    -- a failure must not leave a part of the theorems behind
    let env ← getEnv
    try
      for (ref, n, info) in found do
        withRef ref do
          let (type, proof) ← portTheorem thms R info.type (.const info.name [])
          checkAxioms ref type
          checkAxioms ref proof
          let decl := ns ++ n
          addDecl (.thmDecl { name := decl, levelParams := [], type, value := proof })
          addDocStringCore decl s!"The theorem `{n}` of HOL Light"
          unless ref.isAtom do Term.addTermInfo' ref (.const decl []) (isBinder := true)
    catch e =>
      setEnv env
      throw e

end HOL.Frontend.Port
