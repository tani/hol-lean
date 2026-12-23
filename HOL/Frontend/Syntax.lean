import HOL.Frontend.State
import HOL.Proof.Tactics
/-
The syntax of tactics and other ML expressions in the commands of the frontend.

A *HOL block* is a Lean term in which some notations of ML, as HOL Light uses it with its
preprocessor (`pa_j`, John Harrison and others), are allowed in addition:

  `!x. P x`, `:num`           quotations; elsewhere in a Lean file `` `foo`` stays a name
  REWRITE_TAC[ADD; MULT]      no space before `[`, `(` and a quotation; `;` in lists
  SPEC(`1`)(ADD_SYM)          several arguments without spaces
  INST[`1`,`m:num`] th        `,` for pairs in lists
  fun th -> MP_TAC th
  NUM_REDUCE_CONV `1 + 1`     a function that takes the value of a quotation
  MATCH_MP_TAC o GEN_ALL

The namespace `HOL` is open in a block.  Quotations are parsed as HOL terms when the
block is elaborated, so that mistakes are reported at the quotation.  Every operand of
`THEN` etc. is marked with its position, so that a failing tactic is reported there, with
the goal at which it failed.
-/
namespace HOL.Frontend
open Lean Parser

/-! ### Parsers -/

/-- The parser option that is set inside of HOL blocks only. -/
def blockOption : Name := `hol.block

/-- Outside of HOL blocks, fail like a term parser at a token that begins no term. -/
def inBlockFn : ParserFn := fun c s =>
  if c.options.getBool blockOption then s else
  let s := tokenFn ["term"] c s
  if s.hasError then s else s.mkUnexpectedTokenError "term"

/-- Succeeds in HOL blocks only, without consuming anything. -/
def inBlock : Parser := { fn := inBlockFn, info := epsilonInfo }
@[combinator_parenthesizer inBlock] def inBlock.parenthesizer : PrettyPrinter.Parenthesizer := pure ()
@[combinator_formatter inBlock] def inBlock.formatter : PrettyPrinter.Formatter := pure ()

/-- `quotation` for the tables of the term parser: with the tokens Lean sees at a backquote. -/
def quotationTk : Parser := { quotation with info := {
  collectTokens := ("`" :: ·)
  firstTokens := .tokens ["`", "name", "`("] } }
@[combinator_parenthesizer quotationTk] def quotationTk.parenthesizer := quotation.parenthesizer
@[combinator_formatter quotationTk] def quotationTk.formatter := quotation.formatter

/-- Parse with the notations of HOL blocks and the namespace `HOL` opened. -/
def withBlockFn (p : ParserFn) : ParserFn := adaptUncacheableContextFn (fun c =>
  let env := parserExtension.activateScoped c.env `HOL
  { c with
    env
    openDecls := .simple `HOL [] :: c.openDecls
    options := c.options.setBool blockOption true
    tokens := (parserExtension.getState env).tokens }) p

def withBlock (p : Parser) : Parser := withFn withBlockFn p
@[combinator_parenthesizer withBlock] def withBlock.parenthesizer
  (p : PrettyPrinter.Parenthesizer) := p
@[combinator_formatter withBlock] def withBlock.formatter (p : PrettyPrinter.Formatter) := p

/-- An ML expression of HOL Light, see the beginning of `HOL/Frontend/Syntax.lean`. -/
def holBlock := leading_parser withBlock termParser
@[combinator_parenthesizer holBlock] def holBlock.parenthesizer : PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.node.parenthesizer ``holBlock (termParser.parenthesizer 0)
@[combinator_formatter holBlock] def holBlock.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.node.formatter ``holBlock termParser.formatter

/-- `` `tm` `` or `` `:ty` `` in a HOL block. -/
@[term_parser] def blockQuote := leading_parser:maxPrec inBlock >> quotationTk

private def elems : Parser :=
  sepBy (withoutPosition termParser) ", " (symbol ", " <|> symbol "; ") (allowTrailingSep := true)
/-- `[A; B; C]` in a HOL block.  The separator `,` is that of Lean's lists or makes pairs, see `expandBlock`. -/
@[term_parser] def blockList := leading_parser:maxPrec inBlock >> "[" >> elems >> "]"
/-- `fun x -> e` in a HOL block. -/
@[term_parser] def blockFun := leading_parser:maxPrec
  inBlock >> "fun " >> many1 (ppSpace >> termParser maxPrec) >> " -> " >> termParser

private def openParenFn : ParserFn := fun c s =>
  if h : c.atEnd s.pos then s.mkEOIError else
  if c.get' s.pos h == '(' then s else s.mkError "'('"
private def openParen : Parser := { fn := openParenFn, info := epsilonInfo }
@[combinator_parenthesizer openParen] private def openParen.parenthesizer :
  PrettyPrinter.Parenthesizer := pure ()
@[combinator_formatter openParen] private def openParen.formatter : PrettyPrinter.Formatter := pure ()

/-- An application without a space, `REWRITE_TAC[th]`, in a HOL block. -/
@[term_parser] def blockApp := trailing_parser:maxPrec:maxPrec
  checkNoWsBefore >> inBlock >> (blockList <|> blockQuote <|> (openParen >> termParser maxPrec))

/-- An application `f a b` of which an argument has a quotation; made by `expandBlock`, see `elabQuoteApp`. -/
@[term_parser] def quoteApp := leading_parser:maxPrec "hol_app% " >> termParser maxPrec >> many1 (ppSpace >> termParser maxPrec)

/-- A `quoteApp` that is translated already; made by `resolve`. -/
@[term_parser] def resolvedApp := leading_parser:maxPrec "hol_resolved% " >> termParser maxPrec

/-- `[a, b, c]` in a HOL block: a list with three elements, or as in ML with one, the triple `a, b, c`; made by
`expandBlock`, see `elabCommaList`. -/
@[term_parser] def commaList := leading_parser:maxPrec "hol_list% " >> many1 (ppSpace >> termParser maxPrec)

/-! ### Translation to Lean's syntax -/

/-- So that functions like `TAUT` can be used as conversions, `CONV_TAC TAUT`. -/
instance : Coe (HolM HOL.Term → HolM Thm) Conv := ⟨fun c => return fun tm => c tm⟩

/-- Mark a tactic with its position in the file. -/
def located (start stop : Nat) (tac : Tactic) : Tactic := do
  let fail (g : Option Goal) (e : String) : HolM Goalstate := do
    -- the innermost position counts
    if e.startsWith "\x01" then failwith e
    modify fun st => { st with failed_goal := g }
    failwith s!"\x01{start}:{stop}\x01{e}"
  let tac ← tryCatch tac fun e => do discard <| fail none e; failwith e
  return fun g => tryCatch (tac g) (fail (some g))

/-- Position, if known, and text of an error message. -/
def splitError (e : String) : Option (Nat × Nat) × String :=
  match e.splitOn "\x01" with
  | "" :: pos :: msg => (do
      let [a, b] := pos.splitOn ":" | none
      return (← a.toNat?, ← b.toNat?), "\x01".intercalate msg)
  | _ => (none, e)

/-- The infix operators on tactics, conversions and theorem tacticals. -/
private def operators : List (Name × Name) := [
  (`HOL.term_THEN_, ``then_), (`HOL.term_THENL_, ``thenl_), (`HOL.term_ORELSE_, ``orelse_),
  (`HOL.term_THENC_, ``thenc_), (`HOL.term_ORELSEC_, ``orelsec_),
  (`HOL.term_THEN_TCL_, ``then_tcl_), (`HOL.term_ORELSE_TCL_, ``orelse_tcl_)]
private def tacticals : List Name := [`HOL.term_THEN_, `HOL.term_THENL_, `HOL.term_ORELSE_]

/-- The application without a space, where other readings of `f[x]` are possible -/
private def blockApp? (stx : Syntax) : Option Syntax :=
  if stx.isOfKind ``blockApp then some stx
  else if stx.isOfKind choiceKind then stx.getArgs.find? (·.isOfKind ``blockApp)
  else none

/-- A function and arguments, with applications without a space undone.  Application associates to the left with
or without spaces: `f(a)(b)`, which is parsed as `f` applied to `(a)(b)`, is `f a b`. -/
private partial def flatten (stx : Syntax) : Syntax × Array Syntax :=
  if let some stx := blockApp? stx then
    let (f, as) := flatten stx[0]
    (f, argument as stx[1])
  else if stx.isOfKind ``Lean.Parser.Term.app then
    let (f, as) := flatten stx[0]
    (f, stx[1].getArgs.foldl argument as)
  else (stx, #[])
where
  argument (as : Array Syntax) (a : Syntax) : Array Syntax :=
    if (blockApp? a).isSome then
      let (b, bs) := flatten a
      as.push b ++ bs
    else as.push a

/-- The elements of a list in a HOL block, and whether `,` is certain to make pairs, as it is besides `;` -/
private def listElements (stx : Syntax) : MacroM (Array Lean.Term × Bool) := do
  let args := stx.getArgs
  let isSemi (s : Syntax) : Bool := s.isAtom && s.getAtomVal.trimAscii == ";"
  unless args.any isSemi do return (stx.getSepArgs.map (⟨·⟩), false)
  let mut groups : Array (Array Lean.Term) := #[#[]]
  for h : i in [0:args.size] do
    if i % 2 = 0 then groups := groups.modify (groups.size - 1) (·.push ⟨args[i]⟩)
    else if isSemi args[i] then groups := groups.push #[]
  let es ← (groups.filter (!·.isEmpty)).mapM fun
    | #[e] => return e
    | es => `(($(es[0]!), $(es.extract 1 es.size),*))
  return (es, true)

/-- Translate the notations of ML and mark tactics. -/
partial def expandBlock (stx : Syntax) : MacroM Syntax := withRef stx do
  if stx.isOfKind choiceKind then
    let mine := stx.getArgs.find? fun s => [``blockApp, ``blockList, ``blockFun, ``blockQuote].contains s.getKind
    match mine with
    | some s => return ← expandBlock s
    | none => return stx.setArgs (← stx.getArgs.mapM expandBlock)
  if stx.isOfKind ``blockApp || stx.isOfKind ``Lean.Parser.Term.app then
    let (f, as) := flatten stx
    -- `f a o g b` is `(f a) o (g b)`
    let isO (s : Syntax) : Bool := s.isIdent && s.getId.eraseMacroScopes == `o
    let parts := as.foldl (init := #[#[f]]) fun parts a =>
      if isO a then parts.push #[] else parts.modify (parts.size - 1) (·.push a)
    let parts ← parts.mapM fun p => do
      let p ← p.mapM fun a => return (⟨← expandBlock a⟩ : Lean.Term)
      let some f := p[0]? | Macro.throwError "an argument of `o` is missing"
      if p.size = 1 then return f
      let as := p.extract 1 p.size
      if as.any (·.raw.find? (·.isOfKind ``blockQuote) |>.isSome) then
        return ⟨.node stx.getHeadInfo ``quoteApp #[mkAtom "hol_app% ", f, mkNullNode as]⟩
      let r ← `($f $as*)
      return ⟨r.raw.setInfo stx.getHeadInfo⟩
    let some last := parts.back? | return stx
    return ← parts.pop.foldrM (init := last.raw) fun f g => do
      return (← `($f ∘ $(⟨g⟩))).raw
  if stx.isOfKind ``blockList then
    let (es, certain) ← listElements (stx[1].setArgs (← stx[1].getArgs.mapM expandBlock))
    if certain || es.size < 2 then return (← `([$es,*])).raw
    return .node stx.getHeadInfo ``commaList #[mkAtom "hol_list% ", mkNullNode es]
  if stx.isOfKind ``blockFun then
    let xs ← stx[1].getArgs.mapM fun a => return (⟨← expandBlock a⟩ : Lean.Term)
    return (← `(fun $[$xs:term]* => $(⟨← expandBlock stx[3]⟩))).raw
  let stx' := stx.setArgs (← stx.getArgs.mapM expandBlock)
  let some op := operators.lookup stx.getKind | return stx'
  let l := stx'[0]
  let mut r := stx'[2]
  if stx.isOfKind `HOL.term_THENL_ then
    -- mark the tactics of the list
    let orig := stx[2]
    if r.isOfKind ``commaList then
      let es : Array Lean.Term := r[1].getArgs.map (⟨·⟩)
      r := (← `([$es,*])).raw
    if orig.isOfKind ``blockList || orig.isOfKind `«term[_]» || orig.isOfKind choiceKind then
      if let `([$es,*]) := r then
        let orig := if orig.isOfKind choiceKind then orig[0] else orig
        let es' ← (orig[1].getSepArgs.zip es.getElems).mapM fun (o, e) => do
          return (⟨← mark o e⟩ : Lean.Term)
        r := (← `([$es',*])).raw
  else if tacticals.contains stx.getKind then r ← mark stx[2] r
  let l ← if tacticals.contains stx.getKind then mark stx[0] l else pure l
  return (← `($(mkCIdent op) $(⟨l⟩) $(⟨r⟩))).raw
where
  /-- Mark the tactic `stx`, which comes from `orig`. -/
  mark (orig stx : Syntax) : MacroM Syntax := withRef orig do
    if tacticals.contains orig.getKind then return stx else
    let some r := orig.getRange? | return stx
    return (← `(HOL.Frontend.located $(quote r.start.byteIdx) $(quote r.stop.byteIdx)
      ($(⟨stx⟩) : HOL.Tactic))).raw

/-- The term that a block of type `HOL.Tactic` stands for. -/
def expandTactic (block : Syntax) : MacroM Lean.Term := do
  return ⟨← expandBlock.mark block[0] (← expandBlock block[0])⟩

/-! ### Quotations -/

section
open Elab Term

/-- The text of a quotation, and whether it is a type. -/
def quotationText (stx : Syntax) : String × Bool :=
  let text := (stx.isLit? `HOL.quotation).getD "``"
  let text := ((text.drop 1).dropEnd 1).toString
  if text.startsWith ":" then ((text.drop 1).toString, true) else (text, false)

variable {m : Type → Type} [Monad m] [MonadEnv m] [MonadError m] [MonadLog m] [AddMessageContext m]
  [MonadOptions m]

/-- Log the warnings of a computation. -/
def logHolWarnings (ref : Syntax) (st : HolState) : m Unit := do
  for w in st.messages.reverse do
    let w := if w.startsWith "Warning: " then (w.drop 9).toString else w
    logWarningAt ref (toMessageData w)

/-- Run a computation in the present state, not changing it; errors are reported at `ref`. -/
def runAt {α : Type} (ref : Syntax) (x : HolM α) : m α := do
  match x.run (← getHol) with
  | .ok a st => logHolWarnings ref st; return a
  | .error e _ => throwErrorAt ref (toMessageData (splitError e).2)

/-- The term in a quotation. -/
def quotationTerm (stx : Syntax) : m HOL.Term := do
  let (text, isType) := quotationText stx
  if isType then throwErrorAt stx "a HOL term is expected here, not a type"
  runAt stx (parse_term text)

@[term_elab blockQuote] def elabBlockQuote : TermElab := fun stx ty? => do
  let (text, isType) := quotationText stx[0]
  if isType then
    discard <| runAt stx[0] (parse_type text)
    elabTerm (← `(HOL.parse_type $(quote text))) ty?
  else
    discard <| runAt stx[0] (parse_term text)
    elabTerm (← `(HOL.parse_term $(quote text))) ty?

/-- `HolM α` for a type variable `α` that is returned, if the type has this form -/
private def holM? (ty : Expr) : MetaM (Option Expr) := do
  if (← Meta.whnfR ty).getAppFn.isMVar then return none
  let α ← Meta.mkFreshExprMVar (mkSort 1)
  if ← Meta.withReducible (Meta.isDefEq ty (.app (.const ``HolM []) α)) then return ← instantiateMVars α
  return none

/-- The computations whose values an application needs, with names for the values -/
private abbrev LiftM := StateRefT (Array (Ident × Lean.Term)) TermElabM

private def lift (e : Lean.Term) : LiftM Lean.Term := do
  let x := mkIdent (← MonadQuotation.addMacroScope (.mkSimple s!"x{(← get).size}"))
  modify (·.push (x, e))
  return x

/-- Whether `[a, b]`, where a list with elements of the type `ty` is expected, is a list with the elements `a` and
`b`, and not one with the pair `a, b`.  The first element decides. -/
private partial def isElement (a : Lean.Term) (ty : Expr) : TermElabM Bool := do
  let ty ← Meta.whnfR (← instantiateMVars ty)
  let .app (.app (.const ``Prod _) A) B := ty | return true
  match a with
  | `(($a, $as,*)) =>
    let b ← match as.getElems with
      | #[b] => pure b
      | as => `(($(as[0]!), $(as.extract 1 as.size),*))
    return (← isElement a A) && (← isElement b B)
  | `(($a)) => isElement a ty
  | _ =>
    if a.raw.isOfKind ``blockQuote then return false
    withoutModifyingState do
      let some t ← observing? do Meta.whnfR (← instantiateMVars (← Meta.inferType (← elabTerm a none)))
        | return true
      let t ← match ← holM? t with
        | some α => Meta.whnfR α
        | none => pure t
      return t.getAppFn.isMVar || t.isAppOf ``Prod

/-- The list that a `commaList` stands for, where elements of the type `ty` are expected -/
private def commaListAs (as : Array Lean.Term) (ty : Expr) : TermElabM Lean.Term := do
  if ← isElement as[0]! ty then `([$as,*]) else `([($(as[0]!), $(as.extract 1 as.size),*)])

/-- `[a, b]` is a list with one pair where a list of pairs is expected and `a` is none, as in ``INST[`1`,`x:num`]``. -/
@[term_elab commaList] def elabCommaList : TermElab := fun stx ty? => do
  let as : Array Lean.Term := stx[1].getArgs.map (⟨·⟩)
  if let some ty := ty? then
    if let .app (.const ``List _) A ← Meta.whnfR (← instantiateMVars ty) then
      return ← elabTerm (← withRef stx <| commaListAs as A) ty?
  elabTerm (← withRef stx `([$as,*])) ty?

/-- Replace the computations in the argument `a`, for a parameter of the type `ty`, by names for their
values, where the parameter is a value.  Applications in `a` are resolved. -/
private partial def liftArg (a : Lean.Term) (ty : Expr) : LiftM Lean.Term := withRef a do
  let ty ← Meta.whnfR (← instantiateMVars ty)
  if a.raw.isOfKind ``blockQuote then
    let isType := (quotationText a.raw[0]).2
    if ty.isConstOf (if isType then ``Ty else ``HOL.Term) then return ← lift a
    return a
  if let `(($a)) := a then return ← `(($(← liftArg a ty)))
  if let .app (.app (.const ``Prod _) A) B := ty then
    if let `(($a, $as,*)) := a then
      let a ← liftArg a A
      let b ← match as.getElems with
        | #[b] => liftArg b B
        | as => do liftArg (← `(($(as[0]!), $(as.extract 1 as.size),*))) B
      return ← `(($a, $b))
  if let .app (.const ``List _) A := ty then
    let a ← if a.raw.isOfKind ``commaList then commaListAs (a.raw[1].getArgs.map (⟨·⟩)) A else pure a
    if let `([$as,*]) := a then return ← `([$(← as.getElems.mapM (liftArg · A)),*])
  unless a.raw.isOfKind ``resolvedApp do return a
  if ty.isForall || ty.getAppFn.isMVar || (← holM? ty).isSome then return a
  let α? ← try holM? (← Meta.inferType (← elabTerm a none)) catch _ => pure none
  if α?.isSome then lift a else return a

/-- The kinds of terms in which `resolve` looks for applications.  They bind no variables. -/
private def transparentKinds : List Name := [``quoteApp, ``commaList, ``Lean.Parser.Term.app, ``Lean.Parser.Term.paren,
  ``Lean.Parser.Term.tuple, ``Lean.Parser.Term.typeAscription, `«term[_]», `«term_∘_», nullKind]

/-- Translate the applications to quotations, `quoteApp`, in `stx` to ordinary ones.  Each is translated once, from
the inside, before the applications around it ask for its type; if elaborating it translated it again, the time
would grow exponentially with the depth. -/
private partial def resolve (stx : Syntax) : TermElabM Syntax := do
  unless transparentKinds.contains stx.getKind do return stx
  let stx := stx.setArgs (← stx.getArgs.mapM resolve)
  unless stx.isOfKind ``quoteApp do return stx
  let f : Lean.Term := ⟨stx[1]⟩
  let args : Array Lean.Term := stx[2].getArgs.map (⟨·⟩)
  let plain : Lean.Term := ⟨(Syntax.mkApp f args).raw.setInfo stx.getHeadInfo⟩
  let lifted : LiftM (Option Lean.Term) := do
    let mut ty ← instantiateMVars (← Meta.inferType (← elabTerm f none))
    let mut f := f
    let mut as := #[]
    for a in args do
      ty ← Meta.whnfR ty
      repeat
        let .forallE _ d b bi := ty | break
        if bi.isExplicit then break
        ty ← Meta.whnfR (b.instantiate1 (← Meta.mkFreshExprMVar d))
      unless ty.isForall do
        let some α ← holM? ty | return none
        f ← lift (if as.isEmpty then f else Syntax.mkApp f as)
        as := #[]
        ty ← Meta.whnfR α
      let .forallE _ d b .default := ty | return none
      as := as.push (← liftArg a d)
      ty := b.instantiate1 (← Meta.mkFreshExprMVar d)
    let e := Syntax.mkApp f as
    if (← holM? ty).isSome then return some e
    return some (← `(pure $e))
  let r ← withFreshMacroScope <| withRef stx <| withoutModifyingState do
    try
      let (some e, xs) ← lifted.run #[] | return none
      if xs.isEmpty then return none
      return some (← xs.foldrM (init := e) fun (x, c) e => `(Bind.bind (m := HOL.HolM) $c fun $x => $e))
    catch _ => return none
  return .node stx.getHeadInfo ``resolvedApp #[mkAtom "hol_resolved% ", (r.getD plain).raw]

/-- An application of a function to arguments with quotations.  A quotation is a computation, as is a rule
applied to one.  Many functions take computations, and then this is an ordinary application.  Functions
on syntax and conversions take values: `` NUM_REDUCE_CONV `1 + 1` `` or `` mk_thm ([], `p:bool`) `` stand for
`do let x ← ...; mk_thm ([], x)`.  In the same way the value of a computation is applied, such as
`REWRITE_CONV [ADD]`.  This is decided by the type of the function. -/
@[term_elab quoteApp] def elabQuoteApp : TermElab := fun stx ty? => do elabTerm (← resolve stx) ty?

@[term_elab resolvedApp] def elabResolvedApp : TermElab := fun stx ty? => elabTerm stx[1] ty?

/-- Elaborate an expanded block with the namespace `HOL` opened. -/
def elabBlock (block : Lean.Term) (type : Expr) : TermElabM Expr :=
  withTheReader Core.Context (fun c => { c with
    openDecls := .simple `HOL [] :: c.openDecls }) do
  withOptions (·.setBool `autoImplicit false) do
  withoutErrToSorry do
    let e ← withSynthesize <| elabTermEnsuringType block type
    let e ← instantiateMVars e
    if e.hasExprMVar then throwErrorAt block "this expression has unresolved holes{indentExpr e}"
    return e

/-- Run `e : TacticM Unit`. -/
def evalAction (e : Expr) : Lean.Elab.Tactic.TacticM Unit := Lean.Elab.Tactic.withMainContext do
  let e ← exprToSyntax e
  Lean.Elab.Tactic.evalTactic (← `(tactic| run_tac $e:term))

/-- Run `e : TacticM Unit` for a command. -/
def evalActionCommand (e : Expr) : TermElabM Unit := do
  let g ← Meta.mkFreshExprMVar (mkConst ``True)
  discard <| Lean.Elab.Tactic.run g.mvarId! do
    evalAction e
    Lean.Elab.Tactic.setGoals []
end

end HOL.Frontend
