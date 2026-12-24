import HOL.Frontend.Syntax
import HOL.Export.Export
import HOL.Certify.Derivation
import HOL.Proof.Recursion
/-
Commands for working with HOL Light in Lean files.

  hol_prove NAME : `tm` by tac               let NAME = prove(`tm`, tac);;
  hol_define NAME : `f x = ...`              let NAME = new_definition `...`;;
  hol_new_recursive_definition NAME ax : `...`
                                             let NAME = new_recursive_definition ax `...`;;
  hol_new_inductive_definition (A, B, C) : `...`
                                             let A,B,C = new_inductive_definition `...`;;
  hol_define_type (IND, REC) : "t = C A | D t"
                                             let IND,REC = define_type "t = C A | D t";;
  hol_define_rec NAME : `...`                let NAME = define `...`;;
  hol_let NAME := e                          let NAME = e;;      e : HolM Thm
  hol_let (A, B) := e, (A, B, C) := e        let A,B = e;;
  hol_do e                                   e;;                 e : HolM Unit
  hol_check `tm`, hol_check `:ty`            show a term with its type, or a type
  hol_thm NAME                               show a theorem
  hol_eval e                                 show the value of e : HolM Thm, HolM Term, ...
  hol_export NAME as leanName                export a theorem as a Lean theorem
  hol_certify NAME                           prove in Lean that a theorem is derivable

Tactics and expressions are HOL blocks, see `HOL/Frontend/Syntax.lean`.  A theorem `NAME`
is stored in the state under this name; the Lean function `NAME : HolM Thm` fetches it.
A name cannot be used for two different theorems, since exported proofs refer to
theorems by name.  The same theorem can be given its name again; the first proof stays.

`hol_prove` adds a theorem and changes nothing else.  The commands for definitions change
the state, and define the Lean counterparts of new constants and types right away, so
that all modules agree on them.
-/
namespace HOL.Frontend
open Lean Elab Command Term

/-! ### Evaluation -/

/-- A syntax node that only has a position. -/
def posRef (start stop : Nat) : Syntax := .atom (.synthetic ⟨start⟩ ⟨stop⟩ true) ""

/-- Report the failure of a tactic. -/
def throwTactic {α : Type} (ref : Syntax) (e : String) (st : HolState) (tm : HOL.Term) (tac : Tactic) :
    MetaM α := do
  let (pos?, msg) := splitError e
  let ref := match pos? with
    | some (a, b) => posRef a b
    | none => ref
  let render (g : Goal) : String := match (string_of_goal g).eval st with
    | .ok s => s.trimAsciiEnd.toString
    | .error e => e
  if msg == "TAC_PROOF: Unsolved goals" then
    let goals := match (do (← by_ tac) (← mk_goalstate ([], tm))).eval st with
      | .ok (_, gs, _) => gs
      | .error _ => []
    let text := String.join (goals.map (render · ++ "\n"))
    throwErrorAt ref s!"unsolved goals ({goals.length}){text}"
  let msg := if msg.isEmpty then "the tactic failed" else msg
  match pos?, st.failed_goal with
  | some _, some g => throwErrorAt ref m!"{msg}\nThe goal was{render g}"
  | _, _ => throwErrorAt ref m!"{msg}"

/-- Fail if the name belongs to another theorem. -/
def checkFresh (ref : Syntax) (st : HolState) (name : String) (th : Thm) : CoreM Unit := do
  if let some old := st.theorems[name]? then
    unless old.equals th do
      let s := ((string_of_thm old).eval st).toOption.getD ""
      throwErrorAt ref "there is already another theorem {name} in HOL Light\n  {s}"

/-- Reject code that uses a Lean axiom other than the usual three, or `sorry`: a value of
type `Thm` made with it need not be a theorem. -/
def checkAxioms (ref : Syntax) (e : Expr) : TermElabM Unit := do
  for c in (← instantiateMVars e).getUsedConstants do
    for ax in ← collectAxioms c do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        if ax == ``sorryAx then throwErrorAt ref "HOL Light cannot use code that depends on 'sorry'"
        throwErrorAt ref "HOL Light cannot use code that depends on the Lean axiom '{ax}'"

/-- The axioms among the newest `n` declarations that are not axioms of HOL Light. -/
def newAxioms : Nat → Decls → List HOL.Term
  | n + 1, d :: T =>
    let l := newAxioms n T
    match d with
    | .newAxiom φ => if Std.okDecl T d then l else φ :: l
    | _ => l
  | _, _ => []

/-- Prove a theorem and add it under the name. -/
def proveCore (name text : String) (start stop : Nat) (tac : Tactic) : Lean.Elab.Tactic.TacticM Unit := do
  let ref := posRef start stop
  let st ← getHol
  match (parse_term text).run st with
  | .error e _ => throwErrorAt ref e
  | .ok tm st => match (prove (tm, tac)).run { st with messages := [] } with
    | .error e st' => throwTactic ref e st' tm tac
    | .ok th st' =>
      logHolWarnings ref st'
      if st'.theory.size != st.theory.size then
        throwErrorAt ref "the proof makes declarations"
      checkFresh ref st name th
      addHolThms [(name, th)]

/-- Run a phrase with theorems as values, and store them.  The state changes. -/
def phraseCore (names : List String) (start stop : Nat) (x : HolM (List Thm)) :
    Lean.Elab.Tactic.TacticM Unit := do
  let ref := posRef start stop
  let old ← getHol
  match x.run { old with messages := [] } with
  | .error e _ => throwErrorAt ref (splitError e).2
  | .ok ths st =>
    logHolWarnings ref st
    for (n, th) in names.zip ths do checkFresh ref old n th
    let thms := (names.zip ths).foldl (fun m (n, th) => m.insert n th) st.theorems
    -- names stay with their theorems, and with the proofs of them that others refer to
    let mut thms := thms
    for (n, th) in old.theorems do
      let some th' := thms[n]? | throwErrorAt ref "this removes the theorem {n} of HOL Light"
      checkFresh ref old n th'
      thms := thms.insert n th
    let st := { st with theorems := thms }
    setHol st
    if st.theory.size != old.theory.size then
      for ax in newAxioms (st.theory.size - old.theory.size) st.theory.decls do
        let text := ((string_of_term ax).eval st).toOption.getD ""
        logWarningAt ref m!"the axiom {text} is not one of HOL Light's three; {
          ""}the consistency proof does not cover the theory any more"
      try Export.exportDecls st.theory st.stored?
      catch e => logWarningAt ref m!"no Lean counterparts for the new declarations: {e.toMessageData}"

def phrase0 (start stop : Nat) (x : HolM Unit) := phraseCore [] start stop (do x; return [])
def phrase1 (n : String) (start stop : Nat) (x : HolM Thm) :=
  phraseCore [n] start stop (do return [← x])
def phrase2 (n m : String) (start stop : Nat) (x : HolM (Thm × Thm)) :=
  phraseCore [n, m] start stop (do let (a, b) ← x; return [a, b])
def phrase3 (n m k : String) (start stop : Nat) (x : HolM (Thm × Thm × Thm)) :=
  phraseCore [n, m, k] start stop (do let (a, b, c) ← x; return [a, b, c])

/-- What `hol_eval` can show. -/
class HolShow (α : Type) where
  /-- text for a value -/
  text : α → HolM String
instance : HolShow Thm := ⟨string_of_thm⟩
instance : HolShow HOL.Term := ⟨string_of_term⟩
instance : HolShow Ty := ⟨fun ty => return string_of_type ty⟩
instance : HolShow String := ⟨pure⟩
instance : HolShow Nat := ⟨fun n => return toString n⟩
instance : HolShow Bool := ⟨fun b => return toString b⟩
instance {α : Type} [HolShow α] : HolShow (List α) :=
  ⟨fun l => return "[" ++ "; ".intercalate (← l.mapM HolShow.text) ++ "]"⟩
instance {α β : Type} [HolShow α] [HolShow β] : HolShow (α × β) :=
  ⟨fun (a, b) => return "(" ++ (← HolShow.text a) ++ ", " ++ (← HolShow.text b) ++ ")"⟩

def evalCore {α : Type} [HolShow α] (start stop : Nat) (x : HolM α) : Lean.Elab.Tactic.TacticM Unit := do
  let ref := posRef start stop
  logInfoAt ref (← runAt ref (do HolShow.text (← x)))

/-! ### Commands -/

/-- `let NAME = prove(tm, tac);;` -/
syntax (name := holProve) (docComment)? "hol_prove " ident " : " quotation " by " holBlock : command
/-- `let NAME = new_definition tm;;` -/
syntax (name := holDefine) (docComment)? "hol_define " ident " : " quotation : command
/-- `let NAME = new_recursive_definition ax tm;;`, e.g. with the axiom `num_RECURSION`. -/
syntax (name := holRecDef) (docComment)?
  "hol_new_recursive_definition " ident ppSpace ident " : " quotation : command
/-- `let RULES,INDUCT,CASES = new_inductive_definition tm;;` -/
syntax (name := holIndDef) (docComment)?
  "hol_new_inductive_definition " "(" ident ", " ident ", " ident ")" " : " quotation : command
/-- `let IND,REC = define_type "tree = Leaf A | Node tree tree";;`: an inductive type with its theorems
for induction and recursion.  Afterwards `injectivity "tree"`, `distinctness "tree"` and
`cases "tree"` are theorems about its constructors.  Needs `HOL/Proof/Ind_types.lean`. -/
syntax (name := holDefineType) (docComment)?
  "hol_define_type " "(" ident ", " ident ")" " : " str : command
/-- `let NAME = define `...`;;`: a function by general recursion, whose clauses may have the forms
`!x. p x ==> f (c x) = ...` and call `f` at any smaller argument.  Needs `HOL/Proof/Define.lean`. -/
syntax (name := holDefineRec) (docComment)? "hol_define_rec " ident " : " quotation : command
/-- `let NAME = e;;` for theorems; also with `(A, B)` or `(A, B, C)` for tuples. -/
syntax (name := holLet) (docComment)? "hol_let " ident " := " holBlock : command
@[inherit_doc holLet] syntax (name := holLet2) (docComment)?
  "hol_let " "(" ident ", " ident ")" " := " holBlock : command
@[inherit_doc holLet] syntax (name := holLet3) (docComment)?
  "hol_let " "(" ident ", " ident ", " ident ")" " := " holBlock : command
/-- `e;;` for a phrase that only changes the state, such as `parse_as_infix ("+", (16, "right"))`. -/
syntax (name := holDo) "hol_do " holBlock : command
/-- Show a HOL term with its type, or a type. -/
syntax (name := holCheck) "hol_check " quotation : command
/-- Show a theorem of HOL. -/
syntax (name := holThmShow) "hol_thm " ident : command
/-- Show the value of an ML expression, e.g. a theorem or a term. -/
syntax (name := holEval) "hol_eval " holBlock : command
/-- Export a theorem of HOL as a theorem of Lean. -/
syntax (name := holExport) (docComment)? "hol_export " ident " as " ident : command
/-- Prove in Lean that a theorem of HOL is derivable, from its proof object.  `hol_certify NAME`
declares `NAME.theory`, the declarations its proof needs, `NAME.theory_wf`, that they are
acceptable, and `NAME.derivation : Derives NAME.theory hyps concl`.  Use `hol_certify NAME as n`
for another prefix.  This checks also the stored theorems used, and takes some milliseconds for
each inference. -/
syntax (name := holCertify) "hol_certify " ident (" as " ident)? : command

private def range (stx : Syntax) : Nat × Nat :=
  let r := stx.getRange?.getD ⟨0, 0⟩
  (r.start.byteIdx, r.stop.byteIdx)

private def nameOf (n : Ident) : String := n.getId.eraseMacroScopes.toString (escape := false)

private def fullName (n : Ident) : CommandElabM Name := do
  let id := n.getId.eraseMacroScopes
  if id.getRoot == `_root_ then return id.replacePrefix `_root_ .anonymous
  return (← getCurrNamespace) ++ id

/-- Is this the function for a theorem `NAME`, made by an earlier command? -/
private def isDefined (n : Ident) : CommandElabM Bool := do
  let some (.defnInfo d) := (← getEnv).find? (← fullName n) | return false
  return d.value == .app (.const ``HOL.thm []) (toExpr (nameOf n))

/-- Define `NAME : HolM Thm` for the theorem, if this is not done yet. -/
private def defineName (doc? : Option (TSyntax ``Parser.Command.docComment)) (n : Ident) :
    CommandElabM Unit := do
  if ← isDefined n then return
  elabCommand (← `($[$doc?:docComment]? def $n : HOL.HolM HOL.Thm := HOL.thm $(quote (nameOf n))))

/-- Fail before anything is run if the Lean name is taken. -/
private def checkName (n : Ident) : CommandElabM Unit := do
  let full ← fullName n
  if (← getEnv).contains full then throwErrorAt n "'{full}' has already been declared"

/-- The same for the name of a theorem, which may be that of the same theorem: `checkFresh` compares them. -/
private def checkTheoremName (n : Ident) : CommandElabM Unit := do
  unless ← isDefined n do checkName n

/-- Elaborate the block `b` of type `type` and run `f names.. start stop b`. -/
private def runPhrase (f : Name) (names : Array Ident) (type : Expr) (ref : Syntax) (b : Lean.Term) :
    CommandElabM Unit := do
  names.forM checkTheoremName
  for i in [1:names.size] do
    if (names.extract 0 i).any (nameOf · == nameOf names[i]!) then
      throwErrorAt names[i]! "the name {nameOf names[i]!} is given twice"
  let (start, stop) := range ref
  liftTermElabM do
    let e ← elabBlock b type
    checkAxioms ref e
    evalActionCommand <| mkAppN (mkConst f)
      (names.map (toExpr <| nameOf ·) ++ #[toExpr start, toExpr stop, e])

private def holM (e : Expr) : Expr := mkApp (mkConst ``HolM) e
private def pairT (a b : Expr) : Expr := mkApp2 (mkConst ``Prod [0, 0]) a b
private def thmT : Expr := mkConst ``Thm

/-- Run a definition `f text`, and name its results. -/
private def runDefinition (doc? : Option (TSyntax ``Parser.Command.docComment)) (phrase : Name)
    (names : Array Ident) (type : Expr) (q : Syntax) (mk : Lean.Term → CommandElabM Lean.Term) :
    CommandElabM Unit := do
  discard <| liftTermElabM (quotationTerm q)
  let tm ← `(HOL.parse_term $(quote (quotationText q).1))
  runPhrase phrase names (holM type) q (← mk tm)
  names.forM (defineName doc?)

elab_rules : command
  | `($[$doc:docComment]? hol_prove $n:ident : $q:quotation by $b:holBlock) => do
    checkTheoremName n
    let st ← getHol
    let (start, stop) := range n
    liftTermElabM do
      let tm ← quotationTerm q
      unless type_of tm = .bool do
        throwErrorAt q "the type of this term is {string_of_type (type_of tm)}, not bool"
      if let some old := st.theorems[nameOf n]? then
        unless aconv old.concl tm do
          throwErrorAt n "there is already another theorem {nameOf n} in HOL Light"
      let tac ← elabBlock (← liftMacroM (expandTactic b)) (mkConst ``HOL.Tactic)
      checkAxioms b tac
      evalActionCommand <| mkAppN (mkConst ``proveCore)
        #[toExpr (nameOf n), toExpr (quotationText q).1, toExpr start, toExpr stop, tac]
    defineName doc n
  | `($[$doc:docComment]? hol_define $n:ident : $q:quotation) =>
    runDefinition doc ``phrase1 #[n] thmT q fun tm => `(HOL.new_definition $tm)
  | `($[$doc:docComment]? hol_new_recursive_definition $n:ident $ax:ident : $q:quotation) =>
    runDefinition doc ``phrase1 #[n] thmT q fun tm => `(HOL.new_recursive_definition $ax $tm)
  | `($[$doc:docComment]? hol_new_inductive_definition ($n:ident, $m:ident, $k:ident) : $q:quotation) =>
    runDefinition doc ``phrase3 #[n, m, k] (pairT thmT (pairT thmT thmT)) q fun tm =>
      `(HOL.new_inductive_definition $tm)
  | `($[$doc:docComment]? hol_define_type ($n:ident, $m:ident) : $s:str) => do
    runPhrase ``phrase2 #[n, m] (holM (pairT thmT thmT)) s (← `($(mkIdent `HOL.define_type) $s))
    for n in [n, m] do defineName doc n
  | `($[$doc:docComment]? hol_define_rec $n:ident : $q:quotation) =>
    runDefinition doc ``phrase1 #[n] thmT q fun tm => `($(mkIdent `HOL.define) $tm)
  | `($[$doc:docComment]? hol_let $n:ident := $b:holBlock) => do
    runPhrase ``phrase1 #[n] (holM thmT) b ⟨← liftMacroM (expandBlock b.raw[0])⟩
    defineName doc n
  | `($[$doc:docComment]? hol_let ($n:ident, $m:ident) := $b:holBlock) => do
    runPhrase ``phrase2 #[n, m] (holM (pairT thmT thmT)) b ⟨← liftMacroM (expandBlock b.raw[0])⟩
    for n in [n, m] do defineName doc n
  | `($[$doc:docComment]? hol_let ($n:ident, $m:ident, $k:ident) := $b:holBlock) => do
    runPhrase ``phrase3 #[n, m, k] (holM (pairT thmT (pairT thmT thmT))) b
      ⟨← liftMacroM (expandBlock b.raw[0])⟩
    for n in [n, m, k] do defineName doc n
  | `(hol_do $b:holBlock) => do
    runPhrase ``phrase0 #[] (holM (mkConst ``Unit)) b ⟨← liftMacroM (expandBlock b.raw[0])⟩
  | `(hol_check $q:quotation) => liftTermElabM do
    let (text, isType) := quotationText q
    if isType then logInfo (← runAt q (do return "`:" ++ string_of_type (← parse_type text) ++ "`"))
    else
      let tm ← quotationTerm q
      logInfo (← runAt q (do return "`" ++ (← string_of_term tm) ++ "` : " ++ string_of_type (type_of tm)))
  | `(hol_thm $n:ident) => do
    let st ← getHol
    let some th := st.theorems[nameOf n]? | throwErrorAt n "there is no theorem {nameOf n} in HOL Light"
    logInfo (← liftCoreM <| runAt n (string_of_thm th))
  | `(hol_eval $b:holBlock) => do
    let (start, stop) := range b
    let t ← `(HOL.Frontend.evalCore $(quote start) $(quote stop) $(⟨← liftMacroM (expandBlock b.raw[0])⟩))
    liftTermElabM do
      evalActionCommand (← elabBlock t (← Meta.mkAppM ``Lean.Elab.Tactic.TacticM #[mkConst ``Unit]))
  | `($[$_doc:docComment]? hol_export $n:ident as $l:ident) => do
    let st ← getHol
    let name := nameOf n
    let some th := st.theorems[name]? | throwErrorAt n "there is no theorem {name} in HOL Light"
    checkName l
    let declName ← fullName l
    liftTermElabM do
      -- the proof is translated for the stored theorem, once for all uses
      let _ ← withRef n <| Export.exportCertified (th.store name) st.stored? declName
      addDeclarationRangesFromSyntax declName (← getRef) l
      if let some doc := _doc then addDocString declName (mkNullNode) doc
      Term.addTermInfo' l (mkConst declName) (isBinder := true)
  | `(hol_certify $n:ident $[as $l:ident]?) => do
    let st ← getHol
    let name := nameOf n
    unless st.theorems.contains name do throwErrorAt n "there is no theorem {name} in HOL Light"
    let l := l.getD n
    let declName ← fullName l
    for s in [`theory, `theory_wf, `derivation] do
      if (← getEnv).contains (declName ++ s) then
        throwErrorAt l "'{declName ++ s}' has already been declared"
    liftTermElabM do
      withRef n <| Certify.certify st.theory st.stored? name declName
      for s in [`theory, `theory_wf, `derivation] do
        addDeclarationRangesFromSyntax (declName ++ s) (← getRef) l

end HOL.Frontend
