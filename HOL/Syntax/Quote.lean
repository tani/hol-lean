import HOL.Syntax.Parser
import Lean.Elab.Command
/-
Quotations.  Where upstream writes a term or type in backquotes, write

  hol!`!x. P x ==> ?y. P y`        : HolM Term
  hol!`:num->bool`                 : HolM Ty

The text between the backquotes is raw: backslashes stand for themselves, as in
hol!`\x. ~(p /\ q x)`, and it may extend over several lines.  It is parsed when the
computation runs, with the constants and the parse status of that time.  In a `do`
block one writes `(← hol!`p /\ q`)`.

This is what the camlp5 extension `pa_j` does for HOL Light (John Harrison): a
quotation beginning with a colon is a type, any other one a term.  Inside of the commands
of `HOL/Frontend` quotations are written without `hol!`.
-/
namespace HOL
open Lean Parser

/-- The raw text of a quotation, with its backquotes. -/
def quotationFn : ParserFn := fun c s =>
  let start := s.pos
  if h : c.atEnd start then s.mkEOIError ["'`'"] else
  if c.get' start h != '`' then s.mkUnexpectedError "expected '`' and a HOL quotation" else
  let s := takeUntilFn (· == '`') c (s.next' c start h)
  if h : c.atEnd s.pos then { s with pos := start }.mkError "'`' at the end of the HOL quotation"
  else mkNodeToken `HOL.quotation start true c (s.next' c s.pos h)

def quotation : Parser := withAntiquot (mkAntiquot "quotation" `HOL.quotation) { fn := quotationFn }

@[combinator_parenthesizer quotation] def quotation.parenthesizer :=
  PrettyPrinter.Parenthesizer.visitToken
@[combinator_formatter quotation] def quotation.formatter :=
  PrettyPrinter.Formatter.visitAtom `HOL.quotation

/-- A HOL Light term or, beginning with a colon, type: `` hol!`!x. P x` : HolM Term ``,
`` hol!`:num` : HolM Ty ``. -/
@[term_parser] def holQuotation := leading_parser:maxPrec "hol!" >> quotation

@[macro holQuotation] def expandHolQuotation : Macro := fun stx => do
  let some text := stx[1].isLit? `HOL.quotation | Macro.throwUnsupported
  let text := ((text.drop 1).dropEnd 1).toString
  if text.startsWith ":" then `(HOL.parse_type $(quote (text.drop 1).toString))
  else `(HOL.parse_term $(quote text))

end HOL
