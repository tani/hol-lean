import HOL.Syntax.Preterm
/-
Lexical analyzer, type and preterm parsers, following `parser.ml` of HOL Light
(John Harrison, Andrea Gabrielli, Marco Maggesi).

The grammar and the messages are those of upstream.  Alternatives with a common
beginning are factored where this avoids parsing something several times.  A
syntax error without a message (exception `Noparse`) is reported as "Noparse".
There are no user parsers, since they would be functions in the state.
-/
namespace HOL
open Pretype Preterm

/-! ### Lexical analysis -/

inductive Lexcode where
  | Ident (s : String)
  | Resword (s : String)
  deriving Repr, Inhabited, BEq

namespace Lexer

variable (unicode : Bool)

/-- Alphanumerics; with `unicode` also the letters of `CharClass.isunicode`. -/
def isalnum (c : Char) : Bool := CharClass.isalnum c || unicode && CharClass.isunicode c

/-- `simple_ident`: the longest string of alphanumerics, or of symbolics. -/
def simpleIdent (cs : List Char) : Option (List Char × List Char) :=
  match cs with
  | [] => none
  | c :: _ =>
    if isalnum unicode c then some (cs.span (isalnum unicode))
    else if CharClass.issymb c then some (cs.span CharClass.issymb) else none

/-- Underscores, possibly followed by a simple identifier. -/
def undertail (cs : List Char) : Option (List Char × List Char) :=
  match cs.span (· == '_') with
  | ([], _) => none
  | (u, rest) => match simpleIdent unicode rest with
    | some (i, rest) => some (u ++ i, rest)
    | none => some (u, rest)

partial def undertails (acc : List Char) (cs : List Char) : List Char × List Char :=
  match undertail unicode cs with
  | some (u, rest) => undertails (acc ++ u) rest
  | none => (acc, cs)

def ident (cs : List Char) : Option (List Char × List Char) :=
  (undertail unicode cs <|> simpleIdent unicode cs).map fun (i, rest) => undertails unicode i rest

/-- The bytes of a string, represented by characters up to 255. -/
def utf8Bytes (s : String) : List Char := s.toUTF8.toList.map fun b => Char.ofNat b.toNat

def hexDigit (c : Char) : Option Nat := num_of_string (String.ofList ['0', 'x', c])

/-- The bytes of a string literal up to the closing quote; `none` if it is missing.  The input consists of bytes,
or with `unicode` of characters. -/
partial def stringBody (acc : List Char) : List Char → Except String (Option (List Char × List Char))
  | [] => .ok none
  | '"' :: rest => .ok (some (acc.reverse, rest))
  | '\\' :: rest =>
    let err := .error "lex:unrecognized OCaml-style escape in string"
    match rest with
    | '\\' :: r => stringBody ('\\' :: acc) r
    | '"' :: r => stringBody ('"' :: acc) r
    | '\'' :: r => stringBody ('\'' :: acc) r
    | 'n' :: r => stringBody ('\n' :: acc) r
    | 'r' :: r => stringBody ('\r' :: acc) r
    | 't' :: r => stringBody ('\t' :: acc) r
    | 'b' :: r => stringBody (Char.ofNat 8 :: acc) r
    | ' ' :: r => stringBody (' ' :: acc) r
    | 'x' :: h :: l :: r => match hexDigit h, hexDigit l with
      | some h, some l => stringBody (Char.ofNat (16 * h + l) :: acc) r
      | _, _ => .error "int_of_string"
    | a :: b :: c :: r =>
      if [a, b, c].all Char.isDigit then
        let n := [a, b, c].foldl (fun n d => 10 * n + (d.toNat - 48)) 0
        if n < 256 then stringBody (Char.ofNat n :: acc) r else .error "Char.chr"
      else err
    | _ => err
  | c :: rest => stringBody
    (if unicode && c.val ≥ 128 then (utf8Bytes c.toString).reverse ++ acc else c :: acc) rest

/-- One token, without distinguishing reserved words. -/
def rawtoken (cs : List Char) : Except String (Option (String × List Char)) :=
  match cs with
  | [] => .ok none
  | '"' :: rest => do
    match ← stringBody unicode [] rest with
    | none => return none
    | some (s, rest) => return some ("\"" ++ String.ofList s ++ "\"", rest)
  | c :: rest =>
    if CharClass.isbra c then .ok (some (c.toString, rest))
    else if CharClass.issep c then
      let (s, rest) := cs.span CharClass.issep
      .ok (some (String.ofList s, rest))
    else .ok ((ident unicode cs).map fun (i, rest) => (String.ofList i, rest))

partial def tokens (reswords : List String) (acc : List Lexcode) (cs : List Char) :
    Except String (List Lexcode) := do
  let cs := cs.dropWhile CharClass.isspace
  match ← rawtoken unicode cs with
  | none => if cs.isEmpty then return acc.reverse else throw "Unparsed input"
  | some (s, rest) =>
    if mem s reswords then
      if s == "//" then tokens reswords acc (rest.dropWhile (· != '\n'))
      else tokens reswords (.Resword s :: acc) rest
    else tokens reswords (.Ident s :: acc) rest

end Lexer

/-- `lex o explode`.  As in OCaml strings are sequences of bytes, represented here
by the characters up to 255; only identifiers can have other characters, if `unicode_identifiers` is set. -/
def lex (s : String) : HolM (List Lexcode) := do
  let st ← get
  Lexer.tokens st.unicode_identifiers st.reswords [] (if st.unicode_identifiers then s.toList else Lexer.utf8Bytes s)

/-! ### Parser combinators -/

namespace Parse

inductive Err where
  /-- exception `Noparse`: try the next alternative -/
  | noparse
  /-- exception `Failure`: give up -/
  | failure (s : String)

/-- The rest of the input, and the warnings (newest first). -/
structure Input where
  toks : List Lexcode
  warnings : List String := []

/-- Parsers.  Failing with `noparse` and going on with `|||` restores the input. -/
abbrev P := StateT Input (Except Err)

def noparse {α : Type} : P α := fun _ => .error .noparse
def failP {α : Type} (s : String) : P α := fun _ => .error (.failure s)

/-- `p ||| q` -/
def orP {α : Type} (p : P α) (q : Unit → P α) : P α := fun i =>
  match p i with
  | .error .noparse => q () i
  | r => r
instance {α : Type} : OrElse (P α) := ⟨orP⟩

/-- `fix (err)`: turn `noparse` into a failure. -/
def expected {α : Type} (err : String) (p : P α) : P α := p <|> failP err

partial def many {α : Type} (p : P α) : P (List α) := do
  match ← (some <$> p) <|> pure none with
  | none => return []
  | some x => return x :: (← many p)

def possibly {α : Type} (p : P α) : P (Option α) := (some <$> p) <|> pure none

/-- `a tok` -/
def tok (t : Lexcode) : P Unit := fun i =>
  match i.toks with
  | t' :: rest => if t' == t then .ok ((), { i with toks := rest }) else .error .noparse
  | [] => .error .noparse
def res (s : String) : P Unit := tok (.Resword s)
def idt (s : String) : P Unit := tok (.Ident s)

/-- An identifier with a property. -/
def ident (p : String → Bool) : P String := fun i =>
  match i.toks with
  | .Ident s :: rest => if p s then .ok (s, { i with toks := rest }) else .error .noparse
  | _ => .error .noparse

def listof {α : Type} (p : P α) (sep : P Unit) (err : String) : P (List α) := do
  let h ← p
  return h :: (← many (do sep; expected (err ++ " expected") p))

/-- Operands separated by operators, after the first operand; `right` gives the
associativity. -/
def binopsFrom {α β : Type} (right : Bool) (x : α) (p : P α) (sep : P β)
    (cons : β → α → α → α) (err : String) : P α := do
  let opxs ← many (do let op ← sep; return (op, ← expected (err ++ " expected") p))
  return if right then goR x opxs else opxs.foldl (fun x (op, y) => cons op x y) x
where
  goR (x : α) : List (β × α) → α
    | [] => x
    | (op, y) :: l => cons op x (goR y l)

def binops {α β : Type} (right : Bool) (p : P α) (sep : P β) (cons : β → α → α → α)
    (err : String) : P α := do binopsFrom right (← p) p sep cons err

/-! ### Types -/

partial def prefinty (n : Nat) : Pretype :=
  if n ≤ 1 then Ptycon "1" [] else
  Ptycon (if n % 2 = 0 then "tybit0" else "tybit1") [prefinty (n / 2)]

def typeAtom (st : HolState) : P Pretype := do
  let s ← ident fun _ => true
  if let some ty := assoc? s st.the_type_abbreviations then return pretype_of_type ty
  match num_of_string s with
  | some (n+1) => return prefinty (n + 1)
  | _ => return if st.theory.arity? s = some 0 then Ptycon s [] else Utv s

mutual
partial def pretype (st : HolState) : P Pretype :=
  binops true (sumtype st) (res "->") (op "fun") "proper use of type operator (->)"
partial def sumtype (st : HolState) : P Pretype :=
  binops true (prodtype st) (idt "+") (op "sum") "proper use of type operator (+)"
partial def prodtype (st : HolState) : P Pretype :=
  binops true (carttype st) (idt "#") (op "prod") "proper use of type operator (#)"
partial def carttype (st : HolState) : P Pretype :=
  binops false (apptype st) (idt "^") (op "cart") "proper use of type operator (^)"
partial def apptype (st : HolState) : P Pretype := do
  let tys ← (do
      res "("
      let l ← listof (pretype st) (idt ",") "comma separated list for type constructor"
      res ")"
      return l) <|> (return [← typeAtom st])
  match tys, ← possibly (ident fun s => (st.theory.arity? s).any (· > 0)) with
  | [s], none => return s
  | tys, some c => return Ptycon c tys
  | _, none => failP "Bad type construction"
partial def op (n : String) (_ : Unit) (x y : Pretype) : Pretype := Ptycon n [x, y]
end

/-! ### Preterms -/

/-- Infix operators with their levels and whether they associate to the right.
Operators with the same precedence and associativity are at the same level; the
levels are numbered from the weakest one. -/
abbrev Ops := List (String × Nat × Bool)

/-- Number the levels of the infixes, which are sorted. -/
def levels (infxs : List (String × Nat × String)) : Ops := go 0 infxs
where
  go (n : Nat) : List (String × Nat × String) → Ops
    | [] => []
    | (s, d) :: l =>
      let n' := match l with
        | (_, d') :: _ => if d == d' then n else n + 1
        | [] => n
      (s, n, d.2 == "right") :: go n' l

/-- What the parser needs to know. -/
structure Ctx where
  st : HolState
  ops : Ops
  /-- without `,` -/
  nocomma : Ops

def Ctx.of (st : HolState) : Ctx :=
  ⟨st, Parse.levels st.infix_list, Parse.levels (st.infix_list.filter (·.1 != ","))⟩

abbrev varp (s : String) : Preterm := Varp s dpty
def app1 (f : String) (x : Preterm) : Preterm := Combp (varp f) x
def app2 (f : String) (x y : Preterm) : Preterm := Combp (Combp (varp f) x) y
def app3 (f : String) (x y z : Preterm) : Preterm := Combp (Combp (Combp (varp f) x) y) z

/-- The variables of a varstruct. -/
def pfrees (st : HolState) : Preterm → List Preterm
  | Varp v pty =>
    if v == "" && pty == dpty then []
    else if st.theory.consts[v]?.isSome || (num_of_string v).isSome ||
      (assoc? v st.the_interface).isSome then []
    else [Varp v pty]
  | Constp _ _ => []
  | Combp p1 p2 => union (pfrees st p1) (pfrees st p2)
  | Absp p1 p2 => subtract (pfrees st p2) (pfrees st p1)
  | Typing p _ => pfrees st p

def pmk_let (st : HolState) (bnds : List Preterm) (body : Preterm) : P Preterm := do
  let eqs ← bnds.mapM fun
    | Combp (Combp (Varp o _) l) r =>
      if o == "=" || o == "<=>" then pure (l, r) else failP "let-binding is not an equation"
    | _ => failP "let-binding is not an equation"
  let vars := eqs.map Prod.fst
  let rec pairwise : List (List Preterm) → Bool
    | [] => true
    | h :: t => t.all (fun l => (intersect h l).isEmpty) && pairwise t
  unless pairwise (vars.map (pfrees st)) do
    modify fun i => { i with warnings :=
      "duplicate names on left of let-binding: latest is used" :: i.warnings }
  let labs := app1 "LET" (vars.foldr Absp (app1 "LET_END" body))
  return eqs.foldl (fun f (_, t) => Combp f t) labs

def pmk_binder (n : String) (vs : List Preterm) (bod : Preterm) : Preterm :=
  vs.foldr (fun v bod => if n == "\\" then Absp v bod else app1 n (Absp v bod)) bod

def pmk_exists (v ptm : Preterm) : Preterm := app1 "?" (Absp v ptm)
def pmk_list (els : List Preterm) : Preterm := els.foldr (app2 "CONS") (varp "NIL")
def pmk_set_enum (els : List Preterm) : Preterm := els.foldr (app2 "INSERT") (varp "EMPTY")
def pmk_char (c : Nat) : Preterm :=
  (List.range 8).foldr (fun i y => Combp y (varp (if c.testBit i then "T" else "F")))
    (varp "ASCII")
def pmk_string (s : String) : Preterm := pmk_list (s.toList.map fun c => pmk_char c.toNat)

/-- Bound variables for set comprehensions and pattern matching, which no variable
written by the user can have the name of.  The number makes them unique; later
`canonicalize` renames them. -/
def pgenvar (n : Nat) : Preterm := varp s!"GEN%PVAR%{n}"
def pmk_setcompr (n : Nat) (fabs : Preterm) (bvs : List Preterm) (babs : Preterm) : Preterm :=
  let v := pgenvar (3 * n)
  app1 "GSPEC" (Absp v (bvs.foldr pmk_exists (app3 "SETSPEC" v babs fabs)))
def pmk_setabs (st : HolState) (n : Nat) (fabs babs : Preterm) : Preterm :=
  let fvs := pfrees st fabs
  let bvs := pfrees st babs
  let evs := if fvs.length ≤ 1 || bvs.isEmpty then fvs else intersect fvs bvs
  pmk_setcompr n fabs evs babs
def pmk_pattern (st : HolState) (n : Nat) (pat : Preterm) (guard : Option Preterm)
    (res : Preterm) : Preterm :=
  let x := pgenvar (3 * n + 1)
  let y := pgenvar (3 * n + 2)
  let bod := match guard with
    | none => app2 "_UNGUARDED_PATTERN" (app2 "GEQ" pat x) (app2 "GEQ" res y)
    | some g => app3 "_GUARDED_PATTERN" (app2 "GEQ" pat x) g (app2 "GEQ" res y)
  Absp x (Absp y ((pfrees st pat).foldr pmk_exists bod))

def pmk_decimal (l₀ : String) (r₀ : Option String) : P Preterm := do
  match r₀ with
  | none => return app2 "DECIMAL" (varp l₀) (varp "1")
  | some r₀ => match num_of_string l₀, num_of_string r₀ with
    | some l, some r =>
      let d := 10 ^ r₀.length
      return app2 "DECIMAL" (varp (toString (l * d + r))) (varp (toString d))
    | _, _ => failP "num_of_string: invalid digit for base"

def isString (s : String) : Bool := s.length ≥ 2 && s.front == '"' && s.back == '"'

/-- Parse infix operators, given a parser for the operands (`mk_precedence`).

Upstream has a parser for every level, which calls the one for the next level.
Here the operator after an operand determines the level at which to continue. -/
partial def precedence (prs : P Preterm) (ops : Ops) (min : Nat) : P Preterm := do climb (← prs)
where
  /-- the next token, if it is an operator of a level that can be continued -/
  next : P (Option (Nat × Bool)) := do
    match (← get).toks with
    | .Ident s :: _ => return match ops.lookup s with
      | some (n, right) => if min ≤ n then some (n, right) else none
      | none => none
    | _ => return none
  climb (x : Preterm) : P Preterm := do
    match ← next with
    | none => return x
    | some (n, right) =>
      -- `x` is the first operand at level `n`
      let sep := do
        let s ← ident fun _ => true
        match ops.lookup s with
        | some (n', _) => if n' == n then return s else noparse
        | none => noparse
      climb (← binopsFrom right x (precedence prs ops (n + 1)) sep app2
        "term after binary operator")

/-- The number of tokens left. -/
def position : P Nat := return (← get).toks.length

mutual

partial def preterm (c : Ctx) : P Preterm := precedence (typed_appl_preterm c) c.ops 0
partial def nocommapreterm (c : Ctx) : P Preterm := precedence (typed_appl_preterm c) c.nocomma 0

partial def typed (c : Ctx) (p : P Preterm) : P Preterm := do
  let p ← p
  match ← possibly (do res ":"; pretype c.st) with
  | none => return p
  | some ty => return Typing p ty

partial def typed_appl_preterm (c : Ctx) : P Preterm := typed c (appl_preterm c)
partial def typed_apreterm (c : Ctx) : P Preterm := typed c (atomic_preterm c)

partial def appl_preterm (c : Ctx) : P Preterm :=
  (do let s ← ident (mem · c.st.prefix_list)
      return app1 s (← appl_preterm c))
  <|> (do let h ← binder_preterm c
          return (← many (binder_preterm c)).foldl Combp h)

partial def binder_preterm (c : Ctx) : P Preterm :=
  (do res "let"
      let bnds ← listof (preterm c) (res "and") "binding"
      res "in"
      pmk_let c.st bnds (← preterm c))
  <|> (do let s ← ident (mem · c.st.binder_list)
          let h ← typed_apreterm c
          let t ← many (typed_apreterm c)
          res "."
          return pmk_binder s (h :: t) (← preterm c))
  <|> atomic_preterm c

partial def atomic_preterm (c : Ctx) : P Preterm := do
  match (← get).toks with
  | [] => noparse
  | .Resword "(" :: .Resword ":" :: _ =>
    res "("; res ":"
    let pty ← expected "type in universe construction expected" (pretype c.st)
    expected "closing right parenthesis on universe expected" (res ")")
    return Typing (varp "UNIV") (Ptycon "fun" [pty, Ptycon "bool" []])
  | .Resword "(" :: .Ident s :: .Resword ")" :: rest =>
    -- any identifier in parentheses (upstream even a string literal)
    modify fun i => { i with toks := rest }
    return varp s
  | .Resword "(" :: _ => res "("; let t ← preterm c; res ")"; return t
  | .Resword "if" :: _ =>
    res "if"
    let b ← expected "malformed if-then-else" (preterm c)
    expected "missing 'then' reserved word in if-then-else statement" (res "then")
    let l ← expected "malformed then clause in if-then-else statement" (preterm c)
    expected "missing else following then clause" (res "else")
    let r ← expected "malformed else clause" (preterm c)
    return app3 "COND" b l r
  | .Resword "[" :: _ =>
    res "["
    let l ← listof (preterm c) (res ";") "semicolon separated list of terms" <|> pure []
    expected "closing square bracket of list expected" (res "]")
    return pmk_list l
  | .Resword "{" :: _ =>
    let n ← position
    res "{"
    expected "malformed set {}" <|
      (do let l ← listof (nocommapreterm c) (idt ",") "comma separated list of terms" <|> pure []
          res "}"
          return pmk_set_enum l)
      <|> (do let l ← preterm c
              res "|"
              let r ← preterm c
              (do res "}"; return pmk_setabs c.st n l r)
              <|> (do res "|"
                      let b ← preterm c
                      res "}"
                      return pmk_setcompr n l (pfrees c.st r) b))
  | .Resword "match" :: _ =>
    res "match"
    expected "malformed match-with statement" do
      let e ← preterm c
      res "with"
      return app2 "_MATCH" e (← clauses c)
  | .Resword "function" :: _ =>
    res "function"
    expected "malformed function and pattern clauses" do return app1 "_FUNCTION" (← clauses c)
  | .Resword _ :: _ => noparse
  | .Ident s :: _ =>
    if isString s then
      idt s
      return pmk_string ((s.drop 1).dropEnd 1).toString
    let identifier := ident fun s => !((assoc? s c.st.infix_list).isSome ||
      mem s c.st.prefix_list || mem s c.st.binder_list)
    if s == "#" then
      idt s
      expected "malformed numerical # identifier" do
        let l ← identifier
        pmk_decimal l (← possibly (do res "."; identifier))
    else return varp (← identifier)

partial def clause (c : Ctx) : P Preterm := do
  let n ← position
  let pat ← preterm c
  let guard ← possibly (do res "when"; preterm c)
  res "->"
  return pmk_pattern c.st n pat guard (← preterm c)

partial def clauses (c : Ctx) : P Preterm := do
  let _ ← possibly (res "|")
  let l ← listof (clause c) (res "|") "pattern-match clause"
  return l.dropLast.foldr (app2 "_SEQPATTERN") l.getLast!

end

/-- Rename the variables made by `pgenvar` according to the nesting of their
binders, so that the result depends only on the structure of the preterm. -/
def canonicalize (env : List (String × String)) (d : Nat) : Preterm → Preterm
  | Varp s ty => Varp (assocd s env s) ty
  | Constp s ty => Constp s ty
  | Combp l r => Combp (canonicalize env d l) (canonicalize env d r)
  | Absp (Varp s ty) bod =>
    if s.startsWith "GEN%PVAR%" && s.length > 9 then
      let s' := s!"GEN%PVAR%{d}"
      Absp (Varp s' ty) (canonicalize ((s, s') :: env) (d + 1) bod)
    else Absp (Varp (assocd s env s) ty) (canonicalize env d bod)
  | Absp v bod => Absp (canonicalize env d v) (canonicalize env d bod)
  | Typing p ty => Typing (canonicalize env d p) ty

/-- Run a parser on the whole input. -/
def runAll {α : Type} (p : P α) (toks : List Lexcode) (err : String) : HolM α := do
  match p { toks } with
  | .error .noparse => failwith "Noparse"
  | .error (.failure s) => failwith s
  | .ok (a, i) =>
    i.warnings.reverse.forM (warn true)
    if i.toks.isEmpty then return a else failwith err

end Parse

/-- `parse_preterm`, on the whole input.  Identifiers are variables in the result. -/
def parse_preterm (toks : List Lexcode) : HolM Preterm := do
  let single : Option String := match toks with
    | [.Ident s] => if Parse.isString s then none else some s
    | _ => none
  match single with
  | some s => return Varp s dpty
  | none =>
    let c := Parse.Ctx.of (← get)
    return Parse.canonicalize [] 0
      (← Parse.runAll (Parse.preterm c) toks "Unparsed input following term")

/-- `parse_type s`, for the text between the backquotes without the colon -/
def parse_type (s : String) : HolM Ty := do
  let toks ← lex s
  type_of_pretype (← Parse.runAll (Parse.pretype (← get)) toks "Unparsed input following type")

/-- `parse_term s`, for the text between the backquotes -/
def parse_term (s : String) : HolM Term := do
  term_of_preterm (← retypecheck [] (← parse_preterm (← lex s)))

abbrev parseTerm := parse_term
abbrev parseType := parse_type

end HOL
