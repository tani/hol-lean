import HOL.Syntax.Basics
import HOL.Syntax.Format
/-
The printer for types, terms and theorems, following `printer.ml` of HOL Light
(John Harrison, Marco Maggesi, Andrea Gabrielli), together with the tables
controlling the special parse status of identifiers.

Omitted: colours, and user printers (they would be functions in the state).
-/
namespace HOL

/-! ### Character discrimination

As upstream these are functions on strings that look at the first character. -/

namespace CharClass
def isspace (c : Char) : Bool := " \t\n\r".contains c
def issep (c : Char) : Bool := ",;".contains c
def isbra (c : Char) : Bool := "()[]{}".contains c
def issymb (c : Char) : Bool := "\\!@#$%^&*-+|<=>/?~.:".contains c
def isalpha (c : Char) : Bool := c.isAlpha || c == '\'' || c == '_'
def isnum (c : Char) : Bool := c.isDigit
def isalnum (c : Char) : Bool := isalpha c || isnum c
/-- Letters and subscripts beyond ASCII that Lean allows in identifiers.  They are read as parts of
identifiers only if `HolState.unicode_identifiers` is set. -/
def isunicode (c : Char) : Bool := c.val ≥ 128 && (Lean.isLetterLike c || Lean.isSubScriptAlnum c)
end CharClass

def isalnum (s : String) : Bool := s.front?.any fun c => CharClass.isalnum c || CharClass.isunicode c
def isnum (s : String) : Bool := s.front?.any CharClass.isnum
def issymb (s : String) : Bool := s.front?.any CharClass.issymb

/-! ### Tables for the parse status -/

def reserve_words (ns : List String) : HolM Unit :=
  modify fun st => { st with reswords := union st.reswords ns }
def unreserve_words (ns : List String) : HolM Unit :=
  modify fun st => { st with reswords := subtract st.reswords ns }
def is_reserved_word (n : String) : HolM Bool := return mem n (← get).reswords
def reserved_words : HolM (List String) := return (← get).reswords

def unparse_as_binder (n : String) : HolM Unit :=
  modify fun st => { st with binder_list := subtract st.binder_list [n] }
def parse_as_binder (n : String) : HolM Unit :=
  modify fun st => { st with binder_list := union st.binder_list [n] }
def parses_as_binder (n : String) : HolM Bool := return mem n (← get).binder_list
def binders : HolM (List String) := return (← get).binder_list

def unparse_as_prefix (n : String) : HolM Unit :=
  modify fun st => { st with prefix_list := subtract st.prefix_list [n] }
def parse_as_prefix (n : String) : HolM Unit :=
  modify fun st => { st with prefix_list := union st.prefix_list [n] }
def is_prefix (n : String) : HolM Bool := return mem n (← get).prefix_list
def prefixes : HolM (List String) := return (← get).prefix_list

def unparse_as_infix (n : String) : HolM Unit :=
  modify fun st => { st with infix_list := st.infix_list.filter (·.1 != n) }
/-- `parse_as_infix(name,(precedence,associativity))`, with associativity
`"left"` or `"right"` -/
def parse_as_infix : String × Nat × String → HolM Unit
  | (n, d) => modify fun st =>
    let lt := fun (s, x, a) (t, y, b) => x < y || x == y && (a > b || a == b && s < t)
    let others := st.infix_list.filter (·.1 != n)
    { st with infix_list :=
        others.takeWhile (fun i => lt i (n, d)) ++ (n, d) :: others.dropWhile (fun i => lt i (n, d)) }
def get_infix_status (n : String) : HolM (Nat × String) := do assoc n (← get).infix_list
def infixes : HolM (List (String × Nat × String)) := return (← get).infix_list

/-- The name of a constant or variable, and `""` for other terms. -/
def name_of : Term → String
  | .var x _ | .const x _ => x
  | _ => ""

/-! ### Types -/

/-- `string_of_type`; types are printed without line breaks. -/
partial def string_of_type (ty : Ty) : String := sot 0 ty
where
  soc (sep : String) (flag : Bool) (ss : List String) : String :=
    if ss.isEmpty then "" else
    let s := sep.intercalate ss
    if flag then "(" ++ s ++ ")" else s
  sot (pr : Nat) (ty : Ty) : String :=
    match dest_finty? ty with
    | some n => toString n
    | none => match ty with
      | .var v => v
      | .bool => "bool"
      | .app con [] => con
      | .fn a b => soc "->" (pr > 0) [sot 1 a, sot 0 b]
      | .app "sum" [a, b] => soc "+" (pr > 2) [sot 3 a, sot 2 b]
      | .app "prod" [a, b] => soc "#" (pr > 4) [sot 5 a, sot 4 b]
      | .app "cart" [a, b] => soc "^" (pr > 6) [sot 6 a, sot 7 b]
      | .app con args => soc "," true (args.map (sot 0)) ++ con

/-! ### Terms -/

namespace Printer
open Format (Tok Box)

/-- Printing reads the state and appends to a sequence of tokens. -/
abbrev PP := ReaderT HolState (StateM (Array Tok))

def emit (t : Tok) : PP Unit := modify (·.push t)
def str (s : String) : PP Unit := emit (.text s)
def brk (n : Nat) (off : Int) : PP Unit := emit (.brk n off)
def space : PP Unit := brk 1 0
def opn (b : Box) (ind : Int) : PP Unit := emit (.opn b ind)
def cls : PP Unit := emit .cls

def reverse_interface (st : HolState) (s₀ : String) (ty₀ : Ty) : String :=
  if !st.reverse_interface_mapping then s₀ else
  match st.the_interface.find? fun (_, s', ty) => s' == s₀ && (type_match? ty ty₀ []).isSome with
  | some (s, _) => s
  | none => s₀

/-- `n` is a power of ten. -/
partial def powerof10 (n : Nat) : Bool :=
  if n = 0 then false else if n = 1 then true else n % 10 = 0 && powerof10 (n / 10)

/-- The code of a character literal. -/
def code_of_term (t : Term) : Option Nat :=
  match strip_comb t with
  | (.const "ASCII" _, tms) =>
    if tms.length ≠ 8 then none else
    tms.foldlM (init := 0) fun n b => match b with
      | .const "T" _ => some (2 * n + 1)
      | .const "F" _ => some (2 * n)
      | _ => none
  | _ => none

/-- `String.escaped` of OCaml -/
def escaped (codes : List Nat) : String := String.join <| codes.map fun n =>
  match n with
  | 34 => "\\\""
  | 92 => "\\\\"
  | 10 => "\\n"
  | 9 => "\\t"
  | 13 => "\\r"
  | 8 => "\\b"
  | _ =>
    if 32 ≤ n && n < 127 then toString (Char.ofNat n)
    else "\\" ++ toString (n / 100) ++ toString (n / 10 % 10) ++ toString (n % 10)

/-- The parts of a clause `pattern [when guard] -> result`. -/
def dest_clause : Term → Option (List Term)
  | .abs _ _ (.abs _ _ b) =>
    match strip_comb (strip_exists b).2 with
    | (op, [.comb (.comb _ p) _, .comb (.comb _ r) _]) =>
      if name_of op == "_UNGUARDED_PATTERN" then some [p, r] else none
    | (op, [.comb (.comb _ p) _, g, .comb (.comb _ r) _]) =>
      if name_of op == "_GUARDED_PATTERN" then some [p, g, r] else none
    | _ => none
  | _ => none
partial def dest_clauses (tm : Term) : Option (List (List Term)) :=
  match strip_comb tm with
  | (op, [c, cs]) =>
    if name_of op == "_SEQPATTERN" then return (← dest_clause c) :: (← dest_clauses cs)
    else none
  | _ => return [← dest_clause tm]

partial def dest_conds : Term → List (Term × Term) × Term
  | .comb (.comb (.comb (.const "COND" _) i) t) e =>
    let (l, e) := dest_conds e
    ((i, t) :: l, e)
  | tm => ([], tm)

/-- The parts `(elements, set)` of an iterated `INSERT`. -/
partial def dest_inserts (tm : Term) : List Term × Term :=
  match dest_binary? "INSERT" tm with
  | some (x, s) => let (l, r) := dest_inserts s; (x :: l, r)
  | none => ([], tm)

/-- The parts of `{fabs | evs | babs}`: `(evs, fabs, babs)`. -/
def dest_setcompr : Term → Option (List Term × Term × Term)
  | .comb _ (.abs _ _ b) =>
    match strip_exists b with
    | (evs, .comb (.comb (.comb (.const "SETSPEC" _) _) babs) fabs) => some (evs, fabs, babs)
    | _ => none
  | _ => none

/-- The operands of an iterated binary operator. -/
partial def operands (st : HolState) (hop : Term) (right : Bool) (tm : Term) : List Term :=
  if right then goR tm else goL tm []
where
  same (i : Term) : Bool := i == hop || match i, hop with
    | .const c ty, .const c' ty' => reverse_interface st c ty == reverse_interface st c' ty'
    | _, _ => false
  goR : Term → List Term
    | tm@(.comb (.comb i l) r) => if same i then l :: goR r else [tm]
    | tm => [tm]
  goL (tm : Term) (acc : List Term) : List Term :=
    match tm with
    | .comb (.comb i l) r => if same i then goL l (r :: acc) else tm :: acc
    | tm => tm :: acc

/-- The variables and the body of an iterated binder with the constant `s`; the
flag says whether a variable is a proper varstruct. -/
partial def collectvs (s : Option String) (tm : Term) : List (Bool × Term) × Term :=
  let abs? : Option Term := match s with
    | none => some tm
    | some s => match tm with
      | .comb f x => if name_of f == s then some x else none
      | _ => none
  match abs? with
  | none => ([], tm)
  | some a => match dest_gabs? a with
    | none => ([], tm)
    | some (v, t) => let (vs, bod) := collectvs s t; ((!is_abs a, v) :: vs, bod)

partial def has_invented_typevar : Ty → Bool
  | .var v => v.front? == some '?'
  | ty => ty.args.any has_invented_typevar

mutual

partial def print_term (prec : Nat) (tm : Term) : PP Unit := do
  let st ← read
  if let some n := dest_numeral? tm then return ← str (toString n)
  if let some tms := dest_list? tm then return ← print_string_or_list tm tms
  if is_gabs tm then return ← print_binder prec tm
  let (hop, args) := strip_comb tm
  let s := reverse_interface st (name_of hop) (type_of hop)
  match s, args with
  | "EMPTY", [] => if is_const tm then return ← str "{}"
  | "UNIV", [] =>
    if st.typify_universal_set && is_const tm then
      if let .fn ty _ := type_of tm then return ← str ("(:" ++ string_of_type ty ++ ")")
  | "INSERT", _ =>
    if let (mems, .const "EMPTY" _) := dest_inserts tm then
      opn .box 0; str "{"; opn .box 0
      print_term_sequence true "," 14 mems
      cls; str "}"; cls
      return
  | "GSPEC", _ =>
    if let some (evs, fabs, babs) := dest_setcompr tm then
      return ← print_set_comprehension evs fabs babs
  | "LET", _ =>
    if let some (eq :: eqs, bod) := dest_let? tm then return ← print_let_term prec eq eqs bod
  | "DECIMAL", n :: d :: _ =>
    if let (some n, some d) := (dest_numeral? n, dest_numeral? d) then
      if powerof10 d then
        return ← str ("#" ++ toString (n / d) ++ (if d = 1 then "" else ".") ++
          (toString (d + n % d)).drop 1)
  | "_MATCH", [e, c] =>
    if let some cs := dest_clauses c then
      if prec ≠ 0 then str "("
      opn .hv 0; str "match "; print_term 0 e; str " with"; brk 1 2
      print_clauses cs
      cls
      if prec ≠ 0 then str ")"
      return
  | "_FUNCTION", [c] =>
    if let some cs := dest_clauses c then
      if prec ≠ 0 then str "("
      opn .hv 0; str "function"; brk 1 2
      print_clauses cs
      cls
      if prec ≠ 0 then str ")"
      return
  | "COND", [i, t, e] => return ← print_cond prec tm i t e
  | _, _ => pure ()
  match args with
  | [x] =>
    if mem s st.prefix_list then return ← print_prefix_app s prec x
    if mem s st.binder_list && is_gabs x then return ← print_binder prec tm
  | [_, _] =>
    if let some (newprec, a) := assoc? s st.infix_list then
      return ← print_infix_app s prec newprec (operands st hop (a == "right") tm)
  | _ => pure ()
  match tm with
  | .comb l r => print_generic_app prec l r
  | _ => print_atom hop s

partial def print_string_or_list (tm : Term) (tms : List Term) : PP Unit := do
  if let .app _ (.app "char" _ :: _) := type_of tm then
    if let some codes := tms.mapM code_of_term then
      return ← str ("\"" ++ escaped codes ++ "\"")
  opn .box 0; str "["
  opn .box 0; print_term_sequence true ";" 0 tms
  cls; str "]"
  cls

partial def print_set_comprehension (evs : List Term) (fabs babs : Term) : PP Unit := do
  str "{"
  print_term 0 fabs
  str " | "
  let fvs := frees fabs
  let bvs := frees babs
  unless !(← read).print_unambiguous_comprehensions &&
      set_eq evs (if fvs.length ≤ 1 || bvs.isEmpty then fvs else intersect fvs bvs) do
    print_term_sequence false "," 14 evs
    str " | "
  print_term 0 babs
  str "}"

partial def print_let_term (prec : Nat) (eq : Term × Term) (eqs : List (Term × Term))
    (bod : Term) : PP Unit := do
  if prec = 0 then opn .hv 0 else opn .hv 1; str "("
  str "let "
  print_term 0 (.mkEq eq.1 eq.2)
  for (v, t) in eqs do
    brk 1 0; str "and "
    print_term 0 (.mkEq v t)
  str " in"; brk 1 0
  print_term 0 bod
  if prec ≠ 0 then str ")"
  cls

partial def print_cond (prec : Nat) (tm i t e : Term) : PP Unit := do
  if prec ≠ 0 then str "("
  opn .hv (-1)
  let (ccls, ecl) := dest_conds tm
  if ccls.length ≤ 4 then
    str "if "; print_term 0 i; brk 0 0
    str " then "; print_term 0 t; brk 0 0
    str " else "; print_term 0 e
  else
    let mut first := true
    for (i, t) in ccls do
      str (if first then "if " else " else if "); print_term 0 i
      str " then "; print_term 0 t; brk 0 0
      first := false
    str " else "; print_term 0 ecl
  cls
  if prec ≠ 0 then str ")"

partial def print_prefix_app (s : String) (prec : Nat) (x : Term) : PP Unit := do
  let st ← read
  if prec = 1000 then str "("
  str s
  let sep := isalnum s || s == "~" && is_neg x || s == "--" && match x with
    | .comb l _ => reverse_interface st (name_of l) (type_of l) == "--" || match l with
      | .const c _ => c == "real_of_num" || c == "int_of_num"
      | _ => false
    | _ => false
  if sep then str " "
  print_term 999 x
  if prec = 1000 then str ")"

partial def print_infix_app (s : String) (prec newprec : Nat) (bargs : List Term) :
    PP Unit := do
  let st ← read
  if newprec ≤ prec then opn .hv 1; str "(" else opn .hv 0
  let mut first := true
  for x in bargs do
    if first then first := false
    else if mem s st.unspaced_binops then str s; brk 0 0
    else if mem s st.prebroken_binops then brk 1 0; str s; str " "
    else str " "; str s; brk 1 0
    print_term newprec x
  if newprec ≤ prec then str ")"
  cls

partial def print_atom (hop : Term) (s : String) : PP Unit := do
  let st ← read
  let s' := if mem s st.binder_list || (assoc? s st.infix_list).isSome || mem s st.prefix_list
    then "(" ++ s ++ ")" else s
  if st.print_types_of_subterms = 2 ||
      st.print_types_of_subterms = 1 && has_invented_typevar (type_of hop) then
    opn .box 0; str "("; str s'
    -- `&:` would be a single identifier
    if s'.back?.any CharClass.issymb then str " "
    str ":"; str (string_of_type (type_of hop)); str ")"
    cls
  else str s'

partial def print_generic_app (prec : Nat) (l r : Term) : PP Unit := do
  opn .hv 0
  if prec = 1000 then str "("
  print_term 999 l
  unless l matches .const "real_of_num" _ | .const "int_of_num" _ do space
  print_term 1000 r
  if prec = 1000 then str ")"
  cls

partial def print_term_sequence (break_ : Bool) (sep : String) (prec : Nat) :
    List Term → PP Unit
  | [] => pure ()
  | [t] => print_term prec t
  | t :: ts => do
    print_term prec t
    str sep
    if break_ then space
    print_term_sequence break_ sep prec ts

partial def print_binder (prec : Nat) (tm : Term) : PP Unit := do
  let st ← read
  let (s, s') := match is_gabs tm, tm with
    | false, .comb bt _ => (some (name_of bt), reverse_interface st (name_of bt) (type_of bt))
    | _, _ => (none, "\\")
  let (vs, bod) := collectvs s tm
  if prec = 0 then opn .hv 4 else opn .hv 5; str "("
  str s'
  if isalnum s' then str " "
  let mut first := true
  for (b, x) in vs do
    if first then first := false else str " "
    if b then str "("
    print_term 0 x
    if b then str ")"
  str "."; space
  print_term 0 bod
  if prec ≠ 0 then str ")"
  cls

partial def print_clauses : List (List Term) → PP Unit
  | [] => pure ()
  | [c] => print_clause c
  | c :: cs => do print_clause c; brk 1 0; str "| "; print_clauses cs

partial def print_clause : List Term → PP Unit
  | [p, g, r] => do
    print_term 1 p; str " when "; print_term 1 g; str " -> "; print_term 1 r
  | [p, r] => do print_term 1 p; str " -> "; print_term 1 r
  | _ => pure ()

end

def print_sequent (hyps : List Term) (concl : Term) : PP Unit := do
  if let h :: hs := hyps then
    if (← read).print_all_thm then
      print_term 0 h
      for x in hs do
        str ","; space
        print_term 0 x
    else str "..."
    space
  opn .h 0
  str "|- "
  print_term 0 concl
  cls

def print_thm (th : Thm) : PP Unit := print_sequent th.hyps th.concl

/-- Run a printer and lay out the result. -/
def run (st : HolState) (x : PP Unit) : String :=
  Format.layout ((x.run st).run #[]).2 st.margin

end Printer

/-- Print a term, given the state. -/
def HolState.showTerm (st : HolState) (tm : Term) : String := Printer.run st (Printer.print_term 0 tm)
/-- Print a theorem, given the state. -/
def HolState.showThm (st : HolState) (th : Thm) : String := Printer.run st (Printer.print_thm th)

def string_of_term (tm : Term) : HolM String := return (← get).showTerm tm
def string_of_thm (th : Thm) : HolM String := return (← get).showThm th

/-- A term in backquotes for a failure message, or just dots if it is big. -/
def string_of_small_term (tm : Term) : HolM String := do
  if room tm 201 > 0 then return "`" ++ (← string_of_term tm) ++ "`" else return "`...`"
where
  room (tm : Term) (n : Nat) : Nat :=
    if n = 0 then 0 else
    match tm with
    | .comb l r => room r (room l (n - 1))
    | .abs _ _ b => room b (n - 1)
    | _ => n - 1

end HOL
