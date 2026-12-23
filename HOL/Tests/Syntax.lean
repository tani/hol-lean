import HOL.Proof.Fusion
import HOL.Syntax.Nets
/-
Tests of parser, type inference, printer, nets and the monad.  A comparison with
upstream HOL Light on many more cases is in test/syntax.
-/
namespace HOL.Tests.Syntax
open HOL

/-- The logical constants as `bool.ml`, `class.ml` and `nums.ml` introduce them: the
text of the definitions is upstream's. -/
def logic : HolM Unit := do
  bool_syntax
  let define (tm : HolM Term) : HolM Unit := do discard <| new_basic_definition (← tm)
  define hol!`T = ((\p:bool. p) = (\p:bool. p))`
  define hol!`(/\) = \p q. (\f:bool->bool->bool. f p q) = (\f. f T T)`
  define hol!`(==>) = \p q. p /\ q <=> p`
  define hol!`(!) = \P:A->bool. P = \x. T`
  define hol!`(?) = \P:A->bool. !q. (!x. P x ==> q) ==> q`
  define hol!`(\/) = \p q. !r. (p ==> r) ==> (q ==> r) ==> r`
  define hol!`F = !p:bool. p`
  define hol!`(~) = \p. p ==> F`
  discard <| new_axiom (← hol!`!t:A->B. (\x. t x) = t`)
  new_constant ("@", ← hol!`:(A->bool)->A`)
  parse_as_binder "@"
  discard <| new_axiom (← hol!`!P (x:A). P x ==> P((@) P)`)
  define hol!`ONE_ONE = \f:A->B. !x1 x2. (f x1 = f x2) ==> (x1 = x2)`
  define hol!`ONTO = \f:A->B. !y. ?x. y = f x`
  new_type ("ind", 0)
  discard <| new_axiom (← hol!`?f:ind->ind. ONE_ONE f /\ ~(ONTO f)`)

def stateOf (x : HolM Unit) : HolState := match x.exec with
  | .ok s => s
  | .error e => dbg_trace e; {}

def bst : HolState := stateOf logic

-- the parser gives literally the declarations of `HOL/Spec/Standard.lean`
#guard bst.theory.decls.reverse =
  [Std.defT, Std.defAnd, Std.defImp, Std.defAll, Std.defEx, Std.defOr, Std.defF, Std.defNot,
   .newAxiom Std.etaAx, Std.declSelect, .newAxiom Std.selectAx, Std.defOneOne, Std.defOnto,
   Std.declInd, .newAxiom Std.infinityAx]
#guard bst.theory.decls.standard

/-- With further constants and syntax, merely declared. -/
def more : HolM Unit := do
  logic
  parse_as_binder "?!"
  new_constant ("?!", ← hol!`:(A->bool)->bool`)
  new_constant ("COND", ← hol!`:bool->A->A->A`)
  new_constant ("LET", ← hol!`:(A->B)->A->B`)
  new_constant ("LET_END", ← hol!`:A->A`)
  new_constant ("GEQ", ← hol!`:A->A->bool`)
  new_constant ("GABS", ← hol!`:(A->bool)->A`)
  new_type ("prod", 2)
  new_type ("num", 0)
  new_type ("list", 1)
  new_type ("int", 0)
  new_constant (",", ← hol!`:A->B->A#B`)
  new_constant ("NIL", ← hol!`:(A)list`)
  new_constant ("CONS", ← hol!`:A->(A)list->(A)list`)
  new_constant ("_0", ← hol!`:num`)
  for c in ["NUMERAL", "BIT0", "BIT1", "SUC"] do new_constant (c, ← hol!`:num->num`)
  parse_as_infix ("<", (12, "right"))
  parse_as_infix ("+", (16, "right"))
  parse_as_infix ("-", (18, "left"))
  new_constant ("+", ← hol!`:num->num->num`)
  new_constant ("-", ← hol!`:num->num->num`)
  new_constant ("<", ← hol!`:num->num->bool`)
  new_constant ("int_add", ← hol!`:int->int->int`)
  make_overloadable "+" (← hol!`:A->A->A`)
  overload_interface ("+", ← hol!`(+):num->num->num`)
  overload_interface ("+", ← hol!`int_add`)
  prioritize_overload (← hol!`:num`)

def st : HolState := stateOf more

/-- The value of a computation, with failures as `none`. -/
def ok? {α : Type} (x : HolM α) : Option α := (x.eval st).toOption
/-- Print the parsed term. -/
def pp (x : HolM Term) : Option String := ok? (do string_of_term (← x))
/-- Print the type of the parsed term. -/
def ppTy (x : HolM Term) : Option String := ok? (return string_of_type (type_of (← x)))
/-- Parsing the printed term gives the term again, which prints as expected. -/
def roundTrip (x : HolM Term) (s : String) : Bool :=
  match ok? (do let t ← x; let s ← string_of_term t; return (t, s, ← parse_term s)) with
  | some (t, s', t') => s' == s && t == t'
  | none => false
def fails {α : Type} (x : HolM α) (msg : String) : Bool :=
  match x.eval st with
  | .ok _ => false
  | .error e => e == msg

/-! ### Terms -/

#guard ok? hol!`p /\ q` = some (Std.and (.var "p" .bool) (.var "q" .bool))
#guard ok? hol!`\x:num. x` = some (.abs "x" (.app "num" []) (.var "x" (.app "num" [])))
#guard ok? hol!`
  !m n.
    m + n = n + m` = ok? hol!`!m:num n:num. (m + n = n + m)`

#guard roundTrip hol!`!m n. m + n = n + m` "!m n. m + n = n + m"
#guard roundTrip hol!`(p /\ q) /\ (r /\ ~s \/ ~(t ==> F))` "(p /\\ q) /\\ (r /\\ ~s \\/ ~(t ==> F))"
#guard roundTrip hol!`((p ==> q) ==> r) ==> (s ==> t)` "((p ==> q) ==> r) ==> s ==> t"
#guard roundTrip hol!`(l - m) - (n - 0)` "l - m - (n - 0)"
#guard roundTrip hol!`~(~p)` "~ ~p"
#guard roundTrip hol!`P(~p)(\x. x /\ T)(!x. x) ==> T` "P (~p) (\\x. x /\\ T) (!x. x) ==> T"
#guard roundTrip hol!`(!x. x < 1) /\ !y. (?z. y < z) /\ T` "(!x. x < 1) /\\ (!y. (?z. y < z) /\\ T)"
#guard roundTrip hol!`(<) 1` "(<) 1"
-- the types of the printed term are lost
#guard pp hol!`(!):(bool->bool)->bool` = some "(!)"
#guard roundTrip hol!`(!) (~)` "(!) (~)"
#guard roundTrip hol!`(/\) p` "(/\\) p"
#guard roundTrip hol!`(p <=> q <=> r) = (p = q)` "(p <=> q <=> r) <=> p <=> q"
#guard roundTrip hol!`(\x. SUC x) 2` "(\\x. SUC x) 2"
#guard roundTrip hol!`@x. x < 0x1F + 0b10` "@x. x < 31 + 2"
#guard roundTrip hol!`?!n. SUC(SUC n) = 12345678901234567890` "?!n. SUC (SUC n) = 12345678901234567890"
#guard roundTrip hol!`(if p then 1 else if q then 2 else 3) + 1`
  "(if p then 1 else if q then 2 else 3) + 1"
#guard roundTrip hol!`let x = 1 and y = 2 in x + y` "let x = 1 and y = 2 in x + y"
#guard roundTrip hol!`let (x,y) = p in x + y + 0` "let x,y = p in x + y + 0"
#guard roundTrip hol!`\(x,y) z. x + y < z` "\\(x,y) z. x + y < z"
#guard roundTrip hol!`[1;2 + 3;4],[T],1` "[1; 2 + 3; 4],[T],1"
#guard ok? hol!`1` = ok? hol!`NUMERAL (BIT1 _0)`
#guard pp hol!`x // a comment
  /\ y` = some "x /\\ y"
-- `~~` is a single identifier
#guard pp hol!`~~(p:bool) /\ T` = some "~~ p /\\ T"

-- invented type variables are shown
#guard ok? hol!`x` matches some (.var "x" (.var _))
#guard (pp hol!`x`).any fun s => s.startsWith "(x:?"
#guard ((do discard hol!`x`; return (← get).messages : HolM _).eval st).toOption =
  some ["Warning: inventing type variables"]
#guard fails (do modify ({ · with type_invention_error := true }); hol!`f x /\ y`)
  "typechecking error (cannot infer type of variables): x, f"

/-! ### Type inference -/

#guard ppTy hol!`\(f:A->B) (g:C->A) x. f (g x)` = some "(A->B)->(C->A)->C->B"
#guard ppTy hol!`\p (x:B). p = (x,1)` = some "B#num->B->bool"
#guard ppTy hol!`\x:num. (x,T),[x]` = some "num->(num#bool)#(num)list"
#guard ppTy hol!`\x. x < y` = some "num->bool"
-- overloading; the interface with the highest priority is the default
#guard ok? (do match ← hol!`x + y` with
    | .comb (.comb c _) _ => dest_const c
    | _ => fail) = ok? (return ("+", ← hol!`:num->num->num`))
#guard ok? (do match ← hol!`(x:int) + y` with
    | .comb (.comb c _) _ => return name_of c
    | _ => fail) = some "int_add"
#guard pp hol!`(x:int) + y` = some "x + y"
#guard ok? (do prioritize_overload (← hol!`:int`); return string_of_type (type_of (← hol!`x + y`))) =
  some "int"
-- a bound variable hides a constant of the same name, and so does `hide_constant`
#guard ppTy hol!`\T. T + 1` = some "num->num"
#guard ok? (do hide_constant "SUC"; return is_var (← hol!`SUC:num`)) = some true
#guard ok? (do set_implicit_types [("n", ← hol!`:num`)]; return string_of_type (type_of (← hol!`n`))) =
  some "num"
#guard ok? (do new_type_abbrev ("nat", ← hol!`:num`); hol!`:nat->A`) = ok? hol!`:num->A`

/-! ### Types -/

def tyRoundTrip (x : HolM Ty) (s : String) : Bool :=
  match ok? x with
  | some t => string_of_type t == s && ok? (parse_type s) == some t
  | none => false

#guard tyRoundTrip hol!`:(A->B)->(C->bool)` "(A->B)->C->bool"
#guard tyRoundTrip hol!`:A#(B#C)->(A#B)#C` "A#B#C->(A#B)#C"
#guard tyRoundTrip hol!`:((num)list,A->B)prod` "(num)list#(A->B)"
#guard tyRoundTrip hol!`:((A)list)list` "((A)list)list"

/-! ### Errors -/

#guard fails hol!`p /\` "term after binary operator expected"
#guard fails hol!`p q)` "Unparsed input following term"
#guard fails hol!`(p` "Noparse"
#guard fails hol!`x ; ` "Unparsed input following term"
#guard fails hol!`if p then q` "missing else following then clause"
#guard fails hol!`[1;2` "closing square bracket of list expected"
#guard fails hol!`"abc` "Unparsed input"
#guard fails hol!`1 /\ p` "typechecking error (initial type assignment): 1 cannot have type num and bool simultaneously"
#guard fails hol!`SUC T` "typechecking error (initial type assignment): T has type bool, it cannot be used with type num"
#guard fails hol!`(p /\ q : num)` "typechecking error (initial type assignment): q cannot have type bool and num simultaneously"
-- upstream fails to print this one
#guard fails hol!`((f x : num) : bool)` "typechecking error (initial type assignment): f x cannot have type bool and num simultaneously"

#guard (hol!`\x. x x`.eval st) matches .error _
#guard fails hol!`T + F` "typechecking error (overload resolution)"
#guard fails hol!`x:(num,num)list` "mk_type: wrong number of arguments to list"
#guard fails hol!`:num list list` "Unparsed input following type"
#guard fails hol!`:(num,num)` "Bad type construction"
#guard fails hol!`:num->` "proper use of type operator (->) expected"
-- before `num` is defined there are no numerals
#guard (hol!`1`.eval bst) matches .error _

/-! ### Line breaks and theorems -/

#guard pp hol!`!aaaaaaaaaaaaaaaaaaaa bbbbbbbbbbbbbbbbbbbbbbb. aaaaaaaaaaaaaaaaaaaa < bbbbbbbbbbbbbbbbbbbbbbb ==> aaaaaaaaaaaaaaaaaaaa < bbbbbbbbbbbbbbbbbbbbbbb + 1` =
  some "!aaaaaaaaaaaaaaaaaaaa bbbbbbbbbbbbbbbbbbbbbbb.
    aaaaaaaaaaaaaaaaaaaa < bbbbbbbbbbbbbbbbbbbbbbb
    ==> aaaaaaaaaaaaaaaaaaaa < bbbbbbbbbbbbbbbbbbbbbbb + 1"

#guard ok? (do string_of_thm (← REFL (← hol!`p:bool`))) = some "|- p <=> p"
#guard ok? (do
    string_of_thm (← TRANS (← ASSUME (← hol!`(a:num) = b`)) (← ASSUME (← hol!`(b:num) = c`)))) =
  some "a = b, b = c\n|- a = c"

open Format in
#guard layout #[.opn .box 0, .text "aa", .brk 1 2, .text "bb", .brk 1 2, .text "cc", .cls] 12 =
  "aa bb cc"
open Format in
#guard layout #[.opn .hv 1, .text "aaaaaa", .brk 1 0, .text "bbbbbb", .brk 1 0, .text "c", .cls] 12 =
  "aaaaaa\n bbbbbb\n c"
open Format in
#guard layout #[.opn .box 1, .text "aaaaaa", .brk 1 0, .text "bbbbbb", .brk 1 0, .text "c", .cls] 14 =
  "aaaaaa bbbbbb\n c"

/-! ### `basics.ml` -/

#guard ok? (do subst [(← hol!`y:num`, ← hol!`x + 1`)] (← hol!`!y. x + 1 < y + z`)) =
  ok? hol!`!y'. y < y' + z`
#guard ok? (do let t ← hol!`\x:num. x < y`; alpha (← hol!`z:num`) t) = ok? hol!`\z. z < y`
#guard fails (do let t ← hol!`\x:num. x < y`; alpha (← hol!`y:num`) t) "alpha: Invalid new variable"
#guard ok? (do type_match (← hol!`:A->B`) (← hol!`:num->bool`) []) =
  some [(.app "num" [], aty), (.bool, bty)]
#guard ok? (do dest_numeral (← hol!`37`)) = some 37
#guard ok? (do return conjuncts (← hol!`(p /\ q) /\ r`)) = ok? ([hol!`p:bool`, hol!`q:bool`, hol!`r:bool`].mapM id)
#guard ok? (do mk_let ([(← hol!`x:num`, ← hol!`1`)], ← hol!`x + 1`)) = ok? hol!`let x = 1 in x + 1`
#guard ok? (do let (l, r) ← dest_gabs (← hol!`\(x,y). x + y`); mk_gabs (l, r)) = ok? hol!`\(x,y). x + y`
#guard ok? (do find_path is_abs (← hol!`p /\ !x. x`)) = some "rr"
#guard ok? (do list_mk_icomb "CONS" [← hol!`1`, ← hol!`[]:(num)list`]) = ok? hol!`[1]`
#guard ok? (do let a ← genvar .bool; let b ← genvar .bool; return (name_of a, name_of b)) =
  some ("_1", "_2")
#guard genvars [.var "_v7" .bool] [.bool, aty] = [.var "_v8" .bool, .var "_v9" aty]

/-! ### Letters beyond ASCII -/

-- as upstream they are errors, except in strings
#guard fails hol!`α = β` "Unparsed input"
#guard fails hol!`:α->n₁` "Unparsed input"

/-- with the setting of `HOL/Library/Core.lean` -/
def withUnicode {α : Type} (x : HolM α) : HolM α := do
  modify fun st => { st with unicode_identifiers := true }; x
#guard ok? (withUnicode hol!`(x₁':α) = β_2`) = ok? (mk_eq (.var "x₁'" (.var "α"), .var "β_2" (.var "α")))
-- terms are read again as they are printed
#guard [hol!`!x₁:α. (x₁:α) = (β:α)`, hol!`(\α₁. α₁ + n₂) 1`, hol!`~(é ==> ü)`, hol!`(f:α->(β)list) x`].all fun t =>
  (ok? (withUnicode do
    let t ← t
    let s := string_of_type (type_of t)
    modify fun st => { st with print_types_of_subterms := 2 }
    return (← parse_term (← string_of_term t)) == t && (← parse_type s) == type_of t)) = some true
-- strings are bytes as before, and symbols and other characters are no identifiers
#guard ok? (withUnicode hol!`"é\n"`) = ok? hol!`"é\n"`
#guard ["λx", "Σ", "x → y", "p∧q", "x²", "«x»"].all fun s =>
  match (withUnicode (parse_term s)).eval st with
  | .ok _ => false
  | .error e => e == "Unparsed input"
#guard ok? (withUnicode hol!`\x. x + 1`) = ok? hol!`\x. x + 1`

/-! ### The state -/

#guard fails (thm "FOO") "thm: there is no theorem FOO"
#guard ok? (do
    save_thm "p_refl" (← REFL (← hol!`p:bool`))
    new_type ("foo", 0)
    let th ← thm "p_refl"
    return (th.prf, th.thy.size == (← get).theory.size)) = some (.stored "p_refl", true)
-- as in ML, exceptions do not undo changes of the state
#guard ok? (do (do discard <| genvar aty; fail) <|> pure (); return name_of (← genvar aty)) = some "_2"
#guard ok? (splitlist dest_imp =<< hol!`p ==> q ==> r`) =
  ok? (do return ([← hol!`p:bool`, ← hol!`q:bool`], ← hol!`r:bool`))
-- an extension of the theory by rules in `HolM`
#guard ok? (do
    let th ← ABS (← hol!`x:num`) (← INST [(← hol!`SUC x`, ← hol!`y:num`)] (← REFL (← hol!`y + 1`)))
    string_of_thm th) = some "|- (\\x. SUC x + 1) = (\\x. SUC x + 1)"

/-! ### Nets -/

def net (pats : List (List (HolM Term) × HolM Term)) : HolM (Net Nat) := do
  let mut n := empty_net
  for ((lc, p), i) in pats.zipIdx do
    n := enter compare (← lc.mapM id) (← p, i) n
  return n

def pats : List (List (HolM Term) × HolM Term) :=
  [([], hol!`x + 0`), ([], hol!`x + y`), ([], hol!`(x:num) = y`), ([], hol!`\x:num. x + 0`),
   ([], hol!`x:num`), ([hol!`n:num`], hol!`SUC n`), ([], hol!`SUC (SUC n)`)]

def look (t : HolM Term) : Option (List Nat) := ok? (do return lookup (← t) (← net pats))
#guard look hol!`SUC 1 + 0` = some [0, 1, 4]
#guard look hol!`0 + 1` = some [1, 4]
#guard look hol!`p /\ q` = some [4]
#guard look hol!`\y. y + 0` = some [3, 4]
#guard look hol!`SUC n` = some [5, 4]
#guard look hol!`SUC (SUC m)` = some [6, 4]
#guard ok? (do
    let n := merge_nets compare (← net (pats.take 2), ← net pats)
    return (lookup (← hol!`1 + 0`) n)) = some [0, 1, 4]

end HOL.Tests.Syntax
