import HOL.Library.Export
/-
Tests of `lists.ml`: lists, characters and strings.  A comparison with upstream HOL Light, of the
statements of all its theorems and of several hundred calculations, is in test/lists.
-/
namespace HOL.Tests.Lists
open HOL

def pp (x : HolM Thm) : HolM String := x >>= string_of_thm
def conv (c : Conv) (t : HolM Term) : HolM String := pp (apply_conv c t)

def cases : List (HolM String × String) := [
  (pp APPEND, "|- (forall l. APPEND [] l = l) /\\\n   (forall h t l. APPEND (CONS h t) l = CONS h (APPEND t l))"),
  (pp ALL2, "|- (ALL2 P [] [] <=> true) /\\\n   (ALL2 P (CONS h1 t1) [] <=> false) /\\\n" ++
    "   (ALL2 P [] (CONS h2 t2) <=> false) /\\\n   (ALL2 P (CONS h1 t1) (CONS h2 t2) <=> P h1 h2 /\\ ALL2 P t1 t2)"),
  (conv LENGTH_CONV hol!`LENGTH [a; b; c:A]`, "|- LENGTH [a; b; c] = 3"),
  (conv LENGTH_CONV hol!`LENGTH (CONS (a:A) l)`, "Failure: LENGTH_CONV"),
  (conv EL_CONV hol!`EL 2 "abc"`, "|- EL 2 \"abc\" = ASCII false true true false false false true true"),
  (conv EL_CONV hol!`EL 3 "abc"`, "Failure: EL_CONV"),
  (conv REVERSE_CONV hol!`REVERSE "abc"`, "|- REVERSE \"abc\" = \"cba\""),
  (conv LIST_OF_SEQ_CONV hol!`list_of_seq (\n. n * n) 3`, "|- list_of_seq (\\n. n * n) 3 = [0 * 0; 1 * 1; 2 * 2]"),
  (conv LIST_OF_SEQ_CONV hol!`list_of_seq SUC n`, "Failure: LIST_OF_SEQ_CONV"),
  (conv (LIST_CONV NUM_ADD_CONV) hol!`[1 + 2; 3 + 4]`, "|- [1 + 2; 3 + 4] = [3; 7]"),
  (conv (LIST_CONV NUM_ADD_CONV) hol!`APPEND l [1]`, "Failure: dest_const: not a constant"),
  (conv STRING_EQ_CONV hol!`"abc" = "abd"`, "|- \"abc\" = \"abd\" <=> false"),
  -- `""` is just `[]` for the parser, of any type, as upstream
  (conv STRING_EQ_CONV hol!`"" = ""`, "|- [] = [] <=> true"),
  (conv STRING_EQ_CONV hol!`"ab" = "a"`, "|- \"ab\" = \"a\" <=> false"),
  (conv STRING_EQ_CONV hol!`s = "a"`, "Failure: rand: Not a combination"),
  (conv CHAR_EQ_CONV hol!`ASCII a b T F F F T T = ASCII a b F c d e f g`,
    "|- ASCII a b true false false false true true = ASCII a b false c d e f g <=>\n   false"),
  (do string_of_term (← mk_string "a\"b\n"), "\"a\\\"b\\n\""),
  -- the bytes of the encoding, as in quotations
  (do string_of_term (← mk_string "é"), "\"\\195\\169\""),
  (do dest_string (← hol!`"é"`), "\\195\\169"),
  (do dest_string (← hol!`[1]`), "Failure: dest_string"),
  (return toString (← dest_char (← mk_char 'x')), "x"),
  (do string_of_term (← mk_flist [← hol!`1`, ← hol!`T`]), "Failure: mk_flist"),
  (return string_of_type (← hol!`:string`), "(char)list"),
  (pp (prove (hol!`!l:(A)list. LENGTH (MAP (\x. x,x) l) = LENGTH l`,
      LIST_INDUCT_TAC THEN ASM_REWRITE_TAC [MAP, LENGTH])),
    "|- forall l. LENGTH (MAP (\\x. x,x) l) = LENGTH l"),
  (pp (SMT [] hol!`~NULL (l:(A)list) /\ HD l = x ==> l = CONS x (TL l)`),
    "|- ~NULL l /\\ HD l = x ==> l = CONS x (TL l)")]

run_meta do
  let st ← Frontend.getHol
  let mut n : Nat := 0
  for (x, expected) in cases do
    let actual := match x.eval st with
      | .ok s => s
      | .error e => "Failure: " ++ e
    n := n + 1
    unless actual = expected do
      Lean.logError m!"case {n}: expected\n{expected}\nbut got\n{actual}"

end HOL.Tests.Lists

/-! In the frontend -/

hol_new_recursive_definition SUM_LIST list_RECURSION :
  `(SUM_LIST [] = 0) /\ (!h t. SUM_LIST (CONS h t) = h + SUM_LIST t)`

hol_prove SUM_LIST_APPEND : `!l m. SUM_LIST (APPEND l m) = SUM_LIST l + SUM_LIST m` by
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SUM_LIST; APPEND; ADD_CLAUSES; ADD_ASSOC]

hol_new_inductive_definition (EVENS_RULES, EVENS_INDUCT, EVENS_CASES) :
  `(!l. ALL EVENS l ==> EVENS (LENGTH l * 2))`

/-- info: `"abc"` : (char)list -/
#guard_msgs in hol_check `"abc"`
