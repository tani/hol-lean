# Status of the port

| upstream file | here | status |
|---|---|---|
| `lib.ml` | `HOL/Proof/Monad.lean` | partly, see below |
| `fusion.ml` | `HOL/Spec`, `HOL/Kernel`, syntax operations in `HOL/Syntax/Basics.lean`, rules and declarations in `HolM` in `HOL/Proof/Fusion.lean` | complete |
| `basics.ml` | `HOL/Syntax/Basics.lean` | complete, see below |
| `nets.ml` | `HOL/Syntax/Nets.lean`, the type in `HOL/Proof/ConvNet.lean` | complete, see below |
| `printer.ml` | `HOL/Syntax/Printer.lean`, `HOL/Syntax/Format.lean` | without colours and user printers |
| `preterm.ml` | `HOL/Syntax/Preterm.lean` | complete, see below |
| `parser.ml` | `HOL/Syntax/Parser.lean` | without user parsers |
| `pa_j` | `HOL/Syntax/Quote.lean`, `HOL/Frontend/Syntax.lean` | `` hol!`...` `` for terms and types in Lean code; in the commands of the frontend plain backquotes, see below |
| `equal.ml` | `HOL/Proof/Equal.lean` | complete except `CACHE_CONV` |
| `bool.ml` | `HOL/Proof/Bool.lean`, parse status at the beginning: `bool_syntax` in `HOL/Proof/Fusion.lean` | complete |
| `drule.ml` | `HOL/Proof/Drule.lean` | complete |
| `tactics.ml` | `HOL/Proof/Tactics.lean` | complete except for printing, see below |
| `itab.ml` | `HOL/Proof/Itab.lean` | complete |
| `simp.ml` | `HOL/Proof/Simp.lean`, data of nets in `HOL/Proof/ConvNet.lean` | complete, some types differ, see below |
| `theorems.ml` | `HOL/Proof/Theorems.lean` | complete |
| `ind_defs.ml` | `HOL/Proof/IndDefs.lean` | complete |
| `class.ml` | `HOL/Proof/Class.lean` | complete |
| `trivia.ml` | `HOL/Proof/Trivia.lean` | complete |
| `canon.ml` | `HOL/Proof/Canon.lean` | complete |
| `meson.ml` | `HOL/Proof/Meson.lean` | complete, the same search, see below |
| `firstorder.ml`, `metis.ml`, `thecops.ml`, `quot.ml`, `impconv.ml`, `sat.ml`, `smt.ml` | | not ported |
| `pair.ml` | `HOL/Proof/Pair.lean` | complete except for the extensions of `SMT_TAC` |
| `compute.ml` | | not ported; nothing up to `arith.ml` needs it |
| `nums.ml` | `HOL/Proof/Nums.lean` | complete |
| `recursion.ml` | `HOL/Proof/Recursion.lean` | complete |
| `arith.ml` | `HOL/Proof/Arith.lean` | complete; some proofs differ, see below |

## Conventions

* ML functions with side effects or exceptions are functions into `HolM`, an
  `EStateM` over `HolState` with strings as errors. `HolState` has all references of
  upstream as fields. As in ML, catching an exception does not undo changes of it.
* `HolState` is pure data, since it is stored in `.olean` files.
* `can (f x)` replaces `can f x`. Where a function that cannot fail suffices, there is
  one, with `?` at the end of the name if it returns an `Option` (`type_match?`).
* ML toplevel theorems: `save_thm "NAME" th`, `thm "NAME"`. Theory files use the commands
  of `HOL/Proof/Script.lean`: `hol_thm NAME := e` for `let NAME = e;;`, `hol_step e` for a
  phrase without a value, and `hol_load f` to define the function `f : HolM Unit` that
  runs the steps before it. `loadBool` runs everything up to `tactics.ml`,
  `loadTrivia` everything up to `trivia.ml`, `loadArith` everything up to `arith.ml` (it calls
  `loadCanon`, `loadMeson`, `loadPair`, `loadNums` and `loadArithMl`). The single steps with their names are in
  the list `f.steps`.
* Theorems that upstream proves once and hides in a closure (`pth` etc.) are stored in the
  state as `"RULE.pth"`.
* Rules, tactics and conversions take computations as arguments (`HolM Thm`, `HolM Term`);
  values are coerced. So nested applications look as upstream, without `←`. An argument
  is run once by each function that gets it, but a name bound with `:=` to a
  computation stands for the computation: bind results that are used several times
  with `let th ← ...`. Functions on syntax (`dest_eq`, `concl`) take values.
* `Conv` is `HolM (Term → HolM Thm)` and `Tactic` is `HolM (Goal → HolM Goalstate)`: the
  outer computation is the evaluation of the ML expression, the inner one its
  application. Failures of the two are caught at the same places as upstream. Apply a
  conversion with `(← conv) tm` or `apply_conv conv tm`; write one as
  `return fun tm => ...`.
* `THEN`, `THENL`, `ORELSE`, `THENC`, `ORELSEC`, `THEN_TCL`, `ORELSE_TCL` are infix operators
  of one precedence, associating to the left, as with `pa_j`. The functions are `then_`,
  `thenc_` etc. ML's `o` is `∘`, and `by` is `by_`.
* A partial application that prepares a theorem for many uses has a primed name where the
  type does not have two stages already: `MATCH_MP' ith`.
* Nets of conversions are data in the state and contain descriptions of conversions
  (`Gconv`). A conversion among the basic ones is stored by name: a file that defines
  `NAME : Conv` declares `instance : BasicConvs := BasicConvs.extend inferInstance "NAME" NAME`
  and runs `extend_basic_convs ("NAME", pattern)`. Everything that rewrites has an implicit
  argument `[BasicConvs]`. A function that is defined before such an instance and calls
  the rewriter needs this argument too, to see conversions that are declared later.
* A conversion that upstream builds once from some theorems, before it is applied, is kept
  as a net in the state: `hol_step freeze_net "NAME" [ths]`, `FROZEN_REWRITE_CONV "NAME" TOP_DEPTH_CONV`.
* `new_definition` is that of `pair.ml` with paired arguments. Its simpler predecessor of
  `drule.ml` is `Drule.new_definition`; files before `pair.ml` say `open Drule (new_definition)`.
* `new_type_definition` and `new_basic_type_definition` store the theorem they get, as
  `"new_basic_type_definition:TYNAME"`, for the export.
* Interactive proofs: `g`, `e`, `b`, `p`, `r` etc. in the namespace `HOL.Interactive` are
  functions in `GoalM`, `HolM` with a goalstack as state.

## Frontend

The commands `hol_prove`, `hol_define` etc. are described in `HOL/Frontend/Commands.lean`, the
tactic `hol_light` in `HOL/Frontend/Tactic.lean`. They have no counterpart upstream.

* In these commands ML expressions are Lean terms with some notations of ML in addition:
  quotations, applications without a space, `;` in lists, `fun x -> e` with one or more
  patterns, and `o`. The rest of ML is not understood: no `let ... in`, `match`, comments
  `(* *)`, or the operators `>>`, `|->` etc. Named Lean functions are used as they are, so
  the differences listed below apply.
* The state is kept in the `.olean` files, for each module what it adds. There is no
  toplevel in which a name is bound again: a name of a theorem belongs to one theorem.
* `hol_prove` keeps only the theorem; other changes of the state by a proof are lost.
* No interactive display of goals: a failing or unfinished proof shows its goals in the
  error message. `g`, `e`, `b` etc. exist as functions (`HOL.Interactive`).
* `hol_light` cannot use types above `Type`, types that may be empty, or types that depend on
  bound variables.

## Export

* Constants up to `arith.ml` with a counterpart in Lean are listed in `HOL/Export/Builtin.lean` and
  `HOL/Export/Num.lean`, with proofs of their HOL definitions. `EVEN n` is `n % 2 = 0`,
  `ODD n` is `n % 2 = 1`, and `FACT` is `HOL.Export.Num.FACT`, as Lean's core library has no names
  for them. Others, such as `minimal` or `_MATCH`, become definitions `HOL.Const.«name»`.
* All theorems without hypotheses whose names are ML identifiers are exported as
  `HOL.Native.«NAME»` in `HOL/Library/Export.lean`.

## Omissions and differences

* `lib.ml`: only the list functions, `assoc` etc., `splitlist` etc. and
  `num_of_string`. Missing: finite partial functions (use `Std.TreeMap`), sorting and
  other functions provided by Lean (except `sort`), timing, files, `qmap`, `allpairs`, `gcd`.
* `basics.ml`: `atoms` returns the atoms in reverse order of occurrence; upstream's
  order depends on hash values. `genvar_index` cannot overflow.
* `nets.ml`: `enter` and `merge_nets` take the comparison of the stored elements as
  first argument, in place of the polymorphic `compare`.
* `printer.ml`: no colours, no `install_user_printer`, and no functions printing to
  standard output (`string_of_term` etc. return strings). Line breaking is that of
  OCaml's `Format`.
* `preterm.ml`: warnings are collected in `HolState.messages`. Some type errors for
  which upstream only says `find` or `mk_comb: types do not agree`, because printing
  the message fails, have a proper message.
* `parser.ml`: no `install_parser`. The exception `Noparse` is the failure "Noparse",
  and a `let` binding that is not an equation (`Match_failure` upstream) is a failure
  with a message. The combinators `atleast`, `elistof`, `finished`, `leftbin` and `rightbin`
  and the function `parse_pretype` do not exist under these names, and the comment token
  `comment_token` (`//`) is fixed.
* `equal.ml`: no `CACHE_CONV`, which needs a mutable cache in a closure.
  `PRINT_TERM_CONV` writes to `HolState.messages`.
* `drule.ml`: `mk_thm` adds an axiom, as upstream; `Decls.standard` is false afterwards.
* `tactics.ml`: goals are printed to strings (`string_of_goal`, `string_of_goalstack`), so there
  are no `print_goal`, `pp_print_goal` etc., no colours (`PRINT_COLORED_GOAL_TAC`) and no
  `print_goal_hyp_max_boxes`. No reference `current_goalstack`: it is the state of `GoalM`.
  No switch of `THEN` to `THEN1` (`then_multiple_subgoals`); `RECALL_ACCEPT_TAC` does not
  report the time.
* `itab.ml`: `ITAUT` reports its search limits only if `HolState.verbose` is set; `remark` is
  the same everywhere. Upstream prints them by default.
* `simp.ml`: a net of conversions is a `ConvNet`: a net of data with the list of the
  conversions that a user entered with `net_of_conv` or `ss_of_conv`. `extend_basic_convs`
  and `set_basic_convs` take a name and a pattern instead of a conversion (see above).
  `Prover` keeps the lists of theorems it was augmented with, and computes its state when
  it is applied. The exception by which the simplifier abandons a term is a second
  kind of failure of the simplifier's monad.
* `ind_defs.ml`: `monotonicity_theorems` and the lists of definitions are in `HolState`.
* `class.ml`: `TAUT` is defined once, not twice. The rewrite rules frozen in it are
  `HolState.the_taut_net`, set at the two places where upstream defines it.
* `meson.ml`: the parameters `meson_depth` etc. are fields of `HolState`, and so is the
  number of inferences of the last search (`inferences`). The search is a pure function
  in Lean's monad `EST` of local references. The stores of the translation to first
  order terms are made for each search. As progress is reported after the search, an
  endless search prints nothing.
* `pair.ml`: `PAIR_EQ`, `FST`, `SND` and a lemma of `LET_TAC` are proved without `SMT_TAC`.
  `the_definitions` is `HolState.the_pair_definitions`. No `extend_smt_convs`,
  `extend_smt_rewrites`, `extend_smt_lemmas`.
* `nums.ml`: `num_tydef`, a pair upstream, is `num_tydef_1` and `num_tydef_2`. The first
  versions of `NOT_SUC`, `num_INDUCTION` and `num_Axiom`, about `_0`, are `NOT_SUC_0` etc.
  `mk_numeral` and `dest_numeral` use `Nat`, so `mk_small_numeral` and `dest_small_numeral`
  are the same functions.
* `arith.ml`: all theorems with upstream's statements. Those proved with `SMT_TAC` or
  `IMP_REWRITE_TAC` upstream have other proofs, by `MESON_TAC` and simplification:
  `WLOG_LE_3`, `SUB_ADD`, `EVEN_SUB`, `DIVISION_SIMP`, `EQ_DIVMOD`, `MOD_DIV_EQ_0`,
  `DIV_ADD_EQ_EQ`, `DIV_MOD`, `MOD_MULT_MOD`, `SUB_ELIM_THM`, `DIVMOD_ELIM_THM`,
  `TRANSITIVE_STEPWISE_LT`, `TRANSITIVE_STEPWISE_LE`, `DEPENDENT_CHOICE_FIXED`,
  `DEPENDENT_CHOICE` and a lemma of `MOD_DOWN_CONV`.
* Theorems local to a phrase (`let COND_CONG = ... in extend_basic_congs`) are stored
  as `"basic_congs.COND_CONG"` etc.

`test/syntax` compares parser and printer with a running upstream HOL Light, on hand
written cases and on all theorems of its core.

`test/tactics` compares rules, conversions, matching and tactics with a running upstream HOL
Light, on hand written and on random cases.

`test/simp` does the same for rewriting, simplification and inductive definitions, and compares
the statements of all theorems of `theorems.ml`, `class.ml` and `trivia.ml`, with their types.

`test/arith` compares the statements of all theorems of `pair.ml`, `nums.ml`, `recursion.ml` and
`arith.ml`, canonical forms, definitions and conversions, and for MESON also the number of
inferences of the search, which is the same.

## Loading time

`loadArith` (560 theorems) takes about 20 s in the interpreter and 1.4 s compiled, of which
`arith.ml` 17.6 s and 1.1 s. Hence `precompileModules = true` is set in `lakefile.toml`.

`HOL/Library/Core.lean` runs it once, in the build. Its `.olean` file has 5.7 MB, with all proof
objects. A file that imports it gets the state in about 2.5 ms, also in the interpreter.
A module that adds a few theorems or definitions stores about 0.05 to 0.5 MB.

`HOL/Library/Export.lean` translates all theorems to Lean in 17 s (36 MB, mostly proofs).

A build of everything from scratch takes 2 min 25 s on 4 cores, including tests. Files checked
with `lake env lean FILE` run in the interpreter; `lake lean FILE` uses the compiled code.
