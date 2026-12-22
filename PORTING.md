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
| `pa_j` (quotations) | `HOL/Syntax/Quote.lean` | `` hol!`...` `` for terms and types |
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
  `loadTrivia` everything up to `trivia.ml`. The single steps with their names are in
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
* Interactive proofs: `g`, `e`, `b`, `p`, `r` etc. in the namespace `HOL.Interactive` are
  functions in `GoalM`, `HolM` with a goalstack as state.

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
  with a message.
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
* Theorems local to a phrase (`let COND_CONG = ... in extend_basic_congs`) are stored
  as `"basic_congs.COND_CONG"` etc.

`test/syntax` compares parser and printer with a running upstream HOL Light, on hand
written cases and on all theorems of its core.

`test/tactics` compares rules, conversions, matching and tactics with a running upstream HOL
Light, on hand written and on random cases.

`test/simp` does the same for rewriting, simplification and inductive definitions, and compares
the statements of all theorems of `theorems.ml`, `class.ml` and `trivia.ml`, with their types.

## Loading time

`loadTrivia` takes 0.95 s in the interpreter (176 theorems), and 0.11 s with
`precompileModules = true`. That option adds the compilation of all modules to C and
their linking to each build (about a minute from scratch), and is not set, since only one test
loads this theory so far.
