# Status of the port

| upstream file | here | status |
|---|---|---|
| `lib.ml` | `HOL/Proof/Monad.lean` | partly, see below |
| `fusion.ml` | `HOL/Spec`, `HOL/Kernel`, syntax operations in `HOL/Syntax/Basics.lean`, rules and declarations in `HolM` in `HOL/Proof/Fusion.lean` | complete |
| `basics.ml` | `HOL/Syntax/Basics.lean` | complete, see below |
| `nets.ml` | `HOL/Syntax/Nets.lean` | complete, see below |
| `printer.ml` | `HOL/Syntax/Printer.lean`, `HOL/Syntax/Format.lean` | without colours and user printers |
| `preterm.ml` | `HOL/Syntax/Preterm.lean` | complete, see below |
| `parser.ml` | `HOL/Syntax/Parser.lean` | without user parsers |
| `pa_j` (quotations) | `HOL/Syntax/Quote.lean` | `` hol!`...` `` for terms and types |
| `bool.ml` | `bool_syntax` in `HOL/Proof/Fusion.lean` | only the parse status at the beginning |

## Conventions

* ML functions with side effects or exceptions are functions into `HolM`, an
  `EStateM` over `HolState` with strings as errors. `HolState` has all references of
  upstream as fields. As in ML, catching an exception does not undo changes of it.
* `HolState` is pure data, since it is stored in `.olean` files.
* `can (f x)` replaces `can f x`. Where a function that cannot fail suffices, there is
  one, with `?` at the end of the name if it returns an `Option` (`type_match?`).
* ML toplevel theorems: `save_thm "NAME" th`, `thm "NAME"`.

## Omissions and differences

* `lib.ml`: only the list functions, `assoc` etc., `splitlist` etc. and
  `num_of_string`. Missing: finite partial functions (use `Std.TreeMap`), sorting and
  other functions provided by Lean, timing, files, `qmap`, `allpairs`, `gcd`.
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

`test/syntax` compares parser and printer with a running upstream HOL Light, on hand
written cases and on all theorems of its core.
