# Comparison of parser and printer with upstream

`run.sh HOL_LIGHT_DIR` compares `HOL/Syntax` with `printer.ml`, `preterm.ml` and
`parser.ml` as they behave in a running HOL Light. `HOL_LIGHT_DIR` is an upstream
checkout in which `make` has been run (`mise run upstream`, or on Ubuntu: `apt-get install ocaml-nox camlp5
libcamlp-streams-ocaml-dev libzarith-ocaml-dev`). It takes about a minute and a
half; the exit status is 0 if everything agrees.

`dump.ml` runs in the OCaml toplevel after the whole HOL Light core is loaded. It
writes the constants, types, infixes, binders, prefixes, reserved words, the
interface map, overload skeletons and abbreviations, and then the cases:

* the types in `types.txt` and the terms in `terms.txt` (also malformed ones; `<NL>`
  is a line break): resulting type or term and its printed form, or error message;
* all theorems of the database (about 3000, one third of them with several lines):
  the output of `string_of_thm`;
* the conclusions of these theorems, parsed again from their printed form.

`Check.lean` sets up the same state, with the constants merely declared, and
compares terms, printed strings including line breaks, and messages. Tolerated:

* the numbers of invented type variables (`?123`) may differ, and then line breaks;
* upstream's messages `find` and `mk_comb: types do not agree` for some type errors,
  which come from a failure to print the proper message, may be replaced by it;
* a `let` binding that is not an equation is a `Match_failure` upstream, and here a
  failure with a message.
