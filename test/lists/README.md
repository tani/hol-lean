# Comparison of lists, characters and strings with upstream

`run.sh HOL_LIGHT_DIR [N [SEED]]` runs the cases in an upstream HOL Light, loaded up to
`lists.ml`, and in Lean, and compares the printed results or the messages of failures. The cases
are:

* the statements of all theorems of `lists.ml`, with all types;
* `cases.txt`, in the format of `test/tactics/cases.txt`: the parser and the printer for lists and
  strings, with the structure of the terms and with syntax errors, `mk_list`, `dest_string` etc.,
  `LIST_INDUCT_TAC`, every conversion, also on lists of 200 elements and on terms for which it fails,
  inductive definitions with `ALL` and `ALL2`, the lemmas for `SMT`, and the names and types of all
  constants and type constructors;
* `N` random cases (default 400) from `gencases.py`: the conversions, strings with escapes, printing,
  rewriting with the definitions, and proofs by `SMT` about `HD`, `TL` and `NULL`, true ones and false.

For `SMT` the numbers of variables, clauses, decisions etc. of its search are compared too. A case
that takes upstream more than five seconds is given up; `run.sh` says how many those are.

`prelude.ml` and `Prelude.lean` add to those of `test/tactics`, `test/simp` and `test/smt`; `gen.py` of
`test/tactics` is used. With `KEEP=1` the temporary directory stays.
