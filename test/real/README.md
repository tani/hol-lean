# Comparison of the reals with upstream

`run.sh HOL_LIGHT_DIR [N [SEED]]` runs the cases in an upstream HOL Light, loaded up to
`realarith.ml`, and in Lean, and compares the printed results or the messages of failures. The
cases are:

* the statements of all theorems of `realax.ml`, `calc_int.ml` and `realarith.ml`, with all types;
* `cases.txt`, in the format of `test/tactics/cases.txt`: the parser and the printer for reals, the names
  and types of all constants and type constructors, the functions for the syntax of numbers, every
  conversion, also on terms for which it fails, refutations given by hand to `GEN_REAL_ARITH`,
  right ones and wrong ones, and `REAL_ARITH`;
* `N` random cases (default 1000) from `gencases.py`: calculations, polynomials, and problems of
  linear arithmetic, true ones and false.

For `REAL_ARITH` the hypotheses and the refutation of every case into which the problem is split are
compared too (`str|arith`). Which variable is eliminated from an equation depends on OCaml's
`Hashtbl.hash`, whose values are compared as well (`str|hash`), for terms without invented type
variables. A case that takes upstream more than five seconds is given up; `run.sh` says how many those are.

`prelude.ml` and `Prelude.lean` add to those of `test/tactics`, `test/simp`, `test/smt` and `test/lists`;
`gen.py` of `test/tactics` is used. With `KEEP=1` the temporary directory stays.
