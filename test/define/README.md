# Comparison of Cartesian powers and `define` with upstream

`run.sh HOL_LIGHT_DIR [N [SEED]]` runs the cases in an upstream HOL Light, loaded up to `define.ml`, and in Lean,
and compares the printed results or the messages of failures. The cases are:

* the statements of all theorems of `cart.ml` and `define.ml`, with all types, and the lemmas inside their proofs
  that `MESON`, `SMT` or `ARITH_RULE` proves;
* `cases.txt`, in the format of `test/tactics/cases.txt`: reading and printing of `:A^N`, `x$i` and `lambda`,
  `DIMINDEX_CONV`, `DIMINDEX_TAC`, `HAS_SIZE_DIMINDEX_RULE`, the functions of `define.ml`, and definitions: on numbers,
  lists, pairs and other types, with nested, mutual and tail recursion, `match`, `let` and sums, without a
  terminating order, repeated, and failures;
* `N` (default `N = 60`) terms with Cartesian products from the libraries of HOL Light, read and printed.
  Constants of these libraries are variables here; and `4N/3` random dimensions;
* `N` random recursive definitions, by several clauses with patterns;
* `4N` of the recursive definitions in all sources of HOL Light, from `N = 300` on all of them. Each is made in
  the state that the cases before it leave, so that some fail, because the constant exists or a type does not.

For a definition the theorem is compared as it is printed and with all types; for a part of the random ones also the
results of `instantiate_casewise_recursion`, `pure_prove_recursive_function_exists`, whose hypothesis is what
remains to be proved, and `prove_general_recursive_function_exists`.

A case that takes upstream more than five seconds is given up; `run.sh` says how many those are. With `N = 60` the
test takes about five minutes, with `N = 300` 17. Numbers of invented type variables (`?123`) and what follows
`typechecking error (initial type assignment)` are not compared.

The preludes are those of `test/tactics`, `test/simp`, `test/smt`, `test/lists`, `test/int` and `test/sets`;
`gen.py` of `test/tactics` is used. With `KEEP=1` the temporary directory stays.
