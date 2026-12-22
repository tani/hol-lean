# Comparison of iterated operations and sums with upstream

`run.sh HOL_LIGHT_DIR [N [SEED]]` runs the cases in an upstream HOL Light, loaded up to `iterate.ml`, and
in Lean, and compares the printed results or the messages of failures. The cases are:

* the statements of all theorems of `iterate.ml`, with all types;
* the lemmas inside its proofs that `MESON`, `SMT`, `SET_RULE` or `ARITH_RULE` proves; the first three
  with `SMT`, with statistics of the search;
* `cases.txt`, in the format of `test/tactics/cases.txt`: all constants and types, the basic congruences, what
  the rule `SMT` knows, reading and printing of `m..n` and of sums, `NUMSEG_CONV`, `EXPAND_NSUM_CONV` and
  `EXPAND_SUM_CONV` with their failures, rewriting under sums with the congruences for `nsum` and `sum`, and
  proofs with sums and polynomial functions;
* `N` (default `N = 300`) terms with sums from the libraries of HOL Light (`Library`, `100`, `Examples`,
  `Multivariate`, `iterate.ml`, `cart.ml`), read and printed. Constants of these libraries are variables here;
* `N` random terms for the three conversions, and `2.5 N` random nested sums, expanded and computed, rewritten
  with and without congruences, and printed.

A case that takes upstream more than five seconds is given up; `run.sh` says how many those are.
Numbers of invented type variables (`?123`) and what follows `typechecking error (initial type assignment)`
are not compared: some terms of the libraries are ill-typed without the definitions there, and upstream's
message is then often only `mk_comb: types do not agree`.

The preludes are those of `test/tactics`, `test/simp`, `test/smt`, `test/lists`, `test/int` and `test/sets`;
`gen.py` of `test/tactics` is used. With `KEEP=1` the temporary directory stays.
