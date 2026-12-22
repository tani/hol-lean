# Comparison of the reals, rationals and integers with upstream

`run.sh HOL_LIGHT_DIR [N [SEED]]` runs the cases in an upstream HOL Light, loaded up to `int.ml`, and
in Lean, and compares the printed results or the messages of failures. The cases are:

* the statements of all theorems of `real.ml`, `calc_rat.ml` and `int.ml`, with all types;
* the theorems of these files that one automatic tactic proves, given to `SMT`, with statistics of the
  search;
* `cases.txt`, in the format of `test/tactics/cases.txt`: the parser and the printer with the overloaded
  operators, the names and types of all constants, what the rule `SMT` knows, every conversion, also on
  terms for which it fails, and every decision procedure and tactic;
* about `2 N` (default `N = 300`) problems for `ARITH_RULE`, `INT_ARITH`, `REAL_ARITH`, `REAL_FIELD`,
  `REAL_RING`, `INT_RING`, `NUM_RING`, `INTEGER_RULE` and `NUMBER_RULE` chosen at random from all those in
  the libraries of HOL Light (`Library`, `100`, `Examples`, `Multivariate`);
* about `1.2 N` random cases from `gencases.py`: calculations, polynomials, linear arithmetic with `div` and
  `rem`, rings, fields and divisibility, true ones and false, by the rules above and by `SMT`.

For `REAL_ARITH` the hypotheses and the refutation of every case are compared too (`str|arith`). A case
that takes upstream more than five seconds, or raises `Division_by_zero`, is given up; `run.sh` says how many those are.

`prelude.ml` and `Prelude.lean` add to those of `test/tactics`, `test/simp`, `test/smt` and `test/lists`;
`gen.py` of `test/tactics` is used. With `KEEP=1` the temporary directory stays.
