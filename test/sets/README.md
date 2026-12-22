# Comparison of the theory of sets with upstream

`run.sh HOL_LIGHT_DIR [N [SEED]]` runs the cases in an upstream HOL Light, loaded up to `sets.ml`, and
in Lean, and compares the printed results or the messages of failures. The cases are:

* the statements of all theorems of `sets.ml`, with all types;
* the theorems of this file that one automatic tactic proves, given to `SMT`, with statistics of the
  search;
* `cases.txt`, in the format of `test/tactics/cases.txt`: the parser and the printer with enumerations,
  comprehensions, universal sets and the infix operators, the names and types of all constants, what the
  rule `SMT` knows, the functions for the syntax of enumerations, `SET_RULE` and `SET_TAC`,
  `HAS_SIZE_CONV`, rewriting with the theorems, and inductive and coinductive definitions of sets, with
  failures of all of them;
* `1.3 N` (default `N = 300`) problems for `SET_RULE` and `SET_TAC` chosen at random from the libraries of
  HOL Light (`Library`, `100`, `Examples`, `Multivariate`, `iterate.ml`, `cart.ml`);
* `N` random terms with sets, read and printed, `N / 3` rewritten with the definitions, and `N` random
  statements for `SET_RULE` that hold in small models, with some that do not.

`SET_RULE` is compared with the statistics of the search of `SMT`, which it tries first. A case that takes
upstream more than five seconds is given up; `run.sh` says how many those are.

`prelude.ml` and `Prelude.lean` add to those of `test/tactics`, `test/simp`, `test/smt`, `test/lists` and
`test/int`; `gen.py` of `test/tactics` is used. With `KEEP=1` the temporary directory stays.
Numbers of invented type variables (`?123`) are not compared.
