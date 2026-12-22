# Comparison of SAT_RULE, SMT, quotient types and Compute with upstream

`run.sh HOL_LIGHT_DIR` runs the cases in an upstream HOL Light, loaded up to `arith.ml`, and in
Lean, and compares the printed results or the messages of failures. The cases are:

* those that `gencases.py` finds in upstream's sources: the theorems up to `arith.ml` that are
  proved by `SMT_TAC` or `MESON_TAC` alone, proved by `SMT`, and tautologies, proved by `SAT_RULE`;
* `cases.txt`, in the format of `test/tactics/cases.txt`, for the files `quot.ml`, `sat.ml`,
  `smt.ml` and `compute.ml`. The last ones extend SMT by a toy theory.

For `SMT` and `SAT_RULE` the statistics of the search are compared too: variables, clauses,
decisions, conflicts, and for `SMT` also checks, clauses added and terms. They are the same only if
every step of the search is, including the order in which upstream enumerates hash tables.

`prelude.ml` and `Prelude.lean` add to those of `test/tactics` and `test/simp`; `gen.py` of
`test/tactics` is used. With `KEEP=1` the temporary directory stays.
