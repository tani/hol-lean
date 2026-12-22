# Comparison of Metis with upstream

`run.sh HOL_LIGHT_DIR [N [SEED]]` runs the cases in an upstream HOL Light, loaded up to `arith.ml`,
and in Lean, and compares the results or the messages of failures. The cases are:

* `cases.txt`, written by hand, in the format of `test/tactics/cases.txt`: problems of Pelletier's
  collection, group theory, choice, conditionals and lambda terms, theorems of the core,
  assumptions, failures, and the functions of `firstorder.ml`;
* `N` random ones (default 300) from `randcases.py`: sets of clauses and formulas, with and without
  equations.

After each result the numbers of clauses and of new variables made so far are compared, in
brackets. They continue from case to case, so one step of difference in a search shows in all
later cases. For `mproof` the refutation found by the prover is compared, with all its
inferences: its length, a hash, and the text if it is short.

A case that takes upstream more than `TIME_LIMIT` seconds (default 1) is given up. It is not run in
Lean, which goes on with the counters of upstream; the last line of the output has the number of
these cases. Upstream must be built with OCaml 4, as the random numbers of OCaml 5 are others.
With `KEEP=1` the temporary directory stays; `ml.time` and `lean.time` have the times of the cases.
