# Comparison of implicational rewriting with upstream

`run.sh HOL_LIGHT_DIR [N [SEED]]` runs the cases in an upstream HOL Light, loaded up to `arith.ml`,
and in Lean, and compares the resulting goals or the messages of failures. The cases are:

* `cases.txt`, written by hand, in the format of `test/tactics/cases.txt`;
* `N` random ones (default 400) from `randcases.py`: formulas about numbers, with theorems of
  `arith.ml` and with facts that are discharged from the goal.

Implicational rewriting often does not terminate, e.g. with `LT_TRANS`. A case that takes
upstream more than a second is given up; it is not run in Lean, and the last line of the output
has the number of these. With `KEEP=1` the temporary directory stays.
