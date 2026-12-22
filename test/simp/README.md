# Comparison of rewriting, simplification and inductive definitions with upstream

`run.sh HOL_LIGHT_DIR` runs the cases in an upstream HOL Light, loaded up to `trivia.ml`, and
in Lean, and compares the printed results or the messages of failures. The cases are:

* the statements, with all types, of the theorems that are toplevel values in `theorems.ml`,
  `class.ml` and `trivia.ml` (found in the sources by `run.sh`);
* `cases.txt`, in the format of `test/tactics/cases.txt`;
* with `run.sh HOL_LIGHT_DIR SEED N`, `N` random cases from `randcases.py`: `TAUT`, and rewriting and
  simplification with random conditional and unconditional rules.

Random cases that take upstream more than two seconds or overflow its stack are left out; a
few of the random sets of rules do not terminate.

`prelude.ml` and `Prelude.lean` add to those of `test/tactics`, whose `gen.py` is used. With
`KEEP=1` the temporary directory stays.
