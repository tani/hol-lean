# Comparison of rules, conversions and tactics with upstream

`run.sh HOL_LIGHT_DIR` runs the cases of `cases.txt` in an upstream HOL Light, loaded up to
`tactics.ml`, and in Lean, and compares the printed results or the messages of failures.
`HOL_LIGHT_DIR` is an upstream checkout in which `make` has been run (see
`test/syntax/README.md`). `run.sh HOL_LIGHT_DIR SEED N` adds `N` random cases for matching,
`MATCH_MP`, depth conversions and `SUBS_CONV`. With `KEEP=1` the temporary directory stays.

* `cases.txt`: one case per line, `KIND|ARGUMENT|...`, in the syntax of ML. The kinds are
  `thm`, `conv` (conversion and term), `prove` (goal and tactic), `goal` (goal and tactic; the
  resulting goals are printed), `inst` (`term_match`), `instl` (the same with local constants),
  `unify`, `tyunify` and `str` (an expression whose value is a string).
* `gen.py` writes them as OCaml and as Lean code. The translation to Lean is textual:
  quotations, `fun x ->`, lists and a few operators.
* `prelude.ml`, `Prelude.lean`: functions that print the results.
* `randcases.py`: the random cases.

Numbers of invented type variables (`?123`) are not compared.
