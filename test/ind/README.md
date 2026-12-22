# Comparison of recursive types with upstream

`run.sh HOL_LIGHT_DIR [N [SEED]]` runs the cases in an upstream HOL Light, loaded up to
`ind_types.ml`, and in Lean, and compares the printed results or the messages of failures.
First both define the same types, one after another:

* all types that are defined with `define_type` anywhere in upstream's sources. Types and
  constructors get other names if theirs are used already, and `int` and `real` are types made for
  the purpose;
* `N` random definitions (default 60) from `gencases.py`, up to three types at once, nested in lists,
  options, pairs, sums and the random types before them, and some that fail.

The cases are:

* the statements of all theorems of `ind_types.ml`, with all types;
* for each definition the induction and the recursion theorem, `distinctness`, `injectivity` and
  `cases`, with all types;
* the names and types of all constants, also the internal ones, and all type constructors;
* `3 * N` random terms with the constructors: rewriting of equations and of `match` and
  `function`, `CONSTRUCTORS_DISTINCT_CONV`, `MATCH_CONV`, `SMT`, and `UNWIND_CONV` and
  `FORALL_UNWIND_CONV`;
* `cases.txt`, in the format of `test/tactics/cases.txt`: the parser, `define_type`, the functions for
  constructors with the theorems of other files, conversions and proofs, with failures.

A case that takes upstream more than five seconds is given up; `run.sh` says how many those are,
and how long the definitions took. The constant `hashek` of `thecops.ml`, which is not ported, is
left out.

`prelude.ml` and `Prelude.lean` add to those of `test/tactics` and `test/simp`; `gen.py` of
`test/tactics` is used. With `KEEP=1` the temporary directory stays; `log` and `lean.err` in it have the
times for each definition.
