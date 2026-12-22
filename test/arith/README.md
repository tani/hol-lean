# Comparison of MESON, pairs and arithmetic with upstream

`run.sh HOL_LIGHT_DIR` runs the cases in an upstream HOL Light, loaded up to `arith.ml`, and in
Lean, and compares the printed results or the messages of failures. The cases are:

* those that `gencases.py` finds in upstream's sources: the statements, with all types, of the
  theorems of `pair.ml`, `nums.ml`, `recursion.ml` and `arith.ml`, and the theorems up to `arith.ml` that
  are proved by `MESON_TAC` alone, with the number of inferences of the search;
* `cases.txt`, in the format of `test/tactics/cases.txt`.

`prelude.ml` and `Prelude.lean` add to those of `test/tactics` and `test/simp`; `gen.py` of
`test/tactics` is used. With `KEEP=1` the temporary directory stays.
