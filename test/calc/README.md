# Comparison of numerals, polynomials and Grobner bases with upstream

`run.sh HOL_LIGHT_DIR [N [SEED]]` runs the cases in an upstream HOL Light, loaded up to
`grobner.ml`, and in Lean, and compares the printed results or the messages of failures. The
cases are:

* the statements of all theorems of `wf.ml`, `calc_num.ml`, `normalizer.ml` and `grobner.ml`, with
  all types;
* `cases.txt`, in the format of `test/tactics/cases.txt`: `WF_INDUCT_TAC` and every conversion for
  numerals, `NUM_NORMALIZE_CONV`, `NUM_SIMPLIFY_CONV`, `NUM_RING` and `ideal_cofactors`, with terms for
  which they fail. The normalizer is also tried with another order of variables, and the parts
  of the normalizer and of `RING` for negation, subtraction, division and Rabinowitsch's trick
  with the field of two elements;
* `N` random calculations (default 600) from `gencases.py`: numerals of up to 700 bits,
  arithmetic expressions, polynomials and systems of equations.

For `NUM_RING` the numbers of basis elements and of critical pairs at each step of the algorithm are
compared too; they are the same only if every step is. A case that takes upstream more than five
seconds is given up; `run.sh` says how many those are.

`prelude.ml` and `Prelude.lean` add to those of `test/tactics` and `test/simp`; `gen.py` of
`test/tactics` is used. With `KEEP=1` the temporary directory stays.
