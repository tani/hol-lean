# Comparison of leanCoP and nanoCoP with upstream

`run.sh HOL_LIGHT_DIR [N [SEED]]` runs the cases in an upstream HOL Light, loaded up to `arith.ml`,
and in Lean, and compares the results or the messages of failures. The cases are:

* `cases.txt`, written by hand, in the format of `test/tactics/cases.txt`: the problems of
  `test/metis` (Pelletier's collection, group theory, choice, conditionals, theorems of the core,
  assumptions), the search with other options, the goals after preparation, and the functions of
  the modules. A line `both|TM|THMS` stands for a proof with each of the two provers, once
  without messages and once with them;
* `N` random problems (default 200) from `test/metis/randcases.py` for both provers. Their bound
  variables get types, as numbers of invented types with more digits would change the line breaks.

In a case `trace` the flag `copverb` is set. Then the provers print every step of the search and
of the reconstruction, with the instantiated literals, the path, the lemmas and the limit. The text
printed by upstream is compared with the messages in Lean: its length, a hash, and all of it if
it is shorter than 3000 characters. The numbers of invented type variables are hidden.

The provers never give up, so for a goal that cannot be proved the search does not end. A case that
takes upstream more than `TIME_LIMIT` seconds (default 0.5) is given up and not run in Lean; the last
line of the output has the number of these cases. With `KEEP=1` the temporary directory stays;
`ml.time` and `lean.time` have the times of the cases.
