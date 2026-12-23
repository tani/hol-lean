# Comparison of the names at toplevel with upstream

`run.sh HOL_LIGHT_DIR` takes about two minutes. It loads the files of `hol_lib.ml` into an upstream HOL Light one
by one, and after each writes down the values that are new or changed at toplevel, also those inside of modules
(`names.ml`). `Names.lean` writes the theorems stored after `HOL/Library/Core.lean` and all declarations of the
modules of `HOL`. `compare.py` then looks for each name of upstream:

* a theorem at toplevel must be stored under its name, and `HOL.NAME` must fetch it (except for
  definitions like `_MATCH`);
* another name must exist in the namespace `HOL`, or in another namespace in one of the modules that the status
  table of `PORTING.md` gives for the file, or be a field of `HolState`.

Conversely, a stored theorem whose name has no dot must be a theorem of upstream's toplevel, or one of a pair
(`num_tydef_1`). Lemmas inside of a phrase have names with a dot, such as `RULE.pth`.

All others must be in the section "Names without a counterpart" of `PORTING.md`, with a reason: an item there has a
file, names (in which `*` stands for any characters) and the reason. The test fails if a name is not explained, and
also if an entry explains nothing. A file of `hol_lib.ml` that is not in the status table is an error too.

The names of OCaml's module `Format`, which `printer.ml` includes, are left out.
The test does not compare what the functions do; that is the task of the other tests.
