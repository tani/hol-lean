# Counterparts of upstream's files and names

Input of `compare.py`; see [README.md](README.md). Both parts are parsed, so keep their form.

## Files

| upstream | Lean modules |
|---|---|
| `lib.ml` | `HOL/Proof/Monad.lean`, `HOL/Proof/Lib.lean` |
| `fusion.ml` | `HOL/Spec`, `HOL/Kernel`, `HOL/Syntax/Basics.lean`, `HOL/Proof/Fusion.lean` |
| `basics.ml` | `HOL/Syntax/Basics.lean` |
| `nets.ml` | `HOL/Syntax/Nets.lean`, `HOL/Proof/ConvNet.lean` |
| `printer.ml` | `HOL/Syntax/Printer.lean`, `HOL/Syntax/Format.lean` |
| `preterm.ml` | `HOL/Syntax/Preterm.lean` |
| `parser.ml` | `HOL/Syntax/Parser.lean` |
| `pa_j` | `HOL/Syntax/Quote.lean`, `HOL/Frontend/Syntax.lean` |
| `equal.ml` | `HOL/Proof/Equal.lean` |
| `bool.ml` | `HOL/Proof/Bool.lean`, `HOL/Proof/Fusion.lean` |
| `drule.ml` | `HOL/Proof/Drule.lean` |
| `tactics.ml` | `HOL/Proof/Tactics.lean` |
| `itab.ml` | `HOL/Proof/Itab.lean` |
| `simp.ml` | `HOL/Proof/Simp.lean`, `HOL/Proof/ConvNet.lean` |
| `theorems.ml` | `HOL/Proof/Theorems.lean` |
| `ind_defs.ml` | `HOL/Proof/IndDefs.lean` |
| `class.ml` | `HOL/Proof/Class.lean` |
| `trivia.ml` | `HOL/Proof/Trivia.lean` |
| `canon.ml` | `HOL/Proof/Canon.lean` |
| `meson.ml` | `HOL/Proof/Meson.lean` |
| `firstorder.ml` | `HOL/Proof/Firstorder.lean` |
| `metis.ml` | `HOL/Proof/Metis.lean`, `HOL/Proof/Metis/` |
| `thecops.ml` | `HOL/Proof/Thecops.lean` |
| `quot.ml` | `HOL/Proof/Quot.lean` |
| `impconv.ml` | `HOL/Proof/Impconv.lean` |
| `sat.ml` | `HOL/Proof/Sat.lean` |
| `smt.ml` | `HOL/Proof/Smt.lean`, `HOL/Proof/Hashtbl.lean` |
| `pair.ml` | `HOL/Proof/Pair.lean` |
| `compute.ml` | `HOL/Proof/Compute.lean`, `HOL/Proof/Compset.lean` |
| `nums.ml` | `HOL/Proof/Nums.lean` |
| `recursion.ml` | `HOL/Proof/Recursion.lean` |
| `arith.ml` | `HOL/Proof/Arith.lean` |
| `wf.ml` | `HOL/Proof/Wf.lean` |
| `calc_num.ml` | `HOL/Proof/Calc_num.lean`, `HOL/Proof/WTerm.lean` |
| `normalizer.ml` | `HOL/Proof/Normalizer.lean` |
| `grobner.ml` | `HOL/Proof/Grobner.lean` |
| `ind_types.ml` | `HOL/Proof/Recspace.lean`, `HOL/Proof/DefineTypeRaw.lean`, `HOL/Proof/Ind_types.lean` |
| `lists.ml` | `HOL/Proof/Lists.lean` |
| `realax.ml` | `HOL/Proof/Realax.lean` |
| `calc_int.ml` | `HOL/Proof/Calc_int.lean` |
| `realarith.ml` | `HOL/Proof/Realarith.lean` |
| `real.ml` | `HOL/Proof/Real.lean` |
| `calc_rat.ml` | `HOL/Proof/Calc_rat.lean`, `HOL/Proof/Smt_arith.lean` |
| `int.ml` | `HOL/Proof/Int.lean`, `HOL/Proof/Int_divides.lean`, `HOL/Proof/Int_num.lean` |
| `sets.ml` | `HOL/Proof/Sets.lean`, `HOL/Proof/Sets_card.lean`, `HOL/Proof/Sets_prod.lean`, `HOL/Proof/Sets_sup.lean` |
| `iterate.ml` | `HOL/Proof/Iterate.lean`, `HOL/Proof/Iterate_nsum.lean`, `HOL/Proof/Iterate_sum.lean` |
| `cart.ml` | `HOL/Proof/Cart.lean` |
| `define.ml` | `HOL/Proof/Define.lean` |

## Names without a counterpart

* `system.ml`: `*`: OCaml's library for large and rational numbers (`Num`, `Big_int`), in place of which stand `Nat`,
  `Int` and `Rat`.
* `lib.ml`: `forall`, `exists`, `--`, `|>`, `o`: `Lib.forall_`, `Lib.exists_`, `Lib.range`, and Lean's `|>` and `∘`.
* `lib.ml`: `f_f_`, `|->`, `|=>`, `repeat`: `F_F`, which OCaml spells so, `Lib.update` and `Lib.single` with upstream's
  notation, and `repeatM`, since `repeat` is a keyword of Lean.
* `lib.ml`: `num_0`, `num_1`, `num_2`, `num_10`: numerals of Lean.
* `lib.ml`: `time`, `report_timing`: `HolM` has no clock.
* `lib.ml`: `strings_of_file`, `string_of_file`, `file_of_string`: `HolM` has no input and output; Lean has `IO.FS`.
* `lib.ml`: `pp_print_fpf`, `print_fpf`: they print `<func>`.
* `nets.ml`: `I_map.*`, `Si_map.*`, `Intkey.*`, `Sikey.*`: instances of OCaml's functor `Map`; here `Std.TreeMap`.
* `printer.ml`: `pp_print_*`, `print_type`, `print_qtype`, `print_qterm`, `print_to_string`: printing to a formatter of
  OCaml; `string_of_type`, `string_of_term` and `string_of_thm` return strings.
* `printer.ml`: `printer_color_*`: there are no colours.
* `printer.ml`: `install_user_printer`, `delete_user_printer`, `try_user_printer`, `install_user_color_printer`,
  `delete_user_color_printer`, `try_user_color_printer`: the state has no functions in it.
* `parser.ml`: `install_parser`, `delete_parser`, `installed_parsers`, `try_user_parser`: as for the printers.
* `parser.ml`: `++`, `|||`, `>>`, `a`, `some`, `fix`, `nothing`, `finished`, `atleast`, `elistof`, `leftbin`, `rightbin`: the
  combinators; the parser is written with the operations of a monad instead.
* `parser.ml`: `parse_pretype`, `comment_token`: inside the parser; the comment token is fixed.
* `equal.ml`: `CACHE_CONV`: needs a mutable cache in a closure.
* `tactics.ml`: `by`: a keyword of Lean; `by_`.
* `tactics.ml`: `current_goalstack`: the state of `GoalM`.
* `tactics.ml`: `pp_print_*`, `print_goal`, `print_goalstack`, `print_goal_hyp_max_boxes`, `PRINT_COLORED_GOAL_TAC`: as for
  `printer.ml`; `string_of_goal` and `string_of_goalstack` return strings.
* `meson.ml`: `Meson.reset_vars`, `Meson.reset_consts`, `Meson.clear_contrapos_cache`: the stores are made anew for each
  search.
* `meson.ml`: `Meson.fol_of_form`, `Meson.hol_of_atom`: in the namespace `Mapping`, which `firstorder.ml` has too.
* `meson.ml`: `Meson.assoc_int`, `Meson.assocd_int`, `Meson.rev_assoc_int`, `Meson.fol_term_eq`, `Meson.fol_terms_eq`:
  comparison without the slow polymorphic `compare`; instances of `BEq` here.
* `meson.ml`: `Meson.no_inst`, `Meson.fol_free_in`, `Meson.fol_subst_bump`, `Meson.rules_within`: helpers of the search, which
  has an array for the instantiation.
* `firstorder.ml`: `Mapping.reset_vars`, `Mapping.reset_consts`, `Mapping.mk_hol_of_var`, `Mapping.hol_of_const`: the stores
  are the state of the monad `MapM`.
* `firstorder.ml`: `Utils.List.*`, `Utils.%`, `Utils.%>`, `Utils.const`, `Utils.>>=`: OCaml's module `List`, composition and
  constant functions.
* `metis.ml`: `Metis_debug.*`, `Metis.PRINT_TAC`, `Metis.PRINT_ID_TAC`, `Metis_unify.verb`, `Metis_reconstruct2.string_of_*`:
  for debugging.
* `metis.ml`: `Metis.split_limit`: the field `metis_split_limit`.
* `metis.ml`: `Metis_generate.metis_name`, `Metis_mapping.reset_consts`, `Metis_mapping.fol_of_const`,
  `Metis_mapping.preterm_of_const`: the stores of the translation are the state of its monad.
* `metis.ml`: `Metis_prover.Pmap.*`, `Metis_prover.Pset.*`, `Metis_prover.Intmap.*`, `Metis_prover.Stringmap.*`,
  `Metis_prover.Intset.*`, `Metis_prover.*.Map.*`, `Metis_prover.*.Set.*`, `Metis_prover.*.Set_map.*`,
  `Metis_prover.*.Set_set.*`, `Metis_prover.*.Ma.*`, `Metis_prover.*.Se.*`: trees; here `Std.TreeMap` and, for sets of literals,
  `Metis_prover.Pset` with the functions that are used.
* `metis.ml`: `Metis_prover.Word.*`, `Metis_prover.Option.*`, `Metis_prover.Mlist.*`, `Metis_prover.Useful.*`,
  `Metis_prover.Heap.*`, `Metis_prover.Name.*`: general functions, for which Lean has its own or which nothing uses.
* `metis.ml`: `Metis_prover.Term.*`, `Metis_prover.Formula.*`, `Metis_prover.Rule.flip`: not used by the prover, or local
  to one function; symbols are not printed.
* `metis.ml`: `Metis_prover.Model.*Name`, `Metis_prover.Model.*Fn`, `Metis_prover.Model.*Rel`, `Metis_prover.Model.*N`,
  `Metis_prover.Model.minMaxInterval`, `Metis_prover.Model.emptyFunctions`, `Metis_prover.Model.emptyRelations`,
  `Metis_prover.Model.baseFix`, `Metis_prover.Model.fixMap`, `Metis_prover.Model.randomResult`, `Metis_prover.Model.msize`,
  `Metis_prover.Model.psize`: parts of the values `modularFixed`, `setFixed`, `defaultFixed` etc., which are written there.
* `metis.ml`: `Metis_prover.Term_net.*`, `Metis_prover.Subsume.*`, `Metis_prover.Knuth_bendix_order.*`,
  `Metis_prover.Rewrite.*`, `Metis_prover.Clause.*`, `Metis_prover.Active.*`, `Metis_prover.Waiting.*`: access to fields and
  local functions of the function that follows them.
* `thecops.ml`: `Database.db`, `Ncdatabase.db`: the databases are values.
* `thecops.ml`: `Print.pp_nl`: printing with a new line.
* `sat.ml`: `sat_definitions`: a list of theorems, stored one by one as `sat_definitions.0.0` etc.
* `sat.ml`: `sat_grow`: makes an array longer; arrays of Lean grow.
* `smt.ml`: `smt_time`, `smt_times`: `HolM` has no clock.
* `nums.ml`: `num_tydef`: a pair; `num_tydef_1` and `num_tydef_2`.
* `ind_types.ml`: `recspace_tydef`: `recspace_tydef_1` and `recspace_tydef_2`.
* `realax.ml`: `hreal_tybij`, `real_tybij`: `hreal_tybij_1`, `hreal_tybij_2`, `real_tybij_1` and `real_tybij_2`.
