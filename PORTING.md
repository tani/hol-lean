# Status of the port

| upstream file | here | status |
|---|---|---|
| `lib.ml` | `HOL/Proof/Monad.lean`, what the core does not need in `HOL/Proof/Lib.lean` (namespace `HOL.Lib`) | complete except for timing and files, see below |
| `fusion.ml` | `HOL/Spec`, `HOL/Kernel`, syntax operations in `HOL/Syntax/Basics.lean`, rules and declarations in `HolM` in `HOL/Proof/Fusion.lean` | complete |
| `basics.ml` | `HOL/Syntax/Basics.lean` | complete, see below |
| `nets.ml` | `HOL/Syntax/Nets.lean`, the type in `HOL/Proof/ConvNet.lean` | complete, see below |
| `printer.ml` | `HOL/Syntax/Printer.lean`, `HOL/Syntax/Format.lean` | without colours and user printers |
| `preterm.ml` | `HOL/Syntax/Preterm.lean` | complete, see below |
| `parser.ml` | `HOL/Syntax/Parser.lean` | without user parsers |
| `pa_j` | `HOL/Syntax/Quote.lean`, `HOL/Frontend/Syntax.lean` | `` hol!`...` `` for terms and types in Lean code; in the commands of the frontend plain backquotes, see below |
| `equal.ml` | `HOL/Proof/Equal.lean` | complete except `CACHE_CONV` |
| `bool.ml` | `HOL/Proof/Bool.lean`, parse status at the beginning: `bool_syntax` in `HOL/Proof/Fusion.lean` | complete |
| `drule.ml` | `HOL/Proof/Drule.lean` | complete |
| `tactics.ml` | `HOL/Proof/Tactics.lean` | complete except for printing, see below |
| `itab.ml` | `HOL/Proof/Itab.lean` | complete |
| `simp.ml` | `HOL/Proof/Simp.lean`, data of nets in `HOL/Proof/ConvNet.lean` | complete, some types differ, see below |
| `theorems.ml` | `HOL/Proof/Theorems.lean` | complete |
| `ind_defs.ml` | `HOL/Proof/IndDefs.lean` | complete |
| `class.ml` | `HOL/Proof/Class.lean` | complete |
| `trivia.ml` | `HOL/Proof/Trivia.lean` | complete |
| `canon.ml` | `HOL/Proof/Canon.lean` | complete |
| `meson.ml` | `HOL/Proof/Meson.lean` | complete, the same search, see below |
| `firstorder.ml` | `HOL/Proof/Firstorder.lean` | complete, see below |
| `metis.ml` | `HOL/Proof/Metis.lean`, the prover (`Metis_prover`) in `HOL/Proof/Metis/` | complete except for functions for debugging, the same search, see below |
| `thecops.ml` | `HOL/Proof/Thecops.lean` | complete, the same search, see below |
| `quot.ml` | `HOL/Proof/Quot.lean` | complete |
| `impconv.ml` | `HOL/Proof/Impconv.lean` | complete, see below |
| `sat.ml` | `HOL/Proof/Sat.lean` | complete, the same search |
| `smt.ml` | `HOL/Proof/Smt.lean`, hash tables in `HOL/Proof/Hashtbl.lean` | complete, the same search; the hooks differ, see below |
| `pair.ml` | `HOL/Proof/Pair.lean` | complete |
| `compute.ml` | `HOL/Proof/Compute.lean`, data in `HOL/Proof/Compset.lean` | complete; the interface differs, see below |
| `nums.ml` | `HOL/Proof/Nums.lean` | complete |
| `recursion.ml` | `HOL/Proof/Recursion.lean` | complete |
| `arith.ml` | `HOL/Proof/Arith.lean` | complete |
| `wf.ml` | `HOL/Proof/Wf.lean` | complete |
| `calc_num.ml` | `HOL/Proof/Calc_num.lean`, rules for well typed terms in `HOL/Proof/WTerm.lean` | complete, the same steps of calculation, see below |
| `normalizer.ml` | `HOL/Proof/Normalizer.lean` | complete |
| `grobner.ml` | `HOL/Proof/Grobner.lean` | complete, the same search |
| `ind_types.ml` | `HOL/Proof/Recspace.lean` (the theorems up to `FNIL`), `HOL/Proof/DefineTypeRaw.lean` (the first `define_type_raw`, the parser), `HOL/Proof/Ind_types.lean` (from the type `sum`) | complete, see below |
| `lists.ml` | `HOL/Proof/Lists.lean`; the syntax of lists and strings is in the parser and the printer | complete, see below |
| `realax.ml` | `HOL/Proof/Realax.lean` | complete, see below |
| `calc_int.ml` | `HOL/Proof/Calc_int.lean` | complete, see below |
| `realarith.ml` | `HOL/Proof/Realarith.lean` | complete, the same refutations, see below |
| `real.ml` | `HOL/Proof/Real.lean` | complete |
| `calc_rat.ml` | `HOL/Proof/Calc_rat.lean`; from `extend_smt_values` on, linear arithmetic for `SMT`, `HOL/Proof/Smt_arith.lean` | complete, the same search, see below |
| `int.ml` | `HOL/Proof/Int.lean` (up to `INT_RING`), `HOL/Proof/Int_divides.lean` (`div`, `rem`, divisibility, up to `INTEGER_RULE`), `HOL/Proof/Int_num.lean` (from `num_of_int` on: `ARITH_RULE`, `INT_ARITH`, `NUMBER_RULE`, primes, `zpow`) | complete, see below |
| `sets.ml` | `HOL/Proof/Sets.lean` (up to `SET_TAC` and images), `HOL/Proof/Sets_card.lean` (finite sets, cardinality), `HOL/Proof/Sets_prod.lean` (products, function spaces, lists), `HOL/Proof/Sets_sup.lean` (the rest) | complete, see below |
| `iterate.ml` | `HOL/Proof/Iterate.lean` (segments `m..n`, `iterate`, `iterato`), `HOL/Proof/Iterate_nsum.lean` (`nproduct`, `iproduct`, `product`, `isum`, `nsum`), `HOL/Proof/Iterate_sum.lean` (`sum`, polynomial functions) | complete, see below |
| `cart.ml` | `HOL/Proof/Cart.lean` | complete, see below |
| `define.ml` | `HOL/Proof/Define.lean`, also `check_axioms` of `hol_lib.ml` | complete, see below |

These are all files that `hol_lib.ml` loads, that is, the core of HOL Light. `HOL/Library/Core.lean` loads them in
the order of upstream. No proof script differs from upstream's.

## Conventions

* ML functions with side effects or exceptions are functions into `HolM`, an
  `EStateM` over `HolState` with strings as errors. `HolState` has all references of
  upstream as fields. As in ML, catching an exception does not undo changes of it.
* `HolState` is pure data, since it is stored in `.olean` files.
* `can (f x)` replaces `can f x`. Where a function that cannot fail suffices, there is
  one, with `?` at the end of the name if it returns an `Option` (`type_match?`).
* ML toplevel theorems: `save_thm "NAME" th`, `thm "NAME"`. Theory files use the commands
  of `HOL/Proof/Script.lean`: `hol_thm NAME := e` for `let NAME = e;;`, `hol_step e` for a
  phrase without a value, `hol_thms [A, B] := e` for `let [A; B] = e;;` with `e : HolM (List Thm)`, and `hol_load f` to define the function `f : HolM Unit` that
  runs the steps before it. `loadBool` runs everything up to `tactics.ml`,
  `loadTrivia` everything up to `trivia.ml`, `loadArith` everything up to `arith.ml` (it calls
  `loadCanon`, `loadMeson`, `loadMetis`, `loadThecops`, `loadQuot`, `loadImpconv`, `loadSat`, `loadSmt`, `loadPair`,
  `loadCompute`, `loadNums` and `loadArithMl`), `loadGrobner` everything up to `grobner.ml` (`loadArith`, `loadWf`,
  `loadCalcNum`, `loadNormalizer` and `loadGrobnerMl`), and `loadIndTypes` everything up to
  `ind_types.ml` (`loadGrobner`, `loadRecspace`, `loadDefineTypeRaw` and `loadIndTypesMl`), `loadLists`
  everything up to `lists.ml` (`loadIndTypes` and `loadListsMl`), `loadRealax` everything up to `realax.ml`
  (`loadLists` and `loadRealaxMl`), and `loadRealarith` everything up to `realarith.ml` (`loadRealax`,
  `loadCalcInt` and `loadRealarithMl`), `loadReal` everything up to `real.ml`, `loadCalcRat` everything up to
  `calc_rat.ml` (`loadReal`, `loadCalcRatMl` and `loadSmtArith`), and `loadInt` everything up to `int.ml`
  (`loadCalcRat`, `loadIntRingMl`, `loadIntDividesMl` and `loadIntNumMl`), and `loadSets` everything up to
  `sets.ml` (`loadInt`, `loadSetsMl`, `loadSetsCardMl`, `loadSetsProdMl` and `loadSetsSupMl`), and `loadIterate` everything up to
  `iterate.ml` (`loadSets`, `loadIterateMl`, `loadIterateNsumMl` and `loadIterateSumMl`), `loadCart` everything up to `cart.ml`, and `loadDefine` everything
  up to `define.ml`, the whole core. The single steps with their names are in
  the list `f.steps`.
* Theorems that upstream proves once and hides in a closure (`pth` etc.) are stored in the state as
  `"RULE.pth"`. Every stored name without a dot is that of a theorem at upstream's toplevel, or of a component
  of a pair (`num_tydef_1`); only these are exported. So no lemma takes a name that a user of upstream can
  give. `test/names` checks this. In a namespace, `hol_thm` needs the name with its prefix, since it stores
  the theorem under the name as it is written.
* Rules, tactics and conversions take computations as arguments (`HolM Thm`, `HolM Term`);
  values are coerced. So nested applications look as upstream, without `←`. An argument
  is run once by each function that gets it, but a name bound with `:=` to a
  computation stands for the computation: bind results that are used several times
  with `let th ← ...`. Functions on syntax (`dest_eq`, `concl`) take values.
* `Conv` is `HolM (Term → HolM Thm)` and `Tactic` is `HolM (Goal → HolM Goalstate)`: the
  outer computation is the evaluation of the ML expression, the inner one its
  application. Failures of the two are caught at the same places as upstream. Apply a
  conversion with `(← conv) tm` or `apply_conv conv tm`; write one as
  `return fun tm => ...`.
* A rule that proves a term (`TAUT`, `NUM_RING`) is coerced to a conversion, so that
  `CONV_TAC NUM_RING` is as upstream.
* `THEN`, `THENL`, `ORELSE`, `THENC`, `ORELSEC`, `THEN_TCL`, `ORELSE_TCL` are infix operators
  of one precedence, associating to the left, as with `pa_j`. The functions are `then_`,
  `thenc_` etc. ML's `o` is `∘`, and `by` is `by_`.
* A partial application that prepares a theorem for many uses has a primed name where the
  type does not have two stages already: `MATCH_MP' ith`.
* Nets of conversions are data in the state and contain descriptions of conversions
  (`Gconv`). A conversion among the basic ones is stored by name: a file that defines
  `NAME : Conv` declares `instance : BasicConvs := BasicConvs.extend inferInstance "NAME" NAME`
  and runs `extend_basic_convs ("NAME", pattern)`. Everything that rewrites has an implicit
  argument `[BasicConvs]`. A function that is defined before such an instance and calls
  the rewriter needs this argument too, to see conversions that are declared later.
* A conversion that upstream builds once from some theorems, before it is applied, is kept
  as a net in the state: `hol_step freeze_net "NAME" [ths]`, `FROZEN_REWRITE_CONV "NAME" TOP_DEPTH_CONV`.
  The same for conversions with patterns: `freeze_convs "NAME" [("MY_CONV", pattern)]`, `FROZEN_CONV "NAME"`.
* Lemmas that a rule uses at every step of a long calculation are in an array in the state:
  `save_table "NAME" ths`, `thm_table "NAME"` (`HolState.thm_tables`). Proof objects refer to the lemma
  number `i` as `"NAME#i"`. `HolState.stored?` finds theorems by name and those of tables.
* Programs that take large terms apart and instantiate a theorem at each step use the rules
  of `HOL/Proof/WTerm.lean`. These are the rules of the kernel for terms with a proof that they are
  well typed; the usual ones check the types of the terms again, node by node.
* `new_definition` is that of `pair.ml` with paired arguments. Its simpler predecessor of
  `drule.ml` is `Drule.new_definition`; files before `pair.ml` say `open Drule (new_definition)`.
* `new_type_definition` and `new_basic_type_definition` store the theorem they get, as
  `"new_basic_type_definition:TYNAME"`, for the export.
* Quotations in Lean functions are parsed when the function runs, with the interface of that
  moment. From `realax.ml` on `+`, `<=` etc. are overloaded. So a quotation in a function (not in
  `hol_thm` or `hol_step`) needs types: `` hol!`(x:real) <= y` ``, `` hol!`(+):num->num->num` ``.
* Interactive proofs: `g`, `e`, `b`, `p`, `r` etc. in the namespace `HOL.Interactive` are
  functions in `GoalM`, `HolM` with a goalstack as state.

## Frontend

The commands `hol_prove`, `hol_define`, `hol_define_type`, `hol_define_rec` etc. are described in `HOL/Frontend/Commands.lean`, the
tactic `hol_light` in `HOL/Frontend/Tactic.lean`. They have no counterpart upstream.

* In these commands ML expressions are Lean terms with some notations of ML in addition:
  quotations, applications without a space, `;` in lists, `fun x -> e` with one or more
  patterns, and `o`. The rest of ML is not understood: no `let ... in`, `match`, comments
  `(* *)`, or the operators `>>`, `|->` etc. Named Lean functions are used as they are, so
  the differences listed below apply.
* A quotation is a computation of type `HolM Term`. Where the type of a function asks for a value, as those of
  conversions and functions on syntax do, an application to arguments with quotations runs the computations first:
  `` NUM_REDUCE_CONV `1 + 1` `` stands for ``do NUM_REDUCE_CONV (← `1 + 1`)``, and so do `` mk_thm ([], `p:bool`) ``,
  `` concl(NUM_REDUCE_CONV `1 + 1`) `` and `` REWRITE_CONV[ADD] `0 + x` `` (`elabQuoteApp` in `HOL/Frontend/Syntax.lean`).
  This looks at the types of the function's parameters; other applications are elaborated as usual. It does not
  apply to compositions with `o`, whose functions must fit together.
* Application associates to the left with or without spaces, so `` SPEC(`1`)(ADD_SYM) `` has two arguments. In a list both
  `;` and `,` separate elements, as in Lean. `,` makes a pair in a list that has a `;` as well, and in one
  without `;` where a list of pairs is expected and the first element is none: `` INST[`1`,`m:num`] ``, but
  `` SPECL [`1`, `2`] ``. A list of pairs whose type is not known when it is elaborated needs parentheses around them,
  and so does a list that starts with a numeral (`[(1, 2)]`), unless it has a `;`.
* Quotations can have identifiers with the letters and subscripts beyond ASCII that Lean allows, such as `α` and
  `n₁`. The setting `HolState.unicode_identifiers` says so. It is off by default, so that everything is read as
  upstream, and `HOL/Library/Core.lean` sets it.
* The state is kept in the `.olean` files, for each module what it adds. There is no
  toplevel in which a name is bound again: a name of a theorem belongs to one theorem. A command that gives the
  same theorem its name again is accepted, and the first proof stays.
* `hol_prove` keeps only the theorem; other changes of the state by a proof are lost.
* No interactive display of goals: a failing or unfinished proof shows its goals in the
  error message. `g`, `e`, `b` etc. exist as functions (`HOL.Interactive`).
* `hol_light` tries up to four translations of a goal in turn, those that differ: equations `x % n = y % n` as they are and
  as `(x == y) (mod n)`, and `Int.natAbs`, `Int.gcd` and `Int.lcm` as variables with values in `num` and as the
  functions `abs`, `gcd` and `lcm` of integers (see Export). So `INTEGER_TAC` and `NUMBER_TAC` understand congruences in
  the form in which they are exported, and other tactics see `%`; and tactics for `num` work with `x.natAbs` as with
  any other number. The messages are about the first translation and list the others.
* With several translations the searches of MESON, METIS, leanCoP and nanoCoP are first limited to
  `searchLimit` steps (`HolState.search_limit`, about a second). If no translation is proved, those in which a search met
  the limit are tried again without it. SMT has no such limit, so a search of `SMT_TAC` that does not end in the first
  translation keeps the others from being tried. A tactic that fails for all of them can take several times as long.
* `hol_light` cannot use types above `Type`, types that may be empty, or types that depend on
  bound variables.

## Export

Every theorem without hypotheses whose name is an ML identifier is exported as `HOL.Native.«NAME»`, by
the modules of `HOL/Library/Export`: `Arith` (up to `recspace.ml`), `Lists`, `Reals` (`realax.ml`,
`calc_int.ml`, `realarith.ml`), `Real` (`real.ml`, `calc_rat.ml`), `Ints` (`int.ml`), `Divides` (its last part),
`Sets`, `Iterate`, `Cart` (with `define.ml`). `HOL/Library/Export.lean` imports all of them; import
single ones to have less. `HOL/Audit.lean` checks that they use no other axioms than the three of Lean.

The modules of `HOL/Library/Counterparts` say what the types and constants correspond to in Lean, and prove
the HOL definition of each constant for its counterpart (`HOL/Export/Builtin.lean` and `Num.lean` do so up to
`arith.ml`). Declarations that are not listed here become definitions of Lean, `HOL.Const.«name»` and
`HOL.Types.«name»`, by the translation of their HOL definitions.

| HOL | Lean |
|---|---|
| `EVEN n`, `ODD n`, `FACT n`, `prime n` | `Even n`, `Odd n`, `n.factorial`, `n.Prime` |
| `(A)option`, `A+B`, `(A)list` | `Option A`, `A ⊕ B`, `List A` with their constructors |
| `APPEND` `REVERSE` `LENGTH` `MAP` `BUTLAST` `REPLICATE` `ITLIST` `MEM` | `++` `reverse` `length` `map` `dropLast` `replicate` `foldr` `∈` |
| `FILTER P l`, `NULL l`, `list_of_seq s n` | `l.filter p` with `p : α → Bool`, `l = []`, `(List.range n).map s` |
| `HD_APPEND`, `LAST_APPEND`, `EL_APPEND`, `ASSOC` | `head?`, `getLast?`, `l[i]?`, `List.lookup` with a lawful `BEq`; synchronized failures only |
| `ALL P l`, `EX P l`, `ALLPAIRS`, `PAIRWISE` | `∀ x ∈ l, P x`, `∃ x, x ∈ l ∧ P x`, nested `∀`, `List.Pairwise` |
| `ALL2`, `ZIP`, `MAP2`, `ITLIST2` | `List.Forall₂`, `List.zip`, `List.zipWith`, `List.foldr` on pairs. The defining equations use a `List.ofFn` window on a stream. Specialize to `fun i => HOL.Const.EL i r` to preserve the exact behavior past the end of `r`. |
| `vector` | `List.take` followed by the missing prefix of an arbitrary continuation. `HOL.Mathlib.ofFn_vector_total` uses the actual HOL continuation. |
| `WF`, `MEASURE`, `minimal` | `WellFounded`, `(measure m).rel`, `Nat.find` given existence |
| `recspace`, `BOTTOM`, `CONSTR` | `WType` with a childless leaf and countably branching tagged nodes. Decode layers of an injective algebra with `Function.partialInv`; specialize to `RecTree.algebra` for the predicate codes. |
| `recspace_tydef_1`, `recspace_tydef_2`, `MK_REC_INJ` | `Function.IsPartialInv`, the success criterion for a layer with reachable children, and `Set.BijOn` from the fold's range to `Set.range some`. `none` does not assign a value to HOL's total decoder outside the range. |
| `DEST_REC_INJ` | `WType.elim` is injective iff the algebra is injective on the layers whose children all belong to the range of the fold. |
| `dist`, `real_sgn`, `real_mod`, `integer x` | `Nat.dist`, `Real.sign`, `AddCommGroup.ModEq`, `x ∈ (Int.castRingHom ℝ).range` |
| `REAL_ABS_BETWEEN`, `REAL_ABS_SUB_ABS` | `Metric.ball` and `LipschitzWith 1 (abs : ℝ → ℝ)` |
| `REAL_POS_EQ_SQUARE`, `INT_POS_EQ_SQUARE` | `IsSquare` on a real number, including the real cast of an integer |
| `int_abs`, `INT_REM_2_DIVIDES`, `INT_DIVISION` | Integer absolute value, `Even`/`Odd`, remainder in `Set.Ico 0 \|n\|` for `n ≠ 0` |
| `int_gcd`, `INT_LCM`, `int_coprime` | `Ideal.span` of two integers, intersection of principal ideals, and generation of the unit ideal |
| `num_WOP`, `num_MAX`, `INT_WOP` | `IsLeast` and `IsGreatest`; the integer minimum is taken only over nonnegative witnesses |
| `num_FINITE`, `num_INFINITE_EQ`, `CARD_NUMSEG_LT` | `BddAbove`, `IsCofinal`, and `Finset.range` on the naturals |
| `has_sup`, `has_inf`, `sup`, `inf` | `IsLUB`, `IsGLB`, `sSup` and `sInf` for nonempty, appropriately bounded sets |
| `polynomial_function f` | `f ∈ (Polynomial.aeval (R := ℝ) id).range` |
| `REAL_POLYFUN_ROOTBOUND`, `REAL_POLYFUN_EQ_CONST` | `Polynomial ℝ`, `rootSet` bounded in cardinality by `natDegree` for nonzero polynomials, and equality to `Polynomial.C` |
| `char`, `string`, `ASCII` | `UInt8`, `List UInt8`, `HOL.Export.byte` |
| `int` with `+` `-` `*` `pow` `<=` `<` `>=` `>` `max` `min`, `&n` | `Int`, the same, the cast of `n` |
| `abs x`, `int_sgn x`, `x div y`, `x rem y` | `x.natAbs`, `x.sign`, `x / y`, `x % y` (Euclidean division) |
| `a divides b`, `(x == y) (mod n)`, `coprime`, `gcd`, `lcm` | `a ∣ b`, `Nat.ModEq n x y` or `Int.ModEq n x y`, `Nat.Coprime a b` or `IsCoprime a b`, `Int.gcd`, `Nat.gcd` etc. |
| `BIT0`, `BIT1`, `NUMSUM`, `NUMLEFT`, `NUMRIGHT` | `Nat.bit`, `Nat.bodd` and `Nat.div2`; `NUMPAIR` uses powers of two rather than diagonal pairing |
| `NUMPAIR`, `INJF`, `INJF_INJ` | `HOL.Mathlib.numPairEquiv : (ℕ × ℕ) ≃ ℕ+`, factorization at 2 and `Set.EqOn` on positive codes. Only the actual `INJF` table must agree with the selected positive code at zero. |
| `ZCONSTR`, `ZCONSTR_ZBOT`, `ZBOT` | Low-bit decoding on arbitrary tables. Index 1 distinguishes the branch from the leaf; the even entries of the actual leaf use the original whole-table choice. |
| `CONSTR_IND`, `CONSTR_REC` | `WType.mk` induction and unique recursion given a leaf value and a step that may inspect the original children |
| `ZRECSPACE_RULES`, `ZRECSPACE_CASES`, `ZRECSPACE_INDUCT` | Constructor closure, decomposition and induction on `Set.range f` for any observation of the tree. Use `RecTree.encode` for the HOL codes. |
| `is_nadd f` | `∃ r : ℝ≥0, BddAbove (Set.range fun n : ℕ => dist (f n : ℝ≥0) (r * n))` |
| `nadd_abs`, `nadd_rep` | `Function.invFun` of `Subtype.val` on the subtype of `ℕ → ℕ` with bounded deviation from some slope; a left inverse and a fixed-point test |
| `nadd_add`, `nadd_mul`, `nadd_inv`, `nadd_of_num` | `Function.IsFixedPt` of the same round trip for the actual term sequences, not just equality modulo bounded error |
| `NADD_ADD`, `NADD_MUL`, `NADD_INV`, `NADD_OF_NUM` | bounded deviation at the sum, product, inverse and natural slopes; `Sequences.val_add`, `val_mul`, `val_inv`, `val_natCast` give exact representative equations |
| `hreal_tybij_2` | Fixed points of re-encoding on sets of functions `ℕ → ℕ`; the same bounded-deviation classes as `hreal_tybij_1` |
| `NADD_DIST`, `NADD_SUC`, `NADD_NONZERO` | `LipschitzWith`, `BddAbove` on successive distances, `Filter.Eventually` at `atTop` |
| `NADD_BOUND`, `NADD_UBOUND`, `NADD_LBOUND` | `Asymptotics.IsBigO` on `⊤` for all indices or `atTop` for a tail; paired upper and lower bounds use `IsTheta` |
| unique existence, injections, surjections, inverse laws | `ExistsUnique`, `Function.Injective`, `Function.Surjective`, `Function.LeftInverse` |
| `int_of_real x` | `⌊x⌋` if `x` is integer-valued; no default rounding on nonintegral inputs |
| `x IN s`, `{x \| P x}` | `x ∈ s`, `{x \| P x}`; sets use `Set A`, plain predicates still use `A → Prop` |
| `EMPTY` `UNIV` `INSERT` `DELETE` `UNION` `INTER` `DIFF` `SUBSET` `IMAGE` | Mathlib set operations |
| `FINITE s`, `CARD s` | `s.Finite`, `s.ncard` for finite sets; the infinite branch retains the chosen recursion |
| `UNIONS S`, `INTERS S` | `⋃₀ S`, `⋂₀ S` for `S : Set (Set A)` |
| `UNIONS (IMAGE f s)`, `INTERS (IMAGE f s)` | `⋃ i ∈ s, f i`, `⋂ i ∈ s, f i` |
| `ITSET` | Recursion via `Finset.cons`; `Multiset.foldr` on `hs.toFinset.val` under `LeftCommutative`. Use `List.foldr` when only the seed yields equal results on duplicate-free permutations. Local pairwise commutation suffices for `Multiset.noncommFoldr` on `orderedElems`, not for `ITSET`. |
| `FINREC`, `iterato` | duplicate-free list witnesses and `List.foldr`; sorted finite support under a total order |
| `WF_REC`, `WF_EREC` | locality via `Set.EqOn`, solutions via `Function.IsFixedPt` |
| `WF_RESTRICT`, `WF_LEX_DEPENDENT` | `Set.WellFoundedOn`, `Sigma.Lex` |
| `RESTRICTION`, `EXTENSIONAL` | `Set.piecewise`, `Set.EqOn` on the complement with `Classical.ofNonempty` |
| `admissible`, `tailadmissible`, `CASEWISE` | `Set.EqOn` on predecessors; `List.findSome?` and `Function.invFun` for the first matching clause, `Option.getD` for no match |
| `UNION_OF`, `INTERSECTION_OF` | unions and intersections of subfamilies, with the specified condition on the family |
| `cartesian_product`, `RESTRICTION` | `Set.pi` with the HOL default outside the index set, `Set.piecewise` |
| `monoidal op ⇒ … iterate op …`, `support` | `[CommMonoid B]` with `finprod` or `Finset.prod`; intersection with `Function.support` or `Function.mulSupport` for addition or multiplication |
| `s HAS_SIZE n`, `COUNTABLE s` | `s.Finite ∧ s.ncard = n`, `s.Countable` |
| `(:A) HAS_SIZE n`, `INFINITE (:A)` | `Finite A ∧ Nat.card A = n`, `Infinite A` |
| `HAS_SIZE_INDEX`, `CARD_EQ_BIJECTION`, `CARD_LE_INJ` | existence of `Fin n ≃ s`, `s ≃ t`, `s ↪ t` respectively |
| `<=_c`, `=_c`, `<_c`, `>=_c`, `>_c` | comparisons of `Cardinal.mk ↥s` and `Cardinal.mk ↥t` |
| `m..n` | `Finset.Icc m n` coerced to a set |
| `nsum`, `isum`, `sum` | Mathlib `finsum` (zero for infinite support), `Finset.sum` on finite intervals and finite-set binders |
| `SUM_SUM_PRODUCT`, `ITERATE_ITERATE_PRODUCT`, `CARD_UNIONS_IMAGE` | `Finset.sigma` for indexed pairs, `Finset.biUnion` for disjoint families; no finiteness requirement outside the index set |
| `HAS_SIZE_PRODUCT_DEPENDENT`, `HAS_SIZE_UNIONS`, `CARD_UNIONS_LE` | `Finset.card` of `sigma` and `biUnion`; equal fibre sizes give equality for disjoint unions, bounded sizes suffice for an upper bound |
| `nproduct`, `iproduct`, `product` | Mathlib `finprod` (one for infinite multiplicative support), `Finset.prod` on finite intervals and finite-set binders |
| `A^N`, `lambda`, `x$i` | `Fin n → A` with `[NeZero n]` for a dimension parameter, ordinary functions and application; `i : Fin n` corresponds to HOL index `i.val + 1` |
| `pastecart`, `fstcart`, `sndcart`, `PCROSS` | `Fin.append`, restriction along `Fin.castAdd` and `Fin.natAdd`, `Set.image2 Fin.append` |
| `dimindex`, `finite_image`, `finite_sum`, `finite_prod` | `Fintype.card` for finite nonempty index types, otherwise `max (Nat.card N) 1`; `Fin n`, `Fin (m + n)`, `Fin (m * n)` |

* `real` is Mathlib's `ℝ`. `HOL/Mathlib/Construction.lean` replays the field and completeness proofs
  on the quotient of `realax.ml` to justify the interpretation of `mk_real`, `dest_real` and the lifted
  operations. `HOL/Mathlib/Real.lean` registers the direct interpretation before exporting the library.
  `HOL/Mathlib/Nonnegative.lean` identifies `hreal` with `ℝ≥0` and formal differences modulo
  `treal_eq` with `ℝ`. Statements that inspect a representing sequence or distinguish two pairs
  with the same difference keep those data. Arithmetic, comparisons, absolute value, powers with
  natural or integer exponents and casts from `ℕ` and `ℤ` use Mathlib. The signed root is
  `x.sign * Real.sqrt |x|`, or `Real.sqrt x` for nonnegative arguments.
* Some HOL operations are underspecified. `HOL/Mathlib/Guarded.lean` applies `hol_guarded` rules
  only when the statement supplies their premises. Examples include nonempty lists for `HD`, `TL`
  and `LAST`, index bounds for `EL`, a successful lookup for `ASSOC`, and nonnegativity for
  `num_of_int`. Rules tagged `hol_native_final` run only after those conversions and expose
  conditional expressions that preserve HOL's choices outside the domain. See `HOL/Mathlib/ListOps.lean`,
  `HOL/Mathlib/IntOps.lean`, `HOL/Mathlib/Card.lean` and `HOL/Library/Counterparts/Lemmas.lean`.
* `iterate` without a monoid can still use `List.foldr` on finite support when the updates are
  left-commutative. Otherwise the choice of enumeration matters. `iterato` uses `Finset.sort`
  when the relation supplies the required order laws. Otherwise `List.iterate` picks from the
  minimal elements with `Set.Nonempty.some`, falling back to HOL's choice on the remaining
  support if no minimum exists. An unspecified neutral element remains a choice.
  `finite_diff` and the binary dimension types use `Nat.card` and `Fin`. The binary constructor
  principles use `finSumFinEquiv` to keep the two summands distinct.
* The statements are simplified a little, by unfolding and the rules tagged `hol_clean`. Conjuncts share their outer
  quantifiers, as in HOL. Theorems about notation, such as `IN_ELIM_THM`, can become trivial.
* `HOL.Export.Individual` is definitionally `Nat` but carries a distinct HOL type tag for `ind`.
  `HOL.Mathlib.Individuals.orbitEquiv` identifies `num` with the orbit of the chosen point, not
  with the entire carrier. The representation and abstraction maps are a `Function.LeftInverse`,
  not an equivalence on the entire carrier. Do not replace the chosen injection with `Nat.succ`.
  `INFINITY_AX` characterizes infinite types by non-surjective self-embeddings.
  `IND_SUC_0_EXISTS` can omit exactly a prescribed point. The two sequential choices in
  `IND_SUC_SPEC` only guarantee a point outside the range, not that it is unique.
  `NUM_REP_*` works on any endomap and base point. The index laws require an embedding
  and a base point outside its range.
* `SUM_DIFF` and similar theorems can infer a finite domain from a subset assumption.
  Grouping over an arbitrary superset still uses `finsum` outside and `Finset.filter` inside.
  Equality, predicate and relation tests in finite aggregates are instance parameters, so the
  caller's decision procedure is shared between the filter and the summand.
* `hol_light` recognizes the counterparts of all registered types and constants, except for those that are
  logical formulas, such as that of `ALL`; these are translated as such. Of the formulas, `Int.gcd a b = 1` can be
  read as `coprime(a,b)`, while `Nat.gcd a b = 1` is `gcd(a,b) = 1`; for `x % n = y % n` see above. `Int.gcd`,
  `Int.lcm` and `Int.natAbs` have values in `Nat`. In the first translation they are variables, `t a b`, unless they
  are cast to `Int`. In the second, relations (`=`, `<=`, `<`, `divides`) in which they occur, also below `+`, `*`,
  `^`, `/` and `%`, are written for integers, and elsewhere they become `num_of_int(gcd(a,b))` etc.

## Omissions and differences

* `lib.ml`: the functions in `HOL/Proof/Lib.lean`, many of which have a name that Lean uses too, are in the
  namespace `HOL.Lib`. They compare with the instance of `Ord`, not with a polymorphic `compare`. Finite
  partial functions are `Std.TreeMap`; so `foldl`, `foldr` and `choose` go through the arguments in ascending
  order, upstream in the order of hash values. No timing (`time`) and no files.
* `basics.ml`: `atoms` returns the atoms in reverse order of occurrence; upstream's
  order depends on hash values. `genvar_index` cannot overflow.
* `nets.ml`: `enter` and `merge_nets` take the comparison of the stored elements as
  first argument, in place of the polymorphic `compare`.
* `printer.ml`: no colours, no `install_user_printer`, and no functions printing to
  standard output (`string_of_term` etc. return strings). Line breaking is that of
  OCaml's `Format`.
* `preterm.ml`: warnings are collected in `HolState.messages`. Some type errors for
  which upstream only says `find` or `mk_comb: types do not agree`, because printing
  the message fails, have a proper message.
* `parser.ml`: letters beyond ASCII in identifiers with `unicode_identifiers`, see Frontend. No
  `install_parser`. The exception `Noparse` is the failure "Noparse", and a `let` binding that is not an
  equation (`Match_failure` upstream) is a failure with a message. The combinators `atleast`, `elistof`,
  `finished`, `leftbin` and `rightbin` and the function `parse_pretype` do not exist under these names, and
  the comment token `comment_token` (`//`) is fixed. A character `"\256"` in a string, which raises
  `Invalid_argument` upstream, is a failure. Lists, sets (`{1, 2}`, `{x | P x}`, `{f x y | x,y | P x y}`,
  `(:A)`), characters and strings are read and printed as upstream; a string stands for the bytes of its UTF-8
  encoding.
* `equal.ml`: no `CACHE_CONV`, which needs a mutable cache in a closure.
  `PRINT_TERM_CONV` writes to `HolState.messages`.
* `drule.ml`: `mk_thm` adds an axiom, as upstream; `Decls.standard` is false afterwards.
* `tactics.ml`: goals are printed to strings (`string_of_goal`, `string_of_goalstack`), so there
  are no `print_goal`, `pp_print_goal` etc., no colours (`PRINT_COLORED_GOAL_TAC`) and no
  `print_goal_hyp_max_boxes`. No reference `current_goalstack`: it is the state of `GoalM`.
  No switch of `THEN` to `THEN1` (`then_multiple_subgoals`); `RECALL_ACCEPT_TAC` does not
  report the time.
* `itab.ml`: `ITAUT` reports its search limits only if `HolState.verbose` is set; `remark` is
  the same everywhere. Upstream prints them by default.
* `simp.ml`: a net of conversions is a `ConvNet`: a net of data with the list of the
  conversions that a user entered with `net_of_conv` or `ss_of_conv`. `extend_basic_convs`
  and `set_basic_convs` take a name and a pattern instead of a conversion (see above).
  `Prover` keeps the lists of theorems it was augmented with, and computes its state when
  it is applied. The exception by which the simplifier abandons a term is a second
  kind of failure of the simplifier's monad.
* `ind_defs.ml`: `monotonicity_theorems` and the lists of definitions are in `HolState`.
* `class.ml`: `TAUT` is defined once, not twice. The rewrite rules frozen in it are
  `HolState.the_taut_net`, set at the two places where upstream defines it.
* `meson.ml`: the parameters `meson_depth` etc. are fields of `HolState`, and so is the
  number of inferences of the last search (`inferences`). The search is a pure function
  in Lean's monad `EST` of local references. The stores of the translation to first
  order terms are made for each search. As progress is reported after the search, an
  endless search prints nothing. `HolState.search_limit` can limit the number of inferences, also for `metis.ml`
  and `thecops.ml`; it is not set by default.
* `firstorder.ml`: `Mapping` works in a monad `MapM` with the stores of the translation as state;
  `Mapping.hol_of_var` keeps its new variables in a state of its own, for which upstream has
  the closure made by `mk_hol_of_var`. The functions of `Utils` that can fail return an
  `Option`. The function `union2` goes on with `union1` after the first common element, as upstream.
* `metis.ml`: the modules of upstream are namespaces in `HOL.Metis_prover`, in the files `Basic`,
  `Logic`, `Rule`, `Model`, `Net`, `Rewrite` and `Resolution`; `HOL/Proof/Metis.lean` has the translation
  and the reconstruction of proofs. The search is the same, inference by inference, which
  needs three things that are not visible in the results:
  * Metis interprets clauses in finite models with random numbers. The generator of OCaml
    4.14 is reimplemented, with the state that `Random.init 0` makes, and numbers are
    used up at the same places, also by the balanced trees of upstream (`Pmap`). These are
    replaced by `Std.TreeMap`; only sets of literals keep the shape of OCaml's trees, since the
    order in which `Literal.Set.exists` visits them matters.
  * The counters for new variables (`_17`) and clauses go on from one call of Metis to the next,
    and names are compared as strings. They are the fields `metis_generator` and
    `metis_clause_id` of `HolState`. So a proof may be found in another way, and in rare cases
    faster or slower, if other calls come before it, as upstream.
  * `metisverb` and `metis_split_limit` are fields of `HolState`. With `metisverb` fewer things are
    reported than upstream, and after the search.

  The exceptions `Bug`, `Assert_failure` and `Not_found`, by which upstream reports impossible
  situations, are ordinary failures here; upstream they are not caught by `ORELSE`.
  Not ported: the functions of `Metis_debug`, `PRINT_TAC`, `PRINT_ID_TAC` and some
  printers for debugging; `print_proof` returns a string. The theorems for resolution, local to
  functions upstream, are stored as `"Metis_rules.RESOLVE_1"` etc.
  As upstream, METIS ignores types while it searches, so with free variables of different types
  it can fail in the reconstruction of a proof, with a message about types.
* `thecops.ml`: the modules of upstream are namespaces. The search (`Search`, `Ncsearch`) runs in a
  pure monad `Cop.M`, whose state has the array of the substitution, and makes the same steps in the
  same order.
  * Upstream's streams (`Strom`) are functions with hidden references, which return the next element
    at each call. Here a stream returns the next element and the rest, and `End_of_strom` is `none`.
  * `Substarray.t` is the number of the variables bound; the array is in the state. The signature
    `Substitution` and the functor `Substoff` are not needed: `Substlist` has the same functions as
    `Substarray` without the monad, and `Cop.Subst` is `Substoff (Substarray)`. The array grows on
    demand, but has the same limit of 1000000 variables.
  * The databases of clauses are values, not global tables.
  * With `copverb` the messages are those of upstream, also in their layout, but as for `meson.ml` they
    are reported after the search. So an endless search, which is usual for goals that cannot be
    proved, prints nothing. As upstream, the provers have no limit for the search.
  * `Assert_failure`, `Invalid_argument` and `Not_found` are ordinary failures; the message of
    assertions is "assertion". The formatter argument of the printers is left out.
* `impconv.ml`: what upstream hides in one phrase is in the namespace `HOL.Impconv`, with the
  exception `Unchanged` as a second kind of failure of a monad `IM`. `CASE_REWRITE_TAC` fails
  with "Unchanged" if nothing can be rewritten; upstream that exception escapes, so that `TRY`
  and `ORELSE` do not catch it. Terms are not annotated with types before matching. The net of
  basic rewrites is made once for each tactic, not for each subterm. Two functions that
  upstream defines twice have different names: `IFF_CTXIMPMCONV`, `HINT_EXISTS_CTXIMPCONV`.
  Quirks of upstream are kept: `TARGET_REWRITE_TAC` looks only for the first conjunct of the
  target theorem, and it fails if it meets an atom whose head is a variable. As upstream,
  rewriting with theorems like `LT_TRANS`, and target rewriting without a solution, need not
  terminate.
* `sat.ml`, `smt.ml`: the settings `sat_max_conflicts`, `smt_verbose`, `smt_depth` etc. are fields of
  `HolState`. The solvers are written with the local references of Lean's monad `EST`. The
  statistics of the last search are always in `HolState.sat_stats`; `smt_verbose` reports them, but
  without times. Functions that make new variables, for which upstream passes a function
  `gv`, are in the monad `GvM`.
* `smt.ml`: conversions, functions recognizing values and theory solvers are given by
  names, which the class `BasicConvs` maps to functions, as for `extend_basic_convs`:

      instance : BasicConvs := BasicConvs.extend inferInstance "MY_CONV" MY_CONV
      hol_step extend_smt_convs [("MY_CONV", hol!`pattern`)]
      instance : BasicConvs := BasicConvs.extendValue inferInstance "is_num" is_num
      hol_step extend_smt_values "is_num" [("MY_CONV", hol!`pattern`)]
      instance : BasicConvs := BasicConvs.extendTheory inferInstance "arith" SMT_ARITH
      hol_step extend_smt_theories "arith"

  The last is `smt_theories := !smt_theories @ [...]` upstream. `SMT` uses the instance at the place
  where it is called; if that lacks a solver or a recognizer registered in the state, it fails
  with a message saying so. `extend_smt_rewrites` and `extend_smt_lemmas` are as upstream.
* `pair.ml`: `the_definitions` is `HolState.the_pair_definitions`.
* `compute.ml`: everything is in the namespace `HOL.Compute`. A `Compset` is a value, not a
  mutable table: `add_thms`, `add_conv`, `set_skip`, `scrub_const` and `scrub_thms` return the new one.
  `add_conv` takes the name of a conversion (see `BasicConvs`). `the_compset` is a field of
  `HolState`, and `save_compset "NAME" cs` and `saved_compset "NAME"` keep other ones there.
  `monitoring` and `stoppers` are the fields `compute_monitoring` and `compute_stoppers`, lists of names
  of constants. `listItems` lists the constants in the order in which they were added, and
  not those that only occurred in terms reduced.
  `rws_of` and the reference `auto_import_definitions`, which nothing uses, do not exist.
* `nums.ml`: `num_tydef`, a pair upstream, is `num_tydef_1` and `num_tydef_2`. The first
  versions of `NOT_SUC`, `num_INDUCTION` and `num_Axiom`, about `_0`, are `NOT_SUC.basic` etc.
  `mk_numeral` and `dest_numeral` use `Nat`, so `mk_small_numeral` and `dest_small_numeral`
  are the same functions.
* `calc_num.ml`: the lemmas inside the big definition are theorems with names like
  `NUM_SHIFT_CONV.pth_0`; its 2048 clauses for sums of two digits to the base 16 and other lemmas
  are the table "NUM". The functions inside it, such as `NUM_SQUARE_RULE`, are in the namespace
  `HOL.NUM` and work on `WTerm`s. Upstream's `Match_failure` for terms that are no numerals is a
  failure. `num_red_conv_list` has names of conversions (see `BasicConvs`), and
  `num_compute_add_convs` returns the new `Compset`.
* `normalizer.ml`: `SEMIRING_NORMALIZERS_CONV` makes its 38 theorems each time it is run. For a
  conversion that is used often, keep them: `save_table "NAME" (← Normalizer.thms sth rth)` and
  `Normalizer.lift (← thm_table "NAME") ops Normalizer.POLYNOMIAL_CONV`, as `NUM_NORMALIZE_CONV` does.
  The conversions given for constants must not fail on constants.
* `grobner.ml`: the 13 parameters of `RING` are a structure, `RingParms`, with upstream's names;
  numbers are of the type `Rat` of Lean. The theory of the algorithm is in the namespace
  `HOL.Grobner`. The progress that upstream always prints is reported only if `verbose` is set.
* `ind_types.ml`: `recspace_tydef`, a pair upstream, is `recspace_tydef_1` and `recspace_tydef_2`.
  The first two versions of `define_type_raw` are `define_type_raw.basic` and
  `define_type_raw.general`; the functions inside all three are in the namespace `define_type_raw`.
  `define_type "ty = ..."` and `define_type_raw` store the theorems they return as
  `"define_type:ty:INDUCT"` and `"define_type:ty:RECURSION"`, so that proofs refer to them by name.
  The references `basic_rectype_net` and `constructors_distinct_net` are functions into `HolM`
  that make the net from the state. Since the state is data, the conversions in it are
  numbers of elements of the field `distinct_groups`, which has the theorems they need; the
  theorems they have proved are kept in `distinct_rows`. In the same way `distinctness_store`
  has the recursion theorem until `distinctness` is asked for the theorem.
  `constructors_distinct_convs` returns functions that do not keep the theorems they prove.
* `lists.ml`: a character of OCaml is a byte, here a `Char` below 256: `mk_char` fails for others, and
  `mk_string` takes the bytes of the UTF-8 encoding. The lemmas of `LENGTH_CONV`, `EL_CONV`, `REVERSE_CONV`,
  `LIST_OF_SEQ_CONV`, `CHAR_EQ_CONV` and `STRING_EQ_CONV` are tables with these names, and that of
  `LIST_INDUCT_TAC` is the theorem `LIST_INDUCT_TAC.list_INDUCT`. `monotonicity_theorems` is extended with
  `add_monotonicity_theorem`. A quirk of upstream is kept: for terms `ASCII ...` with arguments that
  are not `T` or `F`, `CHAR_EQ_CONV` can return a theorem about other terms.
* `realax.ml`: `hreal_tybij` and `real_tybij`, pairs upstream, are `hreal_tybij_1`, `hreal_tybij_2` etc.
* `calc_int.ml`: numbers are of the type `Rat`. The functions that recognize numbers without failure are
  `dest_realintconst?` and `rat_of_term?`. `real_int_red_conv_list` has names of conversions (see
  `BasicConvs`), and `real_int_compute_add_convs` returns the new `Compset`. Constants for syntax
  (`real`, `add_tm` etc.) are in the namespace `HOL.RealSyntax`.
* `realarith.ml`: upstream binds `GEN_REAL_ARITH` and `REAL_ARITH` twice here and once more in
  `calc_rat.ml`. The first versions are `RealArith.GEN_REAL_ARITH.basic` and `RealArith.REAL_ARITH.basic`,
  those at the end of the file `RealArith.GEN_REAL_ARITH` and `RealArith.REAL_ARITH`; the names without
  a namespace are those of `calc_rat.ml`. The tuple of parameters is a structure, `RealArith.Parms`. The
  constructors `Axiom_eq` etc. are in the namespace `Positivstellensatz`, and those of rational
  numbers have a `Rat`.
  * The nets for the relations are written as functions on terms. `CACHE_CONV` is replaced by a table
    in the state of the monad of `overall`, for one call and not for the whole session.
  * Linear forms are `Std.TreeMap`s. Upstream's are Patricia trees over `Hashtbl.hash`, and the
    variable eliminated from an equation is the first in such a tree. The hash function of OCaml
    4.14 is reimplemented (`RealArith.Hash`), so the steps are the same. If two variables of one equation
    have the same hash value, the smaller is taken, as upstream.
* `calc_rat.ml`: numbers are of the type `Rat`; `real_rat_red_conv_list` has names of conversions, and
  `real_rat_compute_add_convs` returns the new `Compset`. `extend_smt_arith` takes a name for the type, the
  name of the conversion instead of the conversion, and instead of the function that makes integer
  constants a description of their syntax (`IntSyntax`). What the solver keeps during a call of `SMT` is
  in the field `smt_memo` of `HolState`, which is empty between calls.
* `int.ml`: upstream binds `INT_ARITH`, `INT_ARITH_TAC`, `ASM_INT_ARITH_TAC`, `INTEGER_TAC` and `INTEGER_RULE`
  twice. The first versions are `INT_ARITH.basic` etc.; they serve in the proofs up to the second ones, and
  `INT_ARITH.basic` in `ARITH_RULE`, as upstream. `int_red_conv_list` has names of conversions, and
  `int_compute_add_convs` returns the new `Compset`. Constants for syntax are in the namespace
  `HOL.IntSyntax`. For a division by zero, `INT_DIV_CONV` and `INT_REM_CONV` fail; upstream raises OCaml's
  `Division_by_zero`, which is not a `Failure`, so that it also ends `INT_REDUCE_CONV`, `INT_ARITH` etc.,
  where here the term stays as it is.
* `sets.ml`: the phrase `SET_TAC` prepares its rewriting once, as upstream, with the basic rewrites of that
  moment (the nets `"SET_TAC.1"` to `"SET_TAC.3"`). What upstream hides in the phrase for `new_inductive_set` and `new_coinductive_set` is in the
  namespace `HOL.new_inductive_set`. `FINITE_SUBSET_UNIONS_CHAIN_EQ` is proved without a report of the time
  (`time prove`). All statements and proof scripts are those of upstream. Quirks of upstream are kept:
  in the theorems of `new_inductive_set` only the constants are written with `IN`, not the variable of the
  induction theorem, and the printer shows `GSPEC (\v. ?x. SETSPEC v (P v) x)` as `{x | P v}`.
* `iterate.ml`: all statements and proof scripts are those of upstream. The congruences for `nsum` and `sum`,
  without a name upstream, are the theorems `basic_congs.NSUM_CONG` and `basic_congs.SUM_CONG`, conjunctions of
  three. `EXPAND_NSUM_CONV` and `EXPAND_SUM_CONV`, twice the same code upstream, share the function
  `EXPAND_NSUM_CONV.expand`.
* `cart.ml`: all statements and proof scripts are those of upstream. The theorems before `new_type_definition`, without
  a name upstream, are `finite_sum_tybij.th`, `finite_diff_tybij.th` and `finite_prod_tybij.th`; those inside
  `DIMINDEX_CONV` and `HAS_SIZE_DIMINDEX_RULE` are `DIMINDEX_CONV.pth0` etc.
* `define.ml`: all statements and proof scripts are those of upstream. What upstream hides in the phrases for
  `instantiate_casewise_recursion` and `prove_general_recursive_function_exists` is in the namespace `HOL.RecDef`.
  The rewriting in `GUESS_ORDERING_TAC` is prepared once, when the file is loaded. The list of definitions that `define` looks
  through for a repeated definition is `the_pair_definitions`, shared with `pair.ml`, as upstream.
* Theorems local to a phrase (`let COND_CONG = ... in extend_basic_congs`) are stored
  as `"basic_congs.COND_CONG"` etc.

## Names without a counterpart

`test/names` compares the names that the files of upstream bind at toplevel, also in modules, with the
declarations of the Lean modules in the status table. A theorem must be stored under its name. Another name
must exist in the namespace `HOL`, in another namespace of the modules for the file, or as a field of
`HolState`; so the test finds what was forgotten, but not what behaves differently. The names that are left
are these, and the test fails if one is missing here or listed without need.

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

## Comparison with upstream

`test/names` compares the names of the toplevel, see above.

`test/syntax` compares parser and printer with a running upstream HOL Light, on hand
written cases and on all theorems of its core.

`test/tactics` compares rules, conversions, matching and tactics with a running upstream HOL
Light, on hand written and on random cases.

`test/simp` does the same for rewriting, simplification and inductive definitions, and compares
the statements of all theorems of `theorems.ml`, `class.ml` and `trivia.ml`, with their types.

`test/arith` compares the statements of all theorems of `pair.ml`, `nums.ml`, `recursion.ml` and
`arith.ml`, canonical forms, definitions and conversions, and for MESON also the number of
inferences of the search, which is the same.

`test/smt` compares `SAT_RULE` and `SMT`, on theorems of the core and on other problems, with the
numbers of variables, clauses, decisions, conflicts, checks, instances and terms of the
search, which are the same; also quotient types, the hooks of `smt.ml` and `Compute`.

`test/impconv` compares the goals after implicational rewriting, on hand written and on random
cases. Cases that do not terminate upstream are left out.

`test/calc` compares the statements of all theorems from `wf.ml` to `grobner.ml`, the conversions for
numerals and polynomials, and `NUM_RING` with the sizes of the basis at each step, on hand written
and on random cases.

`test/ind` compares the statements of all theorems of `ind_types.ml`, and for all types defined
anywhere in upstream's sources (102) and for random ones the induction and recursion theorems,
distinctness, injectivity and case analysis, all with their types, and the names of all types
and constants that exist afterwards; also rewriting of equations and `match`, `UNWIND_CONV`,
`FORALL_UNWIND_CONV`, the theory solver of `SMT` and failures.

`test/lists` compares the statements of all theorems of `lists.ml`, reading and printing of lists,
characters and strings, the functions for their syntax, all conversions, rewriting with the
definitions, and `SMT` with the new lemmas, on hand written and on random cases.

`test/real` compares the statements of all theorems of `realax.ml`, `calc_int.ml` and `realarith.ml`, the
conversions for integers and polynomials, and `REAL_ARITH` with the hypotheses and the
refutation of each case, which are the same, on hand written and on random problems.

`test/int` compares the statements of all theorems of `real.ml`, `calc_rat.ml` and `int.ml`, the
conversions for rational numbers and integers, `REAL_ARITH` with the refutations, `REAL_FIELD`, `REAL_RING`,
`INT_ARITH`, `INT_RING`, `INTEGER_RULE`, `ARITH_RULE` and `NUMBER_RULE` on hand written and random problems and on
problems from upstream's libraries, `SMT` with linear arithmetic, with statistics of the search, which
are the same, and the tactics that use the assumptions.

`test/sets` compares the statements of all theorems of `sets.ml`, reading and printing of sets, `SET_RULE`
and `SET_TAC` on hand written and random problems and on problems from upstream's libraries, `SMT` with the
new lemmas, with statistics of the search, which are the same, `HAS_SIZE_CONV`, and inductive definitions
of sets.

`test/iterate` compares the statements of all theorems of `iterate.ml`, reading and printing of `m..n` and of
sums, also on terms from upstream's libraries, `NUMSEG_CONV`, `EXPAND_NSUM_CONV`, `EXPAND_SUM_CONV`, and
rewriting under sums with the new congruences, on hand written and on random cases.

`test/define` compares the statements of all theorems of `cart.ml` and `define.ml`, reading and printing of
Cartesian powers, `DIMINDEX_CONV`, and `define` with the theorem or failure on hand written and random recursive
definitions and on all recursive definitions of upstream's libraries that can be read there.

`test/metis` compares `METIS` and `METIS_TAC` on Pelletier's problems, on others with equations,
theorems and assumptions, and on random ones; after each case also the counters of clauses
and variables, and for a part of them the whole refutation, which are the same; and the functions
of `firstorder.ml`. Cases that take upstream more than a second are left out.

`test/thecops` compares `LEANCOP_TAC` and `NANOCOP_TAC` on the problems of `test/metis`, with and
without the messages of `copverb`, which show each step of the search and the reconstruction. Cases
that take upstream more than half a second are left out.

## Loading time

`loadArith` (646 theorems) takes about 17 s in the interpreter and 1.2 s compiled, of which
`arith.ml` 13 s and 0.9 s. Hence `precompileModules = true` is set in `lakefile.toml`. The files after
it take, compiled: `wf.ml` 0.7 s, `calc_num.ml` 0.5 s, `normalizer.ml` 0.1 s, `grobner.ml` 0.1 s, `ind_types.ml` 0.15 s,
`lists.ml` 0.8 s (upstream 1.3 s), `realax.ml` 0.45 s (1.8 s), `calc_int.ml` 0.1 s (0.4 s), `realarith.ml` 0.55 s (0.8 s),
`real.ml` 1.3 s, `calc_rat.ml` 0.25 s, `int.ml` 1.25 s, `sets.ml` 4.9 s (upstream 10.9 s),
`iterate.ml` 3.4 s (upstream 7.7 s), `cart.ml` 0.65 s (1.5 s), `define.ml` 0.9 s (2.0 s). The whole of
`loadDefine` (3362 theorems) takes about 17 s.

`define_type` takes a few milliseconds for a small type and about 0.3 s for mutually recursive ones with
nested types. The largest in upstream's sources, `Source_text` of `Examples/rectypes.ml`, takes 25 s;
upstream, in OCaml's bytecode, takes 23 s. For a type with many constructors that is not nested,
`M68kInstruction`, it is 3.2 s and 0.8 s: the kernel checks the types of each large term again.

A product of two numbers of 1000 digits takes `NUM_MULT_CONV` 0.9 s, one of 170 digits 0.07 s;
upstream, in OCaml's bytecode, takes 1.3 s and 0.1 s.

The conversions for lists take time linear in the length: for 2000 elements between 0.02 s
(`REVERSE_CONV`) and 0.06 s (`EL_CONV`, `LIST_OF_SEQ_CONV`), as upstream.

`RealArith.REAL_ARITH` takes about as long as upstream, in OCaml's bytecode: `abs(x + y) <= abs x + abs y`
2.2 ms (upstream 2.6 ms), a sum of three triangle inequalities, with nine absolute values, 0.68 s (0.73 s).

The decision procedures take about as long as upstream, in OCaml's bytecode. For problems from upstream's
libraries together with random ones, some of them false:

| | problems | here | upstream |
|---|---|---|---|
| `ARITH_RULE` | 531 | 1.41 s | 2.14 s |
| `NUMBER_RULE` | 248 | 1.31 s | 1.52 s |
| `INT_ARITH` | 383 | 0.64 s | 0.91 s |
| `INTEGER_RULE` | 202 | 0.73 s | 0.74 s |
| `REAL_ARITH` | 371 | 0.41 s | 0.61 s |
| `REAL_FIELD` | 219 | 1.99 s | 1.94 s |
| `REAL_RING` | 155 | 0.42 s | 0.55 s |

`HOL/Library/Core.lean` runs `loadDefine` once, in the build. Its `.olean` file has 70 MB, with all proof
objects. A file that imports it gets the state in about 2.5 ms, also in the interpreter.
A module that adds a few theorems or definitions stores about 0.05 to 0.5 MB.

The modules of `HOL/Library/Export` translate the theorems to Lean; most of the time goes into the check by
Lean's kernel and into writing the files, which consist of proofs. Times in a build on 4 cores:

| module | time | `.olean` |
|---|---|---|
| `Arith` | 13 s | 55 MB |
| `Lists` | 8 s | 23 MB |
| `Reals` | 7 s | 21 MB |
| `Real` | 107 s | 97 MB |
| `Ints` | 11 s | 19 MB |
| `Divides` | 64 s | 63 MB |
| `Sets` | 64 s | 159 MB |
| `Iterate` | 32 s | 87 MB |
| `Cart` | 13 s | 44 MB |
| all of `HOL/Library/Counterparts` | 22 s | 24 MB |

`Lists` and `Reals`, and `Divides` and `Sets`, are built side by side, the others one after the other. `Real` needs about
4 GB of memory. The proofs by `REAL_ARITH` with `abs`, `max` and `min` are the largest; such a
theorem takes about 0.3 to 1 s, and `REAL_ABS_LE_SQRT` 8 s. A file that has only `import HOL` takes 0.65 s,
as the files are mapped into memory, and one with `hol_light "INT_ARITH_TAC"` 0.8 s.

A build of everything from scratch, with tests, took 11 min 10 s on 4 cores (17 min of processor time), while another
program used one of the cores for a part of the time. Of these the modules up to `HOL/Library/Core.lean` took 7 min; they
form a long chain, as the files of upstream do.
Files checked
with `lake env lean FILE` run in the interpreter; `lake lean FILE` uses the compiled code.
