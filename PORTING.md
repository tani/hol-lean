# Status of the port

The core of HOL Light (`hol_lib.ml`, through `define.ml`) is ported. `HOL/Library/Core.lean` loads the
modules in upstream order. No proof script differs from upstream's.

| area | upstream | here | status |
|---|---|---|---|
| library, syntax, kernel | `lib`, `fusion`, `basics`, `nets`, `preterm`, `parser`, `printer`, `pa_j`, `equal`, `bool`, `drule` | `HOL/Proof/{Monad,Lib,Fusion}.lean`, `HOL/Spec`, `HOL/Kernel`, `HOL/Syntax/*`, `HOL/Frontend/Syntax.lean` | complete except items below (timing/files, colours/user printers/parsers, `CACHE_CONV`) |
| tactics, rewriting, automation | `tactics`, `itab`, `simp`, `theorems`, `ind_defs`, `class`, `trivia`, `canon`, `meson`, `firstorder`, `metis`, `thecops`, `quot`, `impconv`, `sat`, `smt`, `pair`, `compute` | corresponding modules in `HOL/Proof`, `HOL/Proof/Metis/*`, `HOL/Proof/{Hashtbl,ConvNet,Compset}.lean` | complete; same searches, interfaces differ locally |
| numbers and arithmetic | `nums`, `recursion`, `arith`, `wf`, `calc_num`, `normalizer`, `grobner`, `realax`, `calc_int`, `realarith`, `real`, `calc_rat`, `int` | `HOL/Proof/{Nums,Recursion,Arith,Wf,Calc_num,Normalizer,Grobner,Realax,Calc_int,Realarith,Real,Calc_rat,Int*.lean}`, `WTerm.lean` | complete; `int` is split into `Int`, `Int_divides`, `Int_num` |
| types, lists, sets, definitions | `ind_types`, `lists`, `sets`, `iterate`, `cart`, `define` | `HOL/Proof/{Recspace,DefineTypeRaw,Ind_types,Lists,Sets*,Iterate*,Cart,Define}.lean` | complete |

## Conventions

* ML functions with side effects or exceptions return `HolM` (an `EStateM` over `HolState`); `HolState`
  holds upstream's references as fields and is pure data, since it is stored in `.olean` files.
  Catching an exception does not undo state changes. `can (f x)` replaces `can f x`; a partial function
  returning an `Option` has a `?` suffix (`type_match?`).
* Scripts (`HOL/Proof/Script.lean`): `hol_thm NAME := e` for `let NAME = e;;`, `hol_step e`,
  `hol_thms [A, B] := e`, `hol_load f`; `f.steps` lists the steps. `loadBool`, `loadTrivia`, `loadArith`,
  `loadGrobner`, `loadIndTypes`, `loadLists`, `loadRealax`, `loadRealarith`, `loadReal`, `loadCalcRat`,
  `loadInt`, `loadSets`, `loadIterate`, `loadCart`, `loadDefine` load up to the corresponding upstream file.
* Names: `save_thm "NAME" th`, `thm "NAME"`. Theorems upstream hides in closures are stored as
  `"RULE.pth"`; exported names without a dot are upstream toplevel names or pair components
  (`num_tydef_1`). In a namespace, `hol_thm` needs the prefixed name.
* Rules, tactics and conversions take computations (`HolM Thm`, `HolM Term`); values are coerced, so
  applications read as upstream. An argument bound with `:=` denotes the computation, not its result:
  bind reused results with `let th ← ...`. Rules proving a term (`TAUT`, `NUM_RING`) coerce to conversions.
  `Conv` is `HolM (Term → HolM Thm)`; `Tactic` is `HolM (Goal → HolM Goalstate)`. Apply with
  `(← conv) tm` or `apply_conv conv tm`. `THEN`, `THENL`, `ORELSE`, `THENC`, `ORELSEC`, `THEN_TCL`,
  `ORELSE_TCL` are left-associative infix operators of one precedence; functions are `then_`, `thenc_`, etc.
  ML `o` is `∘`, `by` is `by_`. Prepared theorem applications have primed names (`MATCH_MP'`).
* Quotations are parsed when the function runs, with the interface of that moment; after `realax.ml`
  overlays exist, quotations in Lean functions need types: `` hol!`(x:real) <= y` ``.
* Rewriting tables: conversions in basic nets are registered by name
  (`instance : BasicConvs := BasicConvs.extend inferInstance "NAME" NAME`, `extend_basic_convs`), and
  rewriting functions take `[BasicConvs]`. Frozen nets use `freeze_net`/`FROZEN_REWRITE_CONV` or
  `freeze_convs`/`FROZEN_CONV`; lemma tables use `save_table`/`thm_table` (`HolState.thm_tables`, `"NAME#i"`).
  Large-term rules use the well-typed kernel rules of `HOL/Proof/WTerm.lean`.
* `new_definition` is that of `pair.ml` (paired arguments); before `pair.ml`, files use
  `Drule.new_definition`. `new_type_definition` stores its theorem as `"new_basic_type_definition:TYNAME"`.
  Interactive `g`, `e`, `b`, `p`, `r` are in `HOL.Interactive` as functions in `GoalM`.

## Frontend

Commands (`hol_prove`, `hol_define`, `hol_define_type`, `hol_define_rec`, ...) are in
`HOL/Frontend/Commands.lean`; the tactic `hol_light` is in `HOL/Frontend/Tactic.lean`.

* ML expressions in commands are Lean terms with some ML notations: quotations, application without
  spaces, `;` in lists, `fun x -> e` with patterns, and `o`. No `let ... in`, `match`, `(* *)`, `>>`,
  `|->` etc. Quotations are computations `HolM Term`; where a value is expected, applications with
  quotations elaborate to run them first (`NUM_REDUCE_CONV \`1 + 1\``, `concl(...)`, `REWRITE_CONV[ADD] \`0 + x\``),
  except through `o`. Application associates left with or without spaces. In lists both `;` and `,`
  separate elements; `,` forms pairs where appropriate, with the parenthesization rules noted in
  `HOL/Frontend/Syntax.lean`.
* Quotations accept non-ASCII identifiers (`α`, `n₁`) only when `HolState.unicode_identifiers` is set;
  it is off by default and enabled by `HOL/Library/Core.lean`.
* State lives in `.olean` files per module; a theorem name belongs to one theorem (re-proving with the
  same name keeps the first proof). `hol_prove` keeps only the theorem, discarding other state changes.
  No interactive goal display: failures show goals in the error message.
* `hol_light` tries up to eight translations of a goal: `x % n = y % n` as-is and as `(x == y) (mod n)`;
  `Int.natAbs`, `Int.gcd`, `Int.lcm` as `num` variables and as integer functions; and, with a real port,
  external reals transported to HOL reals or treated as a type variable. Searches of MESON, METIS,
  leanCoP and nanoCoP are limited to `searchLimit` steps (`HolState.search_limit`) on multiple translations
  and retried without the limit if all fail; SMT has no limit. The axiom audit covers generated proofs
  and translation rewrite proofs, not user proofs supplied with `using`. Types above `Type`, possibly
  empty types, and bound-variable-dependent types are unsupported.

`hol_certify NAME` (`HOL/Certify`) turns the proof object of a theorem into a Lean proof of
`Derives`, with a proof that the theory is well formed; see `docs/Verification.md`.

## Export

Every hypothesis-free theorem with an ML-identifier name is exported as `HOL.Native.«NAME»` by modules
of `HOL/Library/Export`: `Arith` (through `recspace.ml`), `Lists`, `Reals` (`realax`, `calc_int`,
`realarith`), `Real` (`real`, `calc_rat`), `Ints`, `Divides`, `Sets`, `Iterate`, `Cart` (with `define`).
`HOL/Library/Export.lean` imports all; import single modules for less. `HOL/Audit.lean` checks the
axioms. Counterparts in `HOL/Library/Counterparts` give Lean types/constants and prove each HOL
definition (`HOL/Export/Builtin.lean`, `Num.lean` cover through `arith.ml`); unlisted declarations
become `HOL.Const.«name»` and `HOL.Types.«name»` by translation. `lake build LibraryAudit` checks
the imported dictionary and the dependencies, and replays all 6,041 stored proof histories, including the 3,006 public theorems.

| HOL | Lean |
|---|---|
| `ind` | `HOL.Export.Individual`, registered separately from the HOL natural numbers |
| `EVEN n`, `ODD n`, `FACT` | `n % 2 = 0`, `n % 2 = 1`, `HOL.Export.Num.FACT` |
| `option`, `+`, `list` | `Option`, `⊕`, `List` with constructors |
| `APPEND` `REVERSE` `LENGTH` `MAP` `BUTLAST` `REPLICATE` `ITLIST` `MEM` | `++` `reverse` `length` `map` `dropLast` `replicate` `foldr` `∈` |
| `FILTER`, `NULL`, `list_of_seq`, `ALL`, `EX`, `ALLPAIRS`, `PAIRWISE` | `filter`, `= []`, `List.range`, `∀ x ∈ l`, `∃ x ∈ l`, nested `∀`, `List.Pairwise` |
| `char`, `string`, `ASCII` | `UInt8`, `List UInt8`, `HOL.Export.byte` |
| `int` arithmetic, `&n` | `Int` and the same operations, cast of `n` |
| `abs`, `int_sgn`, `div`, `rem` | `natAbs`, `sign`, `/`, `%` (Euclidean) |
| `divides`, `(x == y) (mod n)`, `coprime`, `gcd`, `lcm` | `∣`, `x % n = y % n`, `gcd = 1`, `Int.gcd`, `Nat.gcd` etc. |
| `x IN s`, `{x \| P x}` | `s x`, `fun x => P x` (sets are `A → Prop`) |
| set operations (`EMPTY` ... `CROSS`, `pairwise`) | `HOL.Set.*` functions with usual definitions |
| `FINITE`, `set_of_list`, `m..n` | `HOL.Set.Finite`, `fun x => x ∈ l`, `HOL.Set.segment` |
| `nsum`, `isum`, `nproduct`, `iproduct` | `HOL.Set.*`; sums are 0 and products 1 for infinite support |
| `A^N`, `x$i`, `finite_image`/`sum`/`prod` | `Fin (HOL.Vec.dim N) → A`, `HOL.Vec.nth x i`, `Fin ...`; `dim N` is 1 for infinite `N` |

* `real`, `nadd`, `hreal` are automatic definitions from `realax.ml` (Lean core has no reals).
  `HOL/Library/Counterparts/Reals.lean` gives `HOL.Types.real` Lean notation; `real_add`, `real_mul`,
  `real_neg`, `real_sub`, `real_inv`, `real_div`, `real_pow`, `real_max`, `real_min`, comparisons and
  `real_of_num` are exported with it; `real_abs`, `sqrt`, `sum`, `sup` etc. are automatic. Import
  `HOL.Port` for the `Lean.Grind.Field` instance and `grind` support.
* Other reals connect via `import HOL.Port` (no Mathlib dependency): provide `HOL.CompleteField R`,
  register `HOL.RealPort R` with `ofCompleteField` and `HOL.RealPort.Lawful R` with
  `lawful_ofCompleteField`, and register `HOL.LawfulCast`, `LawfulNumeral`, `LawfulPow`,
  `LawfulMaxMin` for notations. `hol_light` reads goals over `R` (and `R` with `→`, `×`) as goals over
  `real`; `hol_transfer R : NAME ...` restates `HOL.Native.NAME`. Unregistered counterparts stay HOL
  functions applied to transported arguments, so `sqrt` does not become an external square root. For
  Mathlib's `ℝ`, import `HOLLeanMathlib` from the optional `mathlib/` package; see `docs/Mathlib.md`.
* `HD`, `TL`, `LAST`, `EL`, `ZIP`, `MAP2`, `ASSOC`, `OUTL`, `CARD`, `ITSET`, `num_of_int`, `iterate`,
  `cartesian_product`, `lambda`, `pastecart`, `finite_diff`, `tybit0`, `prime`, cardinal comparisons and
  others are automatic because HOL leaves values open for some arguments. `HOL/Library/Counterparts/Lemmas.lean`
  states what `HD`, `TL`, `LAST`, `EL`, `ZIP`, `MAP2`, `CARD`, `ITSET`, `sum` are on other arguments.
* Statements are simplified by unfolding and `hol_clean`; conjuncts share outer quantifiers; notation
  theorems such as `IN_ELIM_THM` can become trivial. `hol_light` recognizes all registered counterparts
  except logical formulas such as `ALL`; `Int.gcd a b = 1` can read as `coprime(a,b)`, while
  `Nat.gcd a b = 1` is `gcd(a,b) = 1`.

## Omissions and differences

The Lean modules for each upstream file and all names without a counterpart are listed in
[test/names/counterparts.md](test/names/counterparts.md), which `test/names` checks against upstream.
The main differences:

* No timing or file I/O (`lib.ml` functions are in `HOL.Lib`; no `time`, `report_timing`,
  `*_of_file`, `file_of_string`). Ordered maps use `Std.TreeMap`, so `foldl`/`foldr`/`choose` go in
  ascending order; upstream follows hash order. `atoms` returns atoms in reverse occurrence order.
  `genvar_index` cannot overflow. No `CACHE_CONV` (needs closure cache); `PRINT_TERM_CONV` writes to
  `HolState.messages`.
* Printing returns strings: no colours, standard-output functions, `pp_print_*`, `print_goal`, user
  printers or user parsers (`install_user_printer`, `install_parser` absent); goal state is `GoalM`, not
  `current_goalstack`; `PRINT_COLORED_GOAL_TAC` etc. are absent. `set`/`list` printing and parsing
  otherwise follow upstream. `unicode_identifiers` gates non-ASCII identifiers. A `"\256"` string
  character fails instead of raising `Invalid_argument`.
* State instead of globals: meson/metis/thecops search parameters, counters (`metis_generator`,
  `metis_clause_id`) and stats are fields of `HolState`; searches use pure monads (`EST`, `Cop.M`);
  `search_limit` can bound inferences for MESON, METIS and leanCoP/nanoCoP (unset by default). Progress
  is reported after the search, so endless searches print nothing. Metis keeps upstream's OCaml 4.14
  random model generator and `Pmap` literal-set shapes, preserving step-by-step searches. Debugging
  functions/printers (`Metis_debug`, `PRINT_TAC`, ...) are not ported.
* `BasicConvs` maps names to conversions for the simplifier, `Compute` and `SMT` hooks (`extend_smt_convs`,
  `extend_smt_values`, `extend_smt_theories`, `extend_smt_rewrites`, `extend_smt_lemmas`). `Compset` is
  immutable; `add_*`/`scrub_*` return new values, `save_compset`/`saved_compset` use the state.
  `impconv` has `IM` and `HOL.Impconv`; upstream quirks are kept (`TARGET_REWRITE_TAC` etc.).
* Conversions/tactics combine as upstream, but `ConvNet` stores conversion names and `Prover` computes
  its state on application. `num_tydef`, `recspace_tydef`, `hreal_tybij`, `real_tybij` are split into
  `*_1`/`*_2`; duplicate upstream bindings have `.basic`/`.general` names (`INT_ARITH.basic`,
  `REAL_ARITH.basic`, `define_type_raw.basic`); local lemmas are named (`NUM_SHIFT_CONV.pth_0`,
  `"basic_congs.COND_CONG"`, `"Metis_rules.RESOLVE_1"`). Lemmas inside `NUM`, `DIMINDEX_CONV`,
  `HOL.NUM`, `HOL.RealSyntax`, `HOL.IntSyntax` live in those namespaces.
* Arithmetic uses Lean `Nat`, `Int`, `Rat`; `mk_numeral`/`dest_numeral` use `Nat`, so
  `mk_small_numeral`/`dest_small_numeral` are the same. For division by zero, `INT_DIV_CONV` and
  `INT_REM_CONV` fail, leaving terms unchanged in `INT_REDUCE_CONV`/`INT_ARITH` (upstream raises
  uncaught `Division_by_zero`). `normalizer` rebuilds 38 theorems per run unless saved with
  `save_table`; `grobner` parameters form `RingParms`, progress only with `verbose`; `realarith` caches
  per call, reimplements OCaml hashing for identical steps.
* Characters are bytes (`Char` < 256); strings use UTF-8 bytes. Constructor-distinctness proofs use
  `distinct_groups` rows in the state. Upstream quirks are kept in `CHAR_EQ_CONV`, `SET_TAC`,
  `new_inductive_set`, `TARGET_REWRITE_TAC`, and `define` shares `the_pair_definitions`.

## Comparison and build

Tests (`test/*`) compare against a running upstream HOL Light: names (`names`), parser/printer
(`syntax`), rules/tactics (`tactics`), rewriting/inductive definitions (`simp`), arithmetic statements
(`arith`, `calc`, `real`, `int`), SMT (`smt`), implicational rewriting (`impconv`), inductive types
(`ind`), lists (`lists`), sets (`sets`), iteration (`iterate`), definitions (`define`), and
METIS/leanCoP/nanoCoP (`metis`, `thecops`). They check statements, conversions, failures and search
statistics as detailed in each directory. See the README for the full command list.

Build: `lake build` compiles `HOL`, `Tests` and `Examples`; `lake build HOL` builds the library;
for one export module use e.g. `lake build HOL.Library.Export.Lists`. `lake env lean FILE` runs in the
interpreter; `lake lean FILE` uses compiled code (`precompileModules = true` in `lakefile.toml`).
`HOL/Library/Core.lean` runs `loadDefine` during the build, and the `HOL/Library/Export` modules
translate theorems to Lean.
