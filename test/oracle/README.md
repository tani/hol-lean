# Comparison with the OCaml kernel

`run.sh HOL_LIGHT_DIR [ROUNDS [SEED]]` tests the functions of
`HOL/Spec/Syntax.lean` against `fusion.ml` of an upstream HOL Light checkout, on
random inputs. It needs `ocamlc` 4.14 (Ubuntu: `apt-get install ocaml-nox`), but
neither camlp5 nor a built HOL Light. The default, 2000 rounds (about 35000
cases), takes about half a minute. The exit status is 0 if everything agrees.

## How it works

* `extract.sh` cuts the needed definitions out of upstream's `lib.ml` and
  `fusion.ml` (up to `term_union`), without the module signature. The code is
  unchanged, except that `(f o g)` is expanded since it needs camlp5.
* `gen.ml` generates well-typed terms and substitutions from few names (`x`,
  `x'`, `x''`, `y`, `y'`) and few types, runs the upstream functions, and writes
  one case per line: operation, inputs and results as s-expressions.
* `Check.lean` reads the cases, evaluates the Lean definitions and compares.
  Results must be identical, not merely α-equivalent. The run also fails if the
  interesting situations (several renamings in one call, ...) did not occur.

| upstream | Lean | comparison |
|---|---|---|
| `type_subst` | `Ty.subst` | equal |
| `type_of` | `Term.typeOf` | equal |
| `frees`, `type_vars_in_term` | `Term.frees`, `Term.tyvars` | equal as sets |
| `vfree_in` | `Term.freeIn` | equal |
| `variant [t] v` | `Term.variant` | equal |
| `variant vs v` | `Term.instAux.freshFor` | equal |
| `safe_mk_eq` | `Term.mkEq` | equal |
| `vsubst` | `Term.vsubst` | equal, see below |
| `inst` | `Term.inst` | equal; never `.clash` |
| `alphaorder s t = 0` | `Term.Alpha` | equal, through a checker proved correct in `Check.lean` |

## Sharing

Upstream uses physical equality (`==`) as a shortcut, so `type_subst`, `vsubst`,
`inst` and `alphaorder` are run twice: on inputs without any sharing, and on
inputs in which all equal subterms are shared.

There is one situation in which upstream's result depends on this. If a
substitution has a repeated key, and its first entry for that key is trivial,
as in

    vsubst [x,x; y,x] (\y. g y x)

then `x` is replaced by `x`. If this is physically the same `x`, then `s' == s`
holds and the abstraction is returned unchanged. Otherwise the capture test,
which looks at all entries, finds the unused entry `y,x`, and the result is
`\y'. g y' x`. The two results are α-equivalent.

`Term.vsubst` always returns what upstream returns without sharing. For distinct
keys it returns what upstream returns in both runs. The test checks this, checks
α-equivalence in the remaining cases, and checks that upstream's result on fully
shared inputs is the one of `vsubstShared` in `Check.lean`, which has the
additional test `if s' = s then .abs x ty s`.
