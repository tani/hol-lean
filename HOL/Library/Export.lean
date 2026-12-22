import HOL.Library.Export.Lists
import HOL.Library.Export.Reals
import HOL.Frontend.Commands
/-
The theorems of `HOL/Library/Core.lean` up to `realarith.ml` as Lean theorems: `ADD_SYM` becomes
`HOL.Native.ADD_SYM (m n : Nat) : m + n = n + m`, and so on.  They are proved by the
translation of their HOL proofs, down to HOL Light's axioms and definitions, for which
`HOL/Export` has Lean proofs.  The translation is done in the modules of `HOL/Library/Export`.

Constants without a counterpart in Lean are defined there as `HOL.Const.«name»`.

The theorems of `real.ml`, `calc_rat.ml`, `int.ml`, `sets.ml`, `iterate.ml`, `cart.ml` and `define.ml` are left out for now: the
proofs by `REAL_ARITH` contain formulas so large that the translation of all of them takes more than 13 GB of
memory.  Single ones can be exported with `hol_export`.

Exports in later files, and the tactic `hol_light`, use the theorems translated here.
-/

/-- Addition is commutative: the theorem `ADD_SYM` of `arith.ml`, proved there from the axioms
of HOL Light, here about the natural numbers of Lean. -/
hol_export ADD_SYM as HOL.ADD_COMM
