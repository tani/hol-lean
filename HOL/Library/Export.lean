import HOL.Library.Counterparts.Lemmas
import HOL.Library.Export.Divides
import HOL.Frontend.Commands
/-
All theorems of `HOL/Library/Core.lean` as Lean theorems: `ADD_SYM` becomes
`HOL.Native.ADD_SYM (m n : Nat) : m + n = n + m`, and so on.  They are proved by the
translation of their HOL proofs, down to HOL Light's axioms and definitions, for which
`HOL/Export` and `HOL/Library/Counterparts` have Lean proofs.  The translation is done in the modules of
`HOL/Library/Export`; import single ones of them if you need a part only, see
`HOL/Library/Export/Common.lean`.

Constants without a counterpart in Lean are defined as `HOL.Const.«name»`, and types as
`HOL.Types.«name»`; the most important ones are the real numbers with their operations.

Exports in later files, and the tactic `hol_light`, use the theorems translated here.
-/

/-- Addition is commutative: the theorem `ADD_SYM` of `arith.ml`, proved there from the axioms
of HOL Light, here about the natural numbers of Lean. -/
hol_export ADD_SYM as HOL.ADD_COMM
