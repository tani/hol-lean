import HOL.Kernel.Thm
import Std.Data.TreeMap
/-
Data types for term nets (`nets.ml`) and for the rewriting conversions stored in them
(`simp.ml` of HOL Light, John Harrison; see its LICENSE).

Upstream keeps nets of conversions, i.e. of closures, in references.  The state
`HolState` may not contain functions, so here nets contain *descriptions* of conversions,
`Gconv`; `HOL/Proof/Simp.lean` interprets them.
-/
namespace HOL

/-- Ordering of keys of nets. -/
def netCmp (a b : String × Nat) : Ordering := (compare a.1 b.1).then (compare a.2 b.2)

/-- Term nets; see `HOL/Syntax/Nets.lean`. -/
inductive Net (α : Type) where
  | node (vnet : Option (Net α))
      (cnets : Std.TreeMap.Raw (String × Nat) (Net α) netCmp)
      (lcnets : Std.TreeMap.Raw (String × Nat) (Net α) netCmp)
      (lnets : Std.TreeMap.Raw Nat (Net α) compare)
      (tips : List α)

def empty_net {α : Type} : Net α := .node none {} {} {} []
instance {α : Type} : Inhabited (Net α) := ⟨empty_net⟩

/-- A theorem prepared for matching a part of it to many terms (`PART_MATCH`). -/
structure PreMatch where
  /-- as for `GEN_PART_MATCH` -/
  gen : Bool
  /-- the theorem, specialized with `SPEC_ALL` -/
  sth : Thm
  /-- the part of its conclusion that is matched -/
  pbod : Term
  /-- the free variables that may not be instantiated -/
  lconsts : List Term
  /-- for `GEN_PART_MATCH`, the free variables that do not occur in the part -/
  fvs : List Term

/-- Description of a conversion in a net. -/
inductive Gconv where
  /-- `REWR_CONV th` -/
  | rewr (th : PreMatch)
  /-- `ORDERED_REWR_CONV term_order th` -/
  | orderedRewr (th : PreMatch)
  /-- `IMP_REWR_CONV th` -/
  | impRewr (th : PreMatch)
  /-- `ORDERED_IMP_REWR_CONV term_order th` -/
  | orderedImpRewr (th : PreMatch)
  /-- the special case for a theorem `|- (\x. v x) = v` -/
  | eta (th : Thm)
  /-- a congruence rule with `n` antecedents -/
  | cong (n : Nat) (th : PreMatch)
  /-- one of the basic conversions, by name -/
  | named (name : String)
  /-- the same, only for a function applied to values (`extend_smt_values` of `smt.ml`) -/
  | valued (name : String)
  /-- the conversion at position `i` of the list kept along with the net -/
  | loc (i : Nat)

/-- Generalized conversion (conversion plus a priority); `gconv` upstream. -/
abbrev PGconv := Nat × Gconv

/-- A quantified formula or a lemma that the rule `SMT` instantiates (`smt.ml`). -/
structure SmtQuant where
  /-- variables to instantiate -/
  qvars : List Term
  /-- theorem with those free -/
  qthm : Thm
  /-- subterms usable as patterns -/
  qpats : List Term
  /-- variables used only as functions -/
  qfuns : List Term
  /-- can types be instantiated too? -/
  qpoly : Bool
  /-- try all terms in the last resort? -/
  qenum : Bool

/-- A type whose constructors are numbered by a function on it (`ind_types.ml`), from which
follows that they are distinct. -/
structure DistinctGroup where
  /-- the existence of the function, and perhaps of others: `|- ?evs. clauses` -/
  eth : Thm
  evs : List Term
  ty : Ty
  /-- the constructors applied to variables -/
  pats : Array Term
  /-- for each constructor `|- !xs. f (C xs) = i`, from the clauses as an assumption -/
  cths : Array Thm
  /-- constructors that are numerals, and their numbers -/
  nums : List (Term × Nat)
  /-- the numbers of the other constructors -/
  ctab : Std.TreeMap String Nat

/-- Ordering of the keys of `distinct_rows`. -/
def rowCmp (a b : Nat × Nat) : Ordering := (compare a.1 b.1).then (compare a.2 b.2)

/-- The distinctness theorem for a type (`distinctness_store` of `ind_types.ml`). -/
inductive Distinctness where
  | proved (th : Thm)
  /-- To be proved from the recursion theorem when it is asked for.  Types that were defined
  together have the same number `key`. -/
  | delayed (key : Nat) (rth : Thm)

end HOL
