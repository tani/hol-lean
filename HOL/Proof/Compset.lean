import HOL.Kernel.Thm
import Std.Data.HashMap
/-
The data of the call-by-value reduction of terms in `Compute.lean`: this is the sections
"clauses.sml" of `compute.ml` of HOL Light (Alexey Solovyev 2018, translated from computeLib
of HOL4 by Bruno Barras 2000; see the LICENSE of HOL Light).

These types are defined here as the state of HOL Light contains sets of rewrites.  Hence
they hold no functions: conversions are given by names, as in `BasicConvs`, and where
upstream has references to the rewrites of constants there are numbers.
-/
namespace HOL.Compute

/-- The arguments on the left-hand side of a rewrite -/
inductive Pattern where
  | pvar (i : Nat)
  | papp (head : Term) (args : List Pattern)
deriving Inhabited

/-- An alternative representation of terms, with all information needed:
- they are real de Bruijn terms, so that abstraction destruction is in constant time;
- application is n-ary, the outermost argument first (the head never is an application);
- the names of variables are forgotten;
- constants are tagged with the set of rewrites that apply to them, by its number in the
  `Compset`: `none` for a constant that had none when the term was translated for reduction. -/
inductive DTerm where
  | bv (i : Nat)
  | fv
  | cst (c : Term) (id : Option Nat)
  | app (head : DTerm) (args : List DTerm)
  | abs (body : DTerm)
deriving Inhabited

structure Rewrite where
  /-- constant which the rule applies to -/
  cst : Term
  /-- patterns = constant args in lhs of thm -/
  lhs : List Pattern
  /-- number of distinct pat vars in lhs -/
  npv : Nat
  rhs : DTerm
  /-- thm we use for rewriting -/
  thm : Thm

inductive Action where
  | rewrite (rws : List Rewrite)
  /-- a conversion, by its name in `BasicConvs` -/
  | conv (name : String)

/-- The rewrites for a constant, by the number of arguments -/
inductive Db where
  | endDb
  | try_ (hcst : Term) (rws : Action) (tail : Db)
  | needArg (tail : Db)
deriving Inhabited

/-- A term in the course of reduction.  `clos` denotes a delayed substitution (closure).
`const` denotes an applied constant: the head constant, the list of its arguments (both the
term and its abstract representation, the last one first), the set of rewrites that still
have a chance to be used, i.e. those with a lhs wider than the number of applied args, and the
argument of `set_skip`.  `neutr` is a slight improvement of `const` with an empty list of
rewrites, so that arguments of a variable are immediately strongly reduced. -/
inductive Fterm where
  | const (head : Term) (args : List (Term × Fterm)) (rws : Db) (skip : Option Nat)
  | neutr
  | clos (env : List Fterm) (term : DTerm)
deriving Inhabited

/-- A set of rewrites: the numbers of the constants, by name, and for each number the
rewrites and the argument of `set_skip`.  (A constant that is removed by `scrub_const` and
added again gets another number, and rewrites from before then continue to use the old one,
as upstream with its references.) -/
structure Compset where
  names : Std.HashMap String Nat := {}
  dbs : Array (Db × Option Nat) := #[]
deriving Inhabited

end HOL.Compute
