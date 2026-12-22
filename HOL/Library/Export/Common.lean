import HOL.Library.Core
import HOL.Export.Export
import HOL.Frontend.State
/-
Export of the theorems of `HOL/Library/Core.lean` as Lean theorems, in groups, each in a module of its
own, so that users can import the part they need, and that the build needs less memory.

There are two kinds of modules.  Those of `HOL/Library/Counterparts` say which types and constants of Lean
the types and constants of HOL Light correspond to, and define Lean counterparts of the others.  They
form a chain, `Lists`, `Ints`, `Sets`, `Iterate`, `Cart`, and are small.  Those of
`HOL/Library/Export` have the theorems:

* `Arith`: the files up to `recspace.ml`; imported by all others;
* `Lists`: `ind_types.ml` and `lists.ml`; imports `Counterparts.Lists`, as do all that follow;
* `Reals`: `realax.ml`, `calc_int.ml`, `realarith.ml`;
* `Real`: `real.ml`, `calc_rat.ml`; imports `Reals`;
* `Ints`: `int.ml` up to `ARITH_TAC`; imports `Real` and `Counterparts.Ints`;
* `Divides`: the rest of `int.ml`, on divisibility; imports `Ints`;
* `Sets`: `sets.ml`; imports `Ints`, `Lists` and `Counterparts.Sets`;
* `Iterate`: `iterate.ml`; imports `Sets` and `Counterparts.Iterate`;
* `Cart`: `cart.ml` and `define.ml`; imports `Iterate` and `Counterparts.Cart`.

A theorem gets its name `HOL.Native.«NAME»` in the module of its group only.  If a group uses a theorem
of one that it does not import, it translates that again, with a private name.

To add a group, extend the table `groups`, and write a module that runs `exportGroup`.
-/
namespace HOL.Library
open Lean Meta Export

/-- Is this the name of an ML toplevel value?  Others, such as `TAUT.pth`, belong to a rule. -/
def isPublic (n : String) : Bool := n.all fun c => c.isAlphanum || c == '_' || c == '\''

/-- The groups after the first, with the modules that prove their theorems -/
def groups : List (String × List Name) := [
  ("lists", [`HOL.Proof.DefineTypeRaw, `HOL.Proof.Ind_types, `HOL.Proof.Lists]),
  ("reals", [`HOL.Proof.Realax, `HOL.Proof.Calc_int, `HOL.Proof.Realarith]),
  ("real", [`HOL.Proof.Real, `HOL.Proof.Calc_rat, `HOL.Proof.Smt_arith]),
  ("ints", [`HOL.Proof.Int]),
  ("divides", [`HOL.Proof.Int_divides, `HOL.Proof.Int_num]),
  ("sets", [`HOL.Proof.Sets, `HOL.Proof.Sets_card, `HOL.Proof.Sets_prod, `HOL.Proof.Sets_sup]),
  ("iterate", [`HOL.Proof.Iterate, `HOL.Proof.Iterate_nsum, `HOL.Proof.Iterate_sum]),
  ("cart", [`HOL.Proof.Cart, `HOL.Proof.Define])]

/-- The theorems of a group with their names; `""` is the first group. -/
def theoremsOf (group : String) : MetaM (List (String × Thm)) := do
  let env ← getEnv
  let st ← Frontend.getHol
  let fromModule (n : String) : Name :=
    ((env.getModuleIdxFor? (`HOL ++ Name.mkSimple n)).bind (env.header.moduleNames[·]?)).getD .anonymous
  let mut l := []
  for (n, th) in st.theorems do
    if isPublic n && (hyp th).isEmpty then
      let m := fromModule n
      if ((groups.find? (·.2.contains m)).map (·.1)).getD "" == group then
        l := (n, th) :: l
  return l.reverse

/-- Export the theorems of a group: `NAME` becomes `HOL.Native.«NAME»`.  The axioms they depend on are
checked in `HOL/Audit.lean`, for all groups at once; Lean stores them in the `.olean` files. -/
def exportGroup (group : String) : MetaM Unit := do
  let st ← Frontend.getHol
  let ths := (← theoremsOf group).map fun (n, th) => (th.store n, `HOL.Native ++ Name.mkSimple n)
  exportThms st.theory ths st.stored? (check := false)

/-- Define Lean counterparts of the types and constants declared before the constant or type `stop`, if
they have none; without `stop`, of all of them.  The others are checked. -/
def exportDeclsBefore (stop : String := "") : MetaM Unit := do
  let st ← Frontend.getHol
  exportDecls st.theory st.stored? (stop := stop)
  checkMaps st.theory st.stored? stop

end HOL.Library
