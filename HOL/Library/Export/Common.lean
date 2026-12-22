import HOL.Library.Core
import HOL.Export.Export
import HOL.Frontend.State
/-
Export of the theorems of `HOL/Library/Core.lean` as Lean theorems, in groups, each in a module of its
own, so that they are built in parallel and with less memory:

* `Arith.lean`: all types and constants, and the theorems up to `grobner.ml`;
* `Lists.lean`: `ind_types.ml` and `lists.ml`;
* `Reals.lean`: `realax.ml`, `calc_int.ml` and `realarith.ml`.

The last two import the first, but not each other.  No Lean theorem may be made in both of them; so the
first module also translates the lemmas of rules that more than one of the others use.

To add a group, extend the table `groups`, and write a module that runs `exportGroup`.
-/
namespace HOL.Library
open Lean Meta Export

/-- Is this the name of an ML toplevel value?  Others, such as `TAUT.pth`, belong to a rule. -/
def isPublic (n : String) : Bool := n.all fun c => c.isAlphanum || c == '_' || c == '\''

/-- The groups after the first, with the modules that prove their theorems.  A group uses only theorems
of the first group and its own. -/
def groups : List (String × List Name) := [
  ("lists", [`HOL.Proof.Recspace, `HOL.Proof.DefineTypeRaw, `HOL.Proof.Ind_types, `HOL.Proof.Lists]),
  ("reals", [`HOL.Proof.Realax, `HOL.Proof.Calc_int, `HOL.Proof.Realarith])]

/-- The modules whose theorems are not exported -/
def notExported : List Name :=
  [`HOL.Proof.Real, `HOL.Proof.Calc_rat, `HOL.Proof.Smt_arith,
   `HOL.Proof.Int, `HOL.Proof.Int_divides, `HOL.Proof.Int_num,
   `HOL.Proof.Sets, `HOL.Proof.Sets_card, `HOL.Proof.Sets_prod, `HOL.Proof.Sets_sup,
   `HOL.Proof.Iterate, `HOL.Proof.Iterate_nsum, `HOL.Proof.Iterate_sum,
   `HOL.Proof.Cart, `HOL.Proof.Define]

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
      if !notExported.contains m && ((groups.find? (·.2.contains m)).map (·.1)).getD "" == group then
        l := (n, th) :: l
  return l.reverse

/-- Add the stored theorems on which the theorems `todo` depend to `seen`. -/
partial def reach (stored : String → Option Thm) (todo : List String) (seen : Std.HashSet String) :
    Std.HashSet String :=
  match todo with
  | [] => seen
  | n :: todo =>
    if seen.contains n then reach stored todo seen else
    match stored n with
    | none => reach stored todo seen
    | some th => reach stored (storedNames (linearize th.prf) ++ todo) (seen.insert n)

/-- The stored theorems that more than one of the groups after the first use. -/
def sharedNames : MetaM (List String) := do
  let stored := (← Frontend.getHol).stored?
  let mut count : Std.TreeMap String Nat := {}
  for (g, _) in groups do
    for n in reach stored ((← theoremsOf g).map (·.1)) {} do
      count := count.insert n (count.getD n 0 + 1)
  return count.toList.filterMap fun (n, k) => if k > 1 then some n else none

/-- Export the theorems of a group: `NAME` becomes `HOL.Native.«NAME»`. -/
def exportGroup (group : String) : MetaM Unit := do
  let st ← Frontend.getHol
  let ths := (← theoremsOf group).map fun (n, th) => (th.store n, `HOL.Native ++ Name.mkSimple n)
  exportThms st.theory ths st.stored?

/-- Define Lean counterparts of all types and constants. -/
def exportAllDecls : MetaM Unit := do
  let st ← Frontend.getHol
  exportDecls st.theory st.stored?

/-- Translate the theorems `sharedNames`, as theorems `HOL.Theorem.«name»`. -/
def exportShared : MetaM Unit := do
  let st ← Frontend.getHol
  let l ← sharedNames
  runTrans st.theory st.stored? (fun n => st.stored? (tyWitnessName n)) `HOL.Theorem do
    l.forM trStored

end HOL.Library
