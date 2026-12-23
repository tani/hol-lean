import HOL.Proof.Monad
/-
Whether a phrase changed the state of HOL Light in anything but theorems, which decides
if the module can be imported together with others (`HOL/Frontend/State.lean`).
-/
namespace HOL

instance : BEq Thm := ⟨Thm.equals⟩
deriving instance BEq for PreMatch
deriving instance BEq for Gconv
instance : BEq PGconv := inferInstanceAs (BEq (Nat × Gconv))

/-- Structural equality of nets. -/
partial def Net.same {α : Type} [BEq α] : Net α → Net α → Bool
  | .node v c l b t, .node v' c' l' b' t' =>
    let opt := match v, v' with
      | none, none => true
      | some a, some b => a.same b
      | _, _ => false
    let list {κ : Type} [BEq κ] (a b : List (κ × Net α)) : Bool :=
      a.length == b.length && (a.zip b).all fun (x, y) => x.1 == y.1 && x.2.same y.2
    opt && t == t' && list c.toList c'.toList && list l.toList l'.toList && list b.toList b'.toList
instance {α : Type} [BEq α] : BEq (Net α) := ⟨Net.same⟩

instance {β : Type} [BEq β] : BEq (Std.TreeMap String β) := ⟨fun a b => a.toList == b.toList⟩
/-- Theories are compared by their declarations. -/
instance : BEq Theory := ⟨fun a b => a.size == b.size && (a.isSuffix b).decide⟩

instance {β : Type} [BEq β] : BEq (Std.TreeMap (Nat × Nat) β rowCmp) := ⟨fun a b => a.toList == b.toList⟩

deriving instance BEq for SmtQuant
deriving instance BEq for DistinctGroup
deriving instance BEq for Distinctness
deriving instance BEq for IntSyntax
deriving instance BEq for SmtArithType
deriving instance BEq for SmtArith
/-- a cache -/
instance : BEq SmtMemo := ⟨fun _ _ => true⟩
instance : BEq ThmTable := ⟨fun a b => a.ths == b.ths⟩

namespace Compute
/-! Sets of rewrites: the theorem of a rewrite determines the rest of it. -/
instance : BEq Rewrite := ⟨fun a b => a.thm == b.thm⟩
deriving instance BEq for Action
deriving instance BEq for Db
instance : BEq Compset := ⟨fun a b => a.names.size == b.names.size && a.dbs == b.dbs &&
  a.names.toList.all fun (s, i) => b.names[s]? == some i⟩
end Compute

deriving instance BEq for HolState

/-- The states agree except for theorems, messages, caches and the counters for new names.  All
other fields are compared, also those added to `HolState` in the future. -/
def HolState.sameButTheorems (old new : HolState) : Bool :=
  old == { new with
    theorems := old.theorems, messages := old.messages, failed_goal := old.failed_goal
    gcounter := old.gcounter, tyv_num := old.tyv_num, next_metavar := old.next_metavar
    inferences := old.inferences, search_limited := old.search_limited, sat_stats := old.sat_stats, smt_branches := old.smt_branches
    metis_generator := old.metis_generator, metis_clause_id := old.metis_clause_id
    distinct_rows := old.distinct_rows, distinctness_cache := old.distinctness_cache
    smt_constructors := old.smt_constructors }

end HOL
