import HOL.Library.Counterparts.Sets
import HOL.Mathlib.Imports

namespace HOL.Mathlib
variable {α : Type}

/-- Expose a Mathlib set as the predicate used by the HOL exporter. -/
def pred (s : _root_.Set α) : α → Prop := fun x => x ∈ s

@[hol_light_simp] theorem mem (s : _root_.Set α) (x : α) : (x ∈ s) = pred s x := rfl
@[hol_light_simp] theorem set_eq (s t : _root_.Set α) : (s = t) = (pred s = pred t) :=
  propext ⟨congrArg pred, fun h => _root_.Set.ext fun x => Iff.of_eq (congrFun h x)⟩
@[hol_light_simp] theorem subset (s t : _root_.Set α) : (s ⊆ t) = Set.Subset (pred s) (pred t) := rfl
@[hol_light_simp] theorem union (s t : _root_.Set α) : pred (s ∪ t) = Set.union (pred s) (pred t) := rfl
@[hol_light_simp] theorem inter (s t : _root_.Set α) : pred (s ∩ t) = Set.inter (pred s) (pred t) := rfl
@[hol_light_simp] theorem diff (s t : _root_.Set α) : pred (s \ t) = Set.diff (pred s) (pred t) := rfl
@[hol_light_simp] theorem empty : pred (∅ : _root_.Set α) = Set.empty := rfl
@[hol_light_simp] theorem univ : pred (_root_.Set.univ : _root_.Set α) = Set.univ := rfl
@[hol_light_simp] theorem finite (s : _root_.Set α) : s.Finite = Set.Finite (pred s) := by
  apply propext
  constructor
  · intro h
    exact ⟨h.toFinset.toList, fun x hx => Finset.mem_toList.mpr (h.mem_toFinset.mpr hx)⟩
  · rintro ⟨l, h⟩
    exact l.finite_toSet.subset fun x hx => h x hx

end HOL.Mathlib
