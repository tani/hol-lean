import HOL.Mathlib.Real
import HOL.Library.Counterparts.Lemmas

namespace HOL.Mathlib
variable {α : Type}

/-- HOL drops terms with value zero before enumerating the support. -/
private theorem sum_support {β : Type} [AddCommMonoid β] (s : Finset α) (f : α → β) :
    s.sum f = ((Set.elems fun x => x ∈ s ∧ f x ≠ 0).map f).sum := by
  classical
  have h : Set.Finite (fun x => x ∈ s ∧ f x ≠ 0) :=
    ⟨s.toList, fun _ hx => Finset.mem_toList.mpr hx.1⟩
  obtain ⟨nd, mem⟩ := Set.elems_spec h
  rw [← List.sum_toFinset f nd]
  have eq : (Set.elems fun x => x ∈ s ∧ f x ≠ 0).toFinset = s.filter (fun x => f x ≠ 0) := by
    ext x
    rw [List.mem_toFinset, mem, Finset.mem_filter]
  rw [eq, Finset.sum_filter_ne_zero]

@[hol_light_simp] theorem nsum (s : Finset α) (f : α → ℕ) :
    s.sum f = Set.nsum (fun x => x ∈ s) f := sum_support s f

@[hol_light_simp] theorem isum (s : Finset α) (f : α → ℤ) :
    s.sum f = Set.isum (fun x => x ∈ s) f := sum_support s f

@[hol_light_simp] theorem real_sum [Nonempty α] (s : Finset α) (f : α → ℝ) :
    s.sum f = HOL.Const.sum (fun x => x ∈ s) f := by
  classical
  have h : (fun x => x ∈ s) = (fun x => x ∈ s.toList) :=
    funext fun _ => propext Finset.mem_toList.symm
  rw [h, Set.sum_mem s.nodup_toList]
  have eq : s.sum f = (s.toList.map f).sum := by
    rw [← List.sum_toFinset f s.nodup_toList, Finset.toList_toFinset]
  rw [eq, List.sum, List.foldr_map]

end HOL.Mathlib
