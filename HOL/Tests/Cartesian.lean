import HOL.Library.Counterparts.Lemmas

namespace HOL.Tests.Cartesian

example : Vec.dim (Fin 3) = 3 := Vec.dim_fin 2

-- HOL uses the first component for an out-of-range index, not wraparound.
example :
    Vec.Seg.abs 3 (by decide) 0 = 0 ∧ Vec.Seg.abs 3 (by decide) 1 = 0 ∧
    Vec.Seg.abs 3 (by decide) 3 = 2 ∧ Vec.Seg.abs 3 (by decide) 5 = 0 := by
  simp [Vec.Seg.abs]

private theorem nat_univ_infinite : ¬ HOL.Set.Finite (@HOL.Set.univ Nat) := by
  intro ⟨l, hl⟩
  have bound : ∀ l : List Nat, ∃ n, ∀ x ∈ l, x < n := by
    intro l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons a l ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨max a n + 1, ?_⟩
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · omega
      · have := hn x hx
        omega
  obtain ⟨n, hn⟩ := bound l
  have := hn n (hl n trivial)
  omega

example : Vec.dim Nat = 1 := by
  show HOL.Export.Cond (HOL.Set.Finite (@HOL.Set.univ Nat)) _ 1 = 1
  rw [HOL.Export.Cond, ite_eq_right nat_univ_infinite]

end HOL.Tests.Cartesian
