import HOL.Mathlib.Bounds

namespace HOL.Mathlib
variable {s t : _root_.Set ℝ} (x y : ℝ)

@[hol_native] theorem sup_pair : sup (Insert.insert x (Insert.insert y ∅)) = sSup {x, y} := by
  rw [sup_insert _ (_root_.Set.finite_empty.insert _), insert_empty_eq]
@[hol_native] theorem inf_pair : inf (Insert.insert x (Insert.insert y ∅)) = sInf {x, y} := by
  rw [inf_insert _ (_root_.Set.finite_empty.insert _), insert_empty_eq]

@[hol_guarded] theorem sup_insert_cases [Decidable (s = ∅)] (hs : s.Finite) :
    (if s = ∅ then x else max x (sup s)) = (if s = ∅ then x else max x (sSup s)) := by
  split
  · rfl
  · rename_i h; rw [sup_finite hs (_root_.Set.ne_empty_iff_nonempty.mp h)]
@[hol_guarded] theorem inf_insert_cases [Decidable (s = ∅)] (hs : s.Finite) :
    (if s = ∅ then x else min x (inf s)) = (if s = ∅ then x else min x (sInf s)) := by
  split
  · rfl
  · rename_i h; rw [inf_finite hs (_root_.Set.ne_empty_iff_nonempty.mp h)]

@[hol_guarded] theorem sup_of_element (h : x ∈ s) (hb : y ∈ upperBounds s) : sup s = sSup s :=
  sup_eq_sSup ⟨x, h⟩ ⟨y, hb⟩
@[hol_guarded] theorem inf_of_element (h : x ∈ s) (hb : y ∈ lowerBounds s) : inf s = sInf s :=
  inf_eq_sInf ⟨x, h⟩ ⟨y, hb⟩

-- HOL and Mathlib need not choose the same default when there is no
-- extremum. For equal sets of bounds both sides use the same default
-- *within* each interpretation, which suffices for equality comparisons.
private theorem no_sup (h : ¬∃ x, IsLUB s x) : sSup s = 0 := by
  rw [Real.sSup_def, dite_eq_right (fun p => h ⟨_, isLUB_csSup p.1 p.2⟩)]
private theorem no_inf (h : ¬∃ x, IsGLB s x) : sInf s = 0 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact Real.sInf_empty
  · exact Real.sInf_of_not_bddBelow fun hb => h ⟨_, isGLB_csInf hs hb⟩

@[hol_guarded] theorem sup_compare (h : upperBounds s = upperBounds t) :
    (sup s = sup t) = (sSup s = sSup t) := by
  have he : IsLUB s = IsLUB t := by funext a; simp only [isLUB_iff_le_iff, h]
  by_cases hs : ∃ x, IsLUB s x
  · obtain ⟨a, ha⟩ := hs
    have hb : IsLUB t a := (congrFun he a).mp ha
    rw [sup_eq_sSup ha.nonempty ha.bddAbove, sup_eq_sSup hb.nonempty hb.bddAbove]
  · have ht : ¬∃ x, IsLUB t x := by rwa [← he]
    rw [no_sup hs, no_sup ht]
    exact propext (iff_of_true (congrArg Classical.epsilon he) rfl)

@[hol_guarded] theorem inf_compare (h : lowerBounds s = lowerBounds t) :
    (inf s = inf t) = (sInf s = sInf t) := by
  have he : IsGLB s = IsGLB t := by funext a; simp only [isGLB_iff_le_iff, h]
  by_cases hs : ∃ x, IsGLB s x
  · obtain ⟨a, ha⟩ := hs
    have hb : IsGLB t a := (congrFun he a).mp ha
    rw [inf_eq_sInf ha.nonempty ha.bddBelow, inf_eq_sInf hb.nonempty hb.bddBelow]
  · have ht : ¬∃ x, IsGLB t x := by rwa [← he]
    rw [no_inf hs, no_inf ht]
    exact propext (iff_of_true (congrArg Classical.epsilon he) rfl)

@[hol_native] theorem upper_eq :
    (∀ b, b ∈ upperBounds s ↔ b ∈ upperBounds t) = (upperBounds s = upperBounds t) :=
  propext _root_.Set.ext_iff.symm
@[hol_native] theorem lower_eq :
    (∀ b, b ∈ lowerBounds s ↔ b ∈ lowerBounds t) = (lowerBounds s = lowerBounds t) :=
  propext _root_.Set.ext_iff.symm

run_meta
  for thm in [``upper_eq, ``lower_eq] do
    Lean.Meta.addSimpTheorem Export.holLightSimpExt thm false true .global (eval_prio default)

@[hol_native] theorem sup_double_insert :
    (sup (Insert.insert y (Insert.insert x s)) = sup (Insert.insert (max x y) s)) =
      (sSup (Insert.insert y (Insert.insert x s)) = sSup (Insert.insert (max x y) s)) := by
  apply sup_compare
  ext b
  simp only [upperBounds_insert, _root_.Set.mem_inter_iff, _root_.Set.mem_Ici, max_le_iff]
  exact and_left_comm.trans and_assoc.symm
@[hol_native] theorem inf_double_insert :
    (inf (Insert.insert y (Insert.insert x s)) = inf (Insert.insert (min x y) s)) =
      (sInf (Insert.insert y (Insert.insert x s)) = sInf (Insert.insert (min x y) s)) := by
  apply inf_compare
  ext b
  simp only [lowerBounds_insert, _root_.Set.mem_inter_iff, _root_.Set.mem_Iic, le_min_iff]
  exact and_left_comm.trans and_assoc.symm

open Classical

-- On ℝ the set of least upper bounds (greatest lower bounds) is empty
-- outside the complete-lattice side conditions, so HOL selects ofNonempty.
@[hol_native_final] theorem total_sup (u : _root_.Set ℝ) :
    sup u = if u.Nonempty ∧ BddAbove u then sSup u else ofNonempty := by
  split
  · rename_i h; exact sup_eq_sSup h.1 h.2
  · rename_i h
    exact epsilon_empty (IsLUB u) (fun ⟨_, ha⟩ => h ⟨ha.nonempty, ha.bddAbove⟩)

@[hol_native_final] theorem total_inf (u : _root_.Set ℝ) :
    inf u = if u.Nonempty ∧ BddBelow u then sInf u else ofNonempty := by
  split
  · rename_i h; exact inf_eq_sInf h.1 h.2
  · rename_i h
    exact epsilon_empty (IsGLB u) (fun ⟨_, ha⟩ => h ⟨ha.nonempty, ha.bddBelow⟩)

-- Mathlib returns zero in both exceptional cases. Guard the reverse
-- translation as well, so a goal about sSup ∅ never asserts a HOL default.
theorem sSup_total (u : _root_.Set ℝ) :
    sSup u = Export.Cond (u.Nonempty ∧ BddAbove u) (Const.sup (pred u)) 0 := by
  unfold Export.Cond
  split
  · rename_i h; exact (sup_eq_sSup h.1 h.2).symm
  · rename_i h; exact no_sup fun ⟨_, ha⟩ => h ⟨ha.nonempty, ha.bddAbove⟩

theorem sInf_total (u : _root_.Set ℝ) :
    sInf u = Export.Cond (u.Nonempty ∧ BddBelow u) (Const.inf (pred u)) 0 := by
  unfold Export.Cond
  split
  · rename_i h; exact (inf_eq_sInf h.1 h.2).symm
  · rename_i h; exact no_inf fun ⟨_, ha⟩ => h ⟨ha.nonempty, ha.bddBelow⟩

run_meta
  for thm in [``total_sup, ``total_inf, ``sup_pair, ``inf_pair] do
    Lean.Meta.addSimpTheorem Export.holLightSimpExt thm false true .global (eval_prio default)
  for thm in [``sSup_total, ``sInf_total] do
    Lean.Meta.addSimpTheorem Export.holLightSimpExt thm true false .global (eval_prio low)

end HOL.Mathlib
