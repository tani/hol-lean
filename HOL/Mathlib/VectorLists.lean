import HOL.Mathlib.Cart
import HOL.Mathlib.ListTotal

namespace HOL.Mathlib
open Vec ListTotal
variable {A N : Type} [Nonempty A] [Nonempty N]

-- A window uses the available prefix and only as much of the continuation
-- as is needed. Index the continuation relative to the end of the list.
local notation "window" n:max l:max d:max =>
  (List.take n l ++ List.map d (List.range (n - List.length l)))

omit [Nonempty A] in
private theorem window_length (n : ℕ) (l : List A) (d : ℕ → A) :
    (window n l d).length = n := by
  simp only [List.length_append, List.length_take, List.length_map, List.length_range]
  omega

omit [Nonempty A] in
private theorem window_index {n : ℕ} (l : List A) (d : ℕ → A) (i : Fin n) :
    (window n l d)[i.val]'(by rw [window_length]; exact i.isLt) =
      l.getD i.val (d (i.val - l.length)) := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i.val < l.length
  · rw [List.getElem_append_left (by simp [h]), List.getElem_take, List.getElem?_eq_getElem h]
    rfl
  · have e : l.length ≤ i.val := Nat.le_of_not_gt h
    rw [List.getElem_append_right (List.length_take_le' _ _ |>.trans e),
      List.getElem_map, List.getElem_range, List.length_take, min_eq_right (e.trans i.isLt.le),
      List.getElem?_eq_none e]
    rfl

/-- For short inputs the actual continuation is the sequence of HOL
    exceptions. It is not in general a constant, or a fresh choice per call. -/
theorem ofFn_vector_total (l : List A) :
    List.ofFn (Const.vector l : Fin (dim N) → A) = window (dim N) l overflow := by
  rw [native_vector]
  apply List.ext_getElem (by rw [List.length_ofFn, window_length])
  intro i hi _
  rw [List.getElem_ofFn]
  exact (ListTotal.el i l).trans (window_index (n := dim N) l overflow ⟨i, by simpa using hi⟩).symm

-- Each continuation is realized by an actual input of length `dim N`.
-- Conversely the exceptional continuation recovers the equation for every
-- original input, including the empty list.
theorem vector_window :
    (∀ l : List A, (Const.vector l : Fin (dim N) → A) = Const.lambda (fun i => Const.EL (i - 1) l)) =
    (∀ (l : List A) (d : ℕ → A),
      List.ofFn (fun i : Fin (dim N) => l.getD i.val (d (i.val - l.length))) =
        window (dim N) l d) := by
  apply propext
  constructor
  · intro h l d
    have len := window_length (dim N) l d
    have e := ofFn_vector (N := N) _ len.ge
    rw [List.take_of_length_le len.le, h, native_lambda] at e
    refine Eq.trans (congrArg List.ofFn ?_) e
    funext i
    rw [Nat.add_sub_cancel, EL_eq_getElem (by rw [len]; exact i.isLt)]
    exact (window_index l d i).symm
  · intro h l
    apply List.ofFn_injective
    rw [ofFn_vector_total, ← h, native_lambda]
    simp only [Nat.add_sub_cancel, ListTotal.el]

theorem vector_windows :
    (∀ (N : Type) [Nonempty N] (l : List A),
      (Const.vector l : Fin (dim N) → A) = Const.lambda (fun i => Const.EL (i - 1) l)) =
    (∀ {n : ℕ} [NeZero n] (l : List A) (d : ℕ → A),
      List.ofFn (fun i : Fin n => l.getD i.val (d (i.val - l.length))) = window n l d) := by
  simp only [vector_window]
  exact forallDim fun n _ => ∀ (l : List A) (d : ℕ → A),
    List.ofFn (fun i : Fin n => l.getD i.val (d (i.val - l.length))) = window n l d

theorem hol_vector_window {n : ℕ} [NeZero n] :
    (∀ (l : List A) (d : ℕ → A),
      List.ofFn (fun i : Fin n => l.getD i.val (d (i.val - l.length))) = window n l d) =
    (∀ l : List A, (Const.vector l : Fin (dim (Fin n)) → A) =
      Const.lambda (fun i => Const.EL (i - 1) l)) := by
  rw [vector_window, dim_fin]

run_meta
  Lean.Meta.addSimpTheorem Export.nativeExt ``vector_windows false false .global (eval_prio high)
  Lean.Meta.addSimpTheorem Export.holLightSimpExt ``hol_vector_window false false .global (eval_prio high)

end HOL.Mathlib
