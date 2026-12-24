import HOL.Mathlib.Representations

namespace HOL.Mathlib

-- A classical decision on a HOL condition does not reduce like Lean's
-- decision on the translated condition. In particular this matters when
-- an exported theorem is applied directly to a goal with a numeric `if`.
private theorem decide_ite {α : Sort u} (p : Prop) (d d' : Decidable p) (x y : α) :
    @ite α p d x y = @ite α p d' x y := by rw [Subsingleton.elim d d']
private theorem decide_dite {α : Sort u} (p : Prop) (d d' : Decidable p)
    (x : p → α) (y : ¬p → α) :
    @dite α p d x y = @dite α p d' x y := by rw [Subsingleton.elim d d']

open Lean Meta in
private def normalizeDecision (thm : Name) (e : Expr) : SimpM Simp.Step := do
  let #[α, p, d, x, y] := e.getAppArgs | return .continue
  let_expr Classical.propDecidable q := d | return .continue
  if p != q then
    unless ← withTransparency .default (isDefEq p q) do return .continue
  let d' := (← synthInstance? (mkApp (mkConst ``Decidable) p)).getD (mkApp d.appFn! p)
  if d == d' then return .continue
  let proof := mkApp6 (.const thm e.getAppFn.constLevels!) α p d d' x y
  return .visit { expr := mkApp5 e.getAppFn α p d' x y, proof? := some proof }

simproc_decl normalizeTest (ite _ _ _) := normalizeDecision ``decide_ite
simproc_decl normalizeDependentTest (dite _ _ _) := normalizeDecision ``decide_dite
attribute [hol_native_proc] normalizeTest normalizeDependentTest

open Classical
variable {α β : Type} [Nonempty α] [Nonempty β]

-- In the interpretation of HOL choice an empty fibre uses the supplied
-- Nonempty proof. It need not use the Inhabited default (even on ℕ).
theorem epsilon_empty (p : α → Prop) (h : ¬∃ x, p x) : epsilon p = ofNonempty := by
  unfold epsilon strongIndefiniteDescription
  rw [dite_eq_right h]
  rfl

@[hol_native_final] theorem total_minimal (p : ℕ → Prop) :
    Const.minimal p = if h : ∃ n, p n then Nat.find h else ofNonempty := by
  split
  · exact minimal_eq_find p ‹_›
  · rename_i h
    exact epsilon_empty (fun n => p n ∧ ∀ m < n, ¬p m) (fun ⟨n, hn, _⟩ => h ⟨n, hn⟩)

@[hol_native] theorem nat_least (p : ℕ → Prop) (n : ℕ) :
    (p n ∧ ∀ m < n, ¬p m) ↔ IsLeast {i | p i} n :=
  ⟨fun ⟨hn, h⟩ => ⟨hn, fun _ hm => le_of_not_gt fun lt => h _ lt hm⟩,
    fun h => ⟨h.1, fun _ lt hm => (not_le_of_gt lt) (h.2 hm)⟩⟩

@[hol_native] theorem nat_greatest (p : ℕ → Prop) (n : ℕ) :
    (p n ∧ ∀ m, p m → m ≤ n) ↔ IsGreatest {i | p i} n :=
  ⟨fun ⟨hn, h⟩ => ⟨hn, fun _ => h _⟩, fun h => ⟨h.1, fun _ hm => h.2 hm⟩⟩

@[hol_native] theorem nat_bounded (p : ℕ → Prop) :
    ((∃ i, p i) ∧ ∃ n, ∀ m, p m → m ≤ n) ↔ {i | p i}.Nonempty ∧ BddAbove {i | p i} :=
  and_congr Iff.rfl (exists_congr fun _ => ⟨fun h _ => h _, fun h _ hm => h hm⟩)

run_meta
  for thm in [``nat_least, ``nat_greatest, ``nat_bounded] do
    Lean.Meta.addSimpTheorem Export.holLightSimpExt thm false true .global (eval_prio default)

@[hol_native_final] theorem total_gabs (p : α → Prop) :
    Const.GABS p = if h : ∃ x, p x then h.choose else ofNonempty := by
  change epsilon p = _
  unfold epsilon strongIndefiniteDescription
  split <;> rfl

@[hol_native] theorem native_falsity : Const._FALSITY_ = False := rfl

-- The partially applied constants also occur as values, not just redexes.
-- A relational match requires uniqueness, whereas branch priority only
-- requires existence. In particular, an ambiguous first branch still wins.
@[hol_native_final] theorem match_operator :
    @Const._MATCH α _ β _ = fun x (r : α → β → Prop) =>
      if ∃! y, r x y then epsilon (r x) else ofNonempty := by
  funext x r
  rw [native_match, epsilon_empty (fun _ : β => False) (by simp)]

@[hol_native_final] theorem function_operator :
    @Const._FUNCTION α _ β _ = Function.swap (@Const._MATCH α _ β _) := rfl

@[hol_native_final] theorem seq_operator :
    @Const._SEQPATTERN α _ β _ = fun (r s : α → β → Prop) =>
      {x | ∃ y, r x y}.piecewise r s := by
  funext r s x
  simp only [native_seqPattern]
  by_cases h : ∃ y, r x y
  · rw [ite_eq_left h, _root_.Set.piecewise_eq_of_mem _ _ _ h]
  · rw [ite_eq_right h, _root_.Set.piecewise_eq_of_notMem _ _ _ h]

@[hol_native_final] theorem unguarded_operator : Const._UNGUARDED_PATTERN = And := rfl
@[hol_native_final] theorem guarded_operator :
    Const._GUARDED_PATTERN = fun p g => And p ∘ And g := rfl

end HOL.Mathlib
