import HOL.Mathlib.FiniteFold
import HOL.Mathlib.SetOps
import HOL.Frontend.Commands

namespace HOL.Mathlib
open Classical
variable {α β : Type} [Nonempty α] [Nonempty β]

hol_export FINREC as finrec_spec

-- FINREC records a possible evaluation order. There is no commutativity
-- assumption here, so replacing this witness by Finset.toList is unsound.
@[hol_native] theorem native_finrec (f : α → β → β) (b : β) (p : α → Prop) (a : β) (n : ℕ) :
    Const.FINREC f b p a n = (∃ l : List α, l.Nodup ∧ l.length = n ∧
      (l.toFinset : _root_.Set α) = _root_.Set.ofPred p ∧ l.foldr f b = a) := by
  suffices ∀ s : _root_.Set α, Const.FINREC f b s.Mem a n ↔
      ∃ l : List α, l.Nodup ∧ l.length = n ∧ (l.toFinset : _root_.Set α) = s ∧ l.foldr f b = a from
    propext (this (_root_.Set.ofPred p))
  induction n generalizing a with
  | zero =>
    intro s
    rw [(finrec_spec a b f 0 s).1]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨[], by simp⟩
    · rintro ⟨l, _, hl, rfl, rfl⟩
      simp [List.length_eq_zero_iff.mp hl]
  | succ n ih =>
    intro s
    rw [(finrec_spec a b f n s).2]
    constructor
    · rintro ⟨x, c, hx, hc, rfl⟩
      obtain ⟨l, nd, hl, hs, rfl⟩ := (ih c _).mp hc
      have hxl : x ∉ l := by
        intro h
        have h' : x ∈ (l.toFinset : _root_.Set α) := List.mem_toFinset.mpr h
        rw [hs] at h'
        exact h'.2 rfl
      refine ⟨x :: l, List.nodup_cons.mpr ⟨hxl, nd⟩, by rw [List.length_cons, hl], ?_, rfl⟩
      rw [List.toFinset_cons, Finset.coe_insert, hs, _root_.Set.insert_sdiff_singleton,
        _root_.Set.insert_eq_of_mem hx]
    · rintro ⟨_ | ⟨x, l⟩, nd, hl, rfl, rfl⟩
      · contradiction
      rw [List.toFinset_cons, Finset.coe_insert]
      have h := List.nodup_cons.mp nd
      refine ⟨x, l.foldr f b, _root_.Set.mem_insert _ _, (ih _ _).mpr ?_, rfl⟩
      refine ⟨l, h.2, Nat.succ.inj hl, ?_, rfl⟩
      ext y
      by_cases e : y = x
      · simp [e, h.1]
      · simp [e]

@[hol_light_simp] theorem finrec (f : α → β → β) (b a : β) (s : _root_.Set α) (n : ℕ) :
    (∃ l : List α, l.Nodup ∧ l.length = n ∧ (l.toFinset : _root_.Set α) = s ∧ l.foldr f b = a) =
      Const.FINREC f b (pred s) a n := (native_finrec f b _ a n).symm

-- Observations invariant under permutation may use Mathlib's enumeration;
-- the list returned by HOL itself need not be in this order.
variable {s : _root_.Set α}
@[hol_guarded] theorem list_length (hs : s.Finite) :
    (listOfSet s).length = hs.toFinset.toList.length := (listOfSet_perm hs).length_eq
@[hol_guarded] theorem list_mem (x : α) (hs : s.Finite) :
    (x ∈ listOfSet s) = (x ∈ hs.toFinset.toList) := propext (listOfSet_perm hs).mem_iff
@[hol_guarded] theorem list_set (hs : s.Finite) :
    (listOfSet s).toFinset = hs.toFinset := listOfSet_toFinset hs

@[hol_native] theorem list_empty : listOfSet (∅ : _root_.Set α) = (∅ : Finset α).toList := by
  simpa using listOfSet_perm (α := α) _root_.Set.finite_empty
@[hol_native] theorem list_singleton (x : α) :
    listOfSet (Insert.insert x ∅) = ({x} : Finset α).toList := by
  rw [insert_empty_eq]
  simpa using listOfSet_perm (_root_.Set.finite_singleton x)

-- Finset.image is introduced by the finite-domain pass before card_index
-- can see the Set.image. Either equality already implies that s is finite.
@[hol_native] theorem card_finset_index (s : _root_.Set α) (f : ℕ → α) (m : ℕ) :
    (s = ↑((Finset.Icc m (card s)).image f)) = (s = ↑((Finset.Icc m s.ncard).image f)) := by
  rw [Finset.coe_image, Finset.coe_image, card_index]

-- Use the defining predicate, not merely a permutation of the chosen list:
-- even with a fixed finite set, two different valid enumerations can differ.
@[hol_native_final] theorem total_listOfSet (t : _root_.Set α) :
    listOfSet t = epsilon (fun l : List α => l.Nodup ∧ (l.toFinset : _root_.Set α) = t) := by
  change epsilon (fun l : List α => (fun x => x ∈ l) = pred t ∧ l.length = card t) = _
  congr 1
  funext l
  rw [eq_pred, ← List.coe_toFinset]
  apply propext
  constructor
  · rintro ⟨rfl, h⟩
    rw [card_finset] at h
    refine ⟨List.dedup_eq_self.mp ((List.dedup_sublist l).eq_of_length ?_), rfl⟩
    rw [h, ← List.toFinset_dedup, List.toFinset_card_of_nodup (List.nodup_dedup _)]
  · rintro ⟨nd, rfl⟩
    exact ⟨rfl, by rw [card_finset, List.toFinset_card_of_nodup nd]⟩

end HOL.Mathlib
