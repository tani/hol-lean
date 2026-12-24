import HOL.Mathlib.FiniteDomains
import HOL.Mathlib.FiniteFold
import HOL.Frontend.Commands

namespace HOL.Mathlib
open Classical
open _root_.Set (ofPred)
variable {α β : Type}
section
variable [Nonempty α]

-- A relation need not admit a least element, or even be acyclic. Use the
-- same Hilbert choices as HOL, including the fallback when no minimum exists.
noncomputable def firstIndex (r : α → α → Prop) (s : _root_.Set α) : α :=
  if ∃ i ∈ s, ∀ j, r j i ∧ j ∈ s → j = i then
    epsilon fun i => i ∈ s ∧ ∀ j, r j i ∧ j ∈ s → j = i
  else epsilon fun i => i ∈ s

theorem firstIndex_mem (r : α → α → Prop) {s : _root_.Set α} (h : s.Nonempty) :
    firstIndex r s ∈ s := by
  unfold firstIndex
  split
  · next he => exact (epsilon_spec he).1
  · exact epsilon_spec h

-- A predecessor set may contain the index itself. Select from all indices
-- with no other predecessor, falling back to the whole support on cycles.
local macro "pickIndex" r:term:max s:term:max : term =>
  `(if h : {i ∈ $s | {j | $r j i} ∩ $s ⊆ {i}}.Nonempty then h.some else epsilon ($s).Mem)

theorem firstIndex_eq (r : α → α → Prop) :
    firstIndex r = fun s => pickIndex r s := by
  funext s
  let m := {i ∈ s | {j | r j i} ∩ s ⊆ {i}}
  have hp : (fun i => i ∈ s ∧ ∀ j, r j i ∧ j ∈ s → j = i) = m.Mem := by
    funext i
    simp only [m, _root_.Set.subset_singleton_iff, _root_.Set.mem_inter_iff, _root_.Set.mem_ofPred_eq]
  unfold firstIndex
  rw [hp]
  change (if m.Nonempty then epsilon m.Mem else epsilon s.Mem) =
    if h : m.Nonempty then h.some else epsilon s.Mem
  by_cases h : m.Nonempty
  · rw [ite_eq_left h, dite_eq_left h]
    -- Membership alone would not identify the tie break. `some` and
    -- `epsilon` use the very same indefinite description on a nonempty set.
    unfold epsilon strongIndefiniteDescription
    rw [dite_eq_left (show Exists m.Mem from h)]
    rfl
  · rw [ite_eq_right h, dite_eq_right h]

/-- Take the successive choices from the remaining supports. `ncard` is zero
on infinite sets, so these contribute no terms without a finiteness test. -/
noncomputable def orderedElems (r : α → α → Prop) (s : _root_.Set α) : List α :=
  (List.iterate (fun t => t \ {firstIndex r t}) s s.ncard).map (firstIndex r)

theorem orderedElems_iterate (r : α → α → Prop) (s : _root_.Set α) :
    orderedElems r s =
      (List.iterate (fun t => t \ {pickIndex r t}) s s.ncard).map (fun t => pickIndex r t) := by
  rw [orderedElems, firstIndex_eq]

private theorem orderedElems_step (r : α → α → Prop) (s : _root_.Set α) :
    orderedElems r s =
      if s.Finite ∧ s.Nonempty then
        firstIndex r s :: orderedElems r (s \ {firstIndex r s})
      else [] := by
  unfold orderedElems
  split
  · next h =>
    rw [_root_.Set.ncard_sdiff_singleton_of_mem (firstIndex_mem r h.2)]
    have hp := (_root_.Set.ncard_pos h.1).mpr h.2
    cases he : s.ncard with
    | zero => simp [he] at hp
    | succ n => rfl
  · next h =>
    have hz : s.ncard = 0 := by
      by_cases hs : s.Finite
      · exact Nat.eq_zero_of_not_pos fun hp => h ⟨hs, (_root_.Set.ncard_pos hs).mp hp⟩
      · exact _root_.Set.Infinite.ncard hs
    rw [hz]
    rfl

@[hol_native] theorem orderedElems_sort (r : α → α → Prop) [DecidableRel r]
    [IsTrans α r] [Std.Antisymm r] [Std.Total r] (s : Finset α) :
    orderedElems r ↑s = s.sort r := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rw [orderedElems_step]
    by_cases hs : s.Nonempty
    · rw [ite_eq_left ⟨s.finite_toSet, Finset.coe_nonempty.mpr hs⟩]
      have he : ∃ i ∈ (s : _root_.Set α), ∀ j, r j i ∧ j ∈ (s : _root_.Set α) → j = i := by
        let : _root_.LE α := ⟨r⟩
        let : IsTrans α (fun a b => r b a) := ⟨fun _ _ _ h k => _root_.trans k h⟩
        obtain ⟨i, hi, hmin⟩ := Finset.exists_minimal hs
        exact ⟨i, hi, fun j hj => Std.Antisymm.antisymm j i hj.1 (hmin hj.2 hj.1)⟩
      let i := firstIndex r ↑s
      have hi : i ∈ s ∧ ∀ j, r j i ∧ j ∈ s → j = i := by
        unfold i firstIndex
        rw [ite_eq_left he]
        exact epsilon_spec he
      have least : ∀ j ∈ s.erase i, r i j := by
        intro j hj
        obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hj
        exact (Std.Total.total (r := r) i j).resolve_right fun h => ne (hi.2 j ⟨h, mem⟩)
      rw [← Finset.coe_erase, ih _ (Finset.erase_ssubset hi.1),
        ← Finset.sort_insert r least (Finset.notMem_erase _ _), Finset.insert_erase hi.1]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp

-- HOL ignores the diagonal when choosing a minimum. This lets a strict
-- order use the same Finset.sort as its reflexive counterpart.
@[hol_native] theorem orderedElems_lt [LinearOrder α] (s : _root_.Set α) :
    orderedElems (· < ·) s = orderedElems (· ≤ ·) s := by
  have first (t : _root_.Set α) : firstIndex (· < ·) t = firstIndex (· ≤ ·) t := by
    have he (i : α) :
        (∀ j, j < i ∧ j ∈ t → j = i) = (∀ j, j ≤ i ∧ j ∈ t → j = i) := by
      simp only [le_iff_lt_or_eq]
      grind
    simp only [firstIndex, he]
  rw [orderedElems, orderedElems, funext first]

@[hol_guarded] theorem orderedElems_of_infinite (r : α → α → Prop) {s : _root_.Set α}
    (hs : s.Infinite) : orderedElems r s = [] := by
  rw [orderedElems, hs.ncard]
  rfl

section
variable (r : α → α → Prop) [DecidableRel r] [IsTrans α r] [Std.Antisymm r] [Std.Total r]

@[hol_guarded] theorem orderedElems_sort_of_finite {s : _root_.Set α} (hs : s.Finite) :
    orderedElems r s = hs.toFinset.sort r := by
  simpa only [hs.coe_toFinset] using orderedElems_sort r hs.toFinset

@[hol_native_final] theorem orderedElems_sort_set (s : _root_.Set α) :
    orderedElems r s = if h : s.Finite then h.toFinset.sort r else [] := by
  split
  · exact orderedElems_sort_of_finite r ‹_›
  · exact orderedElems_of_infinite r ‹_›
end

-- Even a cyclic relation enumerates the support exactly once. Only a
-- permutation-invariant consumer may forget which indices HOL selected.
theorem orderedElems_perm (r : α → α → Prop) {s : _root_.Set α} (hs : s.Finite) :
    (orderedElems r s).Perm hs.toFinset.toList := by
  suffices ∀ t : Finset α, (orderedElems r ↑t).Perm t.toList by
    simpa only [hs.coe_toFinset] using this hs.toFinset
  intro t
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rw [orderedElems_step]
    by_cases ht : t.Nonempty
    · have h := Finset.coe_nonempty.mpr ht
      have hi : firstIndex r ↑t ∈ t := firstIndex_mem r h
      rw [ite_eq_left ⟨t.finite_toSet, h⟩, ← Finset.coe_erase]
      refine ((ih _ (Finset.erase_ssubset hi)).cons _).trans ?_
      simpa only [Finset.insert_erase hi] using
        (Finset.toList_insert (Finset.notMem_erase (firstIndex r ↑t) t)).symm
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
      simp

/-- The list in an unrestricted ordered fold enumerates every active index
exactly once, even if the predecessor relation has cycles. -/
theorem iterate_erase_perm (r : α → α → Prop) {s : _root_.Set α} (hs : s.Finite) :
    ((List.iterate (fun t => t \ {pickIndex r t}) s s.ncard).map (fun t => pickIndex r t)).Perm
      hs.toFinset.toList := by
  rw [← orderedElems_iterate]
  exact orderedElems_perm r hs

/-- If the off-diagonal relation is well-founded on the active indices, the
list is a linear extension: no later index is a predecessor of an earlier one. -/
theorem iterate_erase_pairwise (r : α → α → Prop) {s : _root_.Set α}
    (hr : s.WellFoundedOn (fun i j => r i j ∧ i ≠ j)) :
    ((List.iterate (fun t => t \ {pickIndex r t}) s s.ncard).map (fun t => pickIndex r t)).Pairwise
      (fun i j => ¬r j i) := by
  rw [← orderedElems_iterate, orderedElems_step]
  by_cases h : s.Finite ∧ s.Nonempty
  · rw [ite_eq_left h]
    let i := firstIndex r s
    have hi : {j | r j i} ∩ s ⊆ {i} := by
      obtain ⟨a, ha, hmin⟩ := (_root_.Set.wellFoundedOn_iff.mp hr).has_min s h.2
      have hm : {k ∈ s | {j | r j k} ∩ s ⊆ {k}}.Nonempty :=
        ⟨a, ha, fun j hj => by
          by_contra ne
          exact hmin j hj.2 ⟨⟨hj.1, ne⟩, hj.2, ha⟩⟩
      simp only [i, firstIndex_eq, dite_eq_left hm]
      exact hm.some_mem.2
    refine List.pairwise_cons.mpr ⟨?_, ?_⟩
    · intro j hj hji
      have hj' := (orderedElems_perm r (h.1.sdiff (t := {i}))).mem_iff.mp hj
      rw [Finset.mem_toList, _root_.Set.Finite.mem_toFinset] at hj'
      exact hj'.2 (hi ⟨hji, hj'.1⟩)
    · rw [orderedElems_iterate]
      exact iterate_erase_pairwise r (hr.subset _root_.Set.sdiff_subset)
  · rw [ite_eq_right h]
    exact .nil
termination_by s.ncard
decreasing_by
  exact _root_.Set.ncard_lt_ncard (_root_.Set.sdiff_singleton_ssubset.mpr (firstIndex_mem r h.2)) h.1

@[hol_guarded] theorem orderedElems_foldr_perm (r : α → α → Prop) {s : _root_.Set α}
    (g : α → β → β) (b : β)
    (hp : ∀ l m : List α, l.Nodup → l.Perm m → l.foldr g b = m.foldr g b) (hs : s.Finite) :
    (orderedElems r s).foldr g b = hs.toFinset.toList.foldr g b :=
  (hp _ _ hs.toFinset.nodup_toList (orderedElems_perm r hs).symm).symm

-- Commutation is needed only between *distinct active* indices. This is
-- enough for ordered iteration, not for the global choice defining ITSET.
@[hol_guarded] theorem orderedElems_noncommFoldr (r : α → α → Prop) {s : _root_.Set α}
    (g : α → β → β) (b : β) (hs : s.Finite)
    (hc : s.Pairwise fun i j => ∀ a, g i (g j a) = g j (g i a)) :
    (orderedElems r s).foldr g b =
      hs.toFinset.val.noncommFoldr g
        (fun _ hi _ hj => hc (hs.mem_toFinset.mp hi) (hs.mem_toFinset.mp hj)) b := by
  have e : (↑(orderedElems r s) : Multiset α) = hs.toFinset.val :=
    (Multiset.coe_eq_coe.mpr (orderedElems_perm r hs)).trans (Finset.coe_toList _)
  generalize_proofs comm
  generalize hs.toFinset.val = m at e comm ⊢
  subst m
  exact (Multiset.noncommFoldr_coe ..).symm

@[hol_guarded] theorem orderedElems_foldr (r : α → α → Prop) {s : _root_.Set α}
    (f : α → β → β) (b : β) (hf : LeftCommutative f) (hs : s.Finite) :
    (orderedElems r s).foldr f b = hs.toFinset.toList.foldr f b :=
  (orderedElems_perm r hs).foldr_eq b

-- Commuting updates can forget even a cyclic order; an infinite active
-- domain still returns the seed. No identity or associativity is required.
@[hol_guarded low] theorem orderedElems_foldr_total (r : α → α → Prop) (s : _root_.Set α)
    (g : α → β → β) (b : β) (hc : LeftCommutative g) :
    (orderedElems r s).foldr g b =
      if h : s.Finite then h.toFinset.toList.foldr g b else b := by
  split
  · exact orderedElems_foldr _ _ _ hc ‹_›
  · rw [orderedElems_of_infinite r ‹_›, List.foldr_nil]

@[hol_guarded] theorem orderedElems_foldr_op (r : α → α → Prop) (s : _root_.Set α)
    (op : β → β → β) (f : α → β) (b : β) (hc : LeftCommutative op) :
    (orderedElems r s).foldr (fun i a => op (f i) a) b =
      if h : s.Finite then h.toFinset.toList.foldr (fun i a => op (f i) a) b else b :=
  orderedElems_foldr_total r s _ b ⟨fun i j => hc.left_comm (f i) (f j)⟩

@[hol_guarded] theorem orderedElems_foldr_comp (r : α → α → Prop) (s : _root_.Set α)
    (op : β → β → β) (f : α → β) (b : β) (hc : LeftCommutative (op ∘ f)) :
    (orderedElems r s).foldr (fun i a => op (f i) a) b =
      if h : s.Finite then h.toFinset.toList.foldr (op ∘ f) b else b :=
  orderedElems_foldr_total r s (op ∘ f) b hc

-- Keep the finite-support product distinct from finprod itself: this is
-- precisely the two sides of the HOL theorem ITERATO_ITERATE.
@[to_additive]
theorem orderedElems_prod [CommMonoid β] (r : α → α → Prop) (s : _root_.Set α) (f : α → β) :
    ((orderedElems r s).map f).prod = if h : s.Finite then h.toFinset.prod f else 1 := by
  split
  · rename_i h
    exact ((orderedElems_perm r h).map f).prod_eq.trans (Finset.prod_map_toList _ _)
  · rw [orderedElems_of_infinite r ‹_›, List.map_nil, List.prod_nil]

@[to_additive (attr := hol_native)]
theorem orderedElems_prod_finset [CommMonoid β] (r : α → α → Prop) (s : Finset α) (f : α → β) :
    ((orderedElems r ↑s).map f).prod = s.prod f := by
  rw [orderedElems_prod, dite_eq_left s.finite_toSet, Finset.finite_toSet_toFinset]

-- Consume the permutation-invariant fold before exposing the list iteration.
-- Otherwise prefer sorting whenever the relation has the requisite instances.
run_meta
  Lean.Meta.addSimpTheorem Export.nativeFinalExt ``orderedElems_iterate
    (post := true) (inv := false) .global (eval_prio low)
  for th in [``orderedElems_prod, ``orderedElems_sum] do
    Lean.Meta.addSimpTheorem Export.nativeFinalExt th (post := false) (inv := false)
      .global (eval_prio default)

hol_export iterato as iterato_spec

variable [Nonempty β]

private theorem iterato_fold (d : _root_.Set β) (b : β) (op : β → β → β) (r : α → α → Prop)
    (s : _root_.Set α) (f : α → β) :
    Const.iterato (pred d) b op r (pred s) f =
      (orderedElems r {i | i ∈ s ∧ f i ∈ d \ {b}}).foldr (fun i a => op (f i) a) b := by
  let t := {i | i ∈ s ∧ f i ∈ d \ {b}}
  let i := firstIndex r t
  have eq := iterato_spec d b op r s f
  have assoc (x : α) (p q : Prop) : (x ∈ s ∧ p ∧ q) ↔ ((x ∈ s ∧ p) ∧ q) := and_assoc.symm
  simp only [insert_empty_eq, assoc] at eq
  change Const.iterato (pred d) b op r (pred s) f =
    (if t.Finite ∧ t.Nonempty then op (f i)
      (Const.iterato (pred d) b op r (pred {j | j ∈ s \ {i} ∧ f j ∈ d \ {b}}) f) else b) at eq
  rw [eq, orderedElems_step]
  by_cases h : t.Finite ∧ t.Nonempty
  · rw [ite_eq_left h, ite_eq_left h, List.foldr_cons,
      iterato_fold d b op r {j | j ∈ s \ {i} ∧ f j ∈ d \ {b}} f]
    have ht : {x | x ∈ {j | j ∈ s \ {i} ∧ f j ∈ d \ {b}} ∧ f x ∈ d \ {b}} = t \ {i} := by
      ext x
      simp only [t, _root_.Set.mem_sdiff, _root_.Set.mem_ofPred_eq]
      tauto
    rw [ht]
  · rw [ite_eq_right h, ite_eq_right h, List.foldr_nil]
termination_by {i | i ∈ s ∧ f i ∈ d \ {b}}.ncard
decreasing_by
  apply _root_.Set.ncard_lt_ncard _ h.1
  refine ⟨fun _ hx => ⟨hx.1.1.1, hx.2⟩, fun hs => ?_⟩
  exact (hs (firstIndex_mem r h.2)).1.1.2 rfl

@[hol_native] theorem native_iterato (d : β → Prop) (b : β) (op : β → β → β) (r : α → α → Prop)
    (s : α → Prop) (f : α → β) :
    Const.iterato d b op r s f =
      (orderedElems r (ofPred s ∩ f ⁻¹' (ofPred d \ {b}))).foldr
        (fun i a => op (f i) a) b := iterato_fold _ _ _ _ _ _

-- Reverse the entire fold before `ncard` is lowered to guarded HOL CARD.
theorem iterato_of_list (d : _root_.Set β) (b : β) (op : β → β → β) (r : α → α → Prop)
    (s : _root_.Set α) (f : α → β) :
    ((List.iterate (fun t => t \ {pickIndex r t}) (s ∩ f ⁻¹' (d \ {b}))
        (s ∩ f ⁻¹' (d \ {b})).ncard).map (fun t => pickIndex r t)).foldr
        (fun i a => op (f i) a) b = Const.iterato (pred d) b op r (pred s) f := by
  rw [← orderedElems_iterate]
  exact (iterato_fold d b op r s f).symm

run_meta
  Lean.Meta.addSimpTheorem Export.holLightSimpExt ``iterato_of_list
    (post := false) (inv := false) .global (eval_prio default)

omit [Nonempty β] in
@[hol_native] theorem orderedElems_filter (r : α → α → Prop) (s : Finset α)
    (f : α → β) (d : _root_.Set β) (b : β) :
    orderedElems r (↑s ∩ f ⁻¹' (d \ {b})) =
      orderedElems r ↑(s.filter fun i => f i ∈ d \ {b}) := by
  rw [Finset.coe_filter]
  rfl

-- In particular, the support of multiplication or addition is already a
-- Mathlib set rather than a preimage of the HOL domain.
@[hol_native low] theorem orderedElems_inter (r : α → α → Prop) (s : Finset α)
    (t : _root_.Set α) :
    orderedElems r (↑s ∩ t) = orderedElems r ↑(s.filter (· ∈ t)) := by
  rw [Finset.coe_filter]
  rfl

@[hol_guarded low] theorem orderedElems_inter_of_finite (r : α → α → Prop)
    {s : _root_.Set α} (t : _root_.Set α) (hs : s.Finite) :
    orderedElems r (s ∩ t) = orderedElems r ↑(hs.toFinset.filter (· ∈ t)) := by
  rw [← orderedElems_inter, hs.coe_toFinset]

-- Extensional form exposes both folds even when the HOL theorem equates
-- functions on sets rather than their values.
@[hol_native] theorem iterato_ext (d : β → Prop) (b : β) (op : β → β → β) (r : α → α → Prop)
    (F : (α → Prop) → (α → β) → β) : (Const.iterato d b op r = F) =
      (∀ (s : _root_.Set α) f, Const.iterato d b op r (pred s) f = F (pred s) f) :=
  propext ⟨fun h _ _ => by rw [h], fun h => funext fun s => funext (h (ofPred s))⟩
end

@[hol_native] theorem forall_monoidal_rel (P : (β → β → β) → (α → α → Prop) → Prop) :
    (∀ op r, (∃ m : CommMonoid β, @Mul.mul β m.toMul = op) → P op r) =
      (∀ [CommMonoid β] r, P (fun x y => x * y) r) := by
  rw [← forall_monoidal (fun op => ∀ r, P op r)]
  exact propext ⟨fun h o m r => h o r m, fun h o r m => h o m r⟩

@[hol_native] theorem preimage_univ_sdiff (f : α → β) (b : β) :
    f ⁻¹' (_root_.Set.univ \ {b}) = {i | f i ≠ b} := by
  ext i
  simp

-- These are right folds even without commutativity or associativity.
@[hol_native] theorem foldr_map_prod [Mul β] [One β] (l : List α) (f : α → β) :
    l.foldr (fun i a => f i * a) 1 = (l.map f).prod := by
  rw [List.prod_eq_foldr, List.foldr_map]

@[hol_native] theorem foldr_map_sum [Add β] [Zero β] (l : List α) (f : α → β) :
    l.foldr (fun i a => f i + a) 0 = (l.map f).sum := by
  rw [List.sum_eq_foldr, List.foldr_map]

@[hol_native] theorem native_leftCommutative_all (f : α → β → β) :
    (∀ x y b, f x (f y b) = f y (f x b)) = LeftCommutative f :=
  propext ⟨fun h => ⟨h⟩, fun h => h.left_comm⟩

section
variable [Nonempty β]

@[hol_native low] theorem native_neutral (op : β → β → β) :
    Const.neutral op = epsilon (fun x => ∀ y, op x y = y ∧ op y x = y) := rfl

variable [Nonempty α]

/-- Unordered iteration retains HOL's recursive choice when no commutation
law is available. The candidate identity need not actually be an identity. -/
noncomputable def unorderedFold (op : β → β → β) (s : _root_.Set α) (f : α → β) : β :=
  let b := epsilon fun x => ∀ y, op x y = y ∧ op y x = y
  let t := s ∩ {x | f x ≠ b}
  if t.Finite then Const.ITSET (fun x a => op (f x) a) (pred t) b else b

@[hol_native low] theorem native_iterate (s : α → Prop) (op : β → β → β) (f : α → β) :
    Const.iterate op s f = unorderedFold op (ofPred s) f := by
  unfold Const.iterate Export.Cond unorderedFold
  rw [native_finite, native_support, ofPred_pred]
  rfl

@[hol_native] theorem itset_ite (f : α → β → β) (s : _root_.Set α)
    (b : β) [Decidable s.Finite] :
    (if s.Finite then Const.ITSET f (pred s) b else b) =
      if s.Finite then
        (epsilon fun g : (α → Prop) → β => ∀ l : List α, l.Nodup → g (· ∈ l) = l.foldr f b) (pred s)
      else b := by rw [itset_choice]
end

section
variable [Nonempty α] [Nonempty β]
variable (op : β → β → β) (s : _root_.Set α) (f : α → β)
local macro "unitOf" op:term:max : term => `(epsilon (fun x => ∀ y, $op x y = y ∧ $op y x = y))

@[hol_native_final] theorem total_unorderedFold :
    unorderedFold op s f =
      let b := unitOf op
      let t := s ∩ {i | f i ≠ b}
      let g := fun i a => op (f i) a
      if ht : t.Finite then
        if ∀ l m : List α, l.Nodup → l.Perm m → l.foldr g b = m.foldr g b then
          ht.toFinset.toList.foldr g b
        else (ofNonempty : (α → Prop) → β) (pred t)
      else b := by
  unfold unorderedFold
  dsimp only
  split
  · exact itset_of_finite _ _ _ ‹_›
  · rfl

-- It suffices that the updates commute on the image of f. No associativity
-- or identity law is needed; in particular we must keep filtering the support.
@[hol_guarded] theorem unorderedFold_foldr
    (hc : LeftCommutative (fun i a => op (f i) a)) :
    unorderedFold op s f =
      if h : (s ∩ {i | f i ≠ unitOf op}).Finite then
        h.toFinset.toList.foldr (fun i a => op (f i) a) (unitOf op)
      else unitOf op := by
  unfold unorderedFold
  dsimp only
  split
  · rename_i h
    rw [itset_fold _ _ _ hc h, ← Multiset.coe_foldr, Finset.coe_toList]
  · rfl

-- The guarded pass matches the premise without unfolding Function.comp.
@[hol_guarded] theorem unorderedFold_comp (hc : LeftCommutative (op ∘ f)) :
    unorderedFold op s f =
      if h : (s ∩ {i | f i ≠ unitOf op}).Finite then
        h.toFinset.toList.foldr (op ∘ f) (unitOf op)
      else unitOf op :=
  unorderedFold_foldr op s f hc

@[hol_guarded] theorem unorderedFold_of_leftCommutative (hc : LeftCommutative op) :
    unorderedFold op s f =
      if h : (s ∩ {i | f i ≠ unitOf op}).Finite then
        h.toFinset.toList.foldr (fun i a => op (f i) a) (unitOf op)
      else unitOf op :=
  unorderedFold_foldr op s f ⟨fun i j => hc.left_comm (f i) (f j)⟩

theorem unorderedFold_of_finite (hc : LeftCommutative (fun i a => op (f i) a))
    (hs : (s ∩ {i | f i ≠ unitOf op}).Finite) :
    unorderedFold op s f = hs.toFinset.toList.foldr (fun i a => op (f i) a) (unitOf op) := by
  rw [unorderedFold_foldr op s f hc, dite_eq_left hs]
end

-- Once commutation has exposed a list fold, use any certificate of
-- finiteness in the theorem, without requiring the entire domain to be finite.
@[hol_guarded] theorem foldr_of_finite {s : _root_.Set α} (g : α → β → β) (b : β) (hs : s.Finite) :
    (if h : s.Finite then h.toFinset.toList.foldr g b else b) =
      hs.toFinset.toList.foldr g b := dite_eq_left hs

@[hol_native] theorem foldr_of_finset (s : Finset α) (g : α → β → β) (b : β) :
    (if h : (s : _root_.Set α).Finite then h.toFinset.toList.foldr g b else b) =
      s.toList.foldr g b := by
  rw [dite_eq_left s.finite_toSet, Finset.finite_toSet_toFinset]

@[hol_guarded low] theorem foldr_inter_of_finite {s : _root_.Set α} (f : α → β)
    (g : α → β → β) (b : β) (hs : s.Finite) :
    (if h : (s ∩ {i | f i ≠ b}).Finite then h.toFinset.toList.foldr g b else b) =
      (hs.toFinset.filter fun i => f i ≠ b).toList.foldr g b := by
  rw [foldr_of_finite g b (hs.inter_of_left _)]
  congr 2
  ext i
  simp

@[hol_native] theorem foldr_inter_finset (s : Finset α) (f : α → β) (g : α → β → β) (b : β) :
    (if h : ((s : _root_.Set α) ∩ {i | f i ≠ b}).Finite then h.toFinset.toList.foldr g b else b) =
      (s.filter fun i => f i ≠ b).toList.foldr g b := by
  rw [foldr_inter_of_finite f g b s.finite_toSet]
  simp

theorem unorderedFold_finset [Nonempty α] [Nonempty β] (op : β → β → β) (s : Finset α)
    (f : α → β) (hc : LeftCommutative (fun i a => op (f i) a)) :
    let b := epsilon fun x => ∀ y, op x y = y ∧ op y x = y
    unorderedFold op ↑s f =
      (s.filter fun i => f i ≠ b).toList.foldr (fun i a => op (f i) a) b := by
  rw [unorderedFold_foldr op _ f hc, foldr_inter_finset]

-- A monoidal binder may only become a typeclass after its body is simplified.
-- Recover the usual identities and finite products/sums in that case too.
@[hol_native] theorem epsilon_mul [CommMonoid β] :
    epsilon (fun x : β => ∀ y, x * y = y ∧ y * x = y) = 1 := neutral_mul
@[hol_native] theorem epsilon_add [AddCommMonoid β] :
    epsilon (fun x : β => ∀ y, x + y = y ∧ y + x = y) = 0 := neutral_add

@[hol_native] theorem unorderedFold_mul [Nonempty α] [CommMonoid β] (s : _root_.Set α) (f : α → β) :
    unorderedFold (fun x y => x * y) s f = ∏ᶠ x ∈ s, f x := by
  rw [← ofPred_pred s, ← native_iterate, native_iterate_mul, native_product]
@[hol_native] theorem unorderedFold_add [Nonempty α] [AddCommMonoid β] (s : _root_.Set α) (f : α → β) :
    unorderedFold (fun x y => x + y) s f = ∑ᶠ x ∈ s, f x := by
  rw [← ofPred_pred s, ← native_iterate, native_iterate_add, native_sum]

-- A dependent Decidable instance can prevent simp from descending into an
-- ite guard. Simplify the support test itself, and transport both branches.
private theorem normalized_guard {γ : Sort u} (p q : Prop) [Decidable p] (a b : γ) (h : p = q) :
    (if p then a else b) = if q then a else b :=
  ite_congr h (fun _ => rfl) (fun _ => rfl)

open Lean Meta in
simproc_decl iterateGuard (ite _ _ _) := fun e => do
  let_expr ite t p d a b := e | return .continue
  unless p.containsConst (fun n => n == ``Set.Finite || n == ``Set.insert || n == ``Const.neutral) do
    return .continue
  let r ← Simp.simp p
  if r.expr == p then return .continue
  let h := mkApp7 (.const ``normalized_guard e.getAppFn.constLevels!) t p r.expr d a b (← r.getProof)
  return .visit { expr := (← inferType h).appArg!, proof? := some h }
attribute [hol_native_proc] iterateGuard

@[hol_native] theorem sdiff_insert_empty (s : _root_.Set α) (a : α) :
    s \ Insert.insert a ∅ = s \ {a} := by rw [insert_empty_eq]

@[hol_native] theorem finite_image_id (s : _root_.Set α) :
    ((fun x => x) '' s).Finite = s.Finite := by rw [_root_.Set.image_id']
@[hol_native] theorem nonempty_image_id (s : _root_.Set α) :
    ((fun x => x) '' s).Nonempty = s.Nonempty := by rw [_root_.Set.image_id']

end HOL.Mathlib
