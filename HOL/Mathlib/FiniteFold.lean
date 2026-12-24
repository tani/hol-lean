import HOL.Mathlib.Card
import HOL.Mathlib.Guarded

namespace HOL.Mathlib
variable {α β : Type} (f : α → β → β)

-- Distinct arguments suffice in HOL: interchanging two equal ones is trivial.
@[hol_native] theorem native_leftCommutative :
    (∀ x y b, ¬x = y → f x (f y b) = f y (f x b)) = LeftCommutative f := by
  apply propext
  constructor
  · intro h
    refine ⟨fun x y b => ?_⟩
    by_cases e : x = y
    · rw [e]
    · exact h x y b e
  · exact fun h x y b _ => h.left_comm x y b

@[hol_light_simp] theorem leftCommutative :
    LeftCommutative f = (∀ x y b, ¬x = y → f x (f y b) = f y (f x b)) :=
  (native_leftCommutative f).symm

variable [Nonempty α] [Nonempty β] (s : _root_.Set α) (b : β)

-- No order is canonical. This also justifies using another enumeration
-- without identifying HOL's choice of a list with Finset.toList.
theorem itset_list (hf : LeftCommutative f) (l : List α) (nd : l.Nodup) :
    Const.ITSET f (· ∈ l) b = l.foldr f b :=
  (Set.itset_unique hf.left_comm b ⟨l, fun _ h => h⟩).trans ((Set.elems_mem nd).foldr_eq b)

-- Under left commutativity the enumeration itself is immaterial. Work
-- directly on the underlying multiset; no DecidableEq is needed for a fold.
@[hol_guarded] theorem itset_fold (hf : LeftCommutative f) (hs : s.Finite) :
    Const.ITSET f (pred s) b = hs.toFinset.val.foldr f b := by
  have h : pred s = (· ∈ hs.toFinset.toList) :=
    funext fun _ => propext (hs.mem_toFinset.symm.trans Finset.mem_toList.symm)
  rw [h, itset_list f b hf _ hs.toFinset.nodup_toList, ← Multiset.coe_foldr, Finset.coe_toList]

@[hol_light_simp] theorem fold_itset [hf : LeftCommutative f] (t : Finset α) :
    t.val.foldr f b = Const.ITSET f (pred (t : _root_.Set α)) b := by
  rw [itset_fold f _ b hf t.finite_toSet, Finset.finite_toSet_toFinset]

@[hol_light_simp] theorem fold_zero_itset [hf : LeftCommutative f] :
    (0 : Multiset α).foldr f b = Const.ITSET f (pred ∅) b := by
  simpa only [Finset.empty_val, Finset.coe_empty] using fold_itset f b (∅ : Finset α)

@[hol_guarded] theorem itset_empty (hf : LeftCommutative f) :
    Const.ITSET f (pred ∅) b = (0 : Multiset α).foldr f b := by
  rw [itset_fold f _ b hf _root_.Set.finite_empty, _root_.Set.Finite.toFinset_empty]
  rfl

open Classical in
@[hol_guarded] theorem itset_insert (x : α) (hf : LeftCommutative f) (hs : s.Finite) :
    Const.ITSET f (pred (Insert.insert x s)) b = (Insert.insert x hs.toFinset).val.foldr f b := by
  rw [itset_fold f _ b hf (hs.insert x), _root_.Set.Finite.toFinset_insert]

open Classical in
@[hol_guarded] theorem itset_delete (x : α) (hf : LeftCommutative f) (hs : s.Finite) :
    Const.ITSET f (pred (s \ {x})) b = (hs.toFinset.erase x).val.foldr f b := by
  have h : (hs.sdiff (t := {x})).toFinset = hs.toFinset.erase x := by
    ext y
    simp only [_root_.Set.Finite.mem_toFinset, _root_.Set.mem_sdiff, _root_.Set.mem_singleton_iff,
      Finset.mem_erase, and_comm]
  rw [itset_fold f _ b hf hs.sdiff, h]

open Classical

-- Characterize the entire fibre of the choice, not just its values at
-- finite sets. In particular we must not transport epsilon along the
-- equivalence between predicates and sets.
omit [Nonempty α] [Nonempty β] in
private theorem rec_iff_lists (g : (α → Prop) → β) :
    (g (pred ∅) = b ∧ ∀ x (t : _root_.Set α), t.Finite →
      g (pred (Insert.insert x t)) = if x ∈ t then g (pred t) else f x (g (pred t))) ↔
    ∀ l : List α, l.Nodup → g (· ∈ l) = l.foldr f b := by
  have hnil : pred (∅ : _root_.Set α) = (· ∈ ([] : List α)) := by
    funext x
    exact propext ⟨False.elim, List.not_mem_nil⟩
  rw [hnil]
  constructor
  · rintro ⟨h0, step⟩ l nd
    induction l with
    | nil => exact h0
    | cons x l ih =>
      obtain ⟨hx, hl⟩ := List.nodup_cons.mp nd
      have he : (· ∈ x :: l) = pred (Insert.insert x {y | y ∈ l}) :=
        funext fun _ => propext List.mem_cons
      rw [he, step x _ (List.finite_toSet l), ite_eq_right (show x ∉ {y | y ∈ l} from hx),
        List.foldr_cons]
      exact congrArg (f x) (ih hl)
  · intro h
    refine ⟨h [] List.nodup_nil, fun x t ht => ?_⟩
    by_cases hx : x ∈ t
    · rw [_root_.Set.insert_eq_of_mem hx, ite_eq_left hx]
    let l := ht.toFinset.toList
    have hl : ∀ y, y ∈ l ↔ y ∈ t := fun _ => Finset.mem_toList.trans ht.mem_toFinset
    have he : pred (Insert.insert x t) = (· ∈ x :: l) := by
      funext y
      exact propext (List.mem_cons.trans (or_congr_right (hl y))).symm
    rw [ite_eq_right hx, he, h _ (List.nodup_cons.mpr ⟨mt (hl x).mp hx, ht.toFinset.nodup_toList⟩),
      List.foldr_cons, show pred t = (· ∈ l) from funext fun y => propext (hl y).symm,
      h l ht.toFinset.nodup_toList]

theorem itset_choice (f : α → β → β) (p : α → Prop) (b : β) :
    Const.ITSET f p b =
      (epsilon fun g : (α → Prop) → β => ∀ l : List α, l.Nodup → g (· ∈ l) = l.foldr f b) p := by
  simp only [← rec_iff_lists, Const.ITSET, Export.All, Export.Imp, Export.Cond, native_finite,
    native_insert, native_mem, native_empty, forall_set, pred_ofPred]
  rfl

-- Quantify over finite sets rather than predicates with a finiteness
-- assumption. `cons` carries freshness, avoiding both a test and a branch.
-- The chosen function itself still has the original predicate domain.
omit [Nonempty α] [Nonempty β] in
theorem rec_iff_finset (g : (α → Prop) → β) :
    (g (pred ∅) = b ∧ ∀ x (t : _root_.Set α), t.Finite →
      g (pred (Insert.insert x t)) = if x ∈ t then g (pred t) else f x (g (pred t))) ↔
    (g (· ∈ (∅ : Finset α)) = b ∧ ∀ x (t : Finset α) (hx : x ∉ t),
      g (· ∈ t.cons x hx) = f x (g (· ∈ t))) := by
  have cons (x : α) (t : Finset α) (hx : x ∉ t) :
      (· ∈ t.cons x hx) = pred (Insert.insert x (t : _root_.Set α)) :=
    funext fun _ => propext Finset.mem_cons
  have empty : (· ∈ (∅ : Finset α)) = pred (∅ : _root_.Set α) :=
    funext fun _ => propext ⟨Finset.notMem_empty _, False.elim⟩
  simp only [empty, cons]
  refine and_congr_right fun _ => ⟨fun step x t hx => ?_, fun step x t ht => ?_⟩
  · rw [step x _ t.finite_toSet, ite_eq_right (show x ∉ (t : _root_.Set α) from hx)]
    rfl
  · by_cases hx : x ∈ t
    · rw [_root_.Set.insert_eq_of_mem hx, ite_eq_left hx]
    rw [ite_eq_right hx]
    have h := step x ht.toFinset (mt ht.mem_toFinset.mp hx)
    change g (pred (Insert.insert x (ht.toFinset : _root_.Set α))) =
      f x (g (pred (ht.toFinset : _root_.Set α))) at h
    rwa [ht.coe_toFinset] at h

omit [Nonempty α] in
@[hol_native] theorem recursion_choice :
    (epsilon fun g : (α → Prop) → β => g (pred ∅) = b ∧ ∀ x (t : _root_.Set α), t.Finite →
      g (pred (Insert.insert x t)) = if x ∈ t then g (pred t) else f x (g (pred t))) =
    (epsilon fun g : (α → Prop) → β => g (· ∈ (∅ : Finset α)) = b ∧
      ∀ x (t : Finset α) (hx : x ∉ t), g (· ∈ t.cons x hx) = f x (g (· ∈ t))) :=
  congrArg epsilon (funext fun g => propext (rec_iff_finset f b g))

-- The exact solvability test depends on the seed. Global left commutativity
-- is sufficient but not necessary. On failure HOL chooses a *function*, not
-- an arbitrary element of β.
theorem itset_of_finite (hs : s.Finite) :
    Const.ITSET f (pred s) b =
      if ∀ l m : List α, l.Nodup → l.Perm m → l.foldr f b = m.foldr f b then
        hs.toFinset.toList.foldr f b
      else (ofNonempty : (α → Prop) → β) (pred s) := by
  rw [itset_choice]
  split
  · rename_i h
    have ex : ∃ g : (α → Prop) → β, ∀ l : List α, l.Nodup → g (· ∈ l) = l.foldr f b := by
      refine ⟨fun p => if hp : (_root_.Set.ofPred p).Finite then hp.toFinset.toList.foldr f b else b,
        fun l nd => ?_⟩
      have hl : (_root_.Set.ofPred (· ∈ l)).Finite := List.finite_toSet l
      dsimp only
      rw [dite_eq_left hl]
      refine (h l _ nd ?_).symm
      exact (List.perm_ext_iff_of_nodup nd hl.toFinset.nodup_toList).mpr fun _ =>
        (Finset.mem_toList.trans hl.mem_toFinset).symm
    rw [show pred s = (· ∈ hs.toFinset.toList) from
      funext fun _ => propext (hs.mem_toFinset.symm.trans Finset.mem_toList.symm)]
    exact epsilon_spec ex _ hs.toFinset.nodup_toList
  · rename_i h
    rw [epsilon_empty]
    rintro ⟨g, hg⟩
    apply h
    intro l m nd perm
    rw [← hg l nd, ← hg m (perm.nodup nd), show (· ∈ l) = (· ∈ m) from
      funext fun _ => propext perm.mem_iff]

@[hol_native_final] theorem total_itset (p : α → Prop) :
    Const.ITSET f p b =
      if hs : (_root_.Set.ofPred p).Finite then
        if ∀ l m : List α, l.Nodup → l.Perm m → l.foldr f b = m.foldr f b then
          hs.toFinset.toList.foldr f b
        else (ofNonempty : (α → Prop) → β) p
      else (epsilon fun g : (α → Prop) → β => ∀ l : List α, l.Nodup → g (· ∈ l) = l.foldr f b) p := by
  split
  · exact itset_of_finite f _ b ‹_›
  · exact itset_choice f p b

@[hol_native_final] theorem total_card :
    card s = if s.Finite then s.ncard else
      (epsilon fun g : (α → Prop) → ℕ => ∀ t : Finset α, g (· ∈ t) = t.card) (pred s) := by
  split
  · exact card_eq_ncard ‹_›
  rw [show card s = Const.ITSET (fun _ n => n + 1) (pred s) 0 from rfl, itset_choice]
  apply congrFun _ (pred s)
  apply congrArg epsilon
  funext g
  simp only [List.foldr_add_const, one_mul, zero_add]
  apply propext
  constructor
  · intro h t
    simpa only [Finset.mem_toList, Finset.length_toList] using h t.toList t.nodup_toList
  · intro h l nd
    simpa only [List.mem_toFinset, List.toFinset_card_of_nodup nd] using h l.toFinset

end HOL.Mathlib
