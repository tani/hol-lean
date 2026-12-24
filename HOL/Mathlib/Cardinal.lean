import HOL.Mathlib.Card

namespace HOL.Mathlib
open _root_.Set (ofPred)
variable {α β : Type} [Nonempty α] [Nonempty β]

@[hol_native] theorem subset_of_singleton (s : _root_.Set α) :
    (∃ a, s ⊆ Insert.insert a ∅) = s.Subsingleton := by
  apply propext
  simp only [insert_empty_eq]
  constructor
  · rintro ⟨a, ha⟩
    exact _root_.Set.subsingleton_singleton.anti ha
  · intro h
    rcases s.eq_empty_or_nonempty with hs | ⟨a, ha⟩
    · exact ⟨Classical.ofNonempty, hs ▸ _root_.Set.empty_subset _⟩
    · exact ⟨a, fun _ hx => h hx ha⟩

@[hol_light_simp] theorem subsingleton (s : _root_.Set α) :
    s.Subsingleton = (∃ a, s ⊆ Insert.insert a ∅) := (subset_of_singleton s).symm

attribute [hol_native] _root_.Set.countable_univ_iff Cardinal.mk_univ Cardinal.mk_nat

@[hol_native] theorem native_has_size (p : α → Prop) (n : ℕ) :
    Const.HAS_SIZE p n = ((ofPred p).Finite ∧ (ofPred p).ncard = n) := by
  apply propext
  change Set.Finite p ∧ card (ofPred p) = n ↔ _
  rw [native_finite]
  exact and_congr_right fun h => by rw [card_eq_ncard h]

theorem has_size (s : _root_.Set α) (n : ℕ) :
    (s.Finite ∧ s.ncard = n) = Const.HAS_SIZE (pred s) n := (native_has_size _ _).symm

theorem has_size_type (n : ℕ) :
    (Finite α ∧ Nat.card α = n) = Const.HAS_SIZE (@Set.univ α) n := by
  rw [← _root_.Set.finite_univ_iff, ← _root_.Set.ncard_univ]
  exact has_size _ _

-- Match the conjunction before `finite` rewrites its first conjunct.
run_meta
  for thm in [``has_size, ``has_size_type] do
    Lean.Meta.addSimpTheorem Export.holLightSimpExt thm
      (post := false) (inv := false) .global (eval_prio default)

-- HOL quantifies over total functions, even if the target set is empty.
omit [Nonempty α] in
private theorem extendEmbedding {p : α → Prop} {q : β → Prop} (e : ofPred p ↪ ofPred q) :
    ∃ f : α → β, Set.InjOn f p q ∧ ∀ x : ofPred p, f x = (e x : β) := by
  let f := Function.extend Subtype.val (fun x : ofPred p => (e x : β)) (fun _ => Classical.ofNonempty)
  have hf (x : ofPred p) : f x = (e x : β) := Subtype.val_injective.extend_apply _ _ x
  refine ⟨f, ⟨?_, ?_⟩, hf⟩
  · intro x hx
    exact (hf ⟨x, hx⟩).symm ▸ (e ⟨x, hx⟩).property
  · rintro x y ⟨hx, hy, h⟩
    exact congrArg Subtype.val (e.injective (Subtype.ext
      ((hf ⟨x, hx⟩).symm.trans (h.trans (hf ⟨y, hy⟩)))))

variable (p : α → Prop) (q : β → Prop)

@[hol_native] theorem native_le_c :
    Const.«<=_c» p q = (Cardinal.mk (ofPred p) ≤ Cardinal.mk (ofPred q)) := by
  apply propext
  rw [Cardinal.le_def]
  change (∃ f : α → β, Set.InjOn f p q) ↔ _
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨hm, hi⟩ := (native_inj p f q).mp hf
    exact ⟨⟨_, hm.restrict_inj.mpr hi⟩⟩
  · rintro ⟨e⟩
    obtain ⟨f, hf, _⟩ := extendEmbedding e
    exact ⟨f, hf⟩

@[hol_native] theorem native_eq_c :
    Const.«=_c» p q = (Cardinal.mk (ofPred p) = Cardinal.mk (ofPred q)) := by
  apply propext
  rw [Cardinal.eq]
  change (∃ f : α → β, _root_.Set.MapsTo f (ofPred p) (ofPred q) ∧
    ∀ y ∈ ofPred q, ∃! x, x ∈ ofPred p ∧ f x = y) ↔ _
  constructor
  · rintro ⟨f, hm, hu⟩
    have hb : _root_.Set.BijOn f (ofPred p) (ofPred q) :=
      ⟨hm, fun _ hx _ hy h => (hu _ (hm hy)).unique ⟨hx, h⟩ ⟨hy, rfl⟩,
        fun y hy => (hu y hy).exists⟩
    exact ⟨hb.equiv f⟩
  · rintro ⟨e⟩
    obtain ⟨f, hf, he⟩ := extendEmbedding e.toEmbedding
    obtain ⟨hm, hi⟩ := (native_inj p f q).mp hf
    refine ⟨f, hm, fun y hy => ?_⟩
    obtain ⟨x, hx⟩ := e.surjective ⟨y, hy⟩
    have h : f x = y := (he x).trans (congrArg Subtype.val hx)
    exact ⟨x, ⟨x.property, h⟩, fun _ hz => hi hz.1 x.property (hz.2.trans h.symm)⟩

@[hol_native] theorem native_lt_c :
    Const.«<_c» p q = (Cardinal.mk (ofPred p) < Cardinal.mk (ofPred q)) := by
  rw [Const.«<_c», native_le_c, native_le_c, lt_iff_le_not_ge]

@[hol_native] theorem native_ge_c :
    Const.«>=_c» p q = (Cardinal.mk (ofPred p) ≥ Cardinal.mk (ofPred q)) := native_le_c q p

@[hol_native] theorem native_gt_c :
    Const.«>_c» p q = (Cardinal.mk (ofPred p) > Cardinal.mk (ofPred q)) := native_lt_c q p

@[hol_native] theorem native_countable : Const.COUNTABLE p = (ofPred p).Countable := by
  change Const.«<=_c» p (pred (_root_.Set.univ : _root_.Set ℕ)) = _
  rw [native_le_c, ofPred_pred, Cardinal.mk_univ, Cardinal.mk_nat,
    Cardinal.le_aleph0_iff_set_countable]

variable (s : _root_.Set α) (t : _root_.Set β)

@[hol_light_simp] theorem le_c :
    (Cardinal.mk s ≤ Cardinal.mk t) = Const.«<=_c» (pred s) (pred t) := (native_le_c _ _).symm
@[hol_light_simp] theorem eq_c :
    (Cardinal.mk s = Cardinal.mk t) = Const.«=_c» (pred s) (pred t) := (native_eq_c _ _).symm
@[hol_light_simp] theorem lt_c :
    (Cardinal.mk s < Cardinal.mk t) = Const.«<_c» (pred s) (pred t) := (native_lt_c _ _).symm
@[hol_light_simp] theorem ge_c :
    (Cardinal.mk s ≥ Cardinal.mk t) = Const.«>=_c» (pred s) (pred t) := (native_ge_c _ _).symm
@[hol_light_simp] theorem gt_c :
    (Cardinal.mk s > Cardinal.mk t) = Const.«>_c» (pred s) (pred t) := (native_gt_c _ _).symm
@[hol_light_simp] theorem countable :
    s.Countable = Const.COUNTABLE (pred s) := (native_countable _).symm

@[hol_light_simp] theorem countable_type : Countable α = Const.COUNTABLE (@Set.univ α) :=
  (propext _root_.Set.countable_univ_iff).symm.trans (countable _)

@[hol_light_simp] theorem le_aleph0 :
    (Cardinal.mk s ≤ Cardinal.aleph0) = Const.«<=_c» (pred s) (@Set.univ ℕ) := by
  rw [← Cardinal.mk_nat, ← @Cardinal.mk_univ ℕ]
  exact le_c _ _

@[hol_light_simp low] theorem le_aleph0_type :
    (Cardinal.mk α ≤ Cardinal.aleph0) = Const.«<=_c» (@Set.univ α) (@Set.univ ℕ) := by
  rw [← @Cardinal.mk_univ α]
  exact le_aleph0 _

end HOL.Mathlib
