import HOL.Mathlib.Functions

namespace HOL.Mathlib
variable {α β γ : Type} (s : _root_.Set α) (t : _root_.Set β) (f : α → β) (g : β → α)

@[hol_native] theorem bijOn_unique :
    (_root_.Set.MapsTo f s t ∧ ∀ y ∈ t, ∃! x, x ∈ s ∧ f x = y) = _root_.Set.BijOn f s t := by
  apply propext
  constructor
  · rintro ⟨h, k⟩
    refine ⟨h, ?_, fun y hy => (k y hy).exists⟩
    intro x hx z hz e
    exact (k _ (h hz)).unique ⟨hx, e⟩ ⟨hz, rfl⟩
  · rintro ⟨h, inj, surj⟩
    refine ⟨h, fun y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := surj hy
    exact ⟨x, ⟨hx, rfl⟩, fun z hz => inj hz.1 hx hz.2⟩

@[hol_native] theorem bijOn_surj_inj :
    (_root_.Set.MapsTo f s t ∧ _root_.Set.SurjOn f s t ∧ _root_.Set.InjOn f s) =
      _root_.Set.BijOn f s t := propext (and_congr_right fun _ => and_comm)

@[hol_native] theorem inverse_maps :
    ((∀ x ∈ s, f x ∈ t ∧ g (f x) = x) ∧ ∀ y ∈ t, g y ∈ s ∧ f (g y) = y) =
      (_root_.Set.MapsTo f s t ∧ _root_.Set.MapsTo g t s ∧ _root_.Set.InvOn g f s t) := by
  apply propext
  constructor
  · rintro ⟨h, k⟩
    exact ⟨fun _ hx => (h _ hx).1, fun _ hy => (k _ hy).1,
      fun _ hx => (h _ hx).2, fun _ hy => (k _ hy).2⟩
  · rintro ⟨h, k, l, r⟩
    exact ⟨fun _ hx => ⟨h hx, l hx⟩, fun _ hy => ⟨k hy, r hy⟩⟩

@[hol_light_simp] theorem invOn : _root_.Set.InvOn g f s t =
    (_root_.Set.LeftInvOn g f s ∧ _root_.Set.RightInvOn g f t) := rfl

@[hol_native] theorem bijOn_comp (a : α → γ) (b : β → γ) :
    ((∀ y ∈ t, ∃! x, x ∈ s ∧ f x = y) ∧ ∀ x ∈ s, f x ∈ t ∧ b (f x) = a x) =
      (_root_.Set.BijOn f s t ∧ _root_.Set.EqOn (b ∘ f) a s) := by
  rw [← bijOn_unique]
  exact propext ⟨fun h => ⟨⟨fun _ hx => (h.2 _ hx).1, h.1⟩, fun _ hx => (h.2 _ hx).2⟩,
    fun h => ⟨h.1.2, fun _ hx => ⟨h.1.1 hx, h.2 hx⟩⟩⟩

@[hol_native] theorem inverse_comp (a : α → γ) (b : β → γ) :
    ((∀ y ∈ t, g y ∈ s ∧ f (g y) = y) ∧ ∀ x ∈ s, f x ∈ t ∧ g (f x) = x ∧ b (f x) = a x) =
      (_root_.Set.MapsTo f s t ∧ _root_.Set.MapsTo g t s ∧ _root_.Set.InvOn g f s t ∧
        _root_.Set.EqOn (b ∘ f) a s) := by
  apply propext
  constructor
  · rintro ⟨k, h⟩
    exact ⟨fun _ hx => (h _ hx).1, fun _ hy => (k _ hy).1,
      ⟨fun _ hx => (h _ hx).2.1, fun _ hy => (k _ hy).2⟩, fun _ hx => (h _ hx).2.2⟩
  · rintro ⟨h, k, ⟨l, r⟩, he⟩
    exact ⟨fun _ hy => ⟨k hy, r hy⟩, fun _ hx => ⟨h hx, l hx, he hx⟩⟩

@[hol_native] theorem chain_subset (c : _root_.Set (_root_.Set α)) :
    (∀ s t, s ∈ c ∧ t ∈ c → s ⊆ t ∨ t ⊆ s) = IsChain (· ⊆ ·) c := by
  apply propext
  constructor
  · exact fun h _ hs _ ht _ => h _ _ ⟨hs, ht⟩
  · rintro h s t ⟨hs, ht⟩
    by_cases he : s = t
    · exact .inl he.le
    · exact h hs ht he

@[hol_light_simp] theorem chain (c : _root_.Set (_root_.Set α)) : IsChain (· ⊆ ·) c =
    (∀ s t, s ∈ c ∧ t ∈ c → s ⊆ t ∨ t ⊆ s) := (chain_subset c).symm

-- Defaults must come from the ambient types, not from the (possibly empty) sets.
private theorem extendEquiv (e : s ≃ t) (a : α) (b : β) :
    ∃ (f : α → β) (g : β → α), _root_.Set.MapsTo f s t ∧ _root_.Set.MapsTo g t s ∧
      _root_.Set.InvOn g f s t ∧ (∀ x : s, f x = e x) ∧ (∀ y : t, g y = e.symm y) ∧
      (a ∉ s → f a = b) ∧ (b ∉ t → g b = a) := by
  classical
  let f (x : α) := if hx : x ∈ s then (e ⟨x, hx⟩).val else b
  let g (y : β) := if hy : y ∈ t then (e.symm ⟨y, hy⟩).val else a
  have hf (x : s) : f x = e x := dite_eq_left x.property
  have hg (y : t) : g y = e.symm y := dite_eq_left y.property
  refine ⟨f, g, ?_, ?_, ⟨?_, ?_⟩, hf, hg, fun ha => dite_eq_right ha, fun hb => dite_eq_right hb⟩
  · exact fun x hx => (hf ⟨x, hx⟩).symm ▸ (e ⟨x, hx⟩).property
  · exact fun y hy => (hg ⟨y, hy⟩).symm ▸ (e.symm ⟨y, hy⟩).property
  · intro x hx
    rw [show f x = _ from hf ⟨x, hx⟩, hg, e.symm_apply_apply]
  · intro y hy
    rw [show g y = _ from hg ⟨y, hy⟩, hf, e.apply_symm_apply]

-- Both equations are needed when just one designated point lies outside its set.
@[hol_native] theorem exists_pointed_equiv (a : α) (b : β) :
    (∃ (f : α → β) (g : β → α), f a = b ∧ g b = a ∧
      _root_.Set.MapsTo f s t ∧ _root_.Set.MapsTo g t s ∧ _root_.Set.InvOn g f s t) =
      (∃ e : s ≃ t, ∀ x : s, (e x : β) = b ↔ (x : α) = a) := by
  apply propext
  constructor
  · rintro ⟨f, g, ha, hb, hf, hg, h⟩
    refine ⟨(h.bijOn hf hg).equiv f, fun x => ?_⟩
    change f x = b ↔ (x : α) = a
    exact ⟨fun h' => (h.1 x.property).symm.trans ((congrArg g h').trans hb),
      fun h' => (congrArg f h').trans ha⟩
  · rintro ⟨e, he⟩
    obtain ⟨f, g, hf, hg, h, hf', hg', ha, hb⟩ := extendEquiv s t e a b
    refine ⟨f, g, ?_, ?_, hf, hg, h⟩
    · by_cases hx : a ∈ s
      · exact (hf' ⟨a, hx⟩).trans ((he _).mpr rfl)
      · exact ha hx
    · by_cases hy : b ∈ t
      · exact (hg' ⟨b, hy⟩).trans ((he _).mp (by rw [e.apply_symm_apply]))
      · exact hb hy

theorem pointed_equiv (a : α) (b : β) :
    (∃ e : s ≃ t, ∀ x : s, (e x : β) = b ↔ (x : α) = a) =
    (∃ (f : α → β) (g : β → α), f a = b ∧ g b = a ∧ (∀ x ∈ s, f x ∈ t ∧ g (f x) = x) ∧
      ∀ y ∈ t, g y ∈ s ∧ f (g y) = y) := by
  simp only [inverse_maps, exists_pointed_equiv]

@[hol_native] theorem exists_embedding :
    (∃ f : α → β, (∀ x, f x ∈ t) ∧ Function.Injective f) = Nonempty (α ↪ t) := by
  apply propext
  constructor
  · rintro ⟨f, hm, hi⟩
    exact ⟨⟨_, hi.codRestrict hm⟩⟩
  · rintro ⟨e⟩
    exact ⟨fun x => e x, fun x => (e x).property, Subtype.val_injective.comp e.injective⟩

variable [Nonempty α] [Nonempty β]

@[hol_native] theorem exists_injOn :
    (∃ f, _root_.Set.MapsTo f s t ∧ _root_.Set.InjOn f s) = Nonempty (s ↪ t) := by
  simp only [← native_injOn, ← propext (Cardinal.le_def _ _)]
  exact native_le_c (pred s) (pred t)

@[hol_native] theorem exists_injOn_subset :
    (∃ f, f '' s ⊆ t ∧ _root_.Set.InjOn f s) = Nonempty (s ↪ t) := by
  simp only [← _root_.Set.mapsTo_iff_image_subset, exists_injOn]

@[hol_light_simp] theorem subtype_embedding : Nonempty (s ↪ t) =
    (∃ f, f '' s ⊆ t ∧ _root_.Set.InjOn f s) := (exists_injOn_subset s t).symm

@[hol_native] theorem exists_bijOn :
    (∃ f, _root_.Set.BijOn f s t) = Nonempty (s ≃ t) := by
  simp only [← bijOn_unique, ← propext Cardinal.eq]
  exact native_eq_c (pred s) (pred t)

@[hol_native] theorem exists_inverses :
    (∃ f g, _root_.Set.MapsTo f s t ∧ _root_.Set.MapsTo g t s ∧ _root_.Set.InvOn g f s t) =
      Nonempty (s ≃ t) := by
  rw [← exists_bijOn]
  apply propext
  constructor
  · rintro ⟨f, g, hf, hg, h⟩
    exact ⟨f, h.bijOn hf hg⟩
  · rintro ⟨f, h⟩
    exact ⟨f, _, h.mapsTo, h.surjOn.mapsTo_invFunOn, h.invOn_invFunOn⟩

@[hol_light_simp] theorem subtype_equiv : Nonempty (s ≃ t) =
    (∃ f, _root_.Set.MapsTo f s t ∧ _root_.Set.SurjOn f s t ∧ _root_.Set.InjOn f s) := by
  simp only [bijOn_surj_inj, exists_bijOn]

@[hol_native] theorem exists_fibre_equiv (p : α → γ) (q : β → γ) :
    (∃ (f : α → β) (g : β → α), (∀ x ∈ s, f x ∈ t ∧ g (f x) = x ∧ q (f x) = p x) ∧
      ∀ y ∈ t, g y ∈ s ∧ f (g y) = y) =
      (∃ e : s ≃ t, ∀ x : s, q (e x) = p x) := by
  apply propext
  constructor
  · rintro ⟨f, g, h, k⟩
    obtain ⟨hf, hg, hi⟩ := (inverse_maps s t f g).mp
      ⟨fun x hx => ⟨(h x hx).1, (h x hx).2.1⟩, k⟩
    exact ⟨(hi.bijOn hf hg).equiv f, fun x => (h x x.property).2.2⟩
  · rintro ⟨e, he⟩
    obtain ⟨f, g, hf, hg, h, hf', _⟩ := extendEquiv s t e Classical.ofNonempty Classical.ofNonempty
    exact ⟨f, g, fun x hx => ⟨hf hx, h.1 hx, (congrArg q (hf' ⟨x, hx⟩)).trans (he _)⟩,
      fun _ hy => ⟨hg hy, h.2 hy⟩⟩

@[hol_native] theorem exists_index (n : ℕ) :
    (∃ f : ℕ → α, (∀ m < n, f m ∈ s) ∧ ∀ x ∈ s, ∃! m, m < n ∧ f m = x) =
      Nonempty (Fin n ≃ s) := by
  have h := exists_bijOn (_root_.Set.Iio n) s
  simp only [← bijOn_unique] at h
  exact h.trans (propext (Fin.equivSubtype.symm.equivCongr (Equiv.refl s)).nonempty_congr)

@[hol_light_simp] theorem fin_equiv (n : ℕ) : Nonempty (Fin n ≃ s) =
    (∃ f : ℕ → α, (∀ m < n, f m ∈ s) ∧ ∀ x ∈ s, ∃! m, m < n ∧ f m = x) :=
  (exists_index s n).symm

@[hol_native] theorem exists_injOn_image :
    (∃ f, _root_.Set.InjOn f s ∧ t = f '' s) = Nonempty (s ≃ t) := by
  rw [← exists_bijOn]
  apply propext
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, hf.bijOn_image⟩
  · rintro ⟨f, hf⟩
    exact ⟨f, hf.injOn, hf.image_eq.symm⟩

@[hol_native] theorem exists_finset_index (k : Finset β) [DecidableEq α] :
    (∃ f : β → α, _root_.Set.InjOn f (↑k : _root_.Set β) ∧ s = ↑(k.image f)) =
      Nonempty (Fin k.card ≃ s) := by
  simp only [Finset.coe_image, exists_injOn_image]
  exact propext (k.equivFin.equivCongr (Equiv.refl s)).nonempty_congr

omit [Nonempty α] in
@[hol_native] theorem fin_univ_equiv (n : ℕ) :
    Nonempty (Fin n ≃ (_root_.Set.univ : _root_.Set α)) = Nonempty (Fin n ≃ α) :=
  propext ((Equiv.refl (Fin n)).equivCongr (Equiv.Set.univ α)).nonempty_congr

@[hol_native] theorem exists_type_index (n : ℕ) :
    (∃ f : ℕ → α, ∀ x, ∃! m, m < n ∧ f m = x) = Nonempty (Fin n ≃ α) := by
  rw [← fin_univ_equiv, ← exists_index]
  simp

omit [Nonempty α] in
@[hol_native] theorem fin_segment_equiv (n : ℕ) :
    Nonempty (Fin (Finset.Icc 1 n).card ≃ s) = Nonempty (Fin n ≃ s) := by
  rw [Nat.card_Icc, Nat.add_sub_cancel]

@[hol_native] theorem exists_finite_index :
    (∃ (k : _root_.Set ℕ) (f : ℕ → α), _root_.Set.InjOn f k ∧ k.Finite ∧ s = f '' k) =
      (∃ n, Nonempty (Fin n ≃ s)) := by
  apply propext
  constructor
  · rintro ⟨k, f, hi, hk, rfl⟩
    let := hk.fintype
    exact ⟨_, ⟨(Fintype.equivFin k).symm.trans (hi.bijOn_image.equiv f)⟩⟩
  · rintro ⟨n, e⟩
    have h : Nonempty (_root_.Set.Iio n ≃ s) :=
      (Fin.equivSubtype.equivCongr (Equiv.refl s)).nonempty_congr.mp e
    obtain ⟨f, hi, h⟩ := (exists_injOn_image _ _).mpr h
    exact ⟨_, f, hi, _root_.Set.finite_Iio n, h⟩

-- In a statement with only FINITE and IMAGE the ambient Nonempty binder
-- may be unused. Open it explicitly to justify extending functions off k.
omit [Nonempty α] in
@[hol_native] theorem forall_finite_index (p : _root_.Set α → Prop) :
    (Nonempty α → ∀ s : _root_.Set α, p s ↔
      ∃ (k : _root_.Set ℕ) (f : ℕ → α), _root_.Set.InjOn f k ∧ k.Finite ∧ s = f '' k) =
    (Nonempty α → ∀ s : _root_.Set α, p s ↔ ∃ n, Nonempty (Fin n ≃ s)) := by
  apply propext
  exact forall_congr' fun h => by simp only [exists_finite_index]

-- Both cardinalities agree whenever an enumeration exists, even though
-- HOL leaves CARD unspecified on infinite sets.
theorem ncard_equiv : Nonempty (Fin s.ncard ≃ s) =
    (∃ f : ℕ → α, _root_.Set.InjOn f ↑(Finset.Icc 1 (Const.CARD (pred s))) ∧
      s = f '' ↑(Finset.Icc 1 (Const.CARD (pred s)))) := by
  let k := Finset.Icc 1 (card s)
  rw [exists_injOn_image]
  have h : (↑k : _root_.Set ℕ) ≃ Fin (card s) :=
    Finset.equivFinOfCardEq (s := k) (by simp [k, Nat.card_Icc])
  refine Eq.trans ?_ (propext (h.equivCongr (Equiv.refl s)).nonempty_congr).symm
  apply propext
  constructor <;> rintro ⟨e⟩ <;>
    have hf : s.Finite := Finite.of_equiv _ e
  · rw [card_eq_ncard hf]; exact ⟨e⟩
  · rw [card_eq_ncard hf] at e; exact ⟨e⟩

-- Match before simp changes the inner iff, cardinality, or Fin witness.
run_meta
  for thm in [``pointed_equiv, ``ncard_equiv] do
    Lean.Meta.addSimpTheorem Export.holLightSimpExt thm false false .global (eval_prio default)
  for thm in [``exists_finite_index, ``exists_fibre_equiv] do
    Lean.Meta.addSimpTheorem Export.holLightSimpExt thm false true .global (eval_prio default)
  -- On a subtype prefer the set-specific rule: the subtype can be empty.
  for thm in [``exists_type_index, ``exists_embedding] do
    Lean.Meta.addSimpTheorem Export.holLightSimpExt thm true true .global (eval_prio low)

end HOL.Mathlib
