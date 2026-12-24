import HOL.Mathlib.SetFamilies

namespace HOL.Mathlib.FiniteFamilies
open Classical
variable {α β γ : Type}

-- A family need only be finite at the indices being summed over. Changing
-- the other fibres is sound precisely when the statement respects EqOn.
theorem forall_fibres (s : Finset α) (P : (α → _root_.Set β) → Prop)
    (congr : ∀ t u, _root_.Set.EqOn t u ↑s → P t = P u) :
    (∀ t, (∀ i ∈ (s : _root_.Set α), (t i).Finite) → P t) =
      (∀ t : α → Finset β, P (fun i => ↑(t i))) := by
  apply propext
  constructor
  · exact fun h t => h _ fun i _ => (t i).finite_toSet
  · intro h t ht
    let u : α → Finset β := fun i => if hi : i ∈ s then (ht i hi).toFinset else ∅
    rw [congr t (fun i => ↑(u i)) (fun i hi => by simp [u, show i ∈ s from hi])]
    exact h u

private theorem union_congr {s : _root_.Set α} {t u : α → _root_.Set β}
    (h : _root_.Set.EqOn t u s) : (⋃ i ∈ s, t i) = ⋃ i ∈ s, u i := by
  exact _root_.Set.iUnion_congr fun _ => _root_.Set.iUnion_congr fun hi => h hi

private theorem disjoint_congr {s : _root_.Set α} {t u : α → _root_.Set β}
    (h : _root_.Set.EqOn t u s) : s.PairwiseDisjoint t ↔ s.PairwiseDisjoint u :=
  ⟨fun ht => ht.mono_on fun _ hi => (h hi).ge, fun hu => hu.mono_on fun _ hi => (h hi).le⟩

-- HOL uses ordinary pairs. Mathlib indexes the same fibres by Sigma,
-- so transport the flattened product through the pair equivalence.
private theorem pairs (s : Finset α) (t : α → Finset β) :
    (⋃ i ∈ (s : _root_.Set α), Prod.mk i '' (t i : _root_.Set β)) =
      (Equiv.sigmaEquivProd α β) '' (s.sigma (α := fun _ => β) t : _root_.Set _) := by
  ext ⟨i, j⟩
  simp only [_root_.Set.mem_iUnion, _root_.Set.mem_image, Finset.mem_coe,
    Sigma.exists, Finset.mem_sigma, Equiv.sigmaEquivProd_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, rfl, rfl⟩
    exact ⟨a, b, ⟨ha, hb⟩, rfl, rfl⟩
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl, rfl⟩
    exact ⟨a, ha, b, hb, rfl, rfl⟩

-- Eliminate an auxiliary cardinal m as well as both finiteness guards.
-- In the reverse direction only the fibres over s may be enumerated.
private theorem uniform (R : ℕ → ℕ → Prop)
    (Q : _root_.Set α → (α → _root_.Set β) → ℕ → ℕ → Prop)
    (congr : ∀ s t u m n, _root_.Set.EqOn t u s → Q s t m n = Q s u m n) :
    (∀ s t m n, ((s.Finite ∧ s.ncard = m) ∧
      ∀ i ∈ s, (t i).Finite ∧ R (t i).ncard n) → Q s t m n) =
    (∀ (s : Finset α) (t : α → Finset β) n, (∀ i ∈ s, R (t i).card n) →
      Q ↑s (fun i => ↑(t i)) s.card n) := by
  apply propext
  constructor
  · intro h s t n ht
    exact h _ _ _ _ ⟨⟨s.finite_toSet, _root_.Set.ncard_coe_finset s⟩, fun i hi =>
      ⟨(t i).finite_toSet, by rw [_root_.Set.ncard_coe_finset]; exact ht i hi⟩⟩
  · rintro h s t _ n ⟨⟨hs, rfl⟩, ht⟩
    let P (u : α → _root_.Set β) := (∀ i ∈ s, R (u i).ncard n) → Q s u s.ncard n
    have hc : ∀ t u, _root_.Set.EqOn t u ↑hs.toFinset → P t = P u := by
      intro t u he
      rw [_root_.Set.Finite.coe_toFinset] at he
      unfold P
      rw [congr s t u _ _ he]
      congr 1
      exact propext (forall_congr' fun i => forall_congr' fun hi => by rw [he hi])
    have hp : ∀ u, (∀ i ∈ (hs.toFinset : _root_.Set α), (u i).Finite) → P u := by
      rw [forall_fibres hs.toFinset P hc]
      intro u
      simpa only [P, _root_.Set.Finite.coe_toFinset, _root_.Set.ncard_coe_finset,
        ← _root_.Set.ncard_eq_toFinset_card s hs, ← Finset.mem_coe] using h hs.toFinset u n
    rw [_root_.Set.Finite.coe_toFinset] at hp
    exact hp t (fun i hi => (ht i hi).1) (fun i hi => (ht i hi).2)

@[hol_native] theorem union_bound :
    (∀ (s : _root_.Set α) (t : α → _root_.Set β) m n, ((s.Finite ∧ s.ncard = m) ∧
      ∀ i ∈ s, (t i).Finite ∧ (t i).ncard ≤ n) → (⋃ i ∈ s, t i).ncard ≤ m * n) =
    (∀ [DecidableEq β] (s : Finset α) (t : α → Finset β) n, (∀ i ∈ s, (t i).card ≤ n) →
      (s.biUnion t).card ≤ s.card * n) := by
  rw [uniform (· ≤ ·) (fun s t m n => (⋃ i ∈ s, t i).ncard ≤ m * n)
    (fun _ _ _ _ _ he => by rw [union_congr he])]
  exact propext ⟨fun h _ s t n ht => by
    rw [← _root_.Set.ncard_coe_finset, Finset.coe_biUnion]; exact h s t n ht,
    fun h s t n ht => by rw [← Finset.coe_biUnion, _root_.Set.ncard_coe_finset]; exact h s t n ht⟩

@[hol_native] theorem sigma_size :
    (∀ (s : _root_.Set α) m (t : α → _root_.Set β) n, ((s.Finite ∧ s.ncard = m) ∧
      ∀ i ∈ s, (t i).Finite ∧ (t i).ncard = n) →
      (⋃ i ∈ s, Prod.mk i '' t i).Finite ∧ (⋃ i ∈ s, Prod.mk i '' t i).ncard = m * n) =
    (∀ (s : Finset α) (t : α → Finset β) n, (∀ i ∈ s, (t i).card = n) →
      (s.sigma (α := fun _ => β) t).card = s.card * n) := by
  have h := uniform (α := α) (β := β) (· = ·) (fun s t m n =>
    (⋃ i ∈ s, Prod.mk i '' t i).Finite ∧ (⋃ i ∈ s, Prod.mk i '' t i).ncard = m * n)
    (fun s t u _ _ he => by
      have e : (⋃ i ∈ s, Prod.mk i '' t i) = ⋃ i ∈ s, Prod.mk i '' u i :=
        union_congr (fun i hi => by rw [he hi])
      rw [e])
  conv_lhs => intro s; rw [forall_comm]
  rw [h]
  simp only [pairs, _root_.Set.ncard_image_of_injective _ (Equiv.sigmaEquivProd α β).injective,
    _root_.Set.ncard_coe_finset, Finset.finite_toSet, _root_.Set.Finite.image, true_and]

@[hol_native] theorem pairwise_disjoint (s : _root_.Set α) (t : α → _root_.Set β) :
    (∀ i j, i ∈ s ∧ j ∈ s ∧ ¬i = j → Disjoint (t i) (t j)) = s.PairwiseDisjoint t :=
  propext ⟨fun h _ hi _ hj ne => h _ _ ⟨hi, hj, ne⟩,
    fun h _ _ p => h p.1 p.2.1 p.2.2⟩

@[hol_native] theorem disjoint_size :
    (∀ (s : _root_.Set α) (t : α → _root_.Set β) m n, ((s.Finite ∧ s.ncard = m) ∧
      (∀ i ∈ s, (t i).Finite ∧ (t i).ncard = n) ∧ s.PairwiseDisjoint t) →
      (⋃ i ∈ s, t i).Finite ∧ (⋃ i ∈ s, t i).ncard = m * n) =
    (∀ [DecidableEq β] (s : Finset α) (t : α → Finset β) n, (∀ i ∈ s, (t i).card = n) →
      (s : _root_.Set α).PairwiseDisjoint t → (s.biUnion t).card = s.card * n) := by
  have h := uniform (α := α) (β := β) (· = ·) (fun s t m n =>
    s.PairwiseDisjoint t → (⋃ i ∈ s, t i).Finite ∧ (⋃ i ∈ s, t i).ncard = m * n)
    (fun _ _ _ _ _ he => by rw [disjoint_congr he, union_congr he])
  simp only [and_imp] at h ⊢
  rw [h]
  apply propext
  constructor
  · intro k _ s t n ht hd
    rw [← _root_.Set.ncard_coe_finset, Finset.coe_biUnion]
    exact (k s t n ht (Finset.pairwiseDisjoint_coe.mpr hd)).2
  · intro k s t n ht hd
    rw [← Finset.coe_biUnion, _root_.Set.ncard_coe_finset]
    exact ⟨Finset.finite_toSet _, k s t n ht (Finset.pairwiseDisjoint_coe.mp hd)⟩

@[to_additive (attr := hol_native)]
theorem prod_fibres [CommMonoid γ] (s : Finset α) :
    (∀ (t : α → _root_.Set β) (x : α → β → γ), (∀ i ∈ (s : _root_.Set α), (t i).Finite) →
      (∏ i ∈ s, ∏ᶠ j ∈ t i, x i j) =
        ∏ᶠ z ∈ ⋃ i ∈ (s : _root_.Set α), Prod.mk i '' t i, x z.1 z.2) =
    (∀ (t : α → Finset β) (x : α → β → γ), (∏ i ∈ s, (t i).prod (x i)) =
      ∏ z ∈ s.sigma (α := fun _ => β) t, x z.1 z.2) := by
  let P (t : α → _root_.Set β) := ∀ x : α → β → γ,
    (∏ i ∈ s, ∏ᶠ j ∈ t i, x i j) =
      ∏ᶠ z ∈ ⋃ i ∈ (s : _root_.Set α), Prod.mk i '' t i, x z.1 z.2
  have h : ∀ t u, _root_.Set.EqOn t u ↑s → P t = P u := by
    intro t u he
    apply propext
    apply forall_congr'
    intro x
    have hl := Finset.prod_congr (s₁ := s) (s₂ := s) (f := fun i => ∏ᶠ j ∈ t i, x i j)
      (g := fun i => ∏ᶠ j ∈ u i, x i j) rfl (fun i hi => by rw [he hi])
    have hr : (⋃ i ∈ (s : _root_.Set α), Prod.mk i '' t i) = ⋃ i ∈ (s : _root_.Set α), Prod.mk i '' u i :=
      union_congr (fun i hi => by rw [he hi])
    rw [hl, hr]
  calc
    _ = (∀ t, (∀ i ∈ (s : _root_.Set α), (t i).Finite) → P t) :=
      propext (forall_congr' fun _ => forall_comm)
    _ = _ := by
      rw [forall_fibres s P h]
      simp only [P, pairs, finprod_mem_image (Equiv.sigmaEquivProd α β).injective.injOn,
        finprod_mem_coe_finset]
      rfl

@[hol_native] theorem card_fibres :
    (∀ (t : α → _root_.Set β) (s : Finset α),
      ((∀ i ∈ (s : _root_.Set α), (t i).Finite) ∧
        ∀ i j, i ∈ (s : _root_.Set α) ∧ j ∈ (s : _root_.Set α) ∧ ¬i = j → t i ∩ t j = ∅) →
      (⋃ i ∈ (s : _root_.Set α), t i).ncard = ∑ i ∈ s, (t i).ncard) =
    (∀ (t : α → Finset β) (s : Finset α), (s : _root_.Set α).PairwiseDisjoint t →
      (s.biUnion t).card = ∑ i ∈ s, (t i).card) := by
  apply propext
  rw [forall_comm, forall_comm (α := α → Finset β)]
  refine forall_congr' fun s => ?_
  let P (t : α → _root_.Set β) := (s : _root_.Set α).PairwiseDisjoint t →
    (⋃ i ∈ (s : _root_.Set α), t i).ncard = ∑ i ∈ s, (t i).ncard
  have h : ∀ t u, _root_.Set.EqOn t u ↑s → P t = P u := by
    intro t u he
    unfold P
    rw [disjoint_congr he, union_congr he, Finset.sum_congr (s₁ := s) (s₂ := s) (f := fun i => (t i).ncard)
      (g := fun i => (u i).ncard) rfl (fun i hi => by rw [he hi])]
  have hd (t : α → _root_.Set β) :
      (∀ i j, i ∈ (s : _root_.Set α) ∧ j ∈ (s : _root_.Set α) ∧ ¬i = j → t i ∩ t j = ∅) ↔
        (s : _root_.Set α).PairwiseDisjoint t :=
    ⟨fun k _ hi _ hj hn => _root_.Set.disjoint_iff_inter_eq_empty.mpr (k _ _ ⟨hi, hj, hn⟩),
     fun k _ _ h => _root_.Set.disjoint_iff_inter_eq_empty.mp (k h.1 h.2.1 h.2.2)⟩
  simp only [hd]
  simp only [and_imp]
  change (∀ t, (∀ i ∈ (s : _root_.Set α), (t i).Finite) → P t) ↔ _
  rw [forall_fibres s P h]
  simp only [P, Finset.pairwiseDisjoint_coe, ← Finset.coe_biUnion, _root_.Set.ncard_coe_finset]

-- Reindex a finite collection of finite sets without imposing any order
-- on the enumeration. The coercion is injective, even for the empty set.
@[hol_native] theorem forall_family (P Q : Finset (_root_.Set α) → Prop) :
    (∀ s : Finset (_root_.Set α), ((∀ t ∈ (s : _root_.Set (_root_.Set α)), t.Finite) ∧ P s) → Q s) =
    (∀ s : Finset (Finset α), P (s.map Finset.coeEmb.toEmbedding) → Q (s.map Finset.coeEmb.toEmbedding)) := by
  apply propext
  constructor
  · intro h s hp
    refine h _ ⟨?_, hp⟩
    intro t ht
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp ht
    exact u.finite_toSet
  · rintro h s ⟨hs, hp⟩
    let u := s.attach.image fun i => (hs i.val i.property).toFinset
    have he : u.map Finset.coeEmb.toEmbedding = s := by
      ext t
      rw [Finset.mem_map]
      constructor
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
        change (↑(hs i.val i.property).toFinset : _root_.Set α) ∈ s
        rw [_root_.Set.Finite.coe_toFinset]
        exact i.property
      · intro ht
        exact ⟨_, Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, rfl⟩, (hs t ht).coe_toFinset⟩
    rw [← he] at hp ⊢
    exact h _ hp

@[hol_native] theorem union_family (s : Finset (Finset α)) :
    ⋃₀ (↑(s.map Finset.coeEmb.toEmbedding) : _root_.Set (_root_.Set α)) = ↑(s.biUnion id) := by
  rw [Finset.coe_map, _root_.Set.sUnion_image, Finset.coe_biUnion]
  rfl

@[hol_native] theorem sum_family [AddCommMonoid β] (s : Finset (Finset α)) (f : _root_.Set α → β) :
    (s.map Finset.coeEmb.toEmbedding).sum f = ∑ t ∈ s, f ↑t := Finset.sum_map _ _ _

@[hol_native] theorem disjoint_family (s : Finset (Finset α)) :
    (∀ t u : _root_.Set α, t ∈ (↑(s.map Finset.coeEmb.toEmbedding) : _root_.Set _) ∧
      u ∈ (↑(s.map Finset.coeEmb.toEmbedding) : _root_.Set _) ∧ ¬t = u → t ∩ u = ∅) =
    (s : _root_.Set (Finset α)).PairwiseDisjoint id := by
  simp only [Finset.mem_coe, Finset.mem_map, ← _root_.Set.disjoint_iff_inter_eq_empty]
  apply propext
  constructor
  · exact fun h a ha b hb ne => Finset.disjoint_coe.mp
      (h _ _ ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, Finset.coe_injective.ne ne⟩)
  · rintro h _ _ ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ne⟩
    exact Finset.disjoint_coe.mpr (h ha hb (fun e => ne (e ▸ rfl)))

@[hol_native] theorem disjoint_support [Zero β] [DecidableEq β] (s : Finset (Finset α)) (f : α → β) :
    (∀ (t u : _root_.Set α) x, t ∈ (↑(s.map Finset.coeEmb.toEmbedding) : _root_.Set _) ∧
      u ∈ (↑(s.map Finset.coeEmb.toEmbedding) : _root_.Set _) ∧ ¬t = u ∧ x ∈ t ∧ x ∈ u → f x = 0) =
    (s : _root_.Set (Finset α)).PairwiseDisjoint (fun t => t.filter fun x => f x ≠ 0) := by
  simp only [Finset.mem_coe, Finset.mem_map]
  apply propext
  constructor
  · intro h a ha b hb ne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_filter.mp hx).2 (h _ _ x ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩,
      Finset.coe_injective.ne ne, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hy).1⟩)
  · rintro h _ _ x ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ne, hx, hy⟩
    by_contra hn
    exact Finset.disjoint_left.mp (h ha hb fun e => ne (e ▸ rfl))
      (Finset.mem_filter.mpr ⟨hx, hn⟩) (Finset.mem_filter.mpr ⟨hy, hn⟩)

@[hol_light_simp] theorem hol_card [Nonempty α] (s : Finset α) :
    s.card = Const.CARD (pred (s : _root_.Set α)) := (card_finset s).symm

@[hol_light_simp] theorem hol_member (i : α) (s : Finset α) :
    (i ∈ s) = pred (s : _root_.Set α) i := rfl

@[hol_light_simp] theorem hol_disjoint (s : _root_.Set α) (t : α → Finset β) :
    s.PairwiseDisjoint t = (∀ i j, i ∈ s ∧ j ∈ s ∧ ¬i = j → Disjoint (t i) (t j)) :=
  propext ⟨fun h _ _ p => h p.1 p.2.1 p.2.2,
    fun h _ hi _ hj ne => h _ _ ⟨hi, hj, ne⟩⟩

-- HOL has products but no dependent pairs. Reduce the sigma fold before
-- the usual sum/product rule can expose the index type to the reifier.
attribute [hol_light_simp] Finset.coe_biUnion
run_meta
  for thm in [``Finset.sum_sigma, ``Finset.prod_sigma, ``Finset.card_sigma] do
    Lean.Meta.addSimpTheorem Export.holLightSimpExt thm false false .global (eval_prio high)

end HOL.Mathlib.FiniteFamilies
