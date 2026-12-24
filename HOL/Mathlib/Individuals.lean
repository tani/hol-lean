import HOL.Mathlib.Representations

namespace HOL.Mathlib.Individuals
open Export Export.Num
open _root_.Set (MapsTo range)
noncomputable section

private theorem missing_iff {α : Type} (f : α → α) :
    (∃ z, (∀ x y, f x = f y ↔ x = y) ∧ ∀ x, ¬f x = z) ↔
      Function.Injective f ∧ ¬Function.Surjective f := by
  constructor
  · rintro ⟨z, hi, hz⟩
    exact ⟨fun _ _ => (hi _ _).mp, fun hs => hz _ (hs z).choose_spec⟩
  · rintro ⟨hi, hn⟩
    obtain ⟨z, hz⟩ := not_forall.mp hn
    exact ⟨z, fun _ _ => hi.eq_iff, fun x h => hz ⟨x, h⟩⟩

private theorem bundled {α : Type} :
    (∃ f : α → α, Function.Injective f ∧ ¬Function.Surjective f) ↔
    (∃ f : α ↪ α, ¬Function.Surjective f) :=
  ⟨fun ⟨f, hi, hn⟩ => ⟨⟨f, hi⟩, hn⟩, fun ⟨f, hn⟩ => ⟨f, f.injective, hn⟩⟩

@[hol_native] theorem native_embedding :
    (∃ (f : Individual → Individual) (z : Individual), (∀ x y, f x = f y ↔ x = y) ∧ ∀ x, ¬f x = z) =
      (∃ f : Individual ↪ Individual, ¬Function.Surjective f) :=
  propext ((exists_congr missing_iff).trans bundled)

-- The infinity axiom chooses an injection and a point outside its image.
-- It does not say that they are Nat.succ and Nat.zero on the whole carrier.
def step : Individual ↪ Individual := ⟨IND_SUC, fun {m n} h => (ind_spec.1 m n).mp h⟩
def origin : {x : Individual // x ∉ range step} :=
  ⟨IND_0, fun ⟨i, hi⟩ => ind_spec.2 i hi⟩

@[hol_native] theorem native_step : IND_SUC = ⇑step := rfl
@[hol_native] theorem native_origin : IND_0 = origin.val := rfl

@[hol_native] theorem native_step_injective :
    (∀ x y, step x = step y ↔ x = y) = Function.Injective step :=
  propext ⟨fun h _ _ => (h _ _).mp, fun h _ _ => h.eq_iff⟩

@[hol_native] theorem native_step_misses_origin :
    (∀ x, ¬step x = origin.val) = (origin.val ∉ range step) :=
  propext not_exists.symm

local notation "iterates" f:max z:max => (fun n : ℕ => f^[n] z)

namespace Orbit
variable {α β : Type*} {f : α ↪ α} {z : α}

theorem injective (hz : z ∉ range f) : Function.Injective (iterates f z) := by
  have le {m n : ℕ} (h : f^[m] z = f^[n] z) : m ≤ n := by
    apply Nat.sub_eq_zero_iff_le.mp
    have he := Function.iterate_cancel f.injective h
    cases hk : m - n with
    | zero => rfl
    | succ k =>
      rw [hk, Function.iterate_succ_apply'] at he
      exact (hz ⟨_, he⟩).elim
  exact fun _ _ h => Nat.le_antisymm (le h) (le h.symm)

/-- Only the orbit, not the entire carrier, is in bijection with the naturals. -/
def equiv (hz : z ∉ range f) : ℕ ≃ range (iterates f z) :=
  Equiv.ofInjective _ (injective hz)

theorem equiv_succ (hz : z ∉ range f) (n : ℕ) :
    (equiv hz (n + 1)).val = f (equiv hz n).val :=
  Function.iterate_succ_apply' f n z

/-- Send the nth point of a free orbit to the nth point of any orbit.
    Equivariance is required only on the source orbit. -/
def lift (f : α ↪ α) (z : α) (g : β → β) (w : β) : α → β :=
  (iterates g w) ∘ Function.invFun (iterates f z)

variable (hz : z ∉ range f) (g : β → β) (w : β)
include hz

theorem lift_iterate (n : ℕ) : lift f z g w (f^[n] z) = g^[n] w :=
  congrArg (iterates g w) (Function.leftInverse_invFun (injective hz) n)

theorem lift_zero : lift f z g w z = w := lift_iterate hz g w 0

theorem lift_step {x : α} (hx : x ∈ range (iterates f z)) :
    lift f z g w (f x) = g (lift f z g w x) := by
  obtain ⟨n, rfl⟩ := hx
  rw [← Function.iterate_succ_apply' f, lift_iterate hz, lift_iterate hz,
    Function.iterate_succ_apply']

theorem lift_image : lift f z g w '' range (iterates f z) = range (iterates g w) := by
  rw [← _root_.Set.range_comp]
  exact congrArg _root_.Set.range (funext (lift_iterate hz g w))

theorem lift_step_image :
    lift f z g w '' (f '' range (iterates f z)) = g '' range (iterates g w) := by
  rw [← lift_image hz g w, _root_.Set.image_image, _root_.Set.image_image]
  exact _root_.Set.image_congr fun _ hx => lift_step hz g w hx

end Orbit

-- Conjugate a shift on a countable subset so that the one omitted point
-- is the requested z. The shift fixes the rest of the carrier.
private theorem shift {α : Type} (i : ℕ ↪ α) (z : α) :
    ∃ f : α ↪ α, range f = {z}ᶜ := by
  classical
  let d := ((Equiv.ofInjective i i.injective).sumCongr (Equiv.refl (↥(range i)ᶜ))).trans
    (Equiv.Set.sumCompl (range i))
  let e := d.trans (Equiv.swap (d (.inl 0)) z)
  have he : e (.inl 0) = z := Equiv.swap_apply_left _ _
  let s := Sum.map Nat.succ (id : ↥(range i)ᶜ → ↥(range i)ᶜ)
  have hs : Function.Injective s := Sum.map_injective.mpr ⟨Nat.succ_injective, Function.injective_id⟩
  refine ⟨⟨e ∘ s ∘ e.symm, e.injective.comp (hs.comp e.symm.injective)⟩, ?_⟩
  ext y
  rw [_root_.Set.mem_compl_singleton_iff, ← he]
  constructor
  · rintro ⟨x, rfl⟩ h
    have hx : s (e.symm x) = .inl 0 := e.injective h
    cases hw : e.symm x <;> simp [s, hw] at hx
  · obtain ⟨x, rfl⟩ := e.surjective y
    intro hx
    obtain ⟨w, rfl⟩ : ∃ w, s w = x := by
      match x with
      | .inl 0 => exact (hx rfl).elim
      | .inl (n + 1) => exact ⟨.inl n, rfl⟩
      | .inr a => exact ⟨.inr a, rfl⟩
    exact ⟨e w, congrArg (e ∘ s) (e.symm_apply_apply w)⟩

-- Embed the actual free orbit into the target. Only this private embedding
-- uses the countable model of ind; no rewrite identifies ind with num.
private def copyOrbit {f : Individual ↪ Individual} {a : Individual} (ha : a ∉ range f)
    (α : Type) [Infinite α] : ℕ ↪ α :=
  (⟨iterates f a, Orbit.injective ha⟩ : ℕ ↪ Individual).trans (Infinite.natEmbedding α)

private theorem not_surjective {α : Type} {f : α ↪ α} {z : α} (hf : range f = {z}ᶜ) :
    ¬Function.Surjective f := by
  intro hs
  have hz : z ∈ range f := hs _
  simp [hf] at hz

private theorem dedekind_infinite {α : Type} (i : Infinite α → ℕ ↪ α) :
    Infinite α ↔ ∃ f : α ↪ α, ¬Function.Surjective f := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := shift (i h) (i h 0)
    exact ⟨f, not_surjective hf⟩
  · rintro ⟨f, hn⟩
    exact ⟨fun _ => hn (Finite.surjective_of_injective f.injective)⟩

theorem native_infinity :
    (∃ f : Individual → Individual, Function.Injective f ∧ ¬Function.Surjective f) =
      Infinite Individual :=
  propext (bundled.trans (dedekind_infinite fun _ => Infinite.natEmbedding Individual).symm)

private local instance modelInfinite : Infinite Individual := inferInstanceAs (Infinite ℕ)

@[hol_native] theorem native_characterization :
    (∃ f : Individual → Individual, Function.Injective f ∧ ¬Function.Surjective f) =
    (∀ {α : Type}, Infinite α ↔ ∃ f : α ↪ α, ¬Function.Surjective f) := by
  apply propext
  constructor
  · intro h α
    obtain ⟨f, hn⟩ := bundled.mp h
    obtain ⟨a, ha⟩ := not_forall.mp hn
    exact dedekind_infinite fun _ => copyOrbit (f := f) (a := a) ha α
  · exact fun h => bundled.mpr (h.mp modelInfinite)

@[hol_native] theorem native_shift :
    (∃ f : Individual ↪ Individual, ¬Function.Surjective f) =
    (∀ {α : Type} [Infinite α] (z : α), ∃ f : α ↪ α, range f = {z}ᶜ) := by
  apply propext
  constructor
  · rintro ⟨f, hn⟩ α _ z
    obtain ⟨a, ha⟩ := not_forall.mp hn
    exact shift (copyOrbit (f := f) (a := a) ha α) z
  · intro h
    obtain ⟨f, hf⟩ := h origin.val
    exact ⟨f, not_surjective hf⟩

local notation "chosenStep" α:max =>
  (Classical.epsilon fun f : α → α => Function.Injective f ∧ ¬Function.Surjective f)
local notation "chosenPoint" f:max => (Classical.epsilon fun z => z ∉ range f)

-- Preserve both sequential choices, not just the existence of some pair
-- with the same properties. The second predicate uses the first choice.
theorem step_eq_choice : ⇑step = chosenStep Individual := by
  change IND_SUC = _
  unfold IND_SUC
  apply congrArg Classical.epsilon
  funext f
  simp only [eq_iff_iff, missing_iff]

theorem origin_eq_choice : origin.val = chosenPoint (chosenStep Individual) := by
  rw [← step_eq_choice]
  change IND_0 = chosenPoint IND_SUC
  unfold IND_0
  apply congrArg Classical.epsilon
  funext z
  exact propext ⟨fun h ⟨x, hx⟩ => h.2 x hx, fun h => ⟨ind_spec.1, fun x hx => h ⟨x, hx⟩⟩⟩

private theorem choose_spec {α : Type} [Infinite α] (hi : Function.Injective step)
    (hz : origin.val ∉ range step) :
    Function.Injective (chosenStep α) ∧ chosenPoint (chosenStep α) ∉ range (chosenStep α) := by
  have h := (dedekind_infinite (α := α) fun _ =>
    copyOrbit (f := ⟨step, hi⟩) (a := origin.val) hz α).mp inferInstance
  have hs := Classical.epsilon_spec (bundled.mpr h)
  exact ⟨hs.1, Classical.epsilon_spec (p := fun z => z ∉ range (chosenStep α))
    (not_forall.mp hs.2)⟩

@[hol_native] theorem native_chosen_injective :
    Function.Injective step = (∀ {α : Type} [Infinite α], Function.Injective (chosenStep α)) := by
  apply propext
  refine ⟨fun h _ _ => (choose_spec h origin.property).1, fun h => ?_⟩
  rw [step_eq_choice]
  exact h

@[hol_native] theorem native_chosen_point :
    (origin.val ∉ range step) =
    (∀ {α : Type} [Infinite α], chosenPoint (chosenStep α) ∉ range (chosenStep α)) := by
  apply propext
  refine ⟨fun h _ _ => (choose_spec step.injective h).2, fun h => ?_⟩
  rw [origin_eq_choice, step_eq_choice]
  exact h

@[hol_native] theorem native_chosen_spec :
    ((∀ {α : Type} [Infinite α], Function.Injective (chosenStep α)) ∧
      (∀ {α : Type} [Infinite α], chosenPoint (chosenStep α) ∉ range (chosenStep α))) =
    (∀ {α : Type} [Infinite α], Function.Injective (chosenStep α) ∧
      chosenPoint (chosenStep α) ∉ range (chosenStep α)) := by
  simp only [forall_and]

namespace Dedekind
hol_export INFINITY_AX as infinite_iff
hol_export IND_SUC_0_EXISTS as exists_shift
hol_export IND_SUC_SPEC as spec
hol_export IND_SUC_INJ as injective
hol_export IND_SUC_0 as misses
end Dedekind

theorem individual_infinite : Infinite Individual :=
  Dedekind.infinite_iff.mpr ⟨step, fun hs => origin.property (hs _)⟩

theorem exists_embedding : ∃ f : Individual ↪ Individual, ¬Function.Surjective f :=
  native_shift.mpr Dedekind.exists_shift

theorem step_spec : Function.Injective step ∧ origin.val ∉ range step := by
  rw [origin_eq_choice, step_eq_choice]
  exact Dedekind.spec

theorem step_injective : Function.Injective step := by
  rw [step_eq_choice]
  exact Dedekind.injective

theorem step_misses_origin : origin.val ∉ range step := by
  rw [origin_eq_choice, step_eq_choice]
  exact Dedekind.misses

local notation "orbitFn" => (iterates step origin.val)
local notation "orbitSet" => range orbitFn

theorem iterate_injective : Function.Injective orbitFn := Orbit.injective origin.property

def orbitEquiv : ℕ ≃ orbitSet := Orbit.equiv origin.property

theorem orbit_succ (n : ℕ) : (orbitEquiv (n + 1)).val = step (orbitEquiv n).val :=
  Orbit.equiv_succ origin.property n

@[hol_native] theorem orbit_closed :
    (∀ i ∈ orbitSet, step i ∈ orbitSet) = MapsTo step orbitSet orbitSet := rfl

@[hol_native] theorem orbit_induction :
    (∀ p : Individual → Prop, p origin.val ∧ (∀ i, p i → p (step i)) → ∀ i ∈ orbitSet, p i) =
    (∀ s : _root_.Set Individual, origin.val ∈ s ∧ MapsTo step s s → orbitSet ⊆ s) := by
  apply propext
  exact ⟨fun h s hs i hi => h (· ∈ s) ⟨hs.1, fun _ hx => hs.2 hx⟩ i hi,
    fun h p hp _ hi => h {i | p i} ⟨hp.1, fun _ => hp.2 _⟩ hi⟩

@[hol_native] theorem orbit_cases :
    (∀ x, x ∈ orbitSet ↔ x = origin.val ∨ ∃ i, x = step i ∧ i ∈ orbitSet) =
    (orbitSet = Insert.insert origin.val (step '' orbitSet)) := by
  simp only [_root_.Set.ext_iff, _root_.Set.mem_insert_iff, _root_.Set.mem_image]
  apply propext
  exact forall_congr' fun _ => iff_congr Iff.rfl (or_congr Iff.rfl
    (exists_congr fun _ => and_comm.trans (and_congr_right fun _ => eq_comm)))

@[hol_native] theorem orbit_left_inverse :
    (∀ n, Function.invFun orbitFn (step^[n] origin.val) = n) =
    Function.LeftInverse (Function.invFun orbitFn) orbitFn := rfl

@[hol_native] theorem orbit_roundtrip (x : Individual) :
    (step^[Function.invFun orbitFn x] origin.val = x) =
      Function.IsFixedPt (orbitFn ∘ Function.invFun orbitFn) x := rfl

-- Push closure and the cases equation along the orbit map. For induction
-- pull the invariant back, intersecting with the orbit: equivariance need
-- not hold at arbitrary individuals. No freeness of the target is needed.
@[hol_native] theorem native_rules :
    (origin.val ∈ orbitSet ∧ MapsTo step orbitSet orbitSet) =
    (∀ {α : Type} (f : α → α) (z : α),
      z ∈ range (iterates f z) ∧ MapsTo f (range (iterates f z)) (range (iterates f z))) := by
  apply propext
  refine ⟨fun h α f z => ?_, fun h => h step origin.val⟩
  have hz := _root_.Set.mem_image_of_mem (Orbit.lift step origin.val f z) h.1
  have hs := _root_.Set.image_mono (f := Orbit.lift step origin.val f z) h.2.image_subset
  rw [Orbit.lift_zero origin.property, Orbit.lift_image origin.property] at hz
  rw [Orbit.lift_step_image origin.property, Orbit.lift_image origin.property] at hs
  exact ⟨hz, _root_.Set.mapsTo_iff_image_subset.mpr hs⟩

@[hol_native] theorem native_induction :
    (∀ s : _root_.Set Individual, origin.val ∈ s ∧ MapsTo step s s → orbitSet ⊆ s) =
    (∀ {α : Type} (f : α → α) (z : α) (s : _root_.Set α),
      z ∈ s ∧ MapsTo f s s → range (iterates f z) ⊆ s) := by
  apply propext
  refine ⟨fun h α f z s hs => ?_, fun h => h step origin.val⟩
  rw [← Orbit.lift_image origin.property f z, _root_.Set.image_subset_iff]
  refine (h (orbitSet ∩ Orbit.lift step origin.val f z ⁻¹' s) ?_).trans _root_.Set.inter_subset_right
  constructor
  · refine ⟨⟨0, rfl⟩, ?_⟩
    rw [_root_.Set.mem_preimage, Orbit.lift_zero origin.property]
    exact hs.1
  · rintro x ⟨hx, hx'⟩
    constructor
    · obtain ⟨n, rfl⟩ := hx
      exact ⟨n + 1, Function.iterate_succ_apply' ..⟩
    · rw [_root_.Set.mem_preimage, Orbit.lift_step origin.property f z hx]
      exact hs.2 hx'

@[hol_native] theorem native_cases :
    (orbitSet = Insert.insert origin.val (step '' orbitSet)) =
    (∀ {α : Type} (f : α → α) (z : α),
      range (iterates f z) = Insert.insert z (f '' range (iterates f z))) := by
  apply propext
  refine ⟨fun h α f z => ?_, fun h => h step origin.val⟩
  have he := congrArg (_root_.Set.image (Orbit.lift step origin.val f z)) h
  rwa [_root_.Set.image_insert_eq, Orbit.lift_zero origin.property,
    Orbit.lift_step_image origin.property, Orbit.lift_image origin.property] at he

-- The two index fibres are the same predicate on ℕ. Transport the choice
-- itself, without fixing a new default or comparing off-orbit points.
private theorem index_eq {α : Type} {f : α ↪ α} {z : α} (hz : z ∉ range f) (n : ℕ) :
    Function.invFun orbitFn (step^[n] origin.val) = Function.invFun (iterates f z) (f^[n] z) := by
  rw [← epsilon_invFun, ← epsilon_invFun]
  exact congrArg Classical.epsilon (funext fun _ =>
    propext (iterate_injective.eq_iff.trans (Orbit.injective hz).eq_iff.symm))

@[hol_native] theorem native_left_inverse :
    Function.LeftInverse (Function.invFun orbitFn) orbitFn =
    (∀ {α : Type} (f : α ↪ α) (z : α), z ∉ range f →
      Function.LeftInverse (Function.invFun (iterates f z)) (iterates f z)) :=
  propext ⟨fun h _ _ _ hz n => (index_eq hz n).symm.trans (h n),
    fun h => h step origin.val origin.property⟩

@[hol_native] theorem native_roundtrip :
    (∀ x, x ∈ orbitSet ↔ Function.IsFixedPt (orbitFn ∘ Function.invFun orbitFn) x) =
    (∀ {α : Type} (f : α ↪ α) (z : α), z ∉ range f → ∀ x, x ∈ range (iterates f z) ↔
      Function.IsFixedPt ((iterates f z) ∘ Function.invFun (iterates f z)) x) := by
  apply propext
  refine ⟨fun h α f z hz x => ⟨?_, fun hx => ⟨_, hx⟩⟩, fun h => h step origin.val origin.property⟩
  rintro ⟨n, rfl⟩
  have hi := iterate_injective ((h _).mp ⟨n, rfl⟩)
  exact congrArg (iterates f z) ((index_eq hz n).symm.trans hi)

@[hol_native] theorem native_zero :
    (0 = Function.invFun orbitFn origin.val) =
    (∀ {α : Type} (f : α ↪ α) (z : α), z ∉ range f → 0 = Function.invFun (iterates f z) z) :=
  propext ⟨fun h _ _ _ hz => h.trans (index_eq hz 0), fun h => h step origin.val origin.property⟩

@[hol_native] theorem native_succ :
    (∀ n : ℕ, n + 1 = Function.invFun orbitFn (step (step^[n] origin.val))) =
    (∀ {α : Type} (f : α ↪ α) (z : α), z ∉ range f →
      ∀ n : ℕ, n + 1 = Function.invFun (iterates f z) (f (f^[n] z))) := by
  apply propext
  refine ⟨fun h α f z hz n => (h n).trans ?_, fun h => h step origin.val origin.property⟩
  simpa only [Function.iterate_succ_apply'] using index_eq hz (n + 1)

namespace Orbit
hol_export NUM_REP_RULES as rules
hol_export NUM_REP_INDUCT as induction
hol_export NUM_REP_CASES as cases
hol_export num_tydef_1 as left_inverse
hol_export num_tydef_2 as roundtrip
hol_export ZERO_DEF as zero_index
hol_export SUC_DEF as succ_index
end Orbit

-- Recover the exact equations for the particular choices made by HOL.
theorem orbit_rules : origin.val ∈ orbitSet ∧ MapsTo step orbitSet orbitSet :=
  Orbit.rules step origin.val

theorem orbit_subset (s : _root_.Set Individual) : origin.val ∈ s ∧ MapsTo step s s → orbitSet ⊆ s :=
  Orbit.induction step origin.val s

theorem orbit_eq_insert : orbitSet = Insert.insert origin.val (step '' orbitSet) :=
  Orbit.cases step origin.val

theorem orbit_invFun_left : Function.LeftInverse (Function.invFun orbitFn) orbitFn :=
  Orbit.left_inverse step origin.val origin.property

theorem mem_orbit_iff_fixed (x : Individual) :
    x ∈ orbitSet ↔ Function.IsFixedPt (orbitFn ∘ Function.invFun orbitFn) x :=
  Orbit.roundtrip step origin.val origin.property x

theorem orbit_zero_index : 0 = Function.invFun orbitFn origin.val :=
  Orbit.zero_index step origin.val origin.property

theorem orbit_succ_index (n : ℕ) : n + 1 = Function.invFun orbitFn (step (step^[n] origin.val)) :=
  Orbit.succ_index step origin.val origin.property n

-- The total inverse has one fixed default outside the orbit. Neither
-- this default nor membership of an arbitrary individual is specified.
theorem inverse_off_orbit {x : Individual} (hx : x ∉ orbitSet) :
    Function.invFun orbitFn x = Classical.choice (inferInstance : Nonempty ℕ) :=
  Function.invFun_neg hx

@[hol_light_simp] theorem step_hol : ⇑step = IND_SUC := rfl
@[hol_light_simp] theorem hol_origin : origin.val = IND_0 := rfl
@[hol_light_simp] theorem hol_orbit (n : ℕ) : IND_SUC^[n] IND_0 = dest_num n :=
  congrFun dest_iterate.symm n
@[hol_light_simp] theorem hol_inverse : Function.invFun dest_num = mk_num := mk_inv.symm
@[hol_light_simp high] theorem hol_range : range dest_num = _root_.Set.ofPred NUM_REP :=
  _root_.Set.ext fun i => (num_rep_iff i).symm
theorem hol_orbit_set : orbitSet = _root_.Set.ofPred NUM_REP :=
  (congrArg _root_.Set.range dest_iterate.symm).trans hol_range
@[hol_light_simp high] theorem hol_mem (i : Individual) :
    (i ∈ _root_.Set.ofPred NUM_REP) = NUM_REP i := rfl

-- Match the whole laws before generic rules split up the embedding,
-- iteration, sets or quantified predicates.
run_meta
  -- The general range-to-image rule must not unfold the orbit first.
  Lean.Meta.addSimpTheorem Export.holLightSimpExt ``hol_orbit_set
    (post := false) (inv := false) .global (eval_prio high)
  for thm in [``native_infinity, ``native_characterization, ``native_embedding, ``native_shift,
      ``native_chosen_spec, ``native_chosen_injective, ``native_chosen_point, ``native_step_injective,
      ``native_step_misses_origin, ``orbit_closed, ``orbit_induction, ``orbit_cases,
      ``orbit_roundtrip, ``native_rules, ``native_induction, ``native_cases,
      ``native_left_inverse, ``native_roundtrip, ``native_zero, ``native_succ] do
    Lean.Meta.addSimpTheorem Export.holLightSimpExt thm
      (post := false) (inv := true) .global (eval_prio high)

end
end HOL.Mathlib.Individuals
