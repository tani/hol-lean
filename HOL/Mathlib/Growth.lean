import HOL.Mathlib.Sequences

namespace HOL.Mathlib.Growth
open Filter Asymptotics
open scoped NNReal

-- Rounding the constant upwards is valid even when g vanishes. The filter
-- stays explicit: ⊤ means every index, atTop only a tail of the sequence.
theorem nat_bigO {ι : Type} (l : Filter ι) (f g : ι → ℕ) :
    (∃ C : ℕ, ∀ᶠ i in l, f i ≤ C * g i) ↔
      (fun i => (f i : ℝ)) =O[l] (fun i => (g i : ℝ)) := by
  simp only [isBigO_iff, Real.norm_natCast]
  constructor
  · rintro ⟨C, h⟩
    exact ⟨C, h.mono fun i hi => by simpa only [Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hi⟩
  · rintro ⟨c, h⟩
    obtain ⟨C, hc⟩ := exists_nat_ge c
    refine ⟨C, h.mono fun i hi => (Nat.cast_le (α := ℝ)).mp ?_⟩
    rw [Nat.cast_mul]
    exact hi.trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))

@[hol_native] theorem tail (p : ℕ → Prop) :
    (∃ N, ∀ n, N ≤ n → p n) = (∀ᶠ n in atTop, p n) := propext eventually_atTop.symm

@[hol_native] theorem uniform_tail (p : ℕ → ℕ → Prop) :
    (∃ N, ∀ m n, N ≤ n → p m n) = (∀ᶠ n in atTop, ∀ m, p m n) := by
  rw [eventually_atTop]
  exact propext (exists_congr fun _ => ⟨fun h n hn m => h m n hn, fun h m n hn => h n hn m⟩)

@[hol_native] theorem joint_tail (p : ℕ → ℕ → Prop) :
    (∃ N, ∀ m n, N ≤ m ∧ N ≤ n → p m n) =
      (∀ᶠ z : ℕ × ℕ in atTop, p z.1 z.2) := by
  rw [eventually_atTop_prod_self]
  simp only [and_imp]

@[hol_native] theorem eventual_bound {ι : Type} (l : Filter ι) (f g : ι → ℕ) :
    (∃ C : ℕ, ∀ᶠ i in l, f i ≤ C * g i) =
      ((fun i => (f i : ℝ)) =O[l] (fun i => (g i : ℝ))) := propext (nat_bigO l f g)

theorem bigO {ι : Type} (l : Filter ι) (f g : ι → ℕ) :
    ((fun i => (f i : ℝ)) =O[l] (fun i => (g i : ℝ))) =
      (∃ C : ℕ, ∀ᶠ i in l, f i ≤ C * g i) := (eventual_bound l f g).symm

@[hol_light_simp] theorem atTop_nat (p : ℕ → Prop) :
    (∀ᶠ n in atTop, p n) = (∃ N, ∀ n, N ≤ n → p n) := (tail p).symm

@[hol_light_simp] theorem atTop_pair (p : ℕ × ℕ → Prop) :
    (∀ᶠ z in atTop, p z) = (∃ N, ∀ m n, N ≤ m ∧ N ≤ n → p (m, n)) :=
  (joint_tail (Function.curry p)).symm

@[hol_light_simp] theorem everywhere {ι : Type} (p : ι → Prop) :
    (∀ᶠ i in ⊤, p i) = (∀ i, p i) := propext eventually_top

@[hol_native] theorem bounded (f : ℕ → ℕ) :
    (∃ B, ∀ n, f n ≤ B) = BddAbove (_root_.Set.range f) := by
  simp only [bddAbove_def, _root_.Set.forall_mem_range]

@[hol_native] theorem bounded_error (f g : ℕ → ℕ) :
    (∃ B, ∀ n, f n ≤ g n + B) = BddAbove (_root_.Set.range (f - g)) := by
  simp only [← bounded, Pi.sub_apply, Nat.sub_le_iff_le_add']

@[hol_native] theorem tail_error (f g : ℕ → ℕ) :
    (∃ B, ∀ᶠ n in atTop, f n ≤ g n + B) = IsBoundedUnder (· ≤ ·) atTop (f - g) := by
  simp only [IsBoundedUnder, IsBounded, eventually_map, Pi.sub_apply, Nat.sub_le_iff_le_add']

@[hol_native] theorem unbounded_error (f g : ℕ → ℕ) :
    (∀ B, ∃ n, ¬n = 0 ∧ g n + B < f n) =
      (¬ BddAbove ((f - g) '' _root_.Set.Ioi 0)) := by
  simp only [not_bddAbove_iff, _root_.Set.exists_mem_image, _root_.Set.mem_Ioi, Nat.pos_iff_ne_zero,
    Pi.sub_apply, Nat.lt_sub_iff_add_lt, Nat.add_comm]

-- A linear bound with an intercept must include the value at index 0.
theorem affine_bound {ι : Type} (l : Filter ι) (f g : ι → ℕ) :
    (∃ A B, ∀ᶠ i in l, f i ≤ A * g i + B) =
      ((fun i => (f i : ℝ)) =O[l] (fun i => ((g i + 1 : ℕ) : ℝ))) := by
  rw [← nat_bigO]
  simp only [Nat.mul_succ]
  apply propext
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨max a b, h.mono fun i hi => hi.trans (Nat.add_le_add
      (Nat.mul_le_mul_right (g i) (le_max_left _ _)) (le_max_right _ _))⟩
  · exact fun ⟨c, h⟩ => ⟨c, c, h⟩

@[hol_native] theorem affine (f : ℕ → ℕ) :
    (∃ A : ℕ, BddAbove (_root_.Set.range (f - fun n => A * n))) =
      ((fun n => (f n : ℝ)) =O[⊤] (fun n : ℕ => ((n + 1 : ℕ) : ℝ))) := by
  rw [← affine_bound ⊤ f (fun n => n)]
  simp only [← bounded_error, eventually_top]

-- One pair of constants works for the entire strip, including its boundary.
@[hol_native] theorem strip (f : ℕ → ℕ → ℕ) (N : ℕ) :
    (∃ A B, ∀ m n, m ≤ N → f m n ≤ A * n + B) =
      ((fun z : ℕ × ℕ => (f z.1 z.2 : ℝ)) =O[𝓟 {z | z.1 ≤ N}] (fun z => ((z.2 + 1 : ℕ) : ℝ))) := by
  rw [← affine_bound]
  simp only [eventually_principal, Prod.forall, _root_.Set.mem_ofPred_eq]

@[hol_native low] theorem uniform_bound (f g : ℕ → ℕ → ℕ) :
    (∃ C, ∀ m n, f m n ≤ C * g m n) =
      ((fun z : ℕ × ℕ => (f z.1 z.2 : ℝ)) =O[⊤] (fun z => (g z.1 z.2 : ℝ))) := by
  rw [← nat_bigO]
  simp only [eventually_top, Prod.forall]

@[hol_native] theorem uniform_affine (f : ℕ → ℕ → ℕ) :
    (∃ C, ∀ m n, f m n ≤ C * m + C) =
      ((fun z : ℕ × ℕ => (f z.1 z.2 : ℝ)) =O[⊤] (fun z => ((z.1 + 1 : ℕ) : ℝ))) := by
  rw [← nat_bigO]
  simp only [eventually_top, Prod.forall, Nat.mul_succ]

@[hol_native] theorem bounded_pair (f : ℕ → ℕ → ℕ) :
    (∃ B, ∀ m n, f m n ≤ B) = BddAbove (_root_.Set.range (Function.uncurry f)) := by
  simp only [bddAbove_def, _root_.Set.forall_mem_range, Prod.forall, Function.uncurry_apply_pair]

theorem dist_cast (m n : ℕ) : Dist.dist m n = (Nat.dist m n : ℝ) := by
  rw [Nat.dist_eq]
  rcases le_total m n with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]

theorem lipschitz (f : ℕ → ℕ) :
    (∃ C, ∀ m n, Nat.dist (f m) (f n) ≤ C * Nat.dist m n) = (∃ K, LipschitzWith K f) := by
  apply propext
  simp only [lipschitzWith_iff_dist_le_mul, dist_cast]
  constructor
  · rintro ⟨C, h⟩
    refine ⟨C, fun m n => ?_⟩
    rw [NNReal.coe_natCast, ← Nat.cast_mul, Nat.cast_le]
    exact h m n
  · rintro ⟨K, h⟩
    obtain ⟨C, hc⟩ := exists_nat_ge (K : ℝ)
    refine ⟨C, fun m n => (Nat.cast_le (α := ℝ)).mp ?_⟩
    rw [Nat.cast_mul]
    exact (h m n).trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))

@[hol_native] theorem global_lipschitz (f : ℕ → ℕ) :
    ((fun z : ℕ × ℕ => (Nat.dist (f z.1) (f z.2) : ℝ)) =O[⊤] (fun z => (Nat.dist z.1 z.2 : ℝ))) =
      (∃ K, LipschitzWith K f) := by
  rw [← uniform_bound (fun m n => Nat.dist (f m) (f n)) Nat.dist, lipschitz]

theorem hol_lipschitz (f : ℕ → ℕ) :
    (∃ K, LipschitzWith K f) = (∃ C, ∀ m n, Nat.dist (f m) (f n) ≤ C * Nat.dist m n) :=
  (lipschitz f).symm

@[hol_native] theorem two_sided {ι : Type} (l : Filter ι) (f g : ι → ℝ) :
    (f =O[l] g ∧ g =O[l] f) = (f =Θ[l] g) := rfl

@[hol_light_simp] theorem theta {ι : Type} (l : Filter ι) (f g : ι → ℝ) :
    (f =Θ[l] g) = (f =O[l] g ∧ g =O[l] f) := rfl

-- A bare cast is eta-reduced, so it does not match the composed cast in bigO.
theorem upper (l : Filter ℕ) (f : ℕ → ℕ) :
    ((fun n => (f n : ℝ)) =O[l] (fun n : ℕ => (n : ℝ))) =
      (∃ C : ℕ, ∀ᶠ n in l, f n ≤ C * n) := bigO l f (fun n => n)

theorem lower (l : Filter ℕ) (f : ℕ → ℕ) :
    ((fun n : ℕ => (n : ℝ)) =O[l] (fun n => (f n : ℝ))) =
      (∃ C : ℕ, ∀ᶠ n in l, n ≤ C * f n) := bigO l (fun n => n) f

open Sequences

/-- A bounded error from a real slope implies HOL's cross-product bound.
    This argument also covers zero indices: it does not divide by m or n. -/
theorem isNadd_of_bounded_deviation {f : ℕ → ℕ} {r : ℝ≥0}
    (h : BddAbove (_root_.Set.range fun n : ℕ => Dist.dist (f n : ℝ≥0) (r * n))) :
    IsNadd f := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨B, hB⟩ := exists_nat_ge b
  have bound (m n : ℕ) : |(m : ℝ) * f n - r * (m * n : ℝ)| ≤ m * (B : ℝ) := by
    have hn := (hb (_root_.Set.mem_range_self n)).trans hB
    rw [NNReal.dist_eq, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_natCast] at hn
    rw [mul_left_comm (r : ℝ), ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)
  refine ⟨B, fun m n => (Nat.cast_le (α := ℝ)).mp ?_⟩
  rw [← dist_cast, Nat.dist_eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_add,
    mul_comm (B : ℝ), add_mul]
  refine (abs_sub_le _ ((r : ℝ) * (m * n : ℝ)) _).trans (add_le_add (bound m n) ?_)
  rw [abs_sub_comm, mul_comm (m : ℝ) (n : ℝ)]
  exact bound n m

@[hol_native] theorem linear_approximation (f : ℕ → ℕ) :
    IsNadd f = (∃ r : ℝ≥0, BddAbove (_root_.Set.range fun n : ℕ =>
      Dist.dist (f n : ℝ≥0) (r * n))) :=
  propext ⟨fun h => ⟨_, bounded_deviation ⟨f, h⟩⟩,
    fun ⟨_, h⟩ => isNadd_of_bounded_deviation h⟩

-- The two subtypes have equal predicates. Transport the projection, not
-- just its range: this preserves HOL's choice even for invalid inputs.
local notation "Domain" => { f : ℕ → ℕ // ∃ r : ℝ≥0,
  BddAbove (_root_.Set.range fun n : ℕ => Dist.dist (f n : ℝ≥0) (r * n)) }
local notation "inhabitedDomain" => (⟨⟨0, 0, by simp⟩⟩ : Nonempty Domain)
instance : Nonempty Domain := inhabitedDomain
local notation "project" => (@Function.invFun Domain (ℕ → ℕ) inhabitedDomain Subtype.val)
local notation "reprProject" => Function.invFun (Subtype.val : Sequence → ℕ → ℕ)

private theorem left_congr {p q : (ℕ → ℕ) → Prop} [Nonempty (Subtype p)] [Nonempty (Subtype q)]
    (e : p = q) :
    Function.LeftInverse (Function.invFun (Subtype.val : Subtype p → ℕ → ℕ)) Subtype.val =
    Function.LeftInverse (Function.invFun (Subtype.val : Subtype q → ℕ → ℕ)) Subtype.val := by
  cases e
  rfl

private theorem val_congr {p q : (ℕ → ℕ) → Prop} [Nonempty (Subtype p)] [Nonempty (Subtype q)]
    (e : p = q) (f : ℕ → ℕ) :
    (Function.invFun (Subtype.val : Subtype p → ℕ → ℕ) f).val =
    (Function.invFun (Subtype.val : Subtype q → ℕ → ℕ) f).val := by
  cases e
  rfl

@[hol_native] theorem abs_domain :
    Function.LeftInverse reprProject Subtype.val =
    Function.LeftInverse project Subtype.val := left_congr (funext linear_approximation)

theorem projection_eq (f : ℕ → ℕ) :
    Const.dest_nadd (Const.mk_nadd f) = (project f).val := by
  rw [native_dest, native_mk]
  exact val_congr (funext linear_approximation) f

@[hol_native] theorem rep_domain (f : ℕ → ℕ) :
    Function.IsFixedPt (Subtype.val ∘ reprProject) f =
    Function.IsFixedPt (Subtype.val ∘ project) f := by
  rw [Function.IsFixedPt, Function.comp_apply, ← native_mk, ← native_dest, projection_eq]
  rfl

private theorem hol_domain_left :
    Function.LeftInverse project Subtype.val =
      (∀ x : Types.nadd, Const.mk_nadd (Const.dest_nadd x) = x) := by
  rw [← abs_domain, equiv.forall_congr_left]
  simp only [hol_native]

run_meta
  Lean.Meta.addSimpTheorem Export.holLightSimpExt ``hol_domain_left false false .global (eval_prio high)
  Lean.Meta.addSimpTheorem Export.holLightSimpExt ``projection_eq false true .global (eval_prio high)

-- An equation with the projection on the right can be tested on the
-- actual terms. Unlike equality of slopes this detects a change at even
-- one index. Use the *same* projection as in nadd_rep.
private theorem fixed_terms (x : Sequence) (f : ℕ → ℕ) (h : x.val = f) :
    (x = reprProject f) = Function.IsFixedPt (Subtype.val ∘ project) f := by
  rw [← rep_domain, Function.IsFixedPt, Function.comp_apply, ← h]
  exact propext ⟨fun e => congrArg Subtype.val e.symm, fun e => Subtype.ext e.symm⟩

@[hol_native] theorem fixed_linear (k : ℕ) :
    ((k : Sequence) = reprProject (fun n => k * n)) =
      Function.IsFixedPt (Subtype.val ∘ project) (fun n => k * n) :=
  fixed_terms _ _ (val_natCast k)

@[hol_native] theorem fixed_add (x y : Sequence) :
    (x + y = reprProject (x.val + y.val)) =
      Function.IsFixedPt (Subtype.val ∘ project) (x.val + y.val) :=
  fixed_terms _ _ (val_add x y)

@[hol_native] theorem fixed_comp (x y : Sequence) :
    (x * y = reprProject (x.val ∘ y.val)) =
      Function.IsFixedPt (Subtype.val ∘ project) (x.val ∘ y.val) :=
  fixed_terms _ _ (val_mul x y)

open Classical in
@[hol_native] theorem fixed_inv (x : Sequence) :
    (x⁻¹ = if (limUnder atTop fun n : ℕ => (x.val n : ℝ≥0) / n) = 0 then 0
      else reprProject (id * id / x.val)) =
    Function.IsFixedPt (Subtype.val ∘ project)
      (if value x = 0 then 0 else id * id / x.val) := by
  rw [← fixed_terms _ _ (val_inv x), value, apply_ite reprProject]
  rw [show reprProject 0 = 0 from Function.leftInverse_invFun
    (f := (Subtype.val : Sequence → ℕ → ℕ)) Subtype.val_injective 0]

-- The defining equation x = project f turns the representative equation
-- into closure at a specified slope. Conversely closure puts f in the
-- projection's range, so the equation is recovered exactly.
private theorem projected {x : Sequence} {f : ℕ → ℕ} (h : x = reprProject f) :
    (x.val = f) = BddAbove (_root_.Set.range fun n : ℕ =>
      Dist.dist (f n : ℝ≥0) (value x * n)) := by
  apply propext
  constructor
  · rintro rfl
    exact bounded_deviation x
  · intro hf
    rw [h]
    exact Function.invFun_eq (f := (Subtype.val : Sequence → ℕ → ℕ))
      ⟨⟨f, isNadd_of_bounded_deviation hf⟩, rfl⟩

@[hol_native] theorem linear_closed (k : ℕ) :
    ((k : Sequence).val = fun n => k * n) =
      BddAbove (_root_.Set.range fun n : ℕ => Dist.dist ((k * n : ℕ) : ℝ≥0) (k * (n : ℝ≥0))) := by
  simpa only [value_natCast] using projected (natCast_project k)

@[hol_native] theorem add_closed (x y : Sequence) :
    ((x + y).val = x.val + y.val) =
      BddAbove (_root_.Set.range fun n : ℕ =>
        Dist.dist ((x.val + y.val) n : ℝ≥0) ((value x + value y) * n)) := by
  simpa only [value_add] using projected (add_project x y)

@[hol_native] theorem comp_closed (x y : Sequence) :
    ((x * y).val = x.val ∘ y.val) =
      BddAbove (_root_.Set.range fun n : ℕ =>
        Dist.dist ((x.val ∘ y.val) n : ℝ≥0) ((value x * value y) * n)) := by
  simpa only [value_mul] using projected (mul_project x y)

@[hol_native] theorem inv_closed (x : Sequence) :
    ((x⁻¹).val = if limUnder atTop (fun n : ℕ => (x.val n : ℝ≥0) / n) = 0
      then fun _ => 0 else id * id / x.val) =
      BddAbove (_root_.Set.range fun n : ℕ =>
        Dist.dist ((if value x = 0 then (0 : ℕ → ℕ) else id * id / x.val) n : ℝ≥0)
          ((value x)⁻¹ * n)) := by
  have h : x⁻¹ = reprProject (if value x = 0 then 0 else id * id / x.val) := by
    rw [inv_project, value]
    split
    · exact (Function.leftInverse_invFun (f := (Subtype.val : Sequence → ℕ → ℕ))
        Subtype.val_injective 0).symm
    · rfl
  simpa only [value_inv] using! projected h

private theorem with_slope (f : ℕ → ℕ) (r : ℝ≥0)
    (h : BddAbove (_root_.Set.range fun n : ℕ => Dist.dist (f n : ℝ≥0) (r * n))) :
    value ⟨f, isNadd_of_bounded_deviation h⟩ = r :=
  (tendsto_of_bounded_deviation h).limUnder_eq

-- A whole class is determined by its slope, even after forgetting
-- the subtype. Use the inverse only on this image, never on invalid classes.
private def slopeClass (r : ℝ≥0) : _root_.Set (ℕ → ℕ) :=
  {f | BddAbove (_root_.Set.range fun n : ℕ => Dist.dist (f n : ℝ≥0) (r * n))}

private theorem class_image (r : ℝ≥0) :
    Subtype.val '' fiber r = slopeClass r := by
  ext f
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [show r = value x from hx]
    exact bounded_deviation x
  · exact fun h => ⟨⟨f, isNadd_of_bounded_deviation h⟩, (with_slope f r h).symm, rfl⟩

@[hol_native] theorem recover_slope (r : ℝ≥0) :
    Function.invFun fiber (fiber r) = Function.invFun slopeClass (slopeClass r) := by
  have inj : Function.Injective slopeClass := by
    intro a b h
    rw [← class_image, ← class_image] at h
    exact fiber_injective ((_root_.Set.image_injective.mpr Subtype.val_injective) h)
  rw [Function.leftInverse_invFun fiber_injective, Function.leftInverse_invFun inj]

-- Forgetting the subtype embeds sets of representatives in sets of
-- functions. The inverse's arbitrary value on a non-class is irrelevant:
-- its re-encoding is necessarily a genuine class and cannot fix that set.
@[hol_native] private theorem classes_of_functions :
    (∀ s : _root_.Set Sequence, s ∈ _root_.Set.range fiber ↔
      Function.IsFixedPt (fiber ∘ Function.invFun fiber) s) =
    (∀ s : _root_.Set (ℕ → ℕ), s ∈ _root_.Set.range slopeClass ↔
      Function.IsFixedPt (slopeClass ∘ Function.invFun slopeClass) s) := by
  have transfer (r : ℝ≥0) :
      Function.IsFixedPt (fiber ∘ Function.invFun fiber) (fiber r) ↔
      Function.IsFixedPt (slopeClass ∘ Function.invFun slopeClass) (slopeClass r) := by
    rw [Function.IsFixedPt, Function.IsFixedPt, Function.comp_apply, Function.comp_apply,
      recover_slope, ← class_image, ← class_image, (_root_.Set.image_injective.mpr Subtype.val_injective).eq_iff]
  apply propext
  constructor
  · intro h s
    exact ⟨by rintro ⟨r, rfl⟩; exact (transfer r).mp ((h _).mp ⟨r, rfl⟩),
      fun he => ⟨_, he⟩⟩
  · intro h s
    exact ⟨by rintro ⟨r, rfl⟩; exact (transfer r).mpr ((h _).mp ⟨r, rfl⟩),
      fun he => ⟨_, he⟩⟩

@[hol_native_final] private theorem slopeClass_def :
    slopeClass = fun r : ℝ≥0 => {f : ℕ → ℕ |
      BddAbove (_root_.Set.range fun n : ℕ => Dist.dist (f n : ℝ≥0) (r * n))} := rfl

-- Match the pair of maps before the generic inverse and set rules
-- split them apart. Only the two laws transfer, not an off-image value.
local notation "lines" => (fun r : ℝ≥0 => _root_.Set.ofPred fun f : ℕ → ℕ =>
  BddAbove (_root_.Set.range fun n : ℕ => Dist.dist (f n : ℝ≥0) (r * n)))

private theorem hol_lines_left :
    Function.LeftInverse (Function.invFun lines) lines =
      (∀ x : Types.hreal, Const.mk_hreal (Const.dest_hreal x) = x) := by
  symm
  rw [Nonnegative.equiv.forall_congr_left]
  simp only [hol_native]
  simp only [slopeClass_def]

private theorem hol_lines_fixed :
    (∀ s, s ∈ _root_.Set.range lines ↔ Function.IsFixedPt (lines ∘ Function.invFun lines) s) =
      (∀ p, (∃ x, p = Const.nadd_eq x) ↔ Const.dest_hreal (Const.mk_hreal p) = p) := by
  simp only [hol_native]
  simp only [slopeClass_def]

run_meta
  for thm in [``hol_lines_left, ``hol_lines_fixed] do
    Lean.Meta.addSimpTheorem Export.holLightSimpExt thm false false .global (eval_prio high)

@[hol_native] theorem mem_fiber (x : Sequence) (r : ℝ≥0) :
    (x ∈ fiber r) = (value x = r) := propext eq_comm

@[hol_native] theorem given_slope (f : ℕ → ℕ) (a : ℝ≥0) (P : ℝ≥0 → Prop) :
    (∃ r : ℝ≥0, BddAbove (_root_.Set.range fun n : ℕ =>
      Dist.dist (f n : ℝ≥0) (r * n)) ∧ r = a ∧ P r) =
    (BddAbove (_root_.Set.range fun n : ℕ => Dist.dist (f n : ℝ≥0) (a * n)) ∧ P a) := by
  simp

theorem forall_values (P : _root_.Set ℝ≥0 → Prop) :
    (∀ s : _root_.Set Sequence, P (value '' s)) = (∀ t, P t) :=
  propext (_root_.Set.image_surjective.mpr value_surjective).forall.symm

@[hol_native] theorem values_nonempty (s : _root_.Set Sequence) :
    s.Nonempty = (value '' s).Nonempty := propext _root_.Set.image_nonempty.symm

-- Only descend to sets of slopes when no individual term is inspected.
open Lean Meta in
simproc_decl slopeSets (∀ _ : _root_.Set Sequence, _) := fun e => do
  let .forallE n t b _ := e | return .continue
  unless t.isAppOfArity ``_root_.Set 1 && t.appArg!.isConstOf ``Sequence do return .continue
  let s := Expr.fvar (← mkFreshFVarId)
  let u := Expr.fvar (← mkFreshFVarId)
  let body := (b.instantiate1 s).replace fun a =>
    if a.isAppOfArity ``_root_.Set.image 4 && a.appArg! == s &&
        a.appFn!.appArg!.isConstOf ``value then some u else none
  if body.containsFVar s.fvarId! || !body.containsFVar u.fvarId! then return .continue
  let dom := mkApp (mkConst ``_root_.Set [0]) (mkConst ``NNReal)
  let p := Expr.lam n dom (body.abstract #[u]) .default
  let pf := mkApp (mkConst ``forall_values) p
  return .visit { expr := .forallE n dom p.bindingBody! .default, proof? := some pf }

theorem forall_slope (P : (ℕ → ℕ) → ℝ≥0 → Prop) :
    (∀ x : Sequence, P x.val (value x)) =
      (∀ (f : ℕ → ℕ) (r : ℝ≥0), BddAbove (_root_.Set.range fun n : ℕ =>
        Dist.dist (f n : ℝ≥0) (r * n)) → P f r) := by
  apply propext
  exact ⟨fun k f r h => (with_slope f r h) ▸ k ⟨f, isNadd_of_bounded_deviation h⟩,
    fun k x => k _ _ (bounded_deviation x)⟩

theorem exists_slope (P : (ℕ → ℕ) → ℝ≥0 → Prop) :
    (∃ x : Sequence, P x.val (value x)) =
      (∃ (f : ℕ → ℕ) (r : ℝ≥0), BddAbove (_root_.Set.range fun n : ℕ =>
        Dist.dist (f n : ℝ≥0) (r * n)) ∧ P f r) := by
  apply propext
  constructor
  · exact fun ⟨x, hx⟩ => ⟨_, _, bounded_deviation x, hx⟩
  · rintro ⟨f, r, h, hp⟩
    exact ⟨⟨f, isNadd_of_bounded_deviation h⟩, (with_slope f r h).symm ▸ hp⟩

-- A theorem that observes only the terms and the slope can be used on
-- ordinary functions. Do not erase equality or operations on representatives.
open Lean Meta in
private def slopeBinder (e : Expr) (ex : Bool) : SimpM Simp.Step := do
  let b := if ex then e.appArg! else e
  unless (b.isLambda || b.isForall) && b.bindingDomain!.isConstOf ``Sequence do return .continue
  let x := Expr.fvar (← mkFreshFVarId)
  let f := Expr.fvar (← mkFreshFVarId)
  let r := Expr.fvar (← mkFreshFVarId)
  let val := mkApp (mkConst ``value) x
  let lim := (← getConstInfo ``value).value!.beta #[x]
  let body := (b.bindingBody!.instantiate1 x).replace fun t =>
    if t == lim || t == val then some r
    else if t.isAppOfArity ``Subtype.val 3 && t.appArg! == x then some f
    else none
  if body.containsFVar x.fvarId! || !body.containsFVar f.fvarId! then return .continue
  let p := Expr.lam b.bindingName! (← mkArrow (mkConst ``Nat) (mkConst ``Nat))
    (.lam `r (mkConst ``NNReal) (body.abstract #[f, r]) .default) .default
  let pf := mkApp (mkConst (if ex then ``exists_slope else ``forall_slope)) p
  let some (_, _, out) := (← inferType pf).eq? | return .continue
  return .visit { expr := out, proof? := some pf }

simproc_decl slopeForall (∀ _ : Sequence, _) := fun e => slopeBinder e false
simproc_decl slopeExists (@Exists Sequence _) := fun e => slopeBinder e true
attribute [hol_native_proc] slopeForall slopeExists slopeSets

theorem hol_linear (f : ℕ → ℕ) :
    (∃ r : ℝ≥0, BddAbove (_root_.Set.range fun n : ℕ =>
      Dist.dist (f n : ℝ≥0) (r * n))) = Const.is_nadd f :=
  (linear_approximation f).symm.trans (native_is f).symm

run_meta
  Lean.Meta.addSimpTheorem Export.holLightSimpExt ``hol_linear false false .global (eval_prio high)
  for thm in [``forall_slope, ``exists_slope, ``linear_closed, ``add_closed, ``comp_closed,
      ``inv_closed] do
    Lean.Meta.addSimpTheorem Export.holLightSimpExt thm false true .global (eval_prio high)
  -- Reassemble the operation before hol_invFun_fixed expands the projection.
  for thm in [``fixed_linear, ``fixed_add, ``fixed_comp, ``fixed_inv] do
    Lean.Meta.addSimpTheorem Export.holLightSimpExt thm false true .global (eval_prio high + 1)

@[hol_light_simp] theorem repr_eq (x y : Sequence) :
    (x = y) = (equiv.symm x = equiv.symm y) := propext equiv.symm.injective.eq_iff.symm

@[hol_light_simp] theorem repr_forall (P : Sequence → Prop) :
    (∀ x, P x) = (∀ x : Types.nadd, P (equiv x)) := propext equiv.surjective.forall

@[hol_light_simp] theorem repr_cancel (x : Types.nadd) : equiv.symm (equiv x) = x :=
  equiv.symm_apply_apply x

@[hol_light_simp] theorem repr_project (f : ℕ → ℕ) :
    equiv.symm (Function.invFun (Subtype.val : Sequence → ℕ → ℕ) f) = Const.mk_nadd f :=
  equiv.symm_apply_eq.mpr (native_mk f).symm

@[hol_light_simp] theorem representative (x : Sequence) :
    x.val = Const.dest_nadd (equiv.symm x) := rfl

@[hol_light_simp] theorem repr_add (x y : Sequence) :
    equiv.symm (x + y) = Const.nadd_add (equiv.symm x) (equiv.symm y) := by
  apply equiv.injective
  rw [native_add, Sequences.native_symm, Sequences.native_symm, Sequences.native_symm]

@[hol_light_simp] theorem repr_mul (x y : Sequence) :
    equiv.symm (x * y) = Const.nadd_mul (equiv.symm x) (equiv.symm y) := by
  apply equiv.injective
  rw [native_mul, Sequences.native_symm, Sequences.native_symm, Sequences.native_symm]

@[hol_light_simp] theorem repr_nat (k : ℕ) : equiv.symm k = Const.nadd_of_num k := by
  apply equiv.injective
  rw [native_num, Sequences.native_symm]

@[hol_light_simp] theorem repr_inv (x : Sequence) :
    equiv.symm (x⁻¹) = Const.nadd_inv (equiv.symm x) := by
  apply equiv.injective
  rw [native_inv, Sequences.native_symm, Sequences.native_symm]

@[hol_light_simp] theorem repr_zero : equiv.symm 0 = Const.nadd_of_num 0 := by
  apply equiv.injective
  rw [native_num, Nat.cast_zero, Sequences.native_symm]

@[hol_light_simp] theorem repr_cond (p : Prop) (x y : Sequence) :
    equiv.symm (Export.Cond p x y) = Export.Cond p (equiv.symm x) (equiv.symm y) := by
  unfold Export.Cond
  split <;> rfl

@[hol_light_simp] theorem repr_comp (x y : Types.nadd) :
    Const.dest_nadd x ∘ Const.dest_nadd y = fun n => Const.dest_nadd x (Const.dest_nadd y n) := rfl

@[hol_light_simp] theorem repr_pointwise (x y : Types.nadd) :
    Const.dest_nadd x + Const.dest_nadd y = fun n => Const.dest_nadd x n + Const.dest_nadd y n := rfl

@[hol_light_simp] theorem reciprocal (x : Types.nadd) :
    id * id / Const.dest_nadd x = Const.nadd_rinv x := (native_rinv x).symm

theorem hol_bounded (f : ℕ → ℕ) :
    BddAbove (_root_.Set.range f) = (∃ B, ∀ n, f n ≤ B) := (bounded f).symm

theorem hol_error (f g : ℕ → ℕ) :
    BddAbove (_root_.Set.range (f - g)) = (∃ B, ∀ n, f n ≤ g n + B) := (bounded_error f g).symm

theorem hol_tail_error (f g : ℕ → ℕ) :
    IsBoundedUnder (· ≤ ·) atTop (f - g) = (∃ B, ∀ᶠ n in atTop, f n ≤ g n + B) :=
  (tail_error f g).symm

theorem equal_slope (x y : Sequence) :
    (value x = value y) = Const.nadd_eq (equiv.symm x) (equiv.symm y) := by
  rw [Nonnegative.native_nadd_eq, native_value, native_value]
  rfl

theorem le_slope (x y : Sequence) :
    (value x ≤ value y) = Const.nadd_le (equiv.symm x) (equiv.symm y) := by
  rw [Nonnegative.native_nadd_le, native_value, native_value]
  rfl

theorem zero_slope (x : Sequence) :
    (value x = 0) = Const.nadd_eq (equiv.symm x) (Const.nadd_of_num 0) := by
  rw [Nonnegative.native_nadd_eq, Nonnegative.native_nadd_cast, Nat.cast_zero, native_value]
  rfl

-- Translate both the test and its decidability proof before descending
-- into the ratio defining the slope.
private theorem hol_slope_cases {α : Type} (x : Sequence) (a b : α) :
    (if limUnder atTop (fun n : ℕ => (x.val n : ℝ≥0) / n) = 0 then a else b) =
    Export.Cond (Const.nadd_eq (equiv.symm x) (Const.nadd_of_num 0)) a b := by
  rw [← zero_slope, value]
  unfold Export.Cond
  split <;> simp_all

-- Match the whole proposition before casts and NNReal binders are lowered.
run_meta
  Lean.Meta.addSimpTheorem Export.holLightSimpExt ``hol_bounded false false .global (eval_prio default)
  for thm in [``hol_lipschitz, ``upper, ``lower, ``bigO, ``zero_slope, ``hol_slope_cases,
      ``equal_slope, ``le_slope, ``hol_error, ``hol_tail_error] do
    Lean.Meta.addSimpTheorem Export.holLightSimpExt thm false false .global (eval_prio high)

end HOL.Mathlib.Growth
