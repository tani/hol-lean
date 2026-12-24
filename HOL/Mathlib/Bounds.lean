import HOL.Mathlib.Cardinal
import HOL.Mathlib.Guarded

namespace HOL.Mathlib
open _root_.Set (ofPred)

variable (p : ℝ → Prop) (s : _root_.Set ℝ) (a : ℝ)

@[hol_native] theorem native_has_sup : Const.has_sup p a = IsLUB (ofPred p) a := by
  apply propext
  rw [isLUB_iff_le_iff]
  exact forall_congr' fun _ => eq_iff_iff.trans Iff.comm

@[hol_native] theorem native_has_inf : Const.has_inf p a = IsGLB (ofPred p) a := by
  apply propext
  rw [isGLB_iff_le_iff]
  exact forall_congr' fun _ => eq_iff_iff.trans Iff.comm

@[hol_native] theorem native_upperBound : (∀ x ∈ s, x ≤ a) = (a ∈ upperBounds s) :=
  propext mem_upperBounds.symm
@[hol_native] theorem native_lowerBound : (∀ x ∈ s, a ≤ x) = (a ∈ lowerBounds s) :=
  propext mem_lowerBounds.symm

theorem native_bddAbove : (∃ b, b ∈ upperBounds s) = BddAbove s := rfl
theorem native_bddBelow : (∃ b, b ∈ lowerBounds s) = BddBelow s := rfl

-- Take precedence over the generic nonempty-set conversion.
run_meta
  for thm in [``native_bddAbove, ``native_bddBelow] do
    Lean.Meta.addSimpTheorem Export.nativeExt thm true false .global (eval_prio high)

@[hol_native] theorem native_isGreatest : (a ∈ s ∧ a ∈ upperBounds s) = IsGreatest s a := rfl
@[hol_native] theorem native_isLeast : (a ∈ s ∧ a ∈ lowerBounds s) = IsLeast s a := rfl
@[hol_native] theorem native_isLUB : IsLeast (upperBounds s) a = IsLUB s a := rfl
@[hol_native] theorem native_isGLB : IsGreatest (lowerBounds s) a = IsGLB s a := rfl

-- Contract the characterization in hypotheses (SUP_UNIQUE, INF_UNIQUE),
-- but keep the defining equivalences of has_sup and has_inf informative.
@[hol_native] theorem native_lub_iff (q : Prop) :
    ((∀ c, c ∈ upperBounds s ↔ a ≤ c) → q) = (IsLUB s a → q) := by
  rw [isLUB_iff_le_iff]
  exact propext (imp_congr_left (forall_congr' fun _ => Iff.comm))
@[hol_native] theorem native_glb_iff (q : Prop) :
    ((∀ c, c ∈ lowerBounds s ↔ c ≤ a) → q) = (IsGLB s a → q) := by
  rw [isGLB_iff_le_iff]
  exact propext (imp_congr_left (forall_congr' fun _ => Iff.comm))

@[hol_native] theorem native_cofinal (t : _root_.Set ℝ) :
    (∀ x ∈ s, ∃ y ∈ t, x ≤ y) = IsCofinalFor s t := rfl
@[hol_native] theorem native_coinitial (t : _root_.Set ℝ) :
    (∀ x ∈ s, ∃ y ∈ t, y ≤ x) = IsCoinitialFor s t := rfl

@[hol_native] theorem native_subset_Iio : (∀ x ∈ s, x < a) = (s ⊆ _root_.Set.Iio a) := rfl
@[hol_native] theorem native_subset_Ioi : (∀ x ∈ s, a < x) = (s ⊆ _root_.Set.Ioi a) := rfl
@[hol_native] theorem native_subset_Icc (b : ℝ) :
    (∀ x ∈ s, a ≤ x ∧ x ≤ b) = (s ⊆ _root_.Set.Icc a b) := rfl

@[hol_native] theorem native_abs_subset :
    (∀ x ∈ s, |x| ≤ a) = (s ⊆ _root_.Set.Icc (-a) a) := by
  simp only [abs_le, native_subset_Icc]
@[hol_native] theorem native_abs_sub_subset (b : ℝ) :
    (∀ x ∈ s, |x - a| ≤ b) = (s ⊆ _root_.Set.Icc (a - b) (a + b)) := by
  rw [← native_subset_Icc]
  exact propext (forall_congr' fun _ => imp_congr_right fun _ =>
    abs_sub_le_iff.trans (and_comm.trans (and_congr sub_le_comm sub_le_iff_le_add')))

@[hol_native] theorem native_abs_bounded :
    (∃ b, s ⊆ _root_.Set.Icc (-b) b) = (BddAbove s ∧ BddBelow s) := by
  apply propext
  constructor
  · rintro ⟨b, h⟩
    exact ⟨bddAbove_Icc.mono h, bddBelow_Icc.mono h⟩
  · rintro ⟨⟨b, hb⟩, ⟨a, ha⟩⟩
    refine ⟨max b (-a), fun _ hx => ⟨?_, (hb hx).trans (le_max_left _ _)⟩⟩
    exact (neg_le.mp (le_max_right b (-a))).trans (ha hx)

@[hol_light_simp] theorem has_sup : IsLUB s a = Const.has_sup (pred s) a := (native_has_sup _ _).symm
@[hol_light_simp] theorem has_inf : IsGLB s a = Const.has_inf (pred s) a := (native_has_inf _ _).symm
-- Recognize bounds before the general set membership and subset rules.
run_meta
  for thm in [``native_upperBound, ``native_lowerBound,
      ``native_subset_Iio, ``native_subset_Ioi, ``native_subset_Icc,
      ``native_bddAbove, ``native_bddBelow, ``native_isGreatest, ``native_isLeast,
      ``native_cofinal, ``native_coinitial] do
    Lean.Meta.addSimpTheorem Export.holLightSimpExt thm false true .global (eval_prio default)

-- HOL chooses an unspecified real when no least upper (greatest lower) bound exists.
-- Keep that choice on a Mathlib set until the hypotheses justify replacing it.
noncomputable def sup := Const.sup (pred s)
noncomputable def inf := Const.inf (pred s)

@[hol_native] theorem native_sup : Const.sup p = sup (ofPred p) := rfl
@[hol_native] theorem native_inf : Const.inf p = inf (ofPred p) := rfl
@[hol_light_simp] theorem sup_pred : sup s = Const.sup (pred s) := rfl
@[hol_light_simp] theorem inf_pred : inf s = Const.inf (pred s) := rfl

variable {s : _root_.Set ℝ}

theorem sup_eq_sSup (hn : s.Nonempty) (hb : BddAbove s) : sup s = sSup s := by
  have h := isLUB_csSup hn hb
  exact (Classical.epsilon_spec (p := IsLUB s) ⟨_, h⟩).unique h

theorem inf_eq_sInf (hn : s.Nonempty) (hb : BddBelow s) : inf s = sInf s := by
  have h := isGLB_csInf hn hb
  exact (Classical.epsilon_spec (p := IsGLB s) ⟨_, h⟩).unique h

@[hol_native] theorem sup_singleton : sup (Insert.insert a ∅) = sSup {a} := by
  rw [insert_empty_eq]
  exact sup_eq_sSup (_root_.Set.singleton_nonempty a) bddAbove_singleton
@[hol_native] theorem inf_singleton : inf (Insert.insert a ∅) = sInf {a} := by
  rw [insert_empty_eq]
  exact inf_eq_sInf (_root_.Set.singleton_nonempty a) bddBelow_singleton

@[hol_light_simp] theorem sSup_singleton : sSup {a} = Const.sup (Set.insert a Set.empty) := by
  rw [← sup_singleton, sup_pred, insert_pred, empty]
@[hol_light_simp] theorem sInf_singleton : sInf {a} = Const.inf (Set.insert a Set.empty) := by
  rw [← inf_singleton, inf_pred, insert_pred, empty]

theorem sup_eq_of_lub (h : IsLUB s a) : (sup s = a) = (sSup s = a) := by
  rw [sup_eq_sSup h.nonempty h.bddAbove]
theorem inf_eq_of_glb (h : IsGLB s a) : (inf s = a) = (sInf s = a) := by
  rw [inf_eq_sInf h.nonempty h.bddBelow]

theorem sup_eq_of_approach (h : a ∈ upperBounds s) (ha : ∀ b < a, ∃ x ∈ s, b < x) :
    (sup s = a) = (sSup s = a) := by
  obtain ⟨b, hb⟩ := exists_lt a
  obtain ⟨x, hx, _⟩ := ha b hb
  rw [sup_eq_sSup ⟨x, hx⟩ ⟨a, h⟩]
theorem inf_eq_of_approach (h : a ∈ lowerBounds s) (ha : ∀ b > a, ∃ x ∈ s, x < b) :
    (inf s = a) = (sInf s = a) := by
  obtain ⟨b, hb⟩ := exists_gt a
  obtain ⟨x, hx, _⟩ := ha b hb
  rw [inf_eq_sInf ⟨x, hx⟩ ⟨a, h⟩]

theorem sup_finite (hf : s.Finite) (hn : s.Nonempty) : sup s = sSup s :=
  sup_eq_sSup hn hf.bddAbove
theorem inf_finite (hf : s.Finite) (hn : s.Nonempty) : inf s = sInf s :=
  inf_eq_sInf hn hf.bddBelow

theorem sup_insert (hf : s.Finite) : sup (Insert.insert a s) = sSup (Insert.insert a s) :=
  sup_eq_sSup (_root_.Set.insert_nonempty _ _) (hf.insert a).bddAbove
theorem inf_insert (hf : s.Finite) : inf (Insert.insert a s) = sInf (Insert.insert a s) :=
  inf_eq_sInf (_root_.Set.insert_nonempty _ _) (hf.insert a).bddBelow

theorem le_sup_of_mem (ha : a ∈ s) (hb : BddAbove s) : (a ≤ sup s) = (a ≤ sSup s) :=
  congrArg (a ≤ ·) (sup_eq_sSup ⟨a, ha⟩ hb)
theorem inf_le_of_mem (ha : a ∈ s) (hb : BddBelow s) : (inf s ≤ a) = (sInf s ≤ a) :=
  congrArg (· ≤ a) (inf_eq_sInf ⟨a, ha⟩ hb)

theorem sup_le (hn : s.Nonempty) (h : a ∈ upperBounds s) : (sup s ≤ a) = (sSup s ≤ a) :=
  congrArg (· ≤ a) (sup_eq_sSup hn ⟨a, h⟩)
theorem le_inf (hn : s.Nonempty) (h : a ∈ lowerBounds s) : (a ≤ inf s) = (a ≤ sInf s) :=
  congrArg (a ≤ ·) (inf_eq_sInf hn ⟨a, h⟩)

-- Bounds can also be given by their endpoints rather than existentially.
variable (b : ℝ)

theorem sup_bounds (hn : s.Nonempty) (h : s ⊆ _root_.Set.Icc a b) : sup s = sSup s :=
  sup_eq_sSup hn (bddAbove_Icc.mono h)
theorem inf_bounds (hn : s.Nonempty) (h : s ⊆ _root_.Set.Icc a b) : inf s = sInf s :=
  inf_eq_sInf hn (bddBelow_Icc.mono h)

variable {t : _root_.Set ℝ}

theorem sup_union (hn : s.Nonempty) (hs : BddAbove s) (ht : BddAbove t) :
    sup (s ∪ t) = sSup (s ∪ t) :=
  sup_eq_sSup (hn.mono _root_.Set.subset_union_left) (hs.union ht)
theorem inf_union (hn : s.Nonempty) (hs : BddBelow s) (ht : BddBelow t) :
    inf (s ∪ t) = sInf (s ∪ t) :=
  inf_eq_sInf (hn.mono _root_.Set.subset_union_left) (hs.union ht)

theorem sup_subset (hn : s.Nonempty) (hst : s ⊆ t) (hb : BddAbove t) :
    (sup s ≤ sup t) = (sSup s ≤ sSup t) := by
  rw [sup_eq_sSup hn (hb.mono hst), sup_eq_sSup (hn.mono hst) hb]
theorem inf_subset (hn : s.Nonempty) (hst : s ⊆ t) (hb : BddBelow t) :
    (inf t ≤ inf s) = (sInf t ≤ sInf s) := by
  rw [inf_eq_sInf hn (hb.mono hst), inf_eq_sInf (hn.mono hst) hb]

attribute [hol_guarded] sup_eq_sSup inf_eq_sInf sup_finite inf_finite sup_insert inf_insert
  le_sup_of_mem inf_le_of_mem sup_le le_inf sup_union inf_union sup_subset inf_subset
  sup_bounds inf_bounds
  sup_eq_of_lub inf_eq_of_glb sup_eq_of_approach inf_eq_of_approach

end HOL.Mathlib
