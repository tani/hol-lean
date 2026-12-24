import HOL.Mathlib.Sum

namespace HOL.Mathlib
open Polynomial

/-- Evaluate a polynomial given by a finite family of coefficients. -/
theorem eval_sum_monomial {R : Type*} [Semiring R] (s : Finset ℕ) (c : ℕ → R) (x : R) :
    (∑ i ∈ s, monomial i (c i)).eval x = ∑ i ∈ s, c i * x ^ i := by
  simp only [eval_finsetSum, eval_monomial]

@[hol_native] theorem native_eval_sum_monomial (m n : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    (∑ i ∈ Finset.Icc m n, c i * x ^ i) = (∑ i ∈ Finset.Icc m n, monomial i (c i)).eval x :=
  (eval_sum_monomial _ c x).symm

-- In the reverse direction the inner sum has already been translated.
@[hol_light_simp] theorem eval_segment_monomial (m n : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    (Set.sum (Set.segment m n) (fun i => monomial i (c i))).eval x =
      Set.sum (Set.segment m n) (fun i => c i * x ^ i) := by
  simp only [← segment, ← finset_sum, eval_sum_monomial]

private theorem coeff_sum_monomial {R : Type*} [Semiring R] (s : Finset ℕ)
    (c : ℕ → R) (i : ℕ) :
    (∑ j ∈ s, monomial j (c j)).coeff i = if i ∈ s then c i else 0 := by
  simp only [finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq]

theorem sum_monomial_ne_zero {R : Type*} [Semiring R] (s : Finset ℕ) (c : ℕ → R) :
    (∑ i ∈ s, monomial i (c i)) ≠ 0 ↔ ∃ i ∈ s, c i ≠ 0 := by
  constructor
  · contrapose!
    intro h
    exact Finset.sum_eq_zero fun i hi => by rw [h i hi, map_zero]
  · rintro ⟨i, hi, h⟩ he
    apply h
    have e := congrArg (fun p : R[X] => p.coeff i) he
    simpa only [coeff_sum_monomial, ite_eq_left hi, coeff_zero] using e

theorem sum_monomial_eq_zero {R : Type*} [Semiring R] (s : Finset ℕ) (c : ℕ → R) :
    (∑ i ∈ s, monomial i (c i)) = 0 ↔ _root_.Set.EqOn c (fun _ => 0) ↑s := by
  rw [← not_iff_not, ← ne_eq, sum_monomial_ne_zero]
  simp only [_root_.Set.EqOn, Finset.mem_coe]
  push Not
  rfl

theorem sum_monomial_eq_C {R : Type*} [Semiring R] (n : ℕ) (c : ℕ → R) (k : R) :
    (∑ i ∈ Finset.Icc 0 n, monomial i (c i)) = Polynomial.C k ↔
      c 0 = k ∧ _root_.Set.EqOn c (fun _ => 0) ↑(Finset.Icc 1 n) := by
  rw [AddMonoidAlgebra.ext_iff, DFunLike.ext_iff]
  simp only [coeff_sum_monomial, coeff_C, _root_.Set.EqOn, Finset.mem_coe, Finset.mem_Icc,
    Nat.zero_le, true_and]
  constructor
  · intro h
    refine ⟨by simpa using h 0, fun {i} hi => ?_⟩
    simpa only [ite_eq_left hi.2, ite_eq_right (Nat.ne_of_gt hi.1)] using h i
  · rintro ⟨h₀, h⟩ (_ | i)
    · simpa using h₀
    · simp only [ite_eq_right (Nat.succ_ne_zero i)]
      split
      · next hi => exact h ⟨Nat.succ_pos _, hi⟩
      · rfl

-- The degree need not be exactly n: a HOL coefficient family can have
-- arbitrarily many trailing zeroes, even when the whole polynomial is zero.
private theorem as_sum_Icc {R : Type*} [Semiring R] (p : R[X]) :
    (∑ i ∈ Finset.Icc 0 p.natDegree, monomial i (p.coeff i)) = p := by
  rw [← Nat.range_succ_eq_Icc_zero, ← p.as_sum_range]

private theorem forall_sum_monomial (P : ℝ[X] → Prop) :
    (∀ n (c : ℕ → ℝ), P (∑ i ∈ Finset.Icc 0 n, monomial i (c i))) = (∀ p, P p) :=
  propext ⟨fun h p => by simpa only [as_sum_Icc] using h p.natDegree p.coeff,
    fun h _ _ => h _⟩

@[hol_native] theorem native_polyfun_eq_zero :
    (∀ n (c : ℕ → ℝ), (∀ x, (∑ i ∈ Finset.Icc 0 n, monomial i (c i)).eval x = 0) ↔
      _root_.Set.EqOn c (fun _ => 0) ↑(Finset.Icc 0 n)) =
    (∀ p : ℝ[X], (∀ x, p.eval x = 0) ↔ p = 0) := by
  simpa only [sum_monomial_eq_zero] using
    forall_sum_monomial (fun p => (∀ x, p.eval x = 0) ↔ p = 0)

@[hol_native] theorem native_polyfun_eq_const :
    (∀ n (c : ℕ → ℝ) k, (∀ x, (∑ i ∈ Finset.Icc 0 n, monomial i (c i)).eval x = k) ↔
      c 0 = k ∧ _root_.Set.EqOn c (fun _ => 0) ↑(Finset.Icc 1 n)) =
    (∀ (p : ℝ[X]) k, (∀ x, p.eval x = k) ↔ p = Polynomial.C k) := by
  simpa only [sum_monomial_eq_C] using
    forall_sum_monomial (fun p => ∀ k, (∀ x, p.eval x = k) ↔ p = Polynomial.C k)

-- Only interpret a coefficient witness as a nonzero polynomial when it
-- occurs with the corresponding zero locus, not in unrelated existentials.
@[hol_native] theorem native_finite_roots (s : Finset ℕ) (c : ℕ → ℝ) :
    ({x | (∑ i ∈ s, monomial i (c i)).eval x = 0}.Finite ↔ ∃ i ∈ (s : _root_.Set ℕ), ¬c i = 0) ↔
    ({x | (∑ i ∈ s, monomial i (c i)).eval x = 0}.Finite ↔ (∑ i ∈ s, monomial i (c i)) ≠ 0) := by
  rw [sum_monomial_ne_zero]
  rfl

@[hol_native] theorem native_polyfun_finite_roots :
    (∀ n (c : ℕ → ℝ), {x | (∑ i ∈ Finset.Icc 0 n, monomial i (c i)).eval x = 0}.Finite ↔
      (∑ i ∈ Finset.Icc 0 n, monomial i (c i)) ≠ 0) =
    (∀ p : ℝ[X], {x | p.eval x = 0}.Finite ↔ p ≠ 0) :=
  forall_sum_monomial (fun p => {x | p.eval x = 0}.Finite ↔ p ≠ 0)

@[hol_light_simp] theorem segment_monomial_ne_zero (m n : ℕ) (c : ℕ → ℝ) :
    Set.sum (Set.segment m n) (fun i => monomial i (c i)) ≠ 0 ↔
      ∃ i, Set.segment m n i ∧ ¬c i = 0 := by
  rw [← segment, ← finset_sum, sum_monomial_ne_zero]
  rfl

/-- The inclusive segment used by HOL includes the leading coefficient. -/
theorem eval_eq_sum_Icc {R : Type*} [Semiring R] (p : Polynomial R) (x : R) :
    p.eval x = ∑ i ∈ Finset.Icc 0 p.natDegree, p.coeff i * x ^ i := by
  rw [eval_eq_sum_range, Nat.range_succ_eq_Icc_zero]

/-- Evaluating at the identity function gives the polynomial function pointwise. -/
theorem aeval_id_apply {R : Type*} [CommSemiring R] (p : R[X]) (x : R) :
    aeval (R := R) (id : R → R) p x = p.eval x :=
  (aeval_algHom_apply (Pi.evalAlgHom R (fun _ : R => R) x) id p).symm

@[hol_native] theorem native_polynomial_representation (f : ℝ → ℝ) :
    (∃ (m : ℕ) (c : ℕ → ℝ), ∀ x, f x = (∑ i ∈ Finset.Icc 0 m, monomial i (c i)).eval x) ↔
      ∃ p : ℝ[X], ∀ x, f x = p.eval x := by
  constructor
  · rintro ⟨m, c, h⟩
    exact ⟨_, h⟩
  · rintro ⟨p, h⟩
    exact ⟨p.natDegree, p.coeff, by rwa [as_sum_Icc]⟩

@[hol_native] theorem native_polynomial_function (f : ℝ → ℝ) :
    Const.polynomial_function f ↔ f ∈ (aeval (R := ℝ) (id : ℝ → ℝ)).range := by
  change (∃ (m : ℕ) (c : ℕ → ℝ), ∀ x, f x = Set.sum (Set.segment 0 m) (fun i => c i * x ^ i)) ↔ _
  simp only [← segment, ← finset_sum, native_eval_sum_monomial, native_polynomial_representation,
    AlgHom.mem_range, funext_iff, aeval_id_apply]
  exact exists_congr fun _ => forall_congr' fun _ => eq_comm

@[hol_light_simp] theorem polynomial_function (f : ℝ → ℝ) :
    f ∈ (aeval (R := ℝ) (id : ℝ → ℝ)).range ↔ Const.polynomial_function f :=
  (native_polynomial_function f).symm

/-- Mathlib's root set is empty for zero, whereas its evaluation vanishes everywhere. -/
theorem rootSet_eq_setOf_eval_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    {p : Polynomial R} (hp : p ≠ 0) : p.rootSet R = {x | p.eval x = 0} := by
  ext x
  exact mem_rootSet_of_ne hp

@[hol_native] theorem native_polyfun_rootbound :
    (∀ n (c : ℕ → ℝ), ¬_root_.Set.EqOn c (fun _ => 0) ↑(Finset.Icc 0 n) →
      {x | (∑ i ∈ Finset.Icc 0 n, monomial i (c i)).eval x = 0}.Finite ∧
      {x | (∑ i ∈ Finset.Icc 0 n, monomial i (c i)).eval x = 0}.ncard ≤ n) =
    (∀ p : ℝ[X], p ≠ 0 → (p.rootSet ℝ).Finite ∧ (p.rootSet ℝ).ncard ≤ p.natDegree) := by
  simp only [← sum_monomial_eq_zero]
  apply propext
  constructor
  · intro h p hp
    rw [rootSet_eq_setOf_eval_eq_zero hp]
    simpa only [as_sum_Icc] using h p.natDegree p.coeff (by rwa [as_sum_Icc])
  · intro h n c hp
    have h' := h _ hp
    rw [rootSet_eq_setOf_eval_eq_zero hp] at h'
    exact ⟨h'.1, h'.2.trans (natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (natDegree_monomial_le _).trans (Finset.mem_Icc.mp hi).2)⟩

@[hol_native] theorem native_polynomial_fibers :
    (∀ (f : ℝ → ℝ) a, f ∈ (aeval (R := ℝ) id).range → ({x | f x = a}.Finite ↔ ¬∀ x, f x = a)) =
    (∀ (p : ℝ[X]) a, {x | p.eval x = a}.Finite ↔ p ≠ Polynomial.C a) := by
  let _ : Infinite ℝ := Infinite.of_injective (Nat.cast : ℕ → ℝ) Nat.cast_injective
  have eq (p : ℝ[X]) (a : ℝ) : (∀ x, p.eval x = a) ↔ p = Polynomial.C a :=
    ⟨fun h => Polynomial.funext (fun x => (h x).trans eval_C.symm),
      by rintro rfl _; exact eval_C⟩
  apply propext
  constructor
  · intro h p a
    rw [ne_eq, ← eq]
    exact h (fun x => p.eval x) a ⟨p, funext (aeval_id_apply p)⟩
  · rintro h f a ⟨p, hp⟩
    have hf : f = fun x => p.eval x := hp.symm.trans (funext (aeval_id_apply p))
    rw [hf, eq]
    exact h p a

-- A free polynomial becomes its coefficients up to its actual degree.
@[hol_light_simp] theorem polynomial_eq_zero (p : ℝ[X]) :
    p = 0 ↔ _root_.Set.EqOn p.coeff (fun _ => 0) ↑(Finset.Icc 0 p.natDegree) := by
  rw [← sum_monomial_eq_zero, as_sum_Icc]

@[hol_light_simp] theorem polynomial_eq_const (p : ℝ[X]) (a : ℝ) :
    p = Polynomial.C a ↔ p.coeff 0 = a ∧
      _root_.Set.EqOn p.coeff (fun _ => 0) ↑(Finset.Icc 1 p.natDegree) := by
  rw [← sum_monomial_eq_C, as_sum_Icc]

theorem polynomial_ne_zero (p : ℝ[X]) :
    p ≠ 0 ↔ ∃ i, Set.segment 0 p.natDegree i ∧ ¬p.coeff i = 0 := by
  rw [← segment_monomial_ne_zero, ← segment, ← finset_sum, as_sum_Icc]

@[hol_light_simp] theorem polynomial_ne_const (p : ℝ[X]) (a : ℝ) :
    p ≠ Polynomial.C a ↔ ¬(p.coeff 0 = a ∧
      _root_.Set.EqOn p.coeff (fun _ => 0) ↑(Finset.Icc 1 p.natDegree)) :=
  not_congr (polynomial_eq_const p a)

@[hol_light_simp] theorem polynomial_rootSet (p : ℝ[X]) :
    p.rootSet ℝ = {x | p ≠ 0 ∧ p.eval x = 0} := by
  ext x
  exact mem_rootSet

run_meta
  -- Prefer the original interval when a sum of monomials is already given.
  for thm in [``eval_eq_sum_Icc, ``polynomial_ne_zero] do
    Lean.Meta.addSimpTheorem Export.holLightSimpExt thm true false .global (eval_prio low)
  for thm in [``sum_monomial_eq_zero, ``sum_monomial_eq_C] do
    Lean.Meta.addSimpTheorem Export.holLightSimpExt thm false false .global (eval_prio high)
  -- Recover the original family before descending into a polynomial binder.
  -- Otherwise p.natDegree and p.coeff would still depend on p.
  for thm in [``native_polyfun_eq_zero, ``native_polyfun_eq_const, ``native_polyfun_finite_roots,
      ``native_polyfun_rootbound, ``native_polynomial_representation, ``native_polynomial_fibers] do
    Lean.Meta.addSimpTheorem Export.holLightSimpExt thm false true .global (eval_prio high)

end HOL.Mathlib
