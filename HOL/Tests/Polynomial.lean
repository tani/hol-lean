import HOL

namespace PolynomialIntegration
open HOL.Native HOL.Mathlib Polynomial

example (f g : ℝ → ℝ) :
    f ∈ (aeval (R := ℝ) id).range ∧ g ∈ (aeval (R := ℝ) id).range →
      f * g ∈ (aeval (R := ℝ) id).range := POLYNOMIAL_FUNCTION_MUL f g

example : (fun x : ℝ => x ^ 2 + 3 * x) ∈ (aeval (R := ℝ) (id : ℝ → ℝ)).range := by
  hol_light "SIMP_TAC[POLYNOMIAL_FUNCTION_ADD; POLYNOMIAL_FUNCTION_POW; POLYNOMIAL_FUNCTION_LMUL; POLYNOMIAL_FUNCTION_ID]"

example (f : ℝ → ℝ) : f ∈ (aeval (R := ℝ) id).range ↔ ∃ p : ℝ[X], ∀ x, f x = p.eval x :=
  HOL.Native.polynomial_function f

hol_export POLYNOMIAL_FUNCTION_FINITE_ROOTS as finiteFibers
example (p : ℝ[X]) (a : ℝ) : {x | p.eval x = a}.Finite ↔ p ≠ C a :=
  finiteFibers p a

example (p : ℝ[X]) (hp : p ≠ 0) :
    (p.rootSet ℝ).Finite ∧ (p.rootSet ℝ).ncard ≤ p.natDegree :=
  REAL_POLYFUN_ROOTBOUND p hp

example (p : ℝ[X]) : (∀ x, p.eval x = 0) ↔ p = 0 := REAL_POLYFUN_EQ_0 p
example (p : ℝ[X]) (a : ℝ) : (∀ x, p.eval x = a) ↔ p = C a := REAL_POLYFUN_EQ_CONST p a
example (p : ℝ[X]) : {x | p.eval x = 0}.Finite ↔ p ≠ 0 := REAL_POLYFUN_FINITE_ROOTS p

-- rootSet 0 is empty, but the zero locus of 0 and the matching fiber
-- of a constant polynomial are infinite.
example : ¬{x : ℝ | (0 : ℝ[X]).eval x = 0}.Finite :=
  mt (REAL_POLYFUN_FINITE_ROOTS 0).mp (not_not.mpr rfl)

example (a : ℝ) : ¬{x | (C a).eval x = a}.Finite :=
  mt (finiteFibers (C a) a).mp (not_not.mpr rfl)

example (a : ℝ) (ha : a ≠ 0) : ((C a).rootSet ℝ).ncard = 0 := by
  have h := (REAL_POLYFUN_ROOTBOUND (C a) (by simpa using ha)).2
  rw [natDegree_C] at h
  exact Nat.eq_zero_of_le_zero h

example (f : ℝ → ℝ) : f ∈ (aeval (R := ℝ) id).range ↔ ∃ p : ℝ[X], ∀ x, f x = p.eval x := by
  hol_light "MATCH_ACCEPT_TAC polynomial_function"

example (p : ℝ[X]) : p ≠ 0 → (p.rootSet ℝ).Finite ∧ (p.rootSet ℝ).ncard ≤ p.natDegree := by
  hol_light "DISCH_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[REWRITE_RULE[NOT_FORALL_THM; NOT_IMP; SET_RULE `!P:A->bool. {x | P x} = (\\x. P x)`] REAL_POLYFUN_ROOTBOUND]"

example : ∀ (p : ℝ[X]) a, {x | p.eval x = a}.Finite ↔ p ≠ C a := by
  hol_light "MATCH_ACCEPT_TAC (REWRITE_RULE[SET_RULE `!P:A->bool. {x | P x} = (\\x. P x)`] POLYNOMIAL_FUNCTION_FINITE_ROOTS)"

example (p : ℝ[X]) (a : ℝ) : (∀ x, p.eval x = a) ↔ p = C a := by
  hol_light "MATCH_ACCEPT_TAC REAL_POLYFUN_EQ_CONST"

example (p : ℝ[X]) (a : ℝ) : (¬∀ x, p.eval x = a) ↔ p ≠ C a := by
  hol_light "REWRITE_TAC[REAL_POLYFUN_EQ_CONST]"

example : ∀ p : ℝ[X], (∀ x, p.eval x = 0) ↔ p = 0 := by
  hol_light "MATCH_ACCEPT_TAC REAL_POLYFUN_EQ_0"

example (p : ℝ[X]) : {x | p.eval x = 0}.Finite ↔ p ≠ 0 := by
  hol_light "MATCH_ACCEPT_TAC (REWRITE_RULE[SET_RULE `!P:A->bool. {x | P x} = (\\x. P x)`] REAL_POLYFUN_FINITE_ROOTS)"

example (n : ℕ) (c : ℕ → ℝ) :
    {x | (∑ i ∈ Finset.Icc 0 n, monomial i (c i)).eval x = 0}.Finite ↔
      (∑ i ∈ Finset.Icc 0 n, monomial i (c i)) ≠ 0 := by
  hol_light "MATCH_ACCEPT_TAC (REWRITE_RULE[SET_RULE `!P:A->bool. {x | P x} = (\\x. P x)`] REAL_POLYFUN_FINITE_ROOTS)"

theorem rootSet_eq_coeff_zeros (p : Polynomial ℝ) (hp : p ≠ 0) :
    p.rootSet ℝ = {x | (∑ i ∈ Finset.Icc 0 p.natDegree, p.coeff i * x ^ i) = 0} := by
  rw [rootSet_eq_setOf_eval_eq_zero hp]
  simp only [eval_eq_sum_Icc]

run_meta HOL.Export.checkAxioms [``native_polynomial_function, ``HOL.Mathlib.polynomial_function,
  ``rootSet_eq_coeff_zeros, ``finiteFibers, ``HOL.Native.polynomial_function,
  ``REAL_POLYFUN_ROOTBOUND, ``REAL_POLYFUN_EQ_0, ``REAL_POLYFUN_EQ_CONST, ``REAL_POLYFUN_FINITE_ROOTS]
end PolynomialIntegration
