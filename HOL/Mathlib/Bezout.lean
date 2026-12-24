import HOL.Mathlib.IntegerTheory

namespace HOL.Mathlib.Bezout

-- Ideal membership gives coefficients on the left, HOL puts them on the right.
theorem mem_pair (a b d : ℤ) :
    d ∈ Ideal.span {a, b} ↔ ∃ x y, a * x + b * y = d := by
  rw [Ideal.mem_span_pair]
  exact exists_congr fun x => exists_congr fun y => by rw [mul_comm x, mul_comm y]

@[hol_native] theorem coprime (a b : ℤ) :
    (∃ x y, a * x + b * y = 1) ↔ Ideal.span {a, b} = ⊤ := by
  rw [Ideal.eq_top_iff_one, mem_pair]

-- Common divisibility and the Bézout identity give the two inclusions.
-- No sign or nonzero condition is needed, even for the zero ideal.
@[hol_native] theorem generator (a b d : ℤ) :
    (d ∣ a ∧ d ∣ b ∧ ∃ x y, d = a * x + b * y) ↔ Ideal.span {a, b} = Ideal.span {d} := by
  rw [le_antisymm_iff, Ideal.span_singleton_le_iff_mem, mem_pair, Ideal.span_le,
    _root_.Set.insert_subset_iff, _root_.Set.singleton_subset_iff, and_assoc]
  simp only [SetLike.mem_coe, Ideal.mem_span_singleton]
  exact and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun _ => exists_congr fun _ => eq_comm))

-- Common multiples form the intersection, including when one input is zero.
@[hol_native] theorem multiples (a b m : ℤ) :
    (a ∣ m ∧ b ∣ m ∧ ∀ d, a ∣ d ∧ b ∣ d → m ∣ d) ↔
      Ideal.span {a} ⊓ Ideal.span {b} = Ideal.span {m} := by
  rw [eq_comm, le_antisymm_iff, le_inf_iff, Ideal.span_singleton_le_iff_mem,
    Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton, Ideal.mem_span_singleton,
    and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  simp only [IsMemLE.le_iff_mem_imp_mem, Ideal.mem_inf, Ideal.mem_span_singleton]

run_meta
  for thm in [``generator, ``coprime, ``multiples] do
    Lean.Meta.addSimpTheorem Export.holLightSimpExt thm false true .global (eval_prio high)
  Lean.Meta.addSimpTheorem Export.holLightSimpExt ``mem_pair false false .global (eval_prio default)

end HOL.Mathlib.Bezout
