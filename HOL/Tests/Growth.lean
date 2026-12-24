import HOL

namespace GrowthIntegration
open HOL.Mathlib.Sequences Filter

open scoped NNReal

section
variable (f : ℕ → ℕ) (r : ℝ≥0)
  (h : BddAbove (Set.range fun n : ℕ => dist (f n : ℝ≥0) (r * n)))
include h

example : ∃ K, LipschitzWith K f := HOL.Native.NADD_DIST f r h
example : Tendsto (fun n : ℕ => (f n : ℝ≥0) / n) atTop (nhds r) :=
  tendsto_of_bounded_deviation h
example : BddAbove (Set.range fun n => Nat.dist (f (n + 1)) (f n)) := HOL.Native.NADD_SUC f r h
example : (fun n => (f n : ℝ)) =O[⊤] (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) :=
  HOL.Native.NADD_BOUND f r h
example : (fun n => (f n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)) :=
  HOL.Native.NADD_UBOUND f r h
example (hr : r ≠ 0) : ∀ᶠ n in atTop, f n ≠ 0 := HOL.Native.NADD_NONZERO f r h hr
end

example : ∀ (f : ℕ → ℕ) (r : ℝ≥0),
    BddAbove (Set.range fun n : ℕ => dist (f n : ℝ≥0) (r * n)) → ∃ K, LipschitzWith K f := by
  hol_light "MATCH_ACCEPT_TAC NADD_DIST"
example : ∀ (f : ℕ → ℕ) (r : ℝ≥0),
    BddAbove (Set.range fun n : ℕ => dist (f n : ℝ≥0) (r * n)) →
    r ≠ 0 → ∀ᶠ n in atTop, f n ≠ 0 := by
  hol_light "MATCH_ACCEPT_TAC NADD_NONZERO"

example (x : Sequence) : ∃ K, LipschitzWith K x.val := by hol_light "MATCH_ACCEPT_TAC NADD_DIST"
example (x : Sequence) : value x ≠ 0 → ∀ᶠ n in atTop, x.val n ≠ 0 := by
  hol_light "MATCH_ACCEPT_TAC NADD_NONZERO"

hol_prove SEQ_LINEAR_GROWTH : `!x:nadd. ~nadd_eq x (nadd_of_num 0) ==>
    (?B N. !n. N <= n ==> dest_nadd x n <= B * n) /\ (?A N. !n. N <= n ==> n <= A * dest_nadd x n)` by
  REPEAT STRIP_TAC THENL [MATCH_ACCEPT_TAC NADD_UBOUND; MATCH_MP_TAC NADD_LBOUND THEN ASM_REWRITE_TAC[]]
hol_export SEQ_LINEAR_GROWTH as linearGrowth
example (x : Sequence) (hx : value x ≠ 0) :
    (fun n => (x.val n : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ)) :=
  linearGrowth _ _ (bounded_deviation x) hx
example (x : Sequence) : value x ≠ 0 →
    (fun n => (x.val n : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ)) := by
  hol_light "MATCH_ACCEPT_TAC SEQ_LINEAR_GROWTH"

example (x y : Sequence) : value x = value y ↔
    BddAbove (Set.range fun n => Nat.dist (x.val n) (y.val n)) := by
  hol_light "MATCH_ACCEPT_TAC nadd_eq"
example (x y : Sequence) : value x ≤ value y ↔ BddAbove (Set.range (x.val - y.val)) := by
  hol_light "MATCH_ACCEPT_TAC nadd_le"
example (x y : Sequence) : (x + y).val = x.val + y.val := by hol_light "MATCH_ACCEPT_TAC NADD_ADD"
example (x y : Sequence) : (x * y).val = x.val ∘ y.val := by
  hol_light "REWRITE_TAC[FUN_EQ_THM; o_THM; NADD_MUL]"
example (k : ℕ) : (k : Sequence).val = fun n => k * n := by hol_light "MATCH_ACCEPT_TAC NADD_OF_NUM"
example (x : Sequence) : value x ≠ 0 → (x⁻¹).val = id * id / x.val := by
  hol_light "DISCH_TAC THEN ASM_REWRITE_TAC[NADD_INV]"

example (f g : ℕ → ℕ) :
    BddAbove (Set.range (f - g)) ↔ IsBoundedUnder (· ≤ ·) atTop (f - g) :=
  HOL.Native.BOUNDS_IGNORE f g
example (f g : ℕ → ℕ) :
    BddAbove (Set.range (f - g)) ↔ IsBoundedUnder (· ≤ ·) atTop (f - g) := by
  hol_light "MATCH_ACCEPT_TAC BOUNDS_IGNORE"
example (x y : Sequence) (h : ¬value x ≤ value y) :
    ¬BddAbove ((x.val - y.val) '' Set.Ioi 0) :=
  HOL.Native.NADD_LE_TOTAL_LEMMA _ _ (bounded_deviation x) _ _ (bounded_deviation y) h

-- The estimate at m = 0 must hold for every n, not just eventually.
example (x : Sequence) (hx : value x ≠ 0) :
    let r : ℕ → ℕ := id * id / x.val
    (fun z : ℕ × ℕ => (Nat.dist (z.1 * r z.2) (z.2 * r z.1) : ℝ))
      =O[𝓟 {z | z.1 ≤ 0}] (fun z => ((z.2 + 1 : ℕ) : ℝ)) :=
  HOL.Native.NADD_MUL_LINV_LEMMA7a _ _ (bounded_deviation x) hx 0

-- Bounds on pairs must have a common threshold for both coordinates.
example (x : Sequence) (hx : value x ≠ 0) :
    let r : ℕ → ℕ := id * id / x.val
    (fun z : ℕ × ℕ => (Nat.dist (z.1 * r z.2) (z.2 * r z.1) : ℝ))
      =O[atTop] (fun z => ((z.1 + z.2 : ℕ) : ℝ)) :=
  HOL.Native.NADD_MUL_LINV_LEMMA7 _ _ (bounded_deviation x) hx

example (x : Sequence) :
    (fun z : ℕ × ℕ => (Nat.dist (z.1 * x.val z.2) (z.2 * x.val z.1) : ℝ))
      =O[⊤] (fun z => ((z.1 + z.2 : ℕ) : ℝ)) := by
  hol_light "REWRITE_TAC[FORALL_PAIR_THM] THEN MATCH_ACCEPT_TAC NADD_CAUCHY"

-- A tail estimate alone says nothing about a zero of the comparison function.
example : (fun _ : ℕ => ((1 : ℕ) : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)) ∧
    ¬ ((fun _ : ℕ => ((1 : ℕ) : ℝ)) =O[⊤] (fun n : ℕ => (n : ℝ))) := by
  rw [HOL.Mathlib.Growth.upper atTop (fun _ => 1), HOL.Mathlib.Growth.upper ⊤ (fun _ => 1)]
  refine ⟨⟨1, (eventually_ge_atTop 1).mono fun n h => by simpa only [one_mul]⟩, ?_⟩
  rintro ⟨C, h⟩
  simpa using eventually_top.mp h 0

end GrowthIntegration
