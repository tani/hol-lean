import HOL

namespace SequencesIntegration
open HOL.Native HOL.Mathlib.Sequences Filter Topology
open scoped NNReal
local notation "Domain" => { f : ℕ → ℕ // ∃ r : ℝ≥0,
  BddAbove (Set.range fun n : ℕ => dist (f n : ℝ≥0) (r * n)) }
local notation "project" => Function.invFun (Subtype.val : Domain → ℕ → ℕ)
local notation "reprProject" => Function.invFun (Subtype.val : Sequence → ℕ → ℕ)

example (f : ℕ → ℕ) :
    (∃ r : ℝ≥0, BddAbove (Set.range fun n : ℕ => dist (f n : ℝ≥0) (r * n))) ↔
    (fun z : ℕ × ℕ => (Nat.dist (z.1 * f z.2) (z.2 * f z.1) : ℝ)) =O[⊤]
      (fun z => ((z.1 + z.2 : ℕ) : ℝ)) := is_nadd f
example (f : ℕ → ℕ) :
    (∃ r : ℝ≥0, BddAbove (Set.range fun n : ℕ => dist (f n : ℝ≥0) (r * n))) ↔
    (fun z : ℕ × ℕ => (Nat.dist (z.1 * f z.2) (z.2 * f z.1) : ℝ)) =O[⊤]
      (fun z => ((z.1 + z.2 : ℕ) : ℝ)) := by
  hol_light "REWRITE_TAC[FORALL_PAIR_THM; is_nadd]"
example (f : ℕ → ℕ) :
    (∃ r : ℝ≥0, BddAbove (Set.range fun n : ℕ => dist (f n : ℝ≥0) (r * n))) ↔
      Function.IsFixedPt (Subtype.val ∘ project) f := nadd_rep f
example : Function.LeftInverse project Subtype.val := nadd_abs
example (x : Domain) : project x.val = x := nadd_abs x
example (f : ℕ → ℕ) (hf : ¬ IsNadd f) :
    HOL.Const.dest_nadd (HOL.Const.mk_nadd f) =
      (Classical.choice (inferInstance : Nonempty Domain)).val := by
  have h : ¬∃ x : Domain, x.val = f := by
    rintro ⟨x, rfl⟩
    exact hf ((HOL.Mathlib.Growth.linear_approximation x.val).mpr x.property)
  rw [HOL.Mathlib.Growth.projection_eq, Function.invFun_neg h]

-- Quadratic growth lies outside the subtype, regardless of the default.
example : (project (fun n => n * n)).val ≠ (fun n => n * n) := by
  intro h
  have bad := (nadd_rep _).mpr h
  obtain ⟨B, hb⟩ := (HOL.Mathlib.Growth.linear_approximation _).mpr bad
  have bound := hb 1 (2 * B + 2)
  simp only [Nat.dist, Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.one_mul, Nat.mul_one] at bound
  omega
example : Function.LeftInverse project Subtype.val := by hol_light "MATCH_ACCEPT_TAC nadd_abs"
example (f : ℕ → ℕ) :
    (∃ r : ℝ≥0, BddAbove (Set.range fun n : ℕ => dist (f n : ℝ≥0) (r * n))) ↔
    Function.IsFixedPt (Subtype.val ∘ project) f := by hol_light "MATCH_ACCEPT_TAC nadd_rep"

section
variable (f g : ℕ → ℕ) (r s : ℝ≥0)
  (hf : BddAbove (Set.range fun n : ℕ => dist (f n : ℝ≥0) (r * n)))
  (hg : BddAbove (Set.range fun n : ℕ => dist (g n : ℝ≥0) (s * n)))
include hf

example : (project f).val = f := (nadd_rep f).mp ⟨r, hf⟩
example : BddAbove (Set.range fun n : ℕ =>
    dist ((if r = 0 then (0 : ℕ → ℕ) else id * id / f) n : ℝ≥0) (r⁻¹ * n)) :=
  NADD_INV f r hf
example (hr : r ≠ 0) :
    BddAbove (Set.range fun n : ℕ => dist ((n * n / f n : ℕ) : ℝ≥0) (r⁻¹ * n)) := by
  simpa only [ite_eq_right hr] using! NADD_INV f r hf
include hg
example : BddAbove (Set.range fun n : ℕ => dist ((f + g) n : ℝ≥0) ((r + s) * n)) :=
  NADD_ADD f r hf g s hg
example : BddAbove (Set.range fun n : ℕ => dist ((f ∘ g) n : ℝ≥0) ((r * s) * n)) :=
  NADD_MUL f r hf g s hg
example : (project (f ∘ g)).val = f ∘ g := (nadd_rep _).mp ⟨_, NADD_MUL f r hf g s hg⟩
example : (project (f + g)).val = f + g := nadd_add f r hf g s hg
example : (project (f ∘ g)).val = f ∘ g := nadd_mul f r hf g s hg
end

example (k : ℕ) :
    BddAbove (Set.range fun n : ℕ => dist ((k * n : ℕ) : ℝ≥0) (k * (n : ℝ≥0))) :=
  NADD_OF_NUM k
example (k : ℕ) :
    BddAbove (Set.range fun n : ℕ => dist ((k * n : ℕ) : ℝ≥0) (k * (n : ℝ≥0))) := by
  hol_light "MATCH_ACCEPT_TAC NADD_OF_NUM"
example : ∀ (f : ℕ → ℕ) (r : ℝ≥0),
    BddAbove (Set.range fun n : ℕ => dist (f n : ℝ≥0) (r * n)) → ∀ (g : ℕ → ℕ) (s : ℝ≥0),
    BddAbove (Set.range fun n : ℕ => dist (g n : ℝ≥0) (s * n)) →
    BddAbove (Set.range fun n : ℕ => dist ((f + g) n : ℝ≥0) ((r + s) * n)) := by
  hol_light "MATCH_ACCEPT_TAC NADD_ADD"
example : ∀ (f : ℕ → ℕ) (r : ℝ≥0),
    BddAbove (Set.range fun n : ℕ => dist (f n : ℝ≥0) (r * n)) → ∀ (g : ℕ → ℕ) (s : ℝ≥0),
    BddAbove (Set.range fun n : ℕ => dist (g n : ℝ≥0) (s * n)) →
    BddAbove (Set.range fun n : ℕ => dist ((f ∘ g) n : ℝ≥0) ((r * s) * n)) := by
  hol_light "REWRITE_TAC[FUN_EQ_THM; o_THM; NADD_MUL]"
example : ∀ (f : ℕ → ℕ) (r : ℝ≥0),
    BddAbove (Set.range fun n : ℕ => dist (f n : ℝ≥0) (r * n)) →
    BddAbove (Set.range fun n : ℕ =>
      dist ((if r = 0 then (0 : ℕ → ℕ) else id * id / f) n : ℝ≥0) (r⁻¹ * n)) := by
  hol_light "MATCH_ACCEPT_TAC NADD_INV"

example (x y : Sequence) : (x + y).val = x.val + y.val := val_add x y
example (x y : Sequence) : (x * y).val = x.val ∘ y.val := val_mul x y
example (k : ℕ) : (k : Sequence).val = fun n => k * n := val_natCast k
example (x : Sequence) : (x⁻¹).val =
    if value x = 0 then 0 else id * id / x.val := val_inv x
example (k : ℕ) : Function.IsFixedPt (Subtype.val ∘ project) (fun n => k * n) := nadd_of_num k
example (f : ℕ → ℕ) (r : ℝ≥0) (hf : BddAbove (Set.range fun n : ℕ => dist (f n : ℝ≥0) (r * n))) :
    Function.IsFixedPt (Subtype.val ∘ project) (if r = 0 then 0 else id * id / f) := nadd_inv f r hf
example : ∀ (f : ℕ → ℕ) (r : ℝ≥0), BddAbove (Set.range fun n : ℕ => dist (f n : ℝ≥0) (r * n)) →
    ∀ (g : ℕ → ℕ) (s : ℝ≥0), BddAbove (Set.range fun n : ℕ => dist (g n : ℝ≥0) (s * n)) →
      Function.IsFixedPt (Subtype.val ∘ project) (f + g) := by
  hol_light "MATCH_ACCEPT_TAC nadd_add"
example : ∀ (f : ℕ → ℕ) (r : ℝ≥0), BddAbove (Set.range fun n : ℕ => dist (f n : ℝ≥0) (r * n)) →
    ∀ (g : ℕ → ℕ) (s : ℝ≥0), BddAbove (Set.range fun n : ℕ => dist (g n : ℝ≥0) (s * n)) →
      Function.IsFixedPt (Subtype.val ∘ project) (f ∘ g) := by
  hol_light "MATCH_ACCEPT_TAC nadd_mul"
example : ∀ (f : ℕ → ℕ) (r : ℝ≥0), BddAbove (Set.range fun n : ℕ => dist (f n : ℝ≥0) (r * n)) →
    Function.IsFixedPt (Subtype.val ∘ project) (if r = 0 then 0 else id * id / f) := by
  hol_light "MATCH_ACCEPT_TAC nadd_inv"
example (k : ℕ) : Function.IsFixedPt (Subtype.val ∘ project) (fun n => k * n) := by
  hol_light "MATCH_ACCEPT_TAC nadd_of_num"

example (x y : Sequence) : x + y = reprProject (x.val + y.val) := add_project x y
example (x y : Sequence) : x * y = reprProject (x.val ∘ y.val) := mul_project x y
example (k : ℕ) : (k : Sequence) = reprProject (fun n => k * n) := natCast_project k
example (x : Sequence) : x⁻¹ =
    if value x = 0 then 0 else reprProject (id * id / x.val) := inv_project x
example (x y : Sequence) : x + y = reprProject (x.val + y.val) := by hol_light "MATCH_ACCEPT_TAC nadd_add"
example (x : Sequence) : id * id / x.val = fun n => n * n / x.val n :=
  nadd_rinv _ _ (bounded_deviation x)

-- The product of the representatives themselves must retain its order.
example (s : Finset ℕ) (f : ℕ → Sequence) :
    value (∑ i ∈ s, f i) = ∑ i ∈ s, value (f i) := map_sum valueAddHom f s
example (l : List Sequence) : value l.prod = (l.map value).prod := map_list_prod valueMonoidHom l

example (x : Sequence) : Tendsto (fun n : ℕ => (x.val n : ℝ≥0) / n) atTop (𝓝 (value x)) :=
  tendsto_value x
example (x y : Sequence) :
    limUnder atTop (fun n : ℕ => (x.val n : ℝ≥0) / n) =
      limUnder atTop (fun n : ℕ => (y.val n : ℝ≥0) / n) ↔
    BddAbove (Set.range fun n => Nat.dist (x.val n) (y.val n)) :=
  nadd_eq _ _ (bounded_deviation x) _ _ (bounded_deviation y)
example (x y : Sequence) :
    limUnder atTop (fun n : ℕ => (x.val n : ℝ≥0) / n) ≤
      limUnder atTop (fun n : ℕ => (y.val n : ℝ≥0) / n) ↔
    BddAbove (Set.range (x.val - y.val)) :=
  nadd_le _ _ (bounded_deviation x) _ _ (bounded_deviation y)
example (x y : Sequence) : Tendsto (fun n : ℕ => ((x + y) * x⁻¹).val n / (n : ℝ≥0))
    atTop (𝓝 ((value x + value y) * (value x)⁻¹)) := by
  simpa only [value_mul, value_add, value_inv] using tendsto_value ((x + y) * x⁻¹)

-- The constant-one representative has zero slope, but composition with
-- it on the left need not preserve zero. The inverse tests the slope.
example : ∃ x : Sequence, x ≠ 0 ∧ value x = value 0 ∧ x * 0 ≠ 0 ∧ x⁻¹ = 0 := by
  let x : Sequence := ⟨fun _ => 1, 1, fun m n => by simp only [mul_one, one_mul, Nat.dist]; omega⟩
  have hx : value x = value 0 :=
    (nadd_eq _ _ (bounded_deviation x) _ _ (bounded_deviation 0)).mpr
      ⟨1, by rintro _ ⟨n, rfl⟩; exact le_rfl⟩
  have hne : x ≠ 0 := fun h => Nat.one_ne_zero (congrArg (fun z : Sequence => z.val 0) h)
  exact ⟨x, hne, hx, hne, (inv_project x).trans (ite_eq_left (hx.trans value_zero))⟩

example (x : Sequence) (n : ℕ) : x.val n ≠ 0 →
    Nat.dist (x.val n * (n * n / x.val n)) (n * n) ≤ x.val n :=
  NADD_MUL_LINV_LEMMA1 _ _ (bounded_deviation x) n
example (x : Sequence) (hx : value x ≠ 0) : IsNadd (id * id / x.val) := by
  rw [HOL.Mathlib.Growth.linear_approximation, is_nadd]
  exact NADD_MUL_LINV_LEMMA8 _ _ (bounded_deviation x) hx

private noncomputable def lines (r : ℝ≥0) :=
  {f : ℕ → ℕ | BddAbove (Set.range fun n : ℕ => dist (f n : ℝ≥0) (r * n))}

example : Function.LeftInverse (Function.invFun lines) lines := hreal_tybij_1
example (s : Set (ℕ → ℕ)) : s ∈ Set.range lines ↔
    Function.IsFixedPt (lines ∘ Function.invFun lines) s := hreal_tybij_2 s
example : Function.LeftInverse (Function.invFun lines) lines := by
  unfold lines
  hol_light "MATCH_ACCEPT_TAC hreal_tybij_1"
example : ∀ s, s ∈ Set.range lines ↔ Function.IsFixedPt (lines ∘ Function.invFun lines) s := by
  unfold lines
  hol_light "MATCH_ACCEPT_TAC hreal_tybij_2"
example : lines (Function.invFun lines ∅) ≠ ∅ := by
  intro h
  obtain ⟨r, hr⟩ := (hreal_tybij_2 ∅).mpr h
  obtain ⟨x, rfl⟩ := value_surjective r
  exact Set.Nonempty.ne_empty (show (lines (value x)).Nonempty from ⟨x.val, bounded_deviation x⟩) hr
example (s : Set (ℕ → ℕ)) (f : ℕ → ℕ) (hf : f ∈ s) (bad : ¬IsNadd f) :
    lines (Function.invFun lines s) ≠ s := by
  intro h
  obtain ⟨r, hr⟩ := (hreal_tybij_2 s).mpr h
  rw [← hr] at hf
  exact bad (HOL.Mathlib.Growth.isNadd_of_bounded_deviation (r := r) hf)
example : fiber (ofClass ∅) ≠ ∅ := by
  obtain ⟨x, hx⟩ := value_surjective (ofClass ∅)
  exact Set.Nonempty.ne_empty ⟨x, hx.symm⟩
example (x y : ℝ≥0) : x + y = Function.invFun lines (lines (x + y)) := hreal_add x y
example (x y : ℝ≥0) : x * y = Function.invFun lines (lines (x * y)) := hreal_mul x y
example (x : ℝ≥0) : x⁻¹ = Function.invFun lines (lines x⁻¹) := hreal_inv x
example (k : ℕ) : (k : ℝ≥0) = Function.invFun lines (lines k) := hreal_of_num k
example (x y : ℝ≥0) : x ≤ y ↔
    ∃ a ∈ lines x, ∃ b ∈ lines y, BddAbove (Set.range (a - b)) := hreal_le x y
example (s : Set ℝ≥0) (h : s.Nonempty) (hb : BddAbove s) :
    ∃ M, IsLUB s M := NADD_COMPLETE s ⟨h, hb⟩

-- Purely arithmetic statements still descend to nonnegative reals.
example (x : ℝ≥0) : x ≠ 0 → x⁻¹ * x = 1 := NADD_MUL_LINV x

end SequencesIntegration
