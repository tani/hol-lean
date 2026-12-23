import HOL.Mathlib.Sets
import HOL.Mathlib.BigOperators
/-
Segments and iteration. Mathlib's `finsum` and `finprod` agree with HOL even on
infinite domains: they return the identity when the support is infinite.
HOL Light is by John Harrison and others; see its LICENSE.
-/
namespace HOL.Set
open Classical (epsilon)
variable {A B : Type}

/-- `m..n` -/
def segment (m n : Nat) : Nat → Prop := fun x => m ≤ x ∧ x ≤ n

open HOL Export in
hol_map_const ".." := Set.segment using (rfl : Set.segment = fun m n x => m ≤ x ∧ x ≤ n)

set_option maxHeartbeats 0 in
run_meta HOL.Library.exportDeclsBefore "nproduct"

/-- Predicate-domain representation needed for replay of higher-order HOL proofs. -/
noncomputable def sum [AddCommMonoid B] (s : A → Prop) (f : A → B) : B :=
  ∑ᶠ x ∈ _root_.Set.ofPred s, f x

noncomputable def product [CommMonoid B] (s : A → Prop) (f : A → B) : B :=
  ∏ᶠ x ∈ _root_.Set.ofPred s, f x

/-- The neutral element that HOL chooses for an operation is its only one. -/
theorem neutral_eq [Nonempty B] {op : B → B → B} {e : B} (l : ∀ x, op e x = x) (r : ∀ x, op x e = x) :
    HOL.Const.neutral op = e := by
  have h := Classical.epsilon_spec (p := fun x => ∀ y, op x y = y ∧ op y x = y) ⟨e, fun y => ⟨l y, r y⟩⟩
  exact (r _).symm.trans (h e).1

/-- `iterate` is a fold over the list of the elements in the support. -/
theorem iterate_eq [Nonempty A] [Nonempty B] {op : B → B → B} {e : B} (l : ∀ x, op e x = x) (r : ∀ x, op x e = x)
    (comm : ∀ x y z, op x (op y z) = op y (op x z)) (s : A → Prop) (f : A → B) :
    HOL.Const.iterate op s f = (elems fun x => s x ∧ f x ≠ e).foldr (fun x a => op (f x) a) e := by
  have hs : HOL.Const.support op f s = fun x => s x ∧ f x ≠ e := by
    show (fun v => ∃ x, (s x ∧ ¬ f x = HOL.Const.neutral op) ∧ v = x) = _
    rw [neutral_eq l r]; exact Export.St.single A |>.symm
  show Export.Cond (Finite (HOL.Const.support op f s))
    (HOL.Const.ITSET (fun x a => op (f x) a) (HOL.Const.support op f s) (HOL.Const.neutral op))
    (HOL.Const.neutral op) = _
  rw [hs, neutral_eq l r, Export.Cond]
  split
  · next h => exact itset_unique (fun x y z => comm (f x) (f y) z) e h
  · next h => rw [elems_infinite h]; rfl

end HOL.Set

open HOL
namespace HOL.Export

namespace St
variable (A : Type) [Nonempty A]

theorem sum_def (B : Type) [AddCommMonoid B] :
    @Set.sum A B _ = HOL.Const.iterate fun m n => m + n := by
  classical
  funext s f
  rw [Set.iterate_eq zero_add add_zero add_left_comm, Set.sum]
  let support := fun x => s x ∧ f x ≠ 0
  by_cases h : Set.Finite support
  · obtain ⟨nd, mem⟩ := Set.elems_spec h
    refine (finsum_mem_eq_sum_of_subset f (t := (Set.elems support).toFinset)
      (fun x hx => List.mem_toFinset.mpr ((mem x).mpr hx))
      (fun x hx => ((mem x).mp (List.mem_toFinset.mp hx)).1)).trans ?_
    rw [List.sum_toFinset f nd, List.sum, List.foldr_map]
  · rw [Set.elems_infinite h]
    exact finsum_mem_eq_zero_of_infinite fun hf => h ((Mathlib.native_finite support).mpr hf)

theorem product_def (B : Type) [CommMonoid B] :
    @Set.product A B _ = HOL.Const.iterate fun m n => m * n := by
  classical
  funext s f
  rw [Set.iterate_eq one_mul mul_one mul_left_comm, Set.product]
  let support := fun x => s x ∧ f x ≠ 1
  by_cases h : Set.Finite support
  · obtain ⟨nd, mem⟩ := Set.elems_spec h
    refine (finprod_mem_eq_prod_of_subset f (t := (Set.elems support).toFinset)
      (fun x hx => List.mem_toFinset.mpr ((mem x).mpr hx))
      (fun x hx => ((mem x).mp (List.mem_toFinset.mp hx)).1)).trans ?_
    rw [List.prod_toFinset f nd, List.prod, List.foldr_map]
  · rw [Set.elems_infinite h]
    exact finprod_mem_eq_one_of_infinite fun hf => h ((Mathlib.native_finite support).mpr hf)
end St

hol_map_const "nsum" := fun (A : Type) [Nonempty A] => @Set.sum A ℕ _
  using fun (A : Type) [Nonempty A] => St.sum_def A ℕ
hol_map_const "sum" := fun (A : Type) [Nonempty A] => @Set.sum A ℝ _
  using fun (A : Type) [Nonempty A] => St.sum_def A ℝ
hol_map_const "nproduct" := fun (A : Type) [Nonempty A] => @Set.product A ℕ _
  using fun (A : Type) [Nonempty A] => St.product_def A ℕ
hol_map_const "product" := fun (A : Type) [Nonempty A] => @Set.product A ℝ _
  using fun (A : Type) [Nonempty A] => St.product_def A ℝ
hol_map_const "isum" := fun (A : Type) [Nonempty A] => @Set.sum A ℤ _
  using fun (A : Type) [Nonempty A] => St.sum_def A ℤ
hol_map_const "iproduct" := fun (A : Type) [Nonempty A] => @Set.product A ℤ _
  using fun (A : Type) [Nonempty A] => St.product_def A ℤ

end HOL.Export

set_option maxHeartbeats 0 in
run_meta HOL.Library.exportDeclsBefore "finite_image"
