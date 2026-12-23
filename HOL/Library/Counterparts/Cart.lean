import HOL.Library.Counterparts.Iterate
import HOL.Mathlib.Card
/-
Finite Cartesian products.  A vector `x : A^N` of HOL Light has `dimindex(:N)` components, where `N` is
a type; that is its number of elements if it is finite, and else 1. Proof replay keeps the type
parameter and one-based coordinates. `HOL.Mathlib.Cart` exports ordinary `Fin n → A` tuples.
HOL Light is by John Harrison and others; see its LICENSE.
-/
namespace HOL.Vec
open HOL.Set (univ)

/-- `dimindex(:N)`, the number of elements of `N`, or 1 if `N` is infinite -/
noncomputable def dim (N : Type) [Nonempty N] : Nat := HOL.Const.dimindex (@univ N)

/-- HOL assigns dimension one to infinite index types, unlike `Nat.card`. -/
theorem dim_eq (N : Type) [Nonempty N] : dim N = max (Nat.card N) 1 := by
  classical
  change Export.Cond (Set.Finite (@Set.univ N)) (Const.CARD Set.univ) 1 = _
  rw [Export.Cond, Mathlib.native_finite]
  change (if (_root_.Set.univ : _root_.Set N).Finite then Mathlib.card (_root_.Set.univ : _root_.Set N) else 1) = _
  cases finite_or_infinite N with
  | inl h =>
    rw [ite_eq_left _root_.Set.finite_univ, Mathlib.card_eq_ncard _root_.Set.finite_univ,
      _root_.Set.ncard_univ, max_eq_left (show 1 ≤ Nat.card N from Nat.card_pos)]
  | inr h => rw [ite_eq_right _root_.Set.infinite_univ, Nat.card_eq_zero_of_infinite]; rfl

theorem dim_pos (N : Type) [Nonempty N] : 0 < dim N := by
  rw [dim_eq]
  exact le_max_right _ 1

namespace Seg
/-! A type defined by the segment `1..k` is `Fin k`. -/
variable (k : Nat) (hk : 0 < k)

def rep (i : Fin k) : Nat := i.val + 1
noncomputable def abs (n : Nat) : Fin k := if h : 1 ≤ n ∧ n ≤ k then ⟨n - 1, by omega⟩ else ⟨0, hk⟩

theorem abs_rep (i : Fin k) : abs k hk (rep k i) = i := by
  unfold abs rep; rw [dite_eq_left ⟨by omega, by omega⟩]; exact Fin.ext (Nat.add_sub_cancel ..)
theorem rep_abs (n : Nat) : HOL.Set.segment 1 k n = (rep k (abs k hk n) = n) := by
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · have h' : 1 ≤ n ∧ n ≤ k := h
    unfold abs rep; rw [dite_eq_left h']; exact Nat.sub_add_cancel h.1
  · rw [← h]; exact ⟨by unfold rep; omega, by unfold rep; omega⟩
end Seg

/-- The position in `Fin (dim N)` of the component number `i`, counted from 1 -/
noncomputable def index (N : Type) [Nonempty N] : Nat → Fin (dim N) := Seg.abs _ (dim_pos N)

theorem index_succ {N : Type} [Nonempty N] {i : Nat} (h : i < dim N) : index N (i + 1) = ⟨i, h⟩ := by
  unfold index Seg.abs; rw [dite_eq_left ⟨by omega, h⟩]; rfl

/-- `x$i` -/
noncomputable def nth {A N : Type} [Nonempty N] (x : Fin (dim N) → A) (i : Nat) : A := x (index N i)

theorem nth_succ {A N : Type} [Nonempty N] (x : Fin (dim N) → A) {i : Nat} (h : i < dim N) :
    nth x (i + 1) = x ⟨i, h⟩ := by rw [nth, index_succ h]

end HOL.Vec

namespace HOL.Export
open HOL.Vec
instance (N : Type) [Nonempty N] : Nonempty (Fin (dim N)) := ⟨⟨0, dim_pos N⟩⟩

theorem diff_pos (m n : Nat) : 0 < Cond (n < m) (m - n) 1 := by unfold Cond; split <;> omega

@[hol_clean] theorem dimindex_univ (N : Type) [Nonempty N] : HOL.Const.dimindex (@HOL.Set.univ N) = dim N := rfl

hol_map_type "finite_image" := fun (N : Type) [Nonempty N] => Fin (dim N)
hol_map_const "finite_index" := fun (N : Type) [Nonempty N] => Vec.index N
  using fun (N : Type) [Nonempty N] => Seg.abs_rep _ (dim_pos N)
hol_map_const "dest_finite_image" := fun (N : Type) [Nonempty N] => Seg.rep (dim N)
  using fun (N : Type) [Nonempty N] => Seg.rep_abs _ (dim_pos N)
hol_map_type "cart" := fun (A : Type) [Nonempty A] (N : Type) [Nonempty N] => Fin (dim N) → A
hol_map_const "mk_cart" := fun (A : Type) [Nonempty A] (N : Type) [Nonempty N] => fun x : Fin (dim N) → A => x
  using fun (A : Type) [Nonempty A] (N : Type) [Nonempty N] => fun x : Fin (dim N) → A => (rfl : x = x)
hol_map_const "dest_cart" := fun (A : Type) [Nonempty A] (N : Type) [Nonempty N] => fun x : Fin (dim N) → A => x
  using fun (A : Type) [Nonempty A] (N : Type) [Nonempty N] => fun x : Fin (dim N) → A => (eq_true rfl : (x = x) = True).symm
hol_map_const "$" := fun (A : Type) [Nonempty A] (N : Type) [Nonempty N] => @nth A N _
  using fun (A : Type) [Nonempty A] (N : Type) [Nonempty N] => (rfl : @nth A N _ = fun x i => x (Vec.index N i))

hol_map_type "finite_sum" := fun (M : Type) [Nonempty M] (N : Type) [Nonempty N] => Fin (dim M + dim N)
  using fun (M : Type) [Nonempty M] (N : Type) [Nonempty N] => ⟨⟨0, Nat.add_pos_left (dim_pos M) _⟩⟩
hol_map_const "mk_finite_sum" := fun (M : Type) [Nonempty M] (N : Type) [Nonempty N] =>
    Seg.abs (dim M + dim N) (Nat.add_pos_left (dim_pos M) _)
  using fun (M : Type) [Nonempty M] (N : Type) [Nonempty N] => Seg.abs_rep _ (Nat.add_pos_left (dim_pos M) (dim N))
hol_map_const "dest_finite_sum" := fun (M : Type) [Nonempty M] (N : Type) [Nonempty N] => Seg.rep (dim M + dim N)
  using fun (M : Type) [Nonempty M] (N : Type) [Nonempty N] => Seg.rep_abs _ (Nat.add_pos_left (dim_pos M) (dim N))

hol_map_type "finite_prod" := fun (M : Type) [Nonempty M] (N : Type) [Nonempty N] => Fin (dim M * dim N)
  using fun (M : Type) [Nonempty M] (N : Type) [Nonempty N] => ⟨⟨0, Nat.mul_pos (dim_pos M) (dim_pos N)⟩⟩
hol_map_const "mk_finite_prod" := fun (M : Type) [Nonempty M] (N : Type) [Nonempty N] =>
    Seg.abs (dim M * dim N) (Nat.mul_pos (dim_pos M) (dim_pos N))
  using fun (M : Type) [Nonempty M] (N : Type) [Nonempty N] => Seg.abs_rep _ (Nat.mul_pos (dim_pos M) (dim_pos N))
hol_map_const "dest_finite_prod" := fun (M : Type) [Nonempty M] (N : Type) [Nonempty N] => Seg.rep (dim M * dim N)
  using fun (M : Type) [Nonempty M] (N : Type) [Nonempty N] => Seg.rep_abs _ (Nat.mul_pos (dim_pos M) (dim_pos N))

end HOL.Export

set_option maxHeartbeats 0 in
run_meta HOL.Library.exportDeclsBefore
