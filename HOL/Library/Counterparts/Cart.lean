import HOL.Library.Counterparts.Iterate
/-
Finite Cartesian products.  A vector `x : A^N` of HOL Light has `dimindex(:N)` components, where `N` is
a type; that is its number of elements if it is finite, and else 1.  In Lean this is a function
`Fin (HOL.Vec.dim N) → A`.  The components `x$1, x$2, ...` are counted from 1, so `x$i`, in Lean
`HOL.Vec.nth x i`, is `x ⟨i - 1, _⟩`.
HOL Light is by John Harrison and others; see its LICENSE.
-/
namespace HOL.Vec
open HOL.Set (univ elems)

/-- `dimindex(:N)`, the number of elements of `N`, or 1 if `N` is infinite -/
noncomputable def dim (N : Type) [Nonempty N] : Nat := HOL.Const.dimindex (@univ N)

theorem dim_pos (N : Type) [h : Nonempty N] : 0 < dim N := by
  show 0 < Export.Cond (Set.Finite (@univ N)) (HOL.Const.ITSET (fun _ n => n + 1) univ 0) 1
  unfold Export.Cond; split
  · next hf =>
    have : HOL.Const.ITSET (fun (_ : N) n => n + 1) univ 0 = _ := Set.itset_unique (fun _ _ _ => rfl) 0 hf
    rw [this]
    have hm := (Set.elems_spec hf).2 (Classical.choice h)
    generalize elems (@univ N) = l at hm
    cases l with
    | nil => exact (List.not_mem_nil (hm.mpr trivial)).elim
    | cons x l => exact Nat.succ_pos _
  · decide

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
