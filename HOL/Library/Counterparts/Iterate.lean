import HOL.Library.Counterparts.Sets
/-
Segments `m..n` and the iterated operations on natural numbers and integers.  In HOL Light a sum over
an infinite set is the sum over the elements with a value other than 0, if these are finitely many, and
else 0.  This is also the definition of `HOL.Set.nsum` here, by the sum of a list.  The general
`iterate` and the operations on reals are automatic definitions;
`HOL/Library/Counterparts/Lemmas.lean` relates them to lists.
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

/-- `nsum s f` -/
noncomputable def nsum (s : A → Prop) (f : A → Nat) : Nat := ((elems fun x => s x ∧ f x ≠ 0).map f).sum
/-- `nproduct s f` -/
noncomputable def nproduct (s : A → Prop) (f : A → Nat) : Nat := ((elems fun x => s x ∧ f x ≠ 1).map f).prod
/-- `isum s f` -/
noncomputable def isum (s : A → Prop) (f : A → Int) : Int := ((elems fun x => s x ∧ f x ≠ 0).map f).sum
/-- `iproduct s f` -/
noncomputable def iproduct (s : A → Prop) (f : A → Int) : Int := ((elems fun x => s x ∧ f x ≠ 1).map f).prod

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

theorem nsum_def : @Set.nsum A = HOL.Const.iterate fun m n => m + n :=
  funext fun s => funext fun f => by
    rw [Set.iterate_eq Nat.zero_add Nat.add_zero Nat.add_left_comm, Set.nsum, List.sum, List.foldr_map]
theorem nproduct_def : @Set.nproduct A = HOL.Const.iterate fun m n => m * n :=
  funext fun s => funext fun f => by
    rw [Set.iterate_eq Nat.one_mul Nat.mul_one Nat.mul_left_comm, Set.nproduct, List.prod, List.foldr_map]
theorem isum_def : @Set.isum A = HOL.Const.iterate fun m n => m + n :=
  funext fun s => funext fun f => by
    rw [Set.iterate_eq Int.zero_add Int.add_zero Int.add_left_comm, Set.isum, List.sum, List.foldr_map]
theorem iproduct_def : @Set.iproduct A = HOL.Const.iterate fun m n => m * n :=
  funext fun s => funext fun f => by
    rw [Set.iterate_eq Int.one_mul Int.mul_one Int.mul_left_comm, Set.iproduct, List.prod, List.foldr_map]
end St

hol_map_const "nsum" := fun (A : Type) [Nonempty A] => @Set.nsum A using St.nsum_def
hol_map_const "nproduct" := fun (A : Type) [Nonempty A] => @Set.nproduct A using St.nproduct_def
hol_map_const "isum" := fun (A : Type) [Nonempty A] => @Set.isum A using St.isum_def
hol_map_const "iproduct" := fun (A : Type) [Nonempty A] => @Set.iproduct A using St.iproduct_def

end HOL.Export

set_option maxHeartbeats 0 in
run_meta HOL.Library.exportDeclsBefore "finite_image"
