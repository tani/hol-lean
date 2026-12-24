import HOL

namespace DimensionsIntegration
open HOL.Native
variable {α β : Type} [Nonempty α] [Nonempty β]

example {n : ℕ} [NeZero n] : ∀ (l : List α) (d : ℕ → α),
    List.ofFn (fun i : Fin n => l.getD i.val (d (i.val - l.length))) =
      l.take n ++ (List.range (n - l.length)).map d := by
  hol_light "REWRITE_TAC[vector]"
example (x : α) (d : ℕ → α) :
    List.ofFn (fun i : Fin 3 => [x].getD i.val (d (i.val - 1))) = [x, d 0, d 1] :=
  HOL.Native.vector (n := 3) [x] d
example (l : List α) :
    List.ofFn (HOL.Const.vector l : Fin (HOL.Vec.dim β) → α) =
      l.take (HOL.Vec.dim β) ++
        (List.range (HOL.Vec.dim β - l.length)).map HOL.Mathlib.ListTotal.overflow :=
  HOL.Mathlib.ofFn_vector_total l

example (v : Fin (HOL.Vec.dim β) → α) :
    (HOL.Const.vector (List.ofFn v) : Fin (HOL.Vec.dim β) → α) = v := by
  simp only [hol_native]
example (l : List α) (h : HOL.Vec.dim β ≤ l.length) :
    List.ofFn (HOL.Const.vector l : Fin (HOL.Vec.dim β) → α) = l.take (HOL.Vec.dim β) :=
  HOL.Mathlib.ofFn_vector l h
example (x y : α) :
    List.ofFn (HOL.Const.vector [x, y] : Fin (HOL.Vec.dim Unit) → α) = [x] := by
  have e : HOL.Vec.dim Unit = 1 := (HOL.Vec.dim_fintype Unit).trans Fintype.card_unit
  rw [HOL.Mathlib.ofFn_vector _ (by simp [e]), e]
  rfl
example (i : Fin (HOL.Vec.dim β)) :
    (HOL.Const.vector ([] : List α) : Fin (HOL.Vec.dim β) → α) i =
      HOL.Mathlib.ListTotal.overflow i.val := by
  simp only [HOL.Mathlib.native_vector, HOL.Mathlib.ListTotal.el_nil]

example : Nat.card Unit = 1 := DIMINDEX_1
example : Nat.card (Fin 2) = 2 := DIMINDEX_2
example : Nat.card (Fin 3) = 3 := DIMINDEX_3
example : Nat.card (Fin 4) = 4 := DIMINDEX_4
example : Finite (Fin 4) ∧ Nat.card (Fin 4) = 4 := HAS_SIZE_4

example : Nat.card (Fin (2 * max (Nat.card α) 1)) = 2 * max (Nat.card α) 1 :=
  DIMINDEX_TYBIT0 (A := α)
example : Finite (Fin (2 * max (Nat.card α) 1 + 1)) ∧
    Nat.card (Fin (2 * max (Nat.card α) 1 + 1)) = 2 * max (Nat.card α) 1 + 1 :=
  HAS_SIZE_TYBIT1 (A := α)
example : Finite Unit ∧ Finite (Fin (2 * max (Nat.card α) 1)) ∧
    Finite (Fin (2 * max (Nat.card α) 1 + 1)) := FINITE_CLAUSES (A := α)

example : let n := max (max (Nat.card α) 1 - max (Nat.card β) 1) 1
    Nat.card (Fin n) = n := DIMINDEX_FINITE_DIFF (M := α) (N := β)
example : let n := max (max (Nat.card α) 1 - max (Nat.card β) 1) 1
    Finite (Fin n) ∧ Nat.card (Fin n) = n := DIMINDEX_HAS_SIZE_FINITE_DIFF (M := α) (N := β)

section Constructors
variable {Z : Type} [Nonempty Z]

example : let d := max (Nat.card α) 1
    ∀ P : Fin (2 * d) → Prop,
      (∀ a : Fin d ⊕ Fin d, P (Fin.cast (two_mul d).symm (finSumFinEquiv a))) → ∀ x, P x :=
  tybit0_INDUCT (A := α)
example : let d := max (Nat.card α) 1
    ∀ P : Fin (2 * d + 1) → Prop, (∀ a, P (finSumFinEquiv a)) → ∀ x, P x :=
  tybit1_INDUCT (A := α)
example : let d := max (Nat.card α) 1
    ∀ f : Fin d ⊕ Fin d → Z, ∃ g : Fin (2 * d) → Z,
      ∀ a, g (Fin.cast (two_mul d).symm (finSumFinEquiv a)) = f a :=
  tybit0_RECURSION (A := α)
example : let d := max (Nat.card α) 1
    ∀ f : Fin (2 * d) ⊕ Fin 1 → Z, ∃ g : Fin (2 * d + 1) → Z, ∀ a, g (finSumFinEquiv a) = f a :=
  tybit1_RECURSION (A := α)

example : let n := max (max (Nat.card α) 1 - max (Nat.card β) 1) 1
    letI : NeZero n := ⟨(show 0 < n from le_max_right _ 1).ne'⟩
    Function.LeftInverse (fun r => Fin.ofNat n (r - 1)) (fun i : Fin n => i.val + 1) ∧
      ∀ r, r ∈ (↑(Finset.Icc 1 n) : Set ℕ) ↔ ∃ i : Fin n, i.val + 1 = r :=
  finite_diff_tybij (A := α) (B := β)

end Constructors

-- Infinite indices count as one before either arithmetic operation;
-- zero or negative differences must still yield a nonempty carrier.
example : Nat.card (HOL.Types.tybit1 ℕ) = 3 := by
  simp [HOL.Mathlib.native_card_bit1]
example : Nat.card (HOL.Types.finite_diff (Fin 5) ℕ) = 4 := by
  simp [HOL.Mathlib.native_card_diff]
example : Nat.card (HOL.Types.finite_diff (Fin 2) (Fin 5)) = 1 := by
  simp [HOL.Mathlib.native_card_diff]

example (n : ℕ) [NeZero n] :
    Set.univ = (↑((Finset.Icc 1 n).image (fun i => Fin.ofNat n (i - 1))) : Set (Fin n)) :=
  FINITE_IMAGE_IMAGE
example : let n := max (max (Nat.card α) 1 - max (Nat.card β) 1) 1
    letI : NeZero n := ⟨(show 0 < n from le_max_right _ 1).ne'⟩
    Set.univ = (↑((Finset.Icc 1 n).image (fun i => Fin.ofNat n (i - 1))) : Set (Fin n)) :=
  FINITE_DIFF_IMAGE (A := α) (B := β)

example {m n : ℕ} [NeZero m] [NeZero n] :
    Set.univ = (↑((Finset.Icc 1 (m + n)).image (fun i => Fin.ofNat (m + n) (i - 1))) :
      Set (Fin (m + n))) := FINITE_SUM_IMAGE (A := m) (B := n)

end DimensionsIntegration
