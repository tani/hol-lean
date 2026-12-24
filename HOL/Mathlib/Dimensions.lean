import HOL.Mathlib.Recursion

namespace HOL.Mathlib
open Vec

-- These carriers are finite even when the original index type is infinite.
-- Only rewrite observations of a carrier, not lengths inside dependent tuples.
hol_export FINITE_TYBIT0 as finiteBit0
hol_export FINITE_TYBIT1 as finiteBit1

-- Rewriting `dim` itself would break the one-based bounds that `native_range`
-- and `vectorBinder` transport together with all the tuple coordinates.
private theorem dim_card (A : Type) [Nonempty A] (h : Finite A) (n : ℕ) :
    (dim A = n) = (Nat.card A = n) := by
  rw [dim_eq, max_eq_left Nat.card_pos]

-- Use the constructors themselves to enumerate the carriers: a cardinality
-- equivalence alone need not respect the two summands of a finite sum.
namespace Bit
hol_export tybit0_INDUCT as ind0
hol_export tybit1_INDUCT as ind1
hol_export tybit0_RECURSION as rec0
hol_export tybit1_RECURSION as rec1

private theorem bijective {X Y : Type} (c : X → Y)
    (ind : ∀ P : Y → Prop, (∀ x, P (c x)) → ∀ y, P y)
    (rec : ∃ f : Y → Option X, ∀ x, f (c x) = some x) : Function.Bijective c := by
  obtain ⟨f, hf⟩ := rec
  exact ⟨fun x y h => Option.some.inj ((hf x).symm.trans ((congrArg f h).trans (hf y))),
    ind (fun y => ∃ x, c x = y) (fun x => ⟨x, rfl⟩)⟩

private theorem induction {k n : ℕ} {Y D : Type} (c : Fin k → Y)
    (hc : Function.Bijective c) (h : k = n) (s : D ≃ Fin n) :
    (∀ P : Y → Prop, (∀ x, P (c x)) → ∀ y, P y) =
    (∀ P : Fin n → Prop, (∀ x, P (s x)) → ∀ y, P y) := by
  subst k
  let e := Equiv.ofBijective c hc
  apply propext
  refine (e.symm.arrowCongr (Equiv.refl Prop)).forall_congr fun P => ?_
  exact imp_congr s.forall_congr_right.symm e.forall_congr_right.symm

private theorem recursion {k n : ℕ} {Y D Z : Type} (c : Fin k → Y)
    (hc : Function.Bijective c) (h : k = n) (s : D ≃ Fin n) :
    (∀ f : Fin k → Z, ∃ g : Y → Z, ∀ x, g (c x) = f x) =
    (∀ f : D → Z, ∃ g : Fin n → Z, ∀ x, g (s x) = f x) := by
  subst k
  let e := Equiv.ofBijective c hc
  apply propext
  refine (s.symm.arrowCongr (Equiv.refl Z)).forall_congr fun f =>
    (e.symm.arrowCongr (Equiv.refl Z)).exists_congr fun g => ?_
  exact s.forall_congr_right.symm

end Bit

@[hol_native] theorem native_dim_unit (n : ℕ) : (dim Unit = n) = (Nat.card Unit = n) :=
  dim_card Unit inferInstance n

@[hol_native] theorem native_unit_length : max (Nat.card Unit) 1 = 1 := by
  rw [Nat.card_unique, max_self]

@[hol_native] theorem native_fin_length (n : ℕ) [NeZero n] : max (Nat.card (Fin n)) 1 = n := by
  rw [Nat.card_fin, max_eq_left (NeZero.pos n)]

variable (A B : Type) [Nonempty A] [Nonempty B]

@[hol_native] theorem native_dim_bit0 (n : ℕ) :
    (dim (Types.tybit0 A) = n) = (Nat.card (Types.tybit0 A) = n) :=
  dim_card _ finiteBit0 n

@[hol_native] theorem native_dim_bit1 (n : ℕ) :
    (dim (Types.tybit1 A) = n) = (Nat.card (Types.tybit1 A) = n) :=
  dim_card _ finiteBit1 n

private theorem mk0_bijective : Function.Bijective (@Const.mktybit0 A _) :=
  Bit.bijective _ Bit.ind0 (Bit.rec0 some)

private theorem mk1_bijective : Function.Bijective (@Const.mktybit1 A _) :=
  Bit.bijective _ Bit.ind1 (Bit.rec1 some)

private theorem bit0Length : dim A + dim A = 2 * max (Nat.card A) 1 := by
  rw [two_mul, dim_eq]

local instance : Nonempty (Fin (dim A + dim A)) := ⟨⟨0, Nat.add_pos_left (dim_pos A) _⟩⟩

private theorem bit1Length :
    dim (Fin (dim A + dim A)) + dim Unit = 2 * max (Nat.card A) 1 + 1 := by
  rw [dim_fin, bit0Length, dim_eq Unit, native_unit_length]

private noncomputable def bit0Equiv : Types.tybit0 A ≃ Fin (2 * max (Nat.card A) 1) :=
  (Equiv.ofBijective _ (mk0_bijective A)).symm.trans (finCongr (bit0Length A))

private noncomputable def bit1Equiv : Types.tybit1 A ≃ Fin (2 * max (Nat.card A) 1 + 1) :=
  (Equiv.ofBijective _ (mk1_bijective A)).symm.trans (finCongr (bit1Length A))

@[hol_native] theorem native_bit0_induction :
    (∀ P : Types.tybit0 A → Prop, (∀ a, P (Const.mktybit0 a)) → ∀ x, P x) =
    (∀ P : Fin (2 * max (Nat.card A) 1) → Prop,
      (∀ a : Fin (max (Nat.card A) 1) ⊕ Fin (max (Nat.card A) 1),
        P (Fin.cast (two_mul _).symm (finSumFinEquiv a))) → ∀ x, P x) :=
  Bit.induction _ (mk0_bijective A) (bit0Length A)
    (finSumFinEquiv.trans (finCongr (two_mul _).symm))

@[hol_native] theorem native_bit1_induction :
    (∀ P : Types.tybit1 A → Prop, (∀ a, P (Const.mktybit1 a)) → ∀ x, P x) =
    (∀ P : Fin (2 * max (Nat.card A) 1 + 1) → Prop,
      (∀ a, P (finSumFinEquiv a)) → ∀ x, P x) :=
  Bit.induction _ (mk1_bijective A) (bit1Length A) finSumFinEquiv

@[hol_native] theorem native_bit0_recursion (Z : Type) :
    (∀ f : Fin (dim A + dim A) → Z,
      ∃ g : Types.tybit0 A → Z, ∀ a, g (Const.mktybit0 a) = f a) =
    (∀ f : Fin (max (Nat.card A) 1) ⊕ Fin (max (Nat.card A) 1) → Z,
      ∃ g : Fin (2 * max (Nat.card A) 1) → Z, ∀ a,
        g (Fin.cast (two_mul _).symm (finSumFinEquiv a)) = f a) :=
  Bit.recursion _ (mk0_bijective A) (bit0Length A)
    (finSumFinEquiv.trans (finCongr (two_mul _).symm))

@[hol_native] theorem native_bit1_recursion (Z : Type) :
    (∀ f : Fin (dim (Fin (dim A + dim A)) + dim Unit) → Z,
      ∃ g : Types.tybit1 A → Z, ∀ a, g (Const.mktybit1 a) = f a) =
    (∀ f : Fin (2 * max (Nat.card A) 1) ⊕ Fin 1 → Z,
      ∃ g : Fin (2 * max (Nat.card A) 1 + 1) → Z, ∀ a, g (finSumFinEquiv a) = f a) :=
  Bit.recursion _ (mk1_bijective A) (bit1Length A) finSumFinEquiv

@[hol_native] theorem native_card_bit0 :
    Nat.card (Types.tybit0 A) = Nat.card (Fin (2 * max (Nat.card A) 1)) :=
  Nat.card_congr (bit0Equiv A)

@[hol_native] theorem native_card_bit1 :
    Nat.card (Types.tybit1 A) = Nat.card (Fin (2 * max (Nat.card A) 1 + 1)) :=
  Nat.card_congr (bit1Equiv A)

@[hol_native] theorem native_finite_bit0 :
    Finite (Types.tybit0 A) ↔ Finite (Fin (2 * max (Nat.card A) 1)) :=
  (bit0Equiv A).finite_iff

@[hol_native] theorem native_finite_bit1 :
    Finite (Types.tybit1 A) ↔ Finite (Fin (2 * max (Nat.card A) 1 + 1)) :=
  (bit1Equiv A).finite_iff

-- The subtraction type is the one-based interval, with a singleton when
-- subtraction would give zero. Shift the interval to zero-based Fin indices.
@[hol_native] theorem native_positive_sub (m n : ℕ) [Decidable (n < m)] :
    (if n < m then m - n else 1) = max (m - n) 1 := by split <;> omega

private def segmentEquiv (n : ℕ) : {i : ℕ // 1 ≤ i ∧ i ≤ n} ≃ Fin n where
  toFun i := ⟨i.val - 1, by have := i.property; omega⟩
  invFun i := ⟨i.val + 1, Nat.succ_pos _, i.isLt⟩
  left_inv i := Subtype.ext (Nat.sub_add_cancel i.property.1)
  right_inv i := Fin.ext (Nat.add_sub_cancel ..)

private theorem diffLength : Export.Cond (dim B < dim A) (dim A - dim B) 1 =
    max (max (Nat.card A) 1 - max (Nat.card B) 1) 1 := by
  rw [← dim_eq A, ← dim_eq B]
  unfold Export.Cond
  split <;> omega

private noncomputable def diffEquiv : Types.finite_diff A B ≃
    Fin (max (max (Nat.card A) 1 - max (Nat.card B) 1) 1) := by
  rw [← diffLength]
  exact segmentEquiv _

@[hol_native] theorem native_finite_diff : Finite (Types.finite_diff A B) ↔
    Finite (Fin (max (max (Nat.card A) 1 - max (Nat.card B) 1) 1)) :=
  (diffEquiv A B).finite_iff

@[hol_native] theorem native_card_diff : Nat.card (Types.finite_diff A B) =
    Nat.card (Fin (max (max (Nat.card A) 1 - max (Nat.card B) 1) 1)) :=
  Nat.card_congr (diffEquiv A B)

@[hol_native] theorem native_dim_diff (n : ℕ) :
    (dim (Types.finite_diff A B) = n) = (Nat.card (Types.finite_diff A B) = n) :=
  dim_card _ ((native_finite_diff A B).mpr inferInstance) n

-- A left inverse fixes exactly the range of the representation map. The
-- second clause thus observes no particular choice outside the interval.
private theorem diffRange {k n : ℕ} (he : k = n)
    (h : ∃ i : ℕ, 1 ≤ i ∧ i ≤ k) (r : ℕ) :
    ((Export.absSub (fun i => 1 ≤ i ∧ i ≤ k) h r).val = r) =
    (∃ i : Fin n, i.val + 1 = r) := by
  subst n
  let e := segmentEquiv k
  apply propext
  constructor
  · intro hr
    exact ⟨e (Export.absSub _ h r), (congrArg Subtype.val (e.symm_apply_apply _)).trans hr⟩
  · rintro ⟨i, rfl⟩
    exact congrArg Subtype.val (Export.abs_rep_sub h (e.symm i))

@[hol_native] theorem native_diff_range (r : ℕ) :
    (Const.dest_finite_diff (@Const.mk_finite_diff A _ B _ r) = r) =
    (∃ i : Fin (max (max (Nat.card A) 1 - max (Nat.card B) 1) 1), i.val + 1 = r) :=
  diffRange (diffLength A B) ⟨1, le_rfl, Export.diff_pos (dim A) (dim B)⟩ r

private theorem diffLeftInverse {k n : ℕ} (he : k = n) (hn : 0 < n)
    (h : ∃ i : ℕ, 1 ≤ i ∧ i ≤ k) :
    (∀ a : {i : ℕ // 1 ≤ i ∧ i ≤ k}, Export.absSub _ h a.val = a) =
    Function.LeftInverse (fun r => @Fin.ofNat n ⟨hn.ne'⟩ (r - 1))
      (fun i : Fin n => i.val + 1) := by
  subst n
  apply propext
  refine (segmentEquiv k).forall_congr fun a => ?_
  simp only [Export.abs_rep_sub, Nat.add_sub_cancel, true_iff]
  exact Fin.ext (Nat.mod_eq_of_lt (segmentEquiv k a).isLt)

@[hol_native] theorem native_diff_left_inverse :
    (∀ a : Types.finite_diff A B, Const.mk_finite_diff (Const.dest_finite_diff a) = a) =
    (let n := max (max (Nat.card A) 1 - max (Nat.card B) 1) 1
     letI : NeZero n := ⟨(show 0 < n from le_max_right _ 1).ne'⟩
     Function.LeftInverse (fun r => Fin.ofNat n (r - 1)) (fun i : Fin n => i.val + 1)) :=
  diffLeftInverse (diffLength A B) (le_max_right _ 1)
    ⟨1, le_rfl, Export.diff_pos (dim A) (dim B)⟩

-- The abstraction function of a subtype makes an arbitrary choice outside
-- its defining interval. Only replace it on the interval itself.
private theorem subImage (k : ℕ) (h : ∃ i : ℕ, 1 ≤ i ∧ i ≤ k)
    {n : ℕ} (hn : 0 < n) (he : k = n) :
    (Set.univ = Set.image (Export.absSub (fun i => 1 ≤ i ∧ i ≤ k) h) (Set.segment 1 k)) =
    (Set.univ = Set.image (Seg.abs n hn) (Set.segment 1 n)) := by
  subst n
  simp only [native_univ, native_image, pred_eq, ofPred_pred]
  let e := segmentEquiv k
  rw [← (_root_.Set.image_injective.mpr e.injective).eq_iff,
    _root_.Set.image_univ_of_surjective e.surjective, _root_.Set.image_image]
  congr 1
  apply _root_.Set.image_congr
  intro i hi
  have h' : 1 ≤ i ∧ i ≤ k := hi
  simp only [Export.absSub, Seg.abs, dite_eq_left h']
  rfl

-- `hol_clean` rewrites the dimensions in the test but leaves the original
-- classical decision procedure in the implicit argument of `ite`.
theorem diffImage :
    (Set.univ = Set.image (@Const.mk_finite_diff A _ B _)
      (Set.segment 1 (@ite ℕ (dim B < dim A)
        (Classical.propDecidable (Const.dimindex (@Set.univ B) < Const.dimindex (@Set.univ A)))
        (dim A - dim B) 1))) =
    (Set.univ = Set.image (Seg.abs (max (max (Nat.card A) 1 - max (Nat.card B) 1) 1) (le_max_right _ 1))
      (Set.segment 1 (max (max (Nat.card A) 1 - max (Nat.card B) 1) 1))) := by
  exact subImage _ ⟨1, le_rfl, Export.diff_pos (dim A) (dim B)⟩ (le_max_right _ 1) (diffLength A B)

theorem indexImage (s : ℕ → Prop) :
    Set.image (Vec.index A) s = Set.image (Seg.abs _ (dim_pos A)) s := rfl

theorem segImage (n : ℕ) (h : 0 < n) :
    Set.image (Seg.abs n h) (Set.segment 1 n) =
    pred ↑((Finset.Icc 1 n).image (fun i => @Fin.ofNat n ⟨h.ne'⟩ (i - 1))) := by
  rw [native_image, Finset.coe_image, Finset.coe_Icc]
  congr 1
  apply _root_.Set.image_congr
  intro i hi
  have hn : 1 ≤ i ∧ i ≤ n := hi
  apply Fin.ext
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp [Seg.abs, hn]

-- Match the one-based domain before it is converted to a Finset.
run_meta do
  for thm in [``diffImage, ``indexImage, ``segImage] do
    Lean.Meta.addSimpTheorem Export.nativeExt thm false false .global (eval_prio default)

end HOL.Mathlib
