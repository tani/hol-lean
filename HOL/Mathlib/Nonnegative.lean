import HOL.Mathlib.RealOps

namespace HOL.Mathlib.Nonnegative
noncomputable section
open scoped NNReal
local notation "H" => HOL.Types.hreal
local notation "N" => HOL.Types.nadd

-- Use the lifting equations before installing presentation rules. The existential
-- REAL_HREAL_LEMMA1 alone specifies only the order, not the arithmetic embedding.
open HOL.Export in
set_option maxHeartbeats 0 in
run_meta do
  let st ← HOL.Frontend.getHol
  let names := ["real_of_num_th", "real_le_th", "real_add_th", "real_neg_th", "real_mul_th",
    "real_inv_th", "TREAL_LE_ANTISYM", "HREAL_ADD_LID", "HREAL_ADD_RID", "HREAL_LE_ADD",
    "HREAL_LE_EXISTS", "HREAL_LE_ANTISYM", "HREAL_MUL_LZERO", "HREAL_MUL_RZERO",
    "HREAL_MUL_LINV", "HREAL_INV_0", "hreal_of_num_th", "hreal_add_th", "hreal_mul_th",
    "hreal_inv_th", "hreal_le_th", "NADD_LE_ANTISYM"]
  let ths ← names.mapM fun n => do
    let some th := st.stored? n | throwError "Missing realax theorem {n}"
    return (th.store n, `HOL.Mathlib.Nonnegative.Raw ++ Lean.Name.mkSimple n)
  exportThms st.theory ths st.stored?

/-- The real represented by a formal difference of two HOL nonnegative reals. -/
def difference (p : H × H) : ℝ := Construction.mk (Const.treal_eq p)

private theorem difference_surjective : Function.Surjective difference := by
  intro x
  obtain ⟨p, hp⟩ := (Construction.dest_mk (Construction.dest x)).mpr
    (by rw [Construction.mk_dest])
  exact ⟨p, by rw [difference, ← hp, Construction.mk_dest]⟩

private def embed (x : H) : ℝ := difference (x, Const.hreal_of_num 0)

private theorem embed_cast (n : ℕ) : embed (Const.hreal_of_num n) = n := Raw.real_of_num_th n

private theorem embed_le (x y : H) : Const.hreal_le x y ↔ embed x ≤ embed y := by
  unfold embed difference
  rw [← Raw.real_le_th, Const.treal_le, Raw.HREAL_ADD_RID, Raw.HREAL_ADD_RID]

private theorem embed_nonneg (x : H) : 0 ≤ embed x := by
  rw [← Nat.cast_zero, ← embed_cast, ← embed_le]
  simpa only [Raw.HREAL_ADD_LID] using Raw.HREAL_LE_ADD (Const.hreal_of_num 0) x

private theorem embed_add (x y : H) : embed (Const.hreal_add x y) = embed x + embed y := by
  unfold embed difference
  rw [← Raw.real_add_th, Const.treal_add, Raw.HREAL_ADD_LID]

private theorem embed_mul (x y : H) : embed (Const.hreal_mul x y) = embed x * embed y := by
  unfold embed difference
  rw [← Raw.real_mul_th, Const.treal_mul, Raw.HREAL_MUL_LZERO, Raw.HREAL_MUL_RZERO,
    Raw.HREAL_MUL_LZERO, Raw.HREAL_ADD_RID, Raw.HREAL_ADD_RID]

private theorem difference_pair (x y : H) : difference (x, y) = embed x - embed y := by
  unfold embed difference
  rw [sub_eq_add_neg, ← Raw.real_neg_th, ← Raw.real_add_th, Const.treal_neg, Const.treal_add,
    Raw.HREAL_ADD_RID, Raw.HREAL_ADD_LID]

private theorem embed_bijective : Function.Bijective (fun x => (⟨embed x, embed_nonneg x⟩ : ℝ≥0)) := by
  constructor
  · intro x y e
    have h : embed x = embed y := congrArg NNReal.toReal e
    rw [← Raw.HREAL_LE_ANTISYM, embed_le, embed_le, h]
    exact ⟨le_rfl, le_rfl⟩
  · rintro ⟨r, hr⟩
    obtain ⟨⟨x, y⟩, rfl⟩ := difference_surjective r
    rw [difference_pair, sub_nonneg, ← embed_le] at hr
    obtain ⟨z, rfl⟩ := Raw.HREAL_LE_EXISTS y x hr
    refine ⟨z, NNReal.eq ?_⟩
    change embed z = difference (Const.hreal_add y z, y)
    rw [difference_pair, embed_add, add_sub_cancel_left]

/-- Canonical identification through the real class of `(x,0)`. -/
def equiv : H ≃ ℝ≥0 := Equiv.ofBijective _ embed_bijective

@[hol_native] theorem native_cast (n : ℕ) : equiv (Const.hreal_of_num n) = n :=
  NNReal.eq ((embed_cast n).trans (NNReal.coe_natCast n).symm)
@[hol_native] theorem native_add (x y : H) : equiv (Const.hreal_add x y) = equiv x + equiv y :=
  NNReal.eq (embed_add x y)
@[hol_native] theorem native_mul (x y : H) : equiv (Const.hreal_mul x y) = equiv x * equiv y :=
  NNReal.eq (embed_mul x y)
@[hol_native] theorem native_inv (x : H) : equiv (Const.hreal_inv x) = (equiv x)⁻¹ := by
  by_cases h : x = Const.hreal_of_num 0
  · rw [h, Raw.HREAL_INV_0, native_cast, Nat.cast_zero, inv_zero]
  · apply eq_inv_of_mul_eq_one_left
    rw [← native_mul, Raw.HREAL_MUL_LINV x h, native_cast, Nat.cast_one]
@[hol_native] theorem native_le (x y : H) : Const.hreal_le x y = (equiv x ≤ equiv y) :=
  propext (embed_le x y)
@[hol_native] theorem native_eq (x y : H) : (x = y) = (equiv x = equiv y) :=
  propext equiv.injective.eq_iff.symm

@[hol_native] theorem native_zero : ((0 : ℕ) : ℝ≥0) = 0 := Nat.cast_zero
@[hol_native] theorem native_one : ((1 : ℕ) : ℝ≥0) = 1 := Nat.cast_one
@[hol_native] theorem native_num (n : ℕ) [n.AtLeastTwo] :
    ((no_index (OfNat.ofNat n) : ℕ) : ℝ≥0) = OfNat.ofNat n := rfl
@[hol_native] theorem native_apply_symm (x : ℝ≥0) : equiv (equiv.symm x) = x :=
  equiv.apply_symm_apply x
private theorem native_forall (P : H → Prop) :
    (∀ x, P x) = (∀ x : ℝ≥0, P (equiv.symm x)) := propext equiv.forall_congr_left
private theorem native_exists (P : H → Prop) :
    (∃ x, P x) = (∃ x : ℝ≥0, P (equiv.symm x)) := propext equiv.exists_congr_left
@[hol_native] theorem native_predicate (P : (H → Prop) → Prop) :
    (∀ p, P p) = (∀ p : ℝ≥0 → Prop, P (fun x => p (equiv x))) :=
  propext (Equiv.arrowCongr equiv (Equiv.refl Prop)).forall_congr_left
@[hol_native] theorem native_from_real (P : (ℝ → H) → Prop) :
    (∃ f, P f) = (∃ f : ℝ → ℝ≥0, P (fun x => equiv.symm (f x))) :=
  propext (Equiv.arrowCongr (Equiv.refl ℝ) equiv).exists_congr_left
@[hol_native] theorem native_to_real (P : (H → ℝ) → Prop) :
    (∃ f, P f) = (∃ f : ℝ≥0 → ℝ, P (fun x => f (equiv x))) :=
  propext (Equiv.arrowCongr equiv (Equiv.refl ℝ)).exists_congr_left

-- In the reverse direction an arbitrary Lean expression is a HOL atom via
-- equiv.symm; no arithmetic instances on either HOL representation are needed.
@[hol_light_simp] theorem hol_eq (x y : ℝ≥0) : (x = y) = (equiv.symm x = equiv.symm y) :=
  propext equiv.symm.injective.eq_iff.symm
@[hol_light_simp] theorem hol_ne (x y : ℝ≥0) : (x ≠ y) = (¬ x = y) := rfl
@[hol_light_simp] theorem hol_le (x y : ℝ≥0) :
    (x ≤ y) = Const.hreal_le (equiv.symm x) (equiv.symm y) := by
  rw [native_le, native_apply_symm, native_apply_symm]
@[hol_light_simp] theorem hol_add (x y : ℝ≥0) :
    equiv.symm (x + y) = Const.hreal_add (equiv.symm x) (equiv.symm y) := by
  apply equiv.injective
  rw [native_add, native_apply_symm, native_apply_symm, native_apply_symm]
@[hol_light_simp] theorem hol_mul (x y : ℝ≥0) :
    equiv.symm (x * y) = Const.hreal_mul (equiv.symm x) (equiv.symm y) := by
  apply equiv.injective
  rw [native_mul, native_apply_symm, native_apply_symm, native_apply_symm]
@[hol_light_simp] theorem hol_inv (x : ℝ≥0) :
    equiv.symm (x⁻¹) = Const.hreal_inv (equiv.symm x) := by
  apply equiv.injective
  rw [native_inv, native_apply_symm, native_apply_symm]
@[hol_light_simp] theorem hol_cast (n : ℕ) : equiv.symm n = Const.hreal_of_num n :=
  equiv.symm_apply_eq.mpr (native_cast n).symm
@[hol_light_simp] theorem hol_zero : equiv.symm 0 = Const.hreal_of_num 0 := by
  rw [← hol_cast, Nat.cast_zero]
@[hol_light_simp] theorem hol_one : equiv.symm 1 = Const.hreal_of_num 1 := by
  rw [← hol_cast, Nat.cast_one]
@[hol_light_simp] theorem hol_num (n : ℕ) [n.AtLeastTwo] :
    equiv.symm (OfNat.ofNat n) = Const.hreal_of_num (OfNat.ofNat n) := hol_cast _
@[hol_light_simp] theorem hol_symm_apply (x : H) : equiv.symm (equiv x) = x :=
  equiv.symm_apply_apply x
@[hol_light_simp] theorem hol_forall (P : ℝ≥0 → Prop) :
    (∀ x, P x) = (∀ x : H, P (equiv x)) :=
  propext equiv.surjective.forall
@[hol_light_simp] theorem hol_exists (P : ℝ≥0 → Prop) :
    (∃ x, P x) = (∃ x : H, P (equiv x)) :=
  propext equiv.surjective.exists

-- Casts introduced by descent from signed representatives appear after hol_clean.
attribute [hol_native] HOL.Mathlib.cast_zero HOL.Mathlib.cast_one HOL.Mathlib.cast_num

@[hol_native] theorem native_mk (p : H × H) : Construction.mk (Const.treal_eq p) = difference p := rfl
@[hol_native] theorem native_pair (x y : H) :
    difference (x, y) = (equiv x : ℝ) - equiv y := difference_pair x y
@[hol_native] theorem native_treal_cast (n : ℕ) : difference (Const.treal_of_num n) = n :=
  Raw.real_of_num_th n
@[hol_native] theorem native_treal_add (p q : H × H) :
    difference (Const.treal_add p q) = difference p + difference q := Raw.real_add_th p q
@[hol_native] theorem native_treal_mul (p q : H × H) :
    difference (Const.treal_mul p q) = difference p * difference q := Raw.real_mul_th p q
@[hol_native] theorem native_treal_neg (p : H × H) :
    difference (Const.treal_neg p) = -difference p := Raw.real_neg_th p
@[hol_native] theorem native_treal_inv (p : H × H) :
    difference (Const.treal_inv p) = (difference p)⁻¹ := Raw.real_inv_th p
@[hol_native] theorem native_treal_le (p q : H × H) :
    Const.treal_le p q = (difference p ≤ difference q) := propext (Raw.real_le_th p q)
@[hol_native] theorem native_treal_eq (p q : H × H) :
    Const.treal_eq p q = (difference p = difference q) := by
  rw [← Raw.TREAL_LE_ANTISYM, native_treal_le, native_treal_le]
  exact propext le_antisymm_iff.symm

@[hol_native] theorem native_dest (x : ℝ) (p : H × H) :
    Construction.dest x p = (x = difference p) := by
  obtain ⟨q, rfl⟩ := difference_surjective x
  have h : Construction.dest (difference q) = Const.treal_eq q :=
    (Construction.dest_mk (Const.treal_eq q)).mp ⟨q, rfl⟩
  rw [h, native_treal_eq]

-- Strong equality (e.g. TREAL_MUL_SYM_EQ) compares both components, not just
-- their difference. Only in that case do we keep a pair of nonnegative reals.
private theorem pair_forall (P : H × H → Prop) :
    (∀ p, P p) = (∀ p : ℝ≥0 × ℝ≥0, P (equiv.symm p.1, equiv.symm p.2)) :=
  propext (equiv.prodCongr equiv).forall_congr_left
private theorem pair_exists (P : H × H → Prop) :
    (∃ p, P p) = (∃ p : ℝ≥0 × ℝ≥0, P (equiv.symm p.1, equiv.symm p.2)) :=
  propext (equiv.prodCongr equiv).exists_congr_left

def components (p : H × H) : ℝ≥0 × ℝ≥0 := (equiv p.1, equiv p.2)

@[hol_native] theorem components_eq (p q : H × H) :
    (p = q) = (components p = components q) :=
  propext (equiv.prodCongr equiv).injective.eq_iff.symm
@[hol_native] theorem components_pair (x y : H) : components (x, y) = (equiv x, equiv y) := rfl
@[hol_native] theorem components_eta (p : ℝ≥0 × ℝ≥0) : (p.1, p.2) = p := rfl
@[hol_native] theorem components_cast (n : ℕ) :
    components (Const.treal_of_num n) = ((n : ℝ≥0), 0) := by
  change (equiv (Const.hreal_of_num n), equiv (Const.hreal_of_num 0)) = _
  rw [native_cast, native_cast, Nat.cast_zero]
@[hol_native] theorem components_neg (p : H × H) :
    components (Const.treal_neg p) = (components p).swap := rfl
@[hol_native] theorem components_add (p q : H × H) :
    components (Const.treal_add p q) = components p + components q := by
  simp only [components, Const.treal_add, native_add, Prod.mk_add_mk]
@[hol_native] theorem components_mul (p q : H × H) :
    components (Const.treal_mul p q) =
      ((components p).1 * (components q).1 + (components p).2 * (components q).2,
       (components p).1 * (components q).2 + (components p).2 * (components q).1) := by
  simp only [components, Const.treal_mul, native_add, native_mul]

-- Unlike addition and multiplication, the representative of the reciprocal
-- is normalized: one component is always zero.
@[hol_native] theorem components_inv (p : H × H) :
    components (Const.treal_inv p) =
      (((difference p)⁻¹).toNNReal, (-(difference p)⁻¹).toNNReal) := by
  have hz : (Const.treal_inv p).1 = Const.hreal_of_num 0 ∨
      (Const.treal_inv p).2 = Const.hreal_of_num 0 := by
    unfold Const.treal_inv Export.Cond
    split
    · exact .inl rfl
    · split
      · exact .inr rfl
      · exact .inl rfl
  rw [← native_treal_inv]
  generalize Const.treal_inv p = q at *
  obtain ⟨x, y⟩ := q
  change x = Const.hreal_of_num 0 ∨ y = Const.hreal_of_num 0 at hz
  rw [components_pair, native_pair]
  rcases hz with rfl | rfl <;>
    simp [native_cast, Real.toNNReal_of_nonpos (neg_nonpos.mpr (NNReal.coe_nonneg _))]

@[hol_native] theorem components_ite (p : Prop) [Decidable p] (a b : H × H) :
    components (if p then a else b) = if p then components a else components b :=
  apply_ite components p a b

/-- Value of a representative, not an identification of representatives:
    different nearly additive sequences can have the same value. -/
def naddValue (x : N) : ℝ≥0 := equiv (Const.mk_hreal (Const.nadd_eq x))

private theorem naddValue_surjective : Function.Surjective naddValue := by
  intro y
  obtain ⟨⟨s, x, rfl⟩, rfl⟩ := equiv.surjective y
  exact ⟨x, congrArg equiv (Export.abs_rep_sub Types.hreal.ex ⟨_, x, rfl⟩)⟩

@[hol_native] theorem native_mk_hreal (x : N) :
    equiv (Const.mk_hreal (Const.nadd_eq x)) = naddValue x := rfl
@[hol_native] theorem native_nadd_cast (n : ℕ) : naddValue (Const.nadd_of_num n) = n :=
  (congrArg equiv (Raw.hreal_of_num_th n)).trans (native_cast n)
@[hol_native] theorem native_nadd_add (x y : N) :
    naddValue (Const.nadd_add x y) = naddValue x + naddValue y :=
  (congrArg equiv (Raw.hreal_add_th x y)).trans (native_add _ _)
@[hol_native] theorem native_nadd_mul (x y : N) :
    naddValue (Const.nadd_mul x y) = naddValue x * naddValue y :=
  (congrArg equiv (Raw.hreal_mul_th x y)).trans (native_mul _ _)
@[hol_native] theorem native_nadd_inv (x : N) :
    naddValue (Const.nadd_inv x) = (naddValue x)⁻¹ :=
  (congrArg equiv (Raw.hreal_inv_th x)).trans (native_inv _)
@[hol_native] theorem native_nadd_le (x y : N) :
    Const.nadd_le x y = (naddValue x ≤ naddValue y) :=
  (propext (Raw.hreal_le_th x y)).trans (native_le _ _)
@[hol_native] theorem native_nadd_eq (x y : N) :
    Const.nadd_eq x y = (naddValue x = naddValue y) := by
  rw [← Raw.NADD_LE_ANTISYM, native_nadd_le, native_nadd_le]
  exact propext le_antisymm_iff.symm

@[hol_native] theorem native_dest_hreal (x : H) (y : N) :
    Const.dest_hreal x y = (equiv x = naddValue y) := by
  obtain ⟨z, hz⟩ := naddValue_surjective (equiv x)
  have h : Const.mk_hreal (Const.nadd_eq z) = x := equiv.injective hz
  rw [← hz, ← native_nadd_eq, ← h]
  exact congrFun ((Export.rep_abs_sub Types.hreal.ex (Const.nadd_eq z)).mp ⟨z, rfl⟩) y

private theorem quotient_forall {α β : Type} {f : α → β} (hf : Function.Surjective f) (P : β → Prop) :
    (∀ x, P (f x)) = (∀ y, P y) := propext hf.forall.symm
private theorem quotient_exists {α β : Type} {f : α → β} (hf : Function.Surjective f) (P : β → Prop) :
    (∃ x, P (f x)) = (∃ y, P y) := propext hf.exists.symm

open Lean Meta

-- Keep the names of the original HOL binders when changing their types.
private def equivBinder (n : Name) (t body : Expr) (ex : Bool) (lemmaName : Name) :
    SimpM Simp.Step := do
  let pf := mkApp (mkConst lemmaName) (.lam n t body .default)
  let some (_, _, out) := (← inferType pf).eq? | return .continue
  let b := if ex then out.appArg! else out
  let u := b.bindingDomain!
  let b := b.bindingBody!.headBeta
  let out := if ex then mkApp2 (.const ``Exists [1]) u (.lam n u b .default)
    else Expr.forallE n u b .default
  return .visit { expr := out, proof? := some pf }

-- Descent through a surjection is sound only if *every* occurrence factors
-- through it. In particular, `fn x` and equality of pairs stay representative-level.
private def quotientBinder (n : Name) (t body : Expr) (ex : Bool) : SimpM Simp.Step := do
  if t.isConstOf ``Types.hreal then
    return ← equivBinder n t body ex (if ex then ``native_exists else ``native_forall)
  let (f, onto, target) ← if t.isConstOf ``Types.nadd then
      pure (``naddValue, ``naddValue_surjective, ``NNReal)
    else if t.isAppOfArity ``Prod 2 && t.appFn!.appArg!.isConstOf ``Types.hreal &&
        t.appArg!.isConstOf ``Types.hreal then
      pure (``difference, ``difference_surjective, ``Real)
    else return .continue
  let x := Expr.fvar (← mkFreshFVarId)
  let y := Expr.fvar (← mkFreshFVarId)
  let fx := mkApp (mkConst f) x
  let b := (body.instantiate1 x).replace fun e => if e == fx then some y else none
  if b.containsFVar x.fvarId! then
    if f == ``difference then
      return ← equivBinder n t body ex (if ex then ``pair_exists else ``pair_forall)
    return .continue
  let u := mkConst target
  let b := b.abstract #[y]
  let p := Expr.lam n u b .default
  let pf := mkApp5 (mkConst (if ex then ``quotient_exists else ``quotient_forall))
    t u (mkConst f) (mkConst onto) p
  let out := if ex then mkApp2 (.const ``Exists [1]) u p else Expr.forallE n u b .default
  return .visit { expr := out, proof? := some pf }

simproc_decl quotientForallProc (∀ _, _) := fun e => do
  let .forallE n t b _ := e | return .continue
  quotientBinder n t b false
simproc_decl quotientExistsProc (Exists _) := fun e => do
  let .lam n t b _ := e.appArg! | return .continue
  quotientBinder n t b true
attribute [hol_native_proc] quotientForallProc quotientExistsProc

end
end HOL.Mathlib.Nonnegative
