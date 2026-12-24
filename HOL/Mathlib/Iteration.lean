import HOL.Mathlib.Sum

namespace HOL.Mathlib
variable {α β : Type}

-- A HOL monoidal operation determines its identity uniquely. The remaining
-- CommMonoid fields (including natural powers) need not be chosen in HOL.
@[instance_reducible] private noncomputable def monoidOf [Nonempty β] (op : β → β → β) (h : Const.monoidal op) :
    CommMonoid β where
  mul := op
  one := Const.neutral op
  mul_comm := h.1
  mul_assoc x y z := (h.2.1 x y z).symm
  one_mul := h.2.2
  mul_one x := (h.1 x _).trans (h.2.2 x)

@[hol_native] theorem neutral_mul [CommMonoid β] :
    Const.neutral (fun a b : β => a * b) = 1 := Set.neutral_eq one_mul mul_one
@[hol_native] theorem neutral_add [AddCommMonoid β] :
    Const.neutral (fun a b : β => a + b) = 0 := Set.neutral_eq zero_add add_zero

theorem monoidal_mul [CommMonoid β] : Const.monoidal (fun a b : β => a * b) :=
  ⟨mul_comm, fun x y z => (mul_assoc x y z).symm, fun x => by rw [neutral_mul]; exact one_mul x⟩
theorem monoidal_add [AddCommMonoid β] : Const.monoidal (fun a b : β => a + b) :=
  ⟨add_comm, fun x y z => (add_assoc x y z).symm, fun x => by rw [neutral_add]; exact zero_add x⟩

@[hol_native] theorem native_monoidal [Nonempty β] (op : β → β → β) :
    Const.monoidal op = (∃ m : CommMonoid β, @Mul.mul β m.toMul = op) := by
  apply propext
  constructor
  · intro h
    exact ⟨monoidOf op h, rfl⟩
  · rintro ⟨inst, rfl⟩
    exact monoidal_mul

@[hol_native] theorem forall_monoidal (P : (β → β → β) → Prop) :
    (∀ op, (∃ m : CommMonoid β, @Mul.mul β m.toMul = op) → P op) =
      (∀ [CommMonoid β], P (fun a b => a * b)) := by
  apply propext
  constructor
  · intro h inst
    exact h _ ⟨inst, rfl⟩
  · rintro h _ ⟨inst, rfl⟩
    exact @h inst

@[hol_native] theorem native_iterate_mul [Nonempty α] [CommMonoid β] :
    @Const.iterate α _ β _ (fun a b => a * b) = Set.product := (Export.St.product_def α β).symm
@[hol_native] theorem native_iterate_add [Nonempty α] [AddCommMonoid β] :
    @Const.iterate α _ β _ (fun a b => a + b) = Set.sum := (Export.St.sum_def α β).symm

-- Support makes sense even for operations not known to be monoidal.
@[hol_native] theorem native_support [Nonempty α] [Nonempty β] (op : β → β → β)
    (f : α → β) (s : α → Prop) : Const.support op f s =
      pred (_root_.Set.ofPred s ∩ {x | f x ≠ Const.neutral op}) := (Export.St.single α).symm

@[hol_native] theorem support_zero [Zero β] (f : α → β) :
    {x | f x ≠ 0} = Function.support f := rfl
@[hol_native] theorem support_one [One β] (f : α → β) :
    {x | f x ≠ 1} = Function.mulSupport f := rfl

@[hol_light_simp] theorem support_add [Nonempty α] [AddCommMonoid β] (f : α → β) :
    pred (Function.support f) = Const.support (fun a b => a + b) f Set.univ := by
  rw [native_support, neutral_add, support_zero, native_univ, ofPred_pred, _root_.Set.univ_inter]
@[hol_light_simp] theorem support_mul [Nonempty α] [CommMonoid β] (f : α → β) :
    pred (Function.mulSupport f) = Const.support (fun a b => a * b) f Set.univ := by
  rw [native_support, neutral_mul, support_one, native_univ, ofPred_pred, _root_.Set.univ_inter]

end HOL.Mathlib
