import HOL.Mathlib.SetOps

namespace HOL.Mathlib
variable {α β : Type} (f : α → β) (g : β → α) (s : _root_.Set α) (t : _root_.Set β)

-- Many HOL theorems state the laws directly rather than using INJ, SURJ
-- or BIJ. Unlike INJ, the implication below has no codomain condition.
@[hol_native] theorem native_injOn :
    (∀ x y, x ∈ s ∧ y ∈ s ∧ f x = f y → x = y) = _root_.Set.InjOn f s :=
  propext ⟨fun h _ hx _ hy e => h _ _ ⟨hx, hy, e⟩, fun h _ _ ⟨hx, hy, e⟩ => h hx hy e⟩
@[hol_native] theorem native_surjOn :
    (∀ y ∈ t, ∃ x ∈ s, f x = y) = _root_.Set.SurjOn f s t := rfl
@[hol_native] theorem native_mapsTo :
    (∀ x ∈ s, f x ∈ t) = _root_.Set.MapsTo f s t := rfl
@[hol_native] theorem native_leftInvOn :
    (∀ x ∈ s, g (f x) = x) = _root_.Set.LeftInvOn g f s := rfl
@[hol_native] theorem native_eqOn (h : α → β) :
    (∀ x ∈ s, f x = h x) = _root_.Set.EqOn f h s := rfl
@[hol_native] theorem native_bijOn :
    (_root_.Set.MapsTo f s t ∧ _root_.Set.InjOn f s ∧ _root_.Set.SurjOn f s t) =
      _root_.Set.BijOn f s t := rfl

@[hol_light_simp] theorem injOn :
    _root_.Set.InjOn f s = (∀ x y, x ∈ s ∧ y ∈ s ∧ f x = f y → x = y) := (native_injOn f s).symm
@[hol_light_simp] theorem surjOn :
    _root_.Set.SurjOn f s t = (∀ y ∈ t, ∃ x ∈ s, f x = y) := rfl
@[hol_light_simp] theorem mapsTo : _root_.Set.MapsTo f s t = (∀ x ∈ s, f x ∈ t) := rfl
@[hol_light_simp] theorem leftInvOn : _root_.Set.LeftInvOn g f s = (∀ x ∈ s, g (f x) = x) := rfl
@[hol_light_simp] theorem rightInvOn : _root_.Set.RightInvOn g f t = (∀ y ∈ t, f (g y) = y) := rfl
@[hol_light_simp] theorem eqOn (h : α → β) : _root_.Set.EqOn f h s = (∀ x ∈ s, f x = h x) := rfl
@[hol_light_simp] theorem bijOn : _root_.Set.BijOn f s t = Set.BijOn f (pred s) (pred t) :=
  (native_bij _ _ _).symm

@[hol_native] theorem native_exists_mem : (∃ x, x ∈ s) = s.Nonempty := rfl

@[hol_native] theorem native_range_image : f '' _root_.Set.univ = _root_.Set.range f :=
  _root_.Set.image_univ
@[hol_light_simp] theorem range_image : _root_.Set.range f = f '' _root_.Set.univ :=
  _root_.Set.image_univ.symm

@[hol_native] theorem native_preimage : {x | f x ∈ t} = f ⁻¹' t := rfl
@[hol_native] theorem native_preimage_eq (u : _root_.Set β) :
    ((fun x => f x ∈ t) = (fun x => f x ∈ u)) = (f ⁻¹' t = f ⁻¹' u) :=
  (set_eq (f ⁻¹' t) (f ⁻¹' u)).symm
@[hol_light_simp] theorem preimage : pred (f ⁻¹' t) = fun x => pred t (f x) := rfl

-- Move the set conversion through the conditional, not into its branches.
@[hol_native] theorem native_ite_set (p : Prop) [Decidable p] (u v : α → Prop) :
    _root_.Set.ofPred (if p then u else v) =
      if p then _root_.Set.ofPred u else _root_.Set.ofPred v := by split <;> rfl
@[hol_light_simp] theorem ite_set (p : Prop) [Decidable p] (u v : _root_.Set α) :
    pred (if p then u else v) = if p then pred u else pred v := by split <;> rfl

end HOL.Mathlib
