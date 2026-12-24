import HOL.Mathlib.SetOps
import HOL.Mathlib.Families

namespace HOL.Mathlib
open _root_.Set (ofPred)
variable {α β γ : Type}

-- Transport both the input and the output of an image when the index itself is a set.
@[hol_native] theorem family_image (f : α → β → Prop) (s : _root_.Set α) :
    family (f '' s) = (fun i => ofPred (f i)) '' s := by
  ext t
  exact exists_congr fun _ => and_congr_right fun _ => Iff.of_eq (eq_pred _ _)

@[hol_native] theorem image_family (f : (α → Prop) → β) (U : _root_.Set (α → Prop)) :
    f '' U = (fun s => f (pred s)) '' family U := by
  ext x
  exact ⟨fun ⟨p, hp, e⟩ => ⟨ofPred p, hp, e⟩, fun ⟨s, hs, e⟩ => ⟨pred s, hs, e⟩⟩

@[hol_native] theorem family_range (f : α → β → Prop) :
    family (_root_.Set.range f) = _root_.Set.range (fun i => ofPred (f i)) := by
  ext s
  exact exists_congr fun _ => Iff.of_eq (eq_pred _ _)

@[hol_native] theorem family_univ : family (_root_.Set.univ : _root_.Set (α → Prop)) =
    _root_.Set.univ := rfl
@[hol_native] theorem family_inter (F G : _root_.Set (α → Prop)) :
    family (F ∩ G) = family F ∩ family G := rfl
@[hol_native] theorem family_diff (F G : _root_.Set (α → Prop)) :
    family (F \ G) = family F \ family G := rfl
@[hol_native] theorem family_singleton (p : α → Prop) :
    family {p} = {ofPred p} := _root_.Set.ext fun _ => Iff.of_eq (pred_eq _ _)

variable (F G : _root_.Set (_root_.Set α))
@[hol_light_simp] theorem raw_inter : rawFamily (F ∩ G) = rawFamily F ∩ rawFamily G := rfl
@[hol_light_simp] theorem raw_diff : rawFamily (F \ G) = rawFamily F \ rawFamily G := rfl
@[hol_light_simp] theorem raw_singleton (s : _root_.Set α) : rawFamily {s} = {pred s} :=
  congrArg rawFamily (family_singleton (pred s)).symm

-- Operators on collections of predicates are operators on sets of sets. Do not
-- require both operands to be rawFamily: e.g. one may be ∅ or a comprehension.
variable (U V : _root_.Set (α → Prop))
@[hol_native] theorem family_pred_eq (p q : (α → Prop) → Prop) :
    (p = q) = (family (ofPred p) = family (ofPred q)) :=
  propext ⟨congrArg (fun r => family (ofPred r)), congrArg (fun S => pred (rawFamily S))⟩
@[hol_native] theorem family_preimage (f : (α → Prop) → β) (s : _root_.Set β) :
    family (f ⁻¹' s) = (fun t => f (pred t)) ⁻¹' s := rfl
@[hol_native] theorem families_eq : (U = V) = (family U = family V) :=
  propext ⟨congrArg family, congrArg rawFamily⟩
@[hol_native] theorem families_disjoint : Disjoint U V = Disjoint (family U) (family V) := by
  rw [_root_.Set.disjoint_iff_inter_eq_empty, _root_.Set.disjoint_iff_inter_eq_empty,
    families_eq, family_inter, family_empty]
@[hol_native] theorem families_subset : (U ⊆ V) = (family U ⊆ family V) :=
  (family_subset (family U) (family V))
@[hol_native] theorem families_ssubset : (U ⊂ V) = (family U ⊂ family V) := by
  rw [_root_.Set.ssubset_iff_subset_ne, _root_.Set.ssubset_iff_subset_ne, families_subset,
    ne_eq, families_eq]
@[hol_native] theorem families_finite : U.Finite = (family U).Finite := family_finite (family U)
@[hol_native] theorem families_ncard : U.ncard = (family U).ncard :=
  _root_.Set.ncard_congr (fun s _ => ofPred s) (fun _ h => h)
    (fun _ _ _ _ e => congrArg pred e) (fun s h => ⟨pred s, h, rfl⟩)

private def setEquiv (α : Type) : (α → Prop) ≃ _root_.Set α :=
  ⟨ofPred, pred, fun _ => rfl, fun _ => rfl⟩
private def familyEquiv (α : Type) : _root_.Set (α → Prop) ≃ _root_.Set (_root_.Set α) :=
  ⟨family, rawFamily, fun _ => rfl, fun _ => rfl⟩

-- Membership already changes type before the outer finite sum/product is visited.
@[hol_native] theorem families_finsum [AddCommMonoid β] (f : (α → Prop) → β) :
    (∑ᶠ s : α → Prop, f s) = ∑ᶠ s : _root_.Set α, f (pred s) :=
  (finsum_comp_equiv (setEquiv α).symm (f := f)).symm
@[hol_native] theorem families_finprod [CommMonoid β] (f : (α → Prop) → β) :
    (∏ᶠ s : α → Prop, f s) = ∏ᶠ s : _root_.Set α, f (pred s) :=
  (finprod_comp_equiv (setEquiv α).symm (f := f)).symm
@[hol_native] theorem families_wf (r : (α → Prop) → (α → Prop) → Prop) :
    WellFounded r = WellFounded (fun s t => r (pred s) (pred t)) :=
  propext ⟨InvImage.wf pred, InvImage.wf ofPred⟩
@[hol_native] theorem families_infinite : U.Infinite = (family U).Infinite :=
  congrArg Not (families_finite U)
@[hol_native] theorem families_mem (p : α → Prop) : (p ∈ U) = (ofPred p ∈ family U) := rfl
@[hol_native] theorem families_pairwise (r : (α → Prop) → (α → Prop) → Prop) :
    U.Pairwise r = (family U).Pairwise (fun s t => r (pred s) (pred t)) := by
  apply propext
  exact ⟨fun h _ hs _ ht ne => h hs ht fun e => ne (congrArg ofPred e),
    fun h p hp q hq ne => h (show ofPred p ∈ family U from hp) (show ofPred q ∈ family U from hq)
      fun e => ne (congrArg pred e)⟩

-- Restrict this conversion to lambda bodies: `ofPred Q` is also the marker
-- which tells the outer quantifier to bind Q as a set of sets.
simproc_decl familyBuilder (family (ofPred _)) := fun e => do
  let p := e.appArg!.appArg!
  unless p.isLambda do return .continue
  let a := e.appFn!.appArg!
  let t := Lean.mkApp (.const ``_root_.Set [0]) a
  let b := Lean.mkApp p (Lean.mkApp2 (.const ``pred []) a (.bvar 0))
  return .visit { expr := Lean.mkApp2 (.const ``ofPred [0]) t (.lam `s t b .default) }
attribute [hol_native_proc] familyBuilder

private theorem forallEquiv (e : α ≃ β) (p : α → Prop) :
    (∀ x, p x) = (∀ y, p (e.symm y)) := propext e.forall_congr_left
private theorem existsEquiv (e : α ≃ β) (p : α → Prop) :
    (∃ x, p x) = (∃ y, p (e.symm y)) := propext e.exists_congr_left

-- A predicate on sets need not itself be used as a collection. In induction
-- principles, for example, its arguments are sets but its result is just Prop.
open Lean Meta in
private def higherSetBinder (n : Name) (t body : Expr) (ex : Bool) : SimpM Simp.Step := do
  let .forallE _ d r _ := t | return .continue
  if r.hasLooseBVars then return .continue
  if !d.isForall && !r.isForall && !r.isAppOfArity ``_root_.Set 1 then return .continue
  let mkSet := fun a => mkApp (.const ``_root_.Set [0]) a
  let marker := Expr.fvar (← mkFreshFVarId)
  let b := body.instantiate1 marker
  let wrap := fun (ty val equiv : Expr) => do
    let newBody := (body.liftLooseBVars 1 1).instantiate1 val
    let out := if ex then mkApp2 (.const ``Exists [1]) ty (.lam n ty newBody .default)
      else Expr.forallE n ty newBody .default
    let lemmaName := if ex then ``existsEquiv else ``forallEquiv
    let pf := mkApp4 (.const lemmaName []) t ty equiv (.lam n t body .default)
    return Simp.Step.visit { expr := out, proof? := some pf }
  if let .forallE _ a (.sort .zero) _ := d then
    if (b.find? fun e => e.isApp && e.appFn! == marker && e.appArg!.isAppOfArity ``pred 2).isSome then
      let arg := mkApp2 (.const ``ofPred [0]) a (.bvar 0)
      let eq := mkApp (.const ``setEquiv []) a
      let (dom, value, eq) ← match a with
        | .forallE _ u (.sort .zero) _ => do
          let e ← mkAppM ``Equiv.trans #[eq, mkApp (.const ``familyEquiv []) u]
          pure (mkSet (mkSet u), mkApp2 (.const ``family []) u arg, e)
        | _ => pure (mkSet a, arg, eq)
      let e ← mkAppM ``Equiv.arrowCongr #[eq, ← mkAppM ``Equiv.refl #[r]]
      return ← wrap (← mkArrow dom r) (.lam `s d (mkApp (.bvar 1) value) .default) e
  -- The indexed-set binder in SetOps can itself have predicate-valued elements.
  if r.isAppOfArity ``_root_.Set 1 then
    let .forallE _ a (.sort .zero) _ := r.appArg! | return .continue
    unless (b.find? fun e => e.isAppOfArity ``family 2 && e.appArg!.isApp &&
      e.appArg!.appFn! == marker).isSome do return .continue
    let v := mkApp2 (.const ``rawFamily []) a (mkApp (.bvar 1) (.bvar 0))
    let e ← mkAppM ``Equiv.arrowCongr #[← mkAppM ``Equiv.refl #[d], mkApp (.const ``familyEquiv []) a]
    return ← wrap (← mkArrow d (mkSet (mkSet a))) (.lam `i d v .default) e
  -- Multiple indices in GSPEC. Lift the result equivalence through each
  -- argument, but only if the fully indexed result occurs under ofPred.
  if r.isForall then
    let some use := b.find? (fun e => e.isAppOfArity ``ofPred 2 &&
      e.appArg!.getAppFn == marker && e.appArg!.getAppNumArgs ≥ 2) | return .continue
    let mut args := #[]
    let mut result := t
    for _ in [:use.appArg!.getAppNumArgs] do
      let .forallE _ a rest _ := result | return .continue
      if rest.hasLooseBVars then return .continue
      args := args.push a
      result := rest
    let .forallE _ a (.sort .zero) _ := result | return .continue
    let mut ty := mkSet a
    let mut e := mkApp (.const ``setEquiv []) a
    let mut val := Expr.bvar args.size
    for i in [:args.size] do val := mkApp val (.bvar (args.size - i - 1))
    val := mkApp2 (.const ``pred []) a val
    for arg in args.reverse do
      ty ← mkArrow arg ty
      e ← mkAppM ``Equiv.arrowCongr #[← mkAppM ``Equiv.refl #[arg], e]
      val := .lam `i arg val .default
    return ← wrap ty val e
  return .continue

simproc_decl forallHigherSetProc (∀ _, _) := fun e => do
  let .forallE n t b _ := e | return .continue
  higherSetBinder n t b false
simproc_decl existsHigherSetProc (Exists _) := fun e => do
  let .lam n t b _ := e.appArg! | return .continue
  higherSetBinder n t b true
attribute [hol_native_proc] forallHigherSetProc existsHigherSetProc

@[hol_native] theorem native_powerset (s : _root_.Set α) :
    {t | t ⊆ s} = 𝒫 s := rfl
@[hol_native] theorem native_restricted_preimage (f : α → β) (s : _root_.Set β) (u : _root_.Set α) :
    {x | x ∈ u ∧ f x ∈ s} = u ∩ f ⁻¹' s := rfl
@[hol_native] theorem native_restricted_fiber (f : α → β) (y : β) (s : _root_.Set α) :
    {x | x ∈ s ∧ f x = y} = s ∩ f ⁻¹' {y} := rfl

@[hol_native] theorem builder_image (f : α → β) (s : _root_.Set α) :
    {z | ∃ x ∈ s, z = f x} = f '' s := by
  ext z
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm
@[hol_native] theorem builder_image₂ (f : α → β → γ) (s : _root_.Set α) (t : _root_.Set β) :
    {z | ∃ x y, (x ∈ s ∧ y ∈ t) ∧ z = f x y} = _root_.Set.image2 f s t := by
  ext z
  exact ⟨fun ⟨x, y, ⟨hx, hy⟩, e⟩ => ⟨x, hx, y, hy, e.symm⟩,
    fun ⟨x, hx, y, hy, e⟩ => ⟨x, y, ⟨hx, hy⟩, e.symm⟩⟩

attribute [hol_native] _root_.Set.image2_mk_eq_prod

@[hol_native] theorem builder_dependent_image (s : _root_.Set α) (t : α → _root_.Set β)
    (f : α → β → γ) :
    {z | ∃ i j, (i ∈ s ∧ j ∈ t i) ∧ z = f i j} = ⋃ i ∈ s, f i '' t i := by
  ext z
  simp only [_root_.Set.mem_iUnion, _root_.Set.mem_image, _root_.Set.mem_ofPred_eq]
  exact ⟨fun ⟨i, j, ⟨hi, hj⟩, e⟩ => ⟨i, hi, j, hj, e.symm⟩,
    fun ⟨i, hi, j, hj, e⟩ => ⟨i, j, ⟨hi, hj⟩, e.symm⟩⟩

@[hol_native] theorem sUnion_exists (p : α → _root_.Set β → Prop) :
    ⋃₀ {s | ∃ i, p i s} = ⋃ i, ⋃₀ {s | p i s} := by
  ext x
  simp only [_root_.Set.mem_sUnion, _root_.Set.mem_iUnion, _root_.Set.mem_ofPred_eq]
  exact ⟨fun ⟨s, ⟨i, h⟩, hx⟩ => ⟨i, s, h, hx⟩, fun ⟨i, s, h, hx⟩ => ⟨s, ⟨i, h⟩, hx⟩⟩

@[hol_native] theorem sInter_exists (p : α → _root_.Set β → Prop) :
    ⋂₀ {s | ∃ i, p i s} = ⋂ i, ⋂₀ {s | p i s} := by
  ext x
  simp only [_root_.Set.mem_sInter, _root_.Set.mem_iInter, _root_.Set.mem_ofPred_eq]
  exact ⟨fun h i s hs => h s ⟨i, hs⟩, by rintro h s ⟨i, hs⟩; exact h i s hs⟩

@[hol_native] theorem builder_image_pred (f : α → β) (p : α → Prop) :
    {z | ∃ x, p x ∧ z = f x} = f '' ofPred p := builder_image _ _

@[hol_native] theorem native_pi (s : _root_.Set α) (t : α → _root_.Set β) :
    {f : α → β | ∀ i ∈ s, f i ∈ t i} = s.pi t := rfl

@[hol_light_simp] theorem raw_image (f : α → _root_.Set β) (s : _root_.Set α) :
    rawFamily (f '' s) = (fun i => pred (f i)) '' s := by
  ext p
  exact exists_congr fun _ => and_congr_right fun _ => Iff.of_eq (pred_eq _ _).symm

@[hol_light_simp] theorem raw_image₂ (f : α → β → γ) (s : _root_.Set α) (t : _root_.Set β) :
    pred (_root_.Set.image2 f s t) = fun z => ∃ x y, (pred s x ∧ pred t y) ∧ z = f x y :=
  congrArg pred (builder_image₂ f s t).symm

@[hol_light_simp] theorem raw_powerset (s : _root_.Set α) :
    rawFamily (𝒫 s) = {p | Set.Subset p (pred s)} := rfl

@[hol_light_simp] theorem sprod (s : _root_.Set α) (t : _root_.Set β) :
    pred (s ×ˢ t) = Set.prod (pred s) (pred t) := rfl
@[hol_light_simp] theorem prod (s : _root_.Set α) (t : _root_.Set β) :
    pred (s.prod t) = Set.prod (pred s) (pred t) := rfl

attribute [hol_native] _root_.Set.sUnion_image _root_.Set.sInter_image
  _root_.Set.sUnion_image2 _root_.Set.sInter_image2
  _root_.Set.sUnion_range _root_.Set.sInter_range

@[hol_light_simp] theorem biUnion (f : α → _root_.Set β) (s : _root_.Set α) :
    pred (⋃ i, ⋃ _ : pred s i, f i) = Set.unions (Set.image (fun i => pred (f i)) (pred s)) := by
  rw [native_unions, native_image, ofPred_pred, ofPred_pred, family_image, _root_.Set.sUnion_image]
  rfl
@[hol_light_simp] theorem biInter (f : α → _root_.Set β) (s : _root_.Set α) :
    pred (⋂ i, ⋂ _ : pred s i, f i) = Set.inters (Set.image (fun i => pred (f i)) (pred s)) := by
  rw [native_inters, native_image, ofPred_pred, ofPred_pred, family_image, _root_.Set.sInter_image]
  rfl

end HOL.Mathlib
