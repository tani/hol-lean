import HOL.Mathlib.Iteration

namespace HOL.Mathlib
open Classical
variable {α β : Type}

-- Keep the coercion to Set on the outside. In this form the sum/product
-- rules also apply to compound domains, without a finiteness obligation.
@[hol_native] theorem native_finset_union (s t : Finset α) :
    (s : _root_.Set α) ∪ ↑t = ↑(s ∪ t) := (Finset.coe_union s t).symm
@[hol_native] theorem native_finset_inter (s t : Finset α) :
    (s : _root_.Set α) ∩ ↑t = ↑(s ∩ t) := (Finset.coe_inter s t).symm
@[hol_native] theorem native_finset_diff (s t : Finset α) :
    (s : _root_.Set α) \ ↑t = ↑(s \ t) := (Finset.coe_sdiff s t).symm
@[hol_native] theorem native_finset_erase (s : Finset α) (x : α) :
    (s : _root_.Set α) \ {x} = ↑(s.erase x) := (Finset.coe_erase x s).symm
@[hol_native] theorem native_finset_image (s : Finset α) (f : α → β) :
    f '' (s : _root_.Set α) = ↑(s.image f) := Finset.coe_image.symm
@[hol_native] theorem native_finset_filter (s : Finset α) (p : α → Prop) :
    _root_.Set.ofPred (fun x => x ∈ (s : _root_.Set α) ∧ p x) = ↑(s.filter p) :=
  (Finset.coe_filter p s).symm
-- For the complementary branch, use Lean's decision procedure for ¬ p x
-- rather than a second, unrelated classical decision on the negation.
@[hol_native high] theorem native_finset_filter_not (s : Finset α) (p : α → Prop) :
    _root_.Set.ofPred (fun x => x ∈ (s : _root_.Set α) ∧ ¬ p x) =
      ↑(s.filter fun x => ¬ p x) :=
  (Finset.coe_filter (fun x => ¬ p x) s).symm
@[hol_native] theorem native_finset_disjoint (s t : Finset α) :
    Disjoint (s : _root_.Set α) ↑t = Disjoint s t := propext Finset.disjoint_coe
@[hol_native] theorem native_finset_nonempty (s : Finset α) :
    (s : _root_.Set α).Nonempty = s.Nonempty := propext Finset.coe_nonempty
@[hol_native] theorem native_finset_subset (s t : Finset α) :
    ((s : _root_.Set α) ⊆ ↑t) = (s ⊆ t) := propext Finset.coe_subset

@[hol_native] theorem native_finset_eq (s t : Finset α) :
    ((s : _root_.Set α) = ↑t) = (s = t) := propext Finset.coe_inj

@[hol_native] theorem native_disjoint_inter (s t : Finset α) :
    ((↑(s ∩ t) : _root_.Set α) = ∅) = Disjoint s t := by
  rw [Finset.coe_inter, ← _root_.Set.disjoint_iff_inter_eq_empty, native_finset_disjoint]

-- A finite left operand is enough for a finite intersection, even when
-- the predicate on the right has infinite support (e.g. a fibre of a map).
@[hol_native] theorem sum_inter [AddCommMonoid β] (s : Finset α) (t : _root_.Set α) (f : α → β) :
    (∑ᶠ i ∈ (s : _root_.Set α) ∩ t, f i) = (s.filter (· ∈ t)).sum f := by
  rw [← native_finset_sum, Finset.coe_filter]
  rfl

@[hol_native] theorem prod_inter [CommMonoid β] (s : Finset α) (t : _root_.Set α) (f : α → β) :
    (∏ᶠ i ∈ (s : _root_.Set α) ∩ t, f i) = (s.filter (· ∈ t)).prod f := by
  rw [← native_finset_prod, Finset.coe_filter]
  rfl

-- If the second binder becomes finite later, recover the intersection.
@[hol_native] theorem filter_coe_finset (s t : Finset α) [DecidablePred (· ∈ (t : _root_.Set α))] :
    (s.filter (· ∈ (t : _root_.Set α))) = s ∩ t := by
  ext
  rw [Finset.mem_filter, Finset.mem_inter, Finset.mem_coe]

-- Filtering by equality has an executable test when the codomain does.
@[hol_native] theorem fibre_filter (s : Finset α) (f : α → β) (b : β) :
    (s.filter (· ∈ f ⁻¹' ({b} : _root_.Set β))) = s.filter fun x => f x = b := by
  exact Finset.filter_congr fun _ _ => Iff.rfl

attribute [hol_native] finsum_mem_univ finprod_mem_univ

@[hol_native] theorem univ_support [Zero β] (f : α → β) :
    _root_.Set.univ ∩ Function.support f = Function.support f := _root_.Set.univ_inter _
@[hol_native] theorem univ_mulSupport [One β] (f : α → β) :
    _root_.Set.univ ∩ Function.mulSupport f = Function.mulSupport f := _root_.Set.univ_inter _

@[hol_native] theorem support_condition [Zero β] (s : _root_.Set α) (f : α → β) :
    {x | x ∈ s ∧ ¬f x = 0}.Finite = (s ∩ Function.support f).Finite := rfl
@[hol_native] theorem mulSupport_condition [One β] (s : _root_.Set α) (f : α → β) :
    {x | x ∈ s ∧ ¬f x = 1}.Finite = (s ∩ Function.mulSupport f).Finite := rfl

@[hol_native] theorem zero_off [Zero β] (s t : _root_.Set α) (f : α → β) :
    (∀ x, x ∈ s ∧ x ∉ t → f x = 0) = (s ∩ Function.support f ⊆ t) := by
  exact propext ⟨fun h _ hx => by_contra fun hn => hx.2 (h _ ⟨hx.1, hn⟩),
    fun h _ hx => by_contra fun hn => hx.2 (h ⟨hx.1, hn⟩)⟩

@[hol_light_simp low] theorem sum_univ [AddCommMonoid β] (f : α → β) :
    (∑ᶠ i, f i) = Set.sum Set.univ f := (finsum_mem_univ f).symm

@[hol_light_simp low] theorem prod_univ [CommMonoid β] (f : α → β) :
    (∏ᶠ i, f i) = Set.product Set.univ f := (finprod_mem_univ f).symm

@[hol_light_simp] theorem finset_sub (s t : Finset α) :
    (s ⊆ t) = ((s : _root_.Set α) ⊆ ↑t) := propext Finset.coe_subset.symm
@[hol_light_simp] theorem finset_disjoint (s t : Finset α) :
    Disjoint s t = Set.Disjoint (pred (s : _root_.Set α)) (pred (t : _root_.Set α)) := by
  rw [← native_finset_disjoint, native_disjoint, ofPred_pred, ofPred_pred]

@[hol_light_simp] theorem finset_eq (s t : Finset α) :
    (s = t) = ((s : _root_.Set α) = ↑t) := propext Finset.coe_inj.symm

theorem hol_forall_finset (P : Finset α → Prop) :
    (∀ s, P s) = (∀ s : _root_.Set α, ∀ h : s.Finite, P h.toFinset) := by
  apply propext
  exact ⟨fun k _ h => k _, fun k s => by simpa using k s s.finite_toSet⟩

-- Reify the domain as `pred s` before rewriting membership. Matching
-- just the inner binder as a predicate would leave `fun i => i ∈ s`
-- unrelated to the same s occurring in e.g. a subset hypothesis.
theorem hol_sum_mem [AddCommMonoid β] (s : _root_.Set α) (f : α → β) :
    (∑ᶠ i ∈ s, f i) = Set.sum (pred s) f := rfl
theorem hol_prod_mem [CommMonoid β] (s : _root_.Set α) (f : α → β) :
    (∏ᶠ i ∈ s, f i) = Set.product (pred s) f := rfl

attribute [hol_light_simp] _root_.Set.Finite.coe_toFinset
run_meta
  for thm in [``hol_forall_finset, ``hol_sum_mem, ``hol_prod_mem] do
    Lean.Meta.addSimpTheorem Export.holLightSimpExt thm false false .global (eval_prio high)

-- Use the same interval for a pointwise hypothesis and its sum/product.
@[hol_native low] theorem forall_Icc (m n : ℕ) (p : ℕ → Prop) :
    (∀ i, m ≤ i ∧ i ≤ n → p i) = (∀ i ∈ Finset.Icc m n, p i) := by
  simp only [Finset.mem_Icc]

@[hol_native] theorem native_sum_empty [AddCommMonoid β] (f : α → β) :
    (∑ᶠ x ∈ (∅ : _root_.Set α), f x) = (∅ : Finset α).sum f := by
  rw [finsum_mem_empty, Finset.sum_empty]
@[hol_native] theorem native_sum_insert [AddCommMonoid β] (x : α) (s : Finset α) (f : α → β) :
    (∑ᶠ i ∈ Insert.insert x (s : _root_.Set α), f i) = (Insert.insert x s).sum f := by
  rw [← Finset.coe_insert, native_finset_sum]
@[hol_native] theorem native_sum_singleton [AddCommMonoid β] (x : α) (f : α → β) :
    (∑ᶠ i ∈ Insert.insert x (∅ : _root_.Set α), f i) = ({x} : Finset α).sum f := by
  rw [← Finset.coe_empty, native_sum_insert]
  simp
@[hol_native] theorem native_prod_singleton [CommMonoid β] (x : α) (f : α → β) :
    (∏ᶠ i ∈ Insert.insert x (∅ : _root_.Set α), f i) = ({x} : Finset α).prod f := by
  rw [← Finset.coe_empty, native_prod_insert]
  simp

@[hol_light_simp] theorem coe_union [DecidableEq α] (s t : Finset α) :
    (↑(s ∪ t) : _root_.Set α) = ↑s ∪ ↑t := Finset.coe_union s t
@[hol_light_simp] theorem coe_inter [DecidableEq α] (s t : Finset α) :
    (↑(s ∩ t) : _root_.Set α) = ↑s ∩ ↑t := Finset.coe_inter s t
@[hol_light_simp] theorem coe_diff [DecidableEq α] (s t : Finset α) :
    (↑(s \ t) : _root_.Set α) = ↑s \ ↑t := Finset.coe_sdiff s t
@[hol_light_simp] theorem coe_erase [DecidableEq α] (x : α) (s : Finset α) :
    (↑(s.erase x) : _root_.Set α) = ↑s \ {x} := Finset.coe_erase x s
@[hol_light_simp] theorem coe_image [DecidableEq β] (f : α → β) (s : Finset α) :
    (↑(s.image f) : _root_.Set β) = f '' (s : _root_.Set α) := Finset.coe_image
@[hol_light_simp] theorem coe_filter (p : α → Prop) [DecidablePred p] (s : Finset α) :
    pred (↑(s.filter p) : _root_.Set α) = fun x => pred (↑s : _root_.Set α) x ∧ p x :=
  funext fun _ => propext Finset.mem_filter

-- An equality test chosen while α is abstract need not compute when α
-- is instantiated (for example at ℕ). Abstract the *same* test everywhere,
-- including the filter and the corresponding conditional in its summand.
private theorem all_decisions {D : Type} [Subsingleton D] (d : D) (P : D → Prop) :
    P d = (∀ d', P d') :=
  propext ⟨fun h d' => (Subsingleton.elim d d') ▸ h, fun h => h d⟩

open Lean Meta in
private partial def withDecision (e key : Expr) (cls : Name) : MetaM (Option (Expr × Expr)) := do
  -- Keep all the implicit type parameters together for fixBinders.
  if let .forallE n t b bi := e then
    if t == .sort 1 || t.isAppOf ``Nonempty then
      return ← withLocalDecl n bi t fun v => do
        let some (out, h) ← withDecision (b.instantiate1 v) key cls | return none
        return some (← mkForallFVars #[v] out, ← mkForallCongr (← mkLambdaFVars #[v] h))
  let d := Expr.fvar (← mkFreshFVarId)
  let body := e.replace fun t => do
    guard (t.isAppOfArity ``Classical.propDecidable 1)
    let p := t.appArg!
    if cls == ``DecidableEq then
      let some (a, x, y) := p.eq? | none
      guard (a == key)
      return mkApp2 d x y
    guard (p.getAppFn == key)
    return mkAppN d p.getAppArgs
  unless body.containsFVar d.fvarId! do return none
  let ty ← mkAppM cls #[key]
  let inst ← forallTelescopeReducing ty fun xs target =>
    mkLambdaFVars xs (mkApp (mkConst ``Classical.propDecidable) target.appArg!)
  let b := body.abstract #[d]
  let pf ← mkAppOptM ``all_decisions #[some ty, none, some inst, some (.lam `d ty b .default)]
  return some (.forallE `inst ty b .instImplicit, pf)

open Lean Meta in
simproc_decl finiteDecisions (∀ _, _) := fun e => do
  let .forallE n t b bi := e | return .continue
  let cls ←
    if t.isAppOfArity ``Nonempty 1 && t.appArg!.isFVar then pure ``DecidableEq
    else if t.isArrow && t.bindingBody!.isProp then pure ``DecidablePred
    else if t.isArrow && t.bindingBody!.isArrow && t.bindingBody!.bindingBody!.isProp then
      pure ``DecidableRel
    else return .continue
  unless b.containsConst (· == ``Classical.propDecidable) &&
      b.containsConst (fun c => c == ``Finset || c == ``Finset.filter) do return .continue
  withLocalDecl n bi t fun v => do
    let key := if cls == ``DecidableEq then t.appArg! else v
    let some (out, h) ← withDecision (b.instantiate1 v) key cls | return .continue
    let pf ← mkForallCongr (← mkLambdaFVars #[v] h)
    return .done { expr := ← mkForallFVars #[v] out, proof? := some pf }

attribute [hol_native_proc] finiteDecisions

end HOL.Mathlib
