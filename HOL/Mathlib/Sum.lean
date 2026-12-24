import HOL.Library.Counterparts.Iterate

namespace HOL.Mathlib
variable {α β : Type}
section
variable [AddCommMonoid β]

@[hol_native] theorem native_sum (p : α → Prop) (f : α → β) :
    Set.sum p f = ∑ᶠ x ∈ _root_.Set.ofPred p, f x := rfl

-- Higher-order occurrences, including the defining equations themselves.
@[hol_native] theorem native_sum_fn :
    (Set.sum : (α → Prop) → (α → β) → β) =
      fun p f => ∑ᶠ x ∈ _root_.Set.ofPred p, f x := rfl

@[hol_native] theorem native_segment (m n : ℕ) :
    Set.segment m n = pred (Finset.Icc m n : _root_.Set ℕ) :=
  funext fun _ => propext Finset.mem_Icc.symm

@[hol_native] theorem native_finset_sum (s : Finset α) (f : α → β) :
    (∑ᶠ x ∈ (s : _root_.Set α), f x) = s.sum f := finsum_mem_coe_finset f s

@[hol_light_simp] theorem finset_sum (s : Finset α) (f : α → β) :
    s.sum f = Set.sum (pred (s : _root_.Set α)) f := (native_finset_sum s f).symm

@[hol_light_simp] theorem segment (m n : ℕ) :
    pred (Finset.Icc m n : _root_.Set ℕ) = Set.segment m n := (native_segment m n).symm

-- Membership has already been rewritten to a predicate by `hol_light_simp`.
@[hol_light_simp] theorem finsum (p : α → Prop) (f : α → β) :
    (∑ᶠ (x : α) (_ : p x), f x) = Set.sum p f := rfl

end

section
variable [CommMonoid β]

@[hol_native] theorem native_product (p : α → Prop) (f : α → β) :
    Set.product p f = ∏ᶠ x ∈ _root_.Set.ofPred p, f x := rfl

@[hol_native] theorem native_product_fn :
    (Set.product : (α → Prop) → (α → β) → β) =
      fun p f => ∏ᶠ x ∈ _root_.Set.ofPred p, f x := rfl

@[hol_native] theorem native_finset_prod (s : Finset α) (f : α → β) :
    (∏ᶠ x ∈ (s : _root_.Set α), f x) = s.prod f := finprod_mem_coe_finset f s

@[hol_native] theorem native_prod_empty (f : α → β) :
    (∏ᶠ x ∈ (∅ : _root_.Set α), f x) = (∅ : Finset α).prod f := by
  rw [finprod_mem_empty, Finset.prod_empty]

open Classical in
@[hol_native] theorem native_prod_insert (x : α) (s : Finset α) (f : α → β) :
    (∏ᶠ i ∈ Insert.insert x (s : _root_.Set α), f i) = (Insert.insert x s).prod f := by
  rw [← Finset.coe_insert, native_finset_prod]

@[hol_light_simp] theorem finset_prod (s : Finset α) (f : α → β) :
    s.prod f = Set.product (pred (s : _root_.Set α)) f := (native_finset_prod s f).symm

@[hol_light_simp] theorem finprod (p : α → Prop) (f : α → β) :
    (∏ᶠ (x : α) (_ : p x), f x) = Set.product p f := rfl

@[hol_light_simp] theorem coe_empty : ((∅ : Finset α) : _root_.Set α) = ∅ := Finset.coe_empty
@[hol_light_simp] theorem coe_insert [DecidableEq α] (x : α) (s : Finset α) :
    (↑(Insert.insert x s) : _root_.Set α) = Insert.insert x (s : _root_.Set α) := Finset.coe_insert x s

end

/-- Sums and products quantified over finite sets can use a Finset binder directly. -/
theorem forallFinset (P : _root_.Set α → Prop) :
    (∀ s : _root_.Set α, s.Finite → P s) = (∀ s : Finset α, P s) := by
  apply propext
  constructor
  · exact fun h s => h s s.finite_toSet
  · intro h s hs
    simpa only [hs.coe_toFinset] using h hs.toFinset

private theorem commute_premise (p : Prop) (P : α → Prop) :
    (∀ x, p → P x) = (p → ∀ x, P x) :=
  propext ⟨fun h hp x => h x hp, fun h x hp => h hp x⟩

private theorem split_premise (p q r : Prop) : (p ∧ q → r) = (p → q → r) :=
  propext and_imp

private theorem inferred_finite {p : Prop} {s : _root_.Set α} (q : Prop) (h : p → s.Finite) :
    (p → q) = (s.Finite → p → q) := propext ⟨fun k _ => k, fun k hp => k (h hp) hp⟩

private theorem finite_subset (s : _root_.Set α) (u : Finset α) :
    s ⊆ ↑u → s.Finite := u.finite_toSet.subset

private theorem finite_left (s t : _root_.Set α) (u : Finset α) :
    s ∪ t = ↑u → s.Finite := fun h => (_root_.Set.finite_union.mp (h ▸ u.finite_toSet)).1

private theorem finite_right (s t : _root_.Set α) (u : Finset α) :
    s ∪ t = ↑u → t.Finite := fun h => (_root_.Set.finite_union.mp (h ▸ u.finite_toSet)).2

open Lean Meta

-- Only the smaller set is finite in a subset hypothesis. Keep the original
-- premise, even when it supplies the finiteness proof for more than one set.
private partial def finiteFrom? (s p hp : Expr) : MetaM (Option Expr) := do
  if p.isAppOfArity ``And 2 then
    if let some h ← finiteFrom? s p.appFn!.appArg! (← mkAppM ``And.left #[hp]) then return some h
    return ← finiteFrom? s p.appArg! (← mkAppM ``And.right #[hp])
  unless p.isAppOfArity ``LE.le 4 || p.isAppOfArity ``Eq 3 do return none
  let lhs := p.appFn!.appArg!
  let rhs := p.appArg!
  unless rhs.isAppOfArity ``SetLike.coe 4 && rhs.getAppArgs[0]!.isAppOf ``Finset do return none
  if p.isAppOf ``LE.le && lhs == s then
    return some (← mkAppM ``finite_subset #[s, rhs.appArg!, hp])
  unless p.isAppOf ``Eq && lhs.isAppOfArity ``Max.max 4 do return none
  let a := lhs.appFn!.appArg!
  let b := lhs.appArg!
  unless a == s || b == s do return none
  return some (← mkAppM (if a == s then ``finite_left else ``finite_right) #[a, b, rhs.appArg!, hp])

-- Pull just the finiteness premise to its set binder. It may be separated
-- from it by other binders, e.g. ∀ s t f, s.Finite ∧ t.Finite → ...
-- Unlike simp with assumptions this preserves all unrelated hypotheses.
private partial def pullFinite (s e : Expr) : MetaM (Option (Expr × Expr)) := do
  let .forallE n t b bi := e | return none
  let isFinite := fun (p : Expr) => p.isAppOf ``_root_.Set.Finite && p.appArg! == s
  if !b.hasLooseBVar 0 then
    let q := b.lowerLooseBVars 1 1
    if isFinite t then return some (q, ← mkEqRefl e)
    if t.isAppOfArity ``And 2 && isFinite t.appFn!.appArg! then
      let pf := mkApp3 (.const ``split_premise []) t.appFn!.appArg! t.appArg! q
      return some (← mkArrow t.appArg! q, pf)
    if t.containsConst (· == ``Finset) && (← isProp t) then
      return ← withLocalDeclD `h t fun hp => do
        let some fin ← finiteFrom? s t hp | return none
        return some (e, ← mkAppM ``inferred_finite #[q, ← mkLambdaFVars #[hp] fin])
  unless b.isForall && (← inferType t).isType do return none
  withLocalDecl n bi t fun x => do
    let some (q, pf) ← pullFinite s (b.instantiate1 x) | return none
    let eq ← mkForallCongr (← mkLambdaFVars #[x] pf)
    let fin ← mkAppM ``_root_.Set.Finite #[s]
    let move := mkApp3 (.const ``commute_premise []) t fin (← mkLambdaFVars #[x] q)
    return some (← mkForallFVars #[x] q, ← mkEqTrans eq move)

simproc_decl finiteOpBinder (∀ _, _) := fun e => do
  let .forallE n t b _ := e | return .continue
  unless t.isAppOf ``_root_.Set && b.isForall &&
      b.containsConst (fun c => c == ``_root_.Set.Finite || c == ``Finset) do
    return .continue
  withLocalDeclD n t fun s => do
    let body := b.instantiate1 s
    let some _ := body.find? (fun op =>
      (op.isAppOfArity ``_root_.finsum 4 || op.isAppOfArity ``_root_.finprod 4) &&
        (op.appArg!.find? fun mem => mem.isAppOfArity ``Membership.mem 5 &&
          mem.appFn!.appArg!.containsFVar s.fvarId!).isSome) | return .continue
    let some (q, pf) ← pullFinite s body | return .continue
    let eq ← mkForallCongr (← mkLambdaFVars #[s] pf)
    let fin := mkApp2 (.const ``forallFinset []) t.appArg! (← mkLambdaFVars #[s] q)
    let some (_, _, out) := (← inferType fin).eq? | return .continue
    let expr := Expr.forallE n out.bindingDomain! out.bindingBody!.headBeta .default
    return .visit { expr, proof? := some (← mkEqTrans eq fin) }

attribute [hol_native_proc] finiteOpBinder

end HOL.Mathlib
