import HOL.Library.Counterparts.Iterate

namespace HOL.Mathlib
variable {α β : Type} [AddCommMonoid β]

@[hol_native] theorem native_sum (p : α → Prop) (f : α → β) :
    Set.sum p f = ∑ᶠ x ∈ _root_.Set.ofPred p, f x := rfl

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

/-- A sum quantified over all finite sets can use a Finset binder directly. -/
theorem forallFinset (P : _root_.Set α → Prop) :
    (∀ s : _root_.Set α, s.Finite → P s) = (∀ s : Finset α, P s) := by
  apply propext
  constructor
  · exact fun h s => h s s.finite_toSet
  · intro h s hs
    simpa only [hs.coe_toFinset] using h hs.toFinset

open Lean Meta in
simproc_decl finiteSumBinder (∀ _, _) := fun e => do
  let .forallE n t (.forallE _ h b _) _ := e | return .continue
  unless t.isAppOf ``_root_.Set && h.isAppOf ``_root_.Set.Finite && h.appArg! == .bvar 0 &&
      !b.hasLooseBVar 0 do return .continue
  let body := b.lowerLooseBVars 1 1
  let marker := Expr.fvar (← mkFreshFVarId)
  let some _ := (body.instantiate1 marker).find? (fun term =>
    term.isAppOfArity ``_root_.finsum 4 && (term.find? fun x =>
      x.isAppOfArity ``Membership.mem 5 && x.appFn!.appArg! == marker).isSome) | return .continue
  let pf := mkApp2 (.const ``forallFinset []) t.appArg! (.lam n t body .default)
  let some (_, _, out) := (← inferType pf).eq? | return .continue
  let expr := Expr.forallE n out.bindingDomain! out.bindingBody!.headBeta .default
  return .visit { expr, proof? := some pf }

attribute [hol_native_proc] finiteSumBinder

end HOL.Mathlib
