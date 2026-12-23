import HOL.Mathlib.Sets
import HOL.Mathlib.BigOperators

namespace HOL.Set
variable {A : Type} [Nonempty A]
local notation "CARD" => HOL.Const.CARD
theorem CARD_eq {s : A → Prop} (h : Finite s) : CARD s = (elems s).length := by
  have h' : CARD s = (elems s).foldr (fun _ n => n + 1) 0 := itset_unique (fun _ _ _ => rfl) 0 h
  rw [h']; generalize elems s = l
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.foldr_cons, ih]; rfl

/-- The cardinality of the set of the elements of a list -/
theorem CARD_mem {l : List A} (h : l.Nodup) : CARD (· ∈ l) = l.length :=
  (CARD_eq ⟨l, fun _ h => h⟩).trans (elems_mem h).length_eq

end HOL.Set

namespace HOL.Mathlib
variable {α : Type} [Nonempty α]

/-- On infinite sets HOL leaves CARD unspecified, unlike Mathlib's ncard. -/
noncomputable def card (s : _root_.Set α) := HOL.Const.CARD (pred s)

@[hol_native] theorem native_card (p : α → Prop) :
    HOL.Const.CARD p = card (_root_.Set.ofPred p) := rfl

theorem card_eq_ncard {s : _root_.Set α} (h : s.Finite) : card s = s.ncard := by
  classical
  have hf := (finite s).mp h
  obtain ⟨nd, mem⟩ := Set.elems_spec hf
  have eq : (Set.elems (pred s)).toFinset = h.toFinset := by
    ext x
    rw [List.mem_toFinset, mem, h.mem_toFinset]
    rfl
  rw [card, Set.CARD_eq hf, _root_.Set.ncard_eq_toFinset_card s h, ← eq, List.toFinset_card_of_nodup nd]

@[hol_native] theorem card_finset (s : Finset α) : card (s : _root_.Set α) = s.card := by
  rw [card_eq_ncard s.finite_toSet, _root_.Set.ncard_coe_finset]

open Lean Meta in
private partial def conjuncts (p h : Expr) : MetaM (Array (Expr × Expr)) := do
  if p.isAppOfArity ``And 2 then
    return (← conjuncts p.appFn!.appArg! (← mkAppM ``And.left #[h])) ++
      (← conjuncts p.appArg! (← mkAppM ``And.right #[h]))
  return #[(p, h)]

-- Rewrite only those cardinalities justified by the premise. In particular
-- a subset of a known finite set is finite. Do not simplify the premise away.
open Lean Meta in
simproc_decl finiteCard (∀ _, _) := fun e => do
  let .forallE n p q _ := e | return .continue
  if q.hasLooseBVars || !q.containsConst (· == ``card) || !p.containsConst (· == ``_root_.Set.Finite) then
    return .continue
  withLocalDeclD n p fun h => do
    let facts ← conjuncts p h
    let mut rules : SimpTheorems := {}
    for (t, ht) in facts do
      unless t.isAppOf ``_root_.Set.Finite do continue
      -- Raw HOL quantifiers have explicit Nonempty arguments until fixBinders.
      -- Reuse the instance carried by CARD rather than running typeclass search.
      let α := t.appFn!.appArg!
      let some c := q.find? (fun x => x.isAppOfArity ``card 2 && x.appFn!.appArg! == α &&
          !x.hasLooseBVars) | continue
      let eq := mkApp2 (.const ``card_eq_ncard []) α c.appArg!
      rules ← rules.add (.other (← mkFreshId)) #[] (mkApp2 eq t.appArg! ht)
      for (u, hu) in facts do
        if u.isAppOf ``LE.le && u.appArg! == t.appArg! then
          let hs ← mkAppM ``_root_.Set.Finite.subset #[ht, hu]
          rules ← rules.add (.other (← mkFreshId)) #[] (mkApp2 eq u.appFn!.appArg! hs)
    let ctx ← Simp.mkContext (config := { failIfUnchanged := false })
      (simpTheorems := #[rules]) (congrTheorems := ← getSimpCongrTheorems)
    let (r, _) ← Simp.main q ctx (methods := Simp.mkDefaultMethodsCore #[])
    let some pf := r.proof? | return .continue
    let proof ← mkImpCongrCtx (← mkEqRefl p) (← mkLambdaFVars #[h] pf)
    return .done { expr := e.updateForallE! p r.expr, proof? := some proof }

attribute [hol_native_proc] finiteCard
end HOL.Mathlib
