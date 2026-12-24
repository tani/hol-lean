import HOL

namespace SetOpsIntegration
open HOL.Native Classical
variable {K α β : Type} [Nonempty K] [Nonempty α] [Nonempty β]
variable (k : Set K) (s : K → Set α) (f : K → α)

example (p : K → Prop) (a : K) :
    {x | x ∈ insert a k ∧ p x} = if p a then insert a {x | x ∈ k ∧ p x} else {x | x ∈ k ∧ p x} :=
  INSERT_RESTRICT p k a

example (u : Set (K × α)) :
    u ⊆ {z : K × α | z.1 ∈ k ∧ z.2 ∈ s z.1} ↔
      ∃ t : K → Set α, u = {z : K × α | z.1 ∈ k ∧ z.2 ∈ t z.1} ∧ ∀ i ∈ k, t i ⊆ s i :=
  SUBSET_DISJOINT_UNION_EXISTS k s u

-- The ordinary relation and the family have the same HOL type.
hol_prove SETOPS_PREDICATE : `!r:K->A->bool k s.
    (!i x. i IN k /\ x IN s i ==> r i x) ==> !i x. (i,x) IN disjoint_union k s ==> r i x` by
  REWRITE_TAC[disjoint_union; IN_ELIM_PAIR_THM]
hol_export SETOPS_PREDICATE as setopsPredicate
example (r : K → α → Prop) (h : ∀ i x, i ∈ k ∧ x ∈ s i → r i x) :
    ∀ i x, (i, x) ∈ {z : K × α | z.1 ∈ k ∧ z.2 ∈ s z.1} → r i x :=
  setopsPredicate r k s h

example : f ∈ k.pi s ∩ {g : K → α | Set.EqOn g (fun _ => ofNonempty) kᶜ} ↔
    Set.EqOn f (fun _ => ofNonempty) kᶜ ∧ ∀ i ∈ k, f i ∈ s i :=
  IN_CARTESIAN_PRODUCT k s f

example : (Set.univ : Set K).piecewise f (fun _ => ofNonempty) = f := RESTRICTION_UNIV f
example (i : K) :
    let t := k.pi s ∩ {g : K → α | Set.EqOn g (fun _ => ofNonempty) kᶜ}
    (fun x : K → α => x i) '' t = if t = ∅ then ∅ else if i ∈ k then s i else insert ofNonempty ∅ :=
  IMAGE_PROJECTION_CARTESIAN_PRODUCT k s i

example (i : K) (hi : i ∉ k) : k.piecewise f (fun _ => ofNonempty) i = ofNonempty :=
  RESTRICTION_UNDEFINED k f hi

example (g : K → α → β) :
    (fun x : K → α => k.piecewise (fun i => g i (x i)) (fun _ => ofNonempty)) ''
        (k.pi s ∩ {x | Set.EqOn x (fun _ => ofNonempty) kᶜ}) =
      k.pi (fun i => g i '' s i) ∩ {y | Set.EqOn y (fun _ => ofNonempty) kᶜ} :=
  IMAGE_PRODUCT_MAP g k s

example (g : K → α → β) :
    (fun x : K → α => k.piecewise (fun i => g i (x i)) (fun _ => ofNonempty)) ''
        (k.pi s ∩ {x | Set.EqOn x (fun _ => ofNonempty) kᶜ}) =
      k.pi (fun i => g i '' s i) ∩ {y | Set.EqOn y (fun _ => ofNonempty) kᶜ} := by
  hol_light "REWRITE_TAC[IMAGE_PRODUCT_MAP; ETA_AX]"

example : {z : K × α | z.1 ∈ k ∧ z.2 ∈ s z.1} = ∅ ↔ ∀ i ∈ k, s i = ∅ := by
  hol_light "REWRITE_TAC[DISJOINT_UNION_EQ_EMPTY; IN]"
example : k.piecewise f (fun _ => ofNonempty) ∈ {g : K → α | Set.EqOn g (fun _ => ofNonempty) kᶜ} := by
  hol_light "MATCH_ACCEPT_TAC (REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL)"
example : k.piecewise f (fun _ => ofNonempty) ∈ k.pi s ∩ {g : K → α | Set.EqOn g (fun _ => ofNonempty) kᶜ} ↔
    ∀ i ∈ k, f i ∈ s i := by
  hol_light "REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_CARTESIAN_PRODUCT]"

example (t : Set α) (ht : t.Finite) :
    {x | x ∈ ht.toFinset.toList} = t ∧ ht.toFinset.toList.length = t.ncard :=
  LIST_OF_SET_PROPERTIES t ht
example (t : Set α) (ht : t.Finite) (x : α) : x ∈ ht.toFinset.toList ↔ x ∈ t :=
  MEM_LIST_OF_SET t ht x
example (t : Finset α) : (HOL.Mathlib.listOfSet (↑t : Set α)).Perm t.toList := by
  simpa using HOL.Mathlib.listOfSet_perm t.finite_toSet
example (t : Set α) (ht : t.Finite) : (HOL.Mathlib.listOfSet t).toFinset = ht.toFinset :=
  HOL.Mathlib.listOfSet_toFinset ht

example (t : Set α) : t.Finite → ∀ x, x ∈ HOL.Mathlib.listOfSet t ↔ x ∈ t := by
  hol_light "MATCH_ACCEPT_TAC (REWRITE_RULE[IN] MEM_LIST_OF_SET)"

run_meta HOL.Export.checkAxioms [``setopsPredicate, ``HOL.Mathlib.listOfSet_perm,
  ``HOL.Mathlib.listOfSet_toFinset, ``HOL.Mathlib.native_cartesian_product,
  ``HOL.Mathlib.native_product_map, ``HOL.Mathlib.restriction]

end SetOpsIntegration
