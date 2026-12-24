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

omit [Nonempty α] in
@[hol_native] theorem native_finset_ncard (s : Finset α) :
    (s : _root_.Set α).ncard = s.card := _root_.Set.ncard_coe_finset s

omit [Nonempty α] in
@[hol_native] theorem finset_size (s : Finset α) (n : ℕ) :
    ((s : _root_.Set α).Finite ∧ s.card = n) ↔ s.card = n :=
  and_iff_right s.finite_toSet

-- Initial segments already occur in sets.ml, before the iteration API.
@[hol_native] theorem native_lt_range (n : ℕ) :
    _root_.Set.ofPred (fun i => i < n) = ↑(Finset.range n) := (Finset.coe_range n).symm
@[hol_native] theorem native_le_range (n : ℕ) :
    _root_.Set.ofPred (fun i => i ≤ n) = ↑(Finset.range (n + 1)) := by
  ext i
  exact Nat.lt_succ_iff.symm.trans Finset.mem_range.symm

@[hol_light_simp] theorem coe_range (n : ℕ) :
    pred (↑(Finset.range n) : _root_.Set ℕ) = fun i => i < n :=
  funext fun _ => propext Finset.mem_range

@[hol_native] theorem nat_set_bounded (s : _root_.Set ℕ) :
    (∃ n, ∀ i ∈ s, i ≤ n) ↔ BddAbove s :=
  exists_congr fun _ => ⟨fun h _ => h _, fun h _ hi => h hi⟩

@[hol_native] theorem nat_set_cofinal (s : _root_.Set ℕ) :
    (∀ n, ∃ i, n ≤ i ∧ i ∈ s) ↔ IsCofinal s :=
  forall_congr' fun _ => exists_congr fun _ => and_comm

-- Prefer the sequence rules for BddAbove (Set.range f), which quantify
-- over indices rather than introducing a HOL image and its membership.
run_meta
  for thm in [``nat_set_bounded, ``nat_set_cofinal] do
    Lean.Meta.addSimpTheorem Export.holLightSimpExt thm false true .global (eval_prio low)

-- Whole carriers are shared by finite-set and dimension exports.
attribute [hol_native] _root_.Set.finite_univ_iff _root_.Set.infinite_univ_iff _root_.Set.ncard_univ

omit [Nonempty α] in
@[hol_light_simp] theorem finite_type : Finite α = Set.Finite (@Set.univ α) :=
  (propext _root_.Set.finite_univ_iff).symm.trans (finite _)

omit [Nonempty α] in
@[hol_light_simp] theorem infinite_type : Infinite α = Set.Infinite (@Set.univ α) :=
  (propext not_finite_iff_infinite).symm.trans (congrArg Not finite_type)

omit [Nonempty α] in
@[hol_light_simp] theorem infinite (s : _root_.Set α) :
    s.Infinite = Set.Infinite (pred s) := (native_infinite (pred s)).symm

theorem ncard (s : _root_.Set α) [Finite s] :
    s.ncard = Const.CARD (pred s) := (card_eq_ncard s.toFinite).symm

-- Mathlib assigns zero to an infinite set. HOL's CARD is unspecified
-- there, so a reverse translation must guard CARD, not identify the two.
open Classical in
@[hol_light_simp] theorem ncard_total (s : _root_.Set α) :
    s.ncard = if s.Finite then Const.CARD (pred s) else 0 := by
  by_cases h : s.Finite
  · exact (card_eq_ncard h).symm.trans (ite_eq_left h).symm
  · exact (_root_.Set.Infinite.ncard h).trans (ite_eq_right h).symm

run_meta
  Lean.Meta.addSimpTheorem Export.holLightSimpExt ``ncard false false .global (eval_prio high)
  Lean.Meta.addSimpTheorem Export.holLightSimpExt ``_root_.Set.ncard_univ
    (post := false) (inv := true) .global (eval_prio default)

omit [Nonempty α] in
@[hol_light_simp] theorem singleton_pred (a : α) :
    pred {a} = Set.insert a Set.empty := by
  rw [_root_.Set.singleton_def, insert_pred, empty]

omit [Nonempty α] in
@[hol_native] theorem ncard_singleton (a : α) :
    (Insert.insert a (∅ : _root_.Set α)).ncard = ({a} : _root_.Set α).ncard := by
  rw [_root_.Set.singleton_def]

-- Keep the HOL definition on arbitrary sets. Only replace an occurrence of
-- CARD when we have a proof of finiteness, including in a guarded branch.
open _root_.Set (ofPred)
open Classical

theorem card_ite (p : α → Prop) (n : ℕ) [Decidable (Set.Finite p)] :
    (if Set.Finite p then Const.CARD p else n) =
      if (ofPred p).Finite then (ofPred p).ncard else n := by
  by_cases h : (ofPred p).Finite
  · rw [ite_eq_left ((native_finite p).mpr h), ite_eq_left h, native_card, card_eq_ncard h]
  · rw [ite_eq_right (mt (native_finite p).mp h), ite_eq_right h]

-- Match before simplifying the condition changes its Decidable argument.
run_meta
  Lean.Meta.addSimpTheorem Export.nativeExt ``card_ite
    (post := false) (inv := false) .global (eval_prio default)

@[hol_native] theorem card_bounded (m : ℕ) (p : ℕ → Prop) :
    card (ofPred fun i => i < m ∧ p i) = (ofPred fun i => i < m ∧ p i).ncard :=
  card_eq_ncard ((_root_.Set.finite_Iio m).sep p)

-- A finite enumeration certifies finiteness in either direction, even if
-- the endpoint of the enumerating interval itself refers to CARD.
@[hol_native] theorem card_index (s : _root_.Set α) (f : ℕ → α) (m : ℕ) :
    (s = f '' (↑(Finset.Icc m (card s)) : _root_.Set ℕ)) =
      (s = f '' (↑(Finset.Icc m s.ncard) : _root_.Set ℕ)) := by
  apply propext
  constructor <;> intro h
  · have hs : s.Finite := h.symm ▸ (Finset.finite_toSet _).image f
    rwa [card_eq_ncard hs] at h
  · have hs : s.Finite := h.symm ▸ (Finset.finite_toSet _).image f
    rwa [card_eq_ncard hs]

variable {β : Type}

section
omit [Nonempty α]
private theorem finitePowerset (s : _root_.Set α) [Finite s] :
    (ofPred fun t => ofPred t ⊆ s).Finite :=
  s.toFinite.powerset.preimage _root_.Set.ofPred_injective.injOn

private theorem finiteProd (s : _root_.Set α) (t : _root_.Set β) [Finite s] [Finite t] :
    (s.prod t).Finite := s.toFinite.prod t.toFinite

private theorem finiteFunspace (s : _root_.Set α) (t : _root_.Set β) (d : β) [Finite s] [Finite t] :
    (ofPred fun f : α → β => (∀ x ∈ s, f x ∈ t) ∧ ∀ x ∉ s, f x = d).Finite := by
  let F : {f : α → β | (∀ x ∈ s, f x ∈ t) ∧ ∀ x ∉ s, f x = d} → (s → t) :=
    fun f x => ⟨f.1 x, f.2.1 x x.property⟩
  refine Finite.of_injective F ?_
  intro f g e
  apply Subtype.ext
  funext x
  by_cases h : x ∈ s
  · exact congrArg Subtype.val (congrFun e ⟨x, h⟩)
  · exact (f.2.2 x h).trans (g.2.2 x h).symm

private theorem finiteSUnion (s : _root_.Set (_root_.Set α)) [Finite s] (h : ∀ t ∈ s, t.Finite) :
    (⋃₀ s).Finite := s.toFinite.sUnion h

private theorem finiteBiUnion (s : _root_.Set α) (t : α → _root_.Set β) [Finite s]
    (h : ∀ x ∈ s, (t x).Finite) : (⋃ x ∈ s, t x).Finite := s.toFinite.biUnion h

private theorem finiteOfCover {s : _root_.Set α} {t : _root_.Set β} {f : α → β}
    {p : β → α → Prop} (h : ∀ y ∈ t, ∃ x, (x ∈ s ∧ f x = y) ∧ p y x) [Finite s] :
    t.Finite := by
  refine s.toFinite.image f |>.subset ?_
  intro y hy
  obtain ⟨x, hx, _⟩ := h y hy
  exact ⟨x, hx⟩

private theorem finiteOfBijOn {s : _root_.Set α} {t : _root_.Set β} {f : α → β}
    (hf : _root_.Set.BijOn f s t) [Finite s] : t.Finite := (s.toFinite.image f).subset hf.2.2

private theorem finiteOfInverses {s : _root_.Set α} {t : _root_.Set β} {f : α → β} {g : β → α}
    (h : s.Finite ∨ t.Finite) (hi : _root_.Set.InvOn g f s t)
    (hf : _root_.Set.MapsTo f s t) (hg : _root_.Set.MapsTo g t s) : s.Finite ∧ t.Finite := by
  rcases h with h | h
  · exact ⟨h, (h.image f).subset fun y hy => ⟨g y, hg hy, hi.2 hy⟩⟩
  · exact ⟨(h.image g).subset fun x hx => ⟨f x, hf hx, hi.1 hx⟩, h⟩

private theorem finiteUniv {α : Type} (h : (_root_.Set.univ : _root_.Set α).Finite) : Finite α :=
  _root_.Set.finite_univ_iff.mp h

private theorem unionSubset {s t u : _root_.Set α} (h : s ∪ t ⊆ u) :
    s ⊆ u ∧ t ⊆ u := _root_.Set.union_subset_iff.mp h
end

-- Either conjunct can supply a finiteness certificate for the other.
-- This congruence is local to the CARD pass; it does not simplify hypotheses.
private theorem andCardCongr {a b a' b' : Prop} (ha : b → a = a') (hb : a' → b = b') :
    (a ∧ b) = (a' ∧ b') := by
  apply propext
  constructor
  · rintro ⟨x, y⟩
    have x' := (ha y).mp x
    exact ⟨x', (hb x').mp y⟩
  · rintro ⟨x, y⟩
    have y' := (hb x).mpr y
    exact ⟨(ha y').mpr x, y'⟩

open Lean Meta

private partial def conjuncts (p h : Expr) : MetaM (Array (Expr × Expr)) := do
  if p.isAppOfArity ``And 2 then
    return (← conjuncts p.appFn!.appArg! (← mkAppM ``And.left #[h])) ++
      (← conjuncts p.appArg! (← mkAppM ``And.right #[h]))
  return #[(p, h)]

private def cardFacts : MetaM (Array (Expr × Expr)) := do
  let mut facts := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || !(← isProp d.type) then continue
    facts := facts ++ (← conjuncts d.type d.toExpr)
  -- A bounded universal can supply the certificate in the body of a sum.
  for (p, h) in facts do
    let .forallE _ _ (.forallE _ m b _) _ := p | continue
    unless m.isAppOf ``Membership.mem && m.appArg! == .bvar 0 &&
        b.containsConst (· == ``_root_.Set.Finite) do continue
    if b.isAppOf ``And && b.appFn!.appArg!.isAppOf ``_root_.Set.Finite then
      let first ← forallTelescope p fun xs _ => do
        mkLambdaFVars xs (← mkAppM ``And.left #[mkAppN h xs])
      facts := facts.push (← inferType first, first)
    for (q, hq) in facts do
      unless q.isAppOf ``Membership.mem && m.instantiate1 q.appArg! == q do continue
      let pr := mkApp2 h q.appArg! hq
      facts := facts ++ (← conjuncts (← inferType pr) pr)
  return facts

-- Make Set.Finite proofs available to Mathlib's Finite instances (insert,
-- image, union, intersection, difference, restrictions and function types).
private def withFiniteInstances (proofs : List Expr) (k : MetaM (Option Expr)) :
    MetaM (Option Expr) := do
  match proofs with
  | [] => k
  | p :: ps =>
    withLetDecl `inst (← inferType p) p fun inst => do
      let some pr ← withFiniteInstances ps k | return none
      return some (← mkLetFVars #[inst] pr)

-- A small set of constructors without global Finite instances. Match their
-- conclusions, then discharge only instance arguments and explicit premises.
private def viaFiniteRule? (goal : Expr) (facts : Array (Expr × Expr)) (rule : Name) :
    MetaM (Option Expr) := withNewMCtxDepth do
  let c ← mkConstWithFreshMVarLevels rule
  let (xs, bis, t) ← forallMetaTelescope (← inferType c)
  -- MapsTo and ExistsUnique may already have replaced their quantified forms.
  unless t.isAppOf ``And || (← withTransparency .default (isDefEq t goal)) do return none
  for x in xs, bi in bis do
    if ← x.mvarId!.isAssigned then continue
    let p ← instantiateMVars (← inferType x)
    if bi.isInstImplicit then
      if p.hasExprMVar then return none
      let some i ← synthInstance? p | return none
      x.mvarId!.assign i
    else if bi.isExplicit then
      let some (_, h) ← facts.findM? fun (q, _) =>
        withTransparency .default (isDefEqGuarded p q) | return none
      x.mvarId!.assign h
  let pr ← instantiateMVars (mkAppN c xs)
  if pr.hasExprMVar then return none
  if t.isAppOf ``And then
    let t ← instantiateMVars t
    if t.appFn!.appArg! == goal then return some (← mkAppM ``And.left #[pr])
    if t.appArg! == goal then return some (← mkAppM ``And.right #[pr])
    return none
  return some pr

private def finiteInstance? (s : Expr) : MetaM (Option Expr) := do
  if s.isAppOf ``_root_.Set.ofPred && s.appArg!.isLambda then
    if let some h ← viaFiniteRule? (← mkAppM ``_root_.Set.Finite #[s]) #[] ``List.finite_toSet then
      return some h
  synthInstance? (← mkAppM ``Finite #[← mkAppM ``_root_.Set.Elem #[s]])

-- Treat strict subsets and equalities as inclusions too. Propagate them
-- before instance search so a subset can itself occur inside an image, etc.
private def inclusions (facts : Array (Expr × Expr)) : MetaM (Array (Expr × Expr × Expr)) := do
  let mut edges := #[]
  for (p, h) in facts do
    unless p.isAppOf ``LE.le || p.isAppOf ``LT.lt || p.isAppOf ``Eq do continue
    unless p.getAppArgs[0]!.isAppOf ``_root_.Set do continue
    let a := p.appFn!.appArg!
    let b := p.appArg!
    if p.isAppOf ``Eq then edges := edges.push (b, a, ← mkAppM ``ge_of_eq #[h])
    let sub ← if p.isAppOf ``LT.lt then mkAppM ``le_of_lt #[h]
      else if p.isAppOf ``Eq then mkAppM ``le_of_eq #[h] else pure h
    edges := edges.push (a, b, sub)
    if a.isAppOf ``Max.max then
      let both ← mkAppM ``unionSubset #[sub]
      edges := edges.push (a.appFn!.appArg!, b, ← mkAppM ``And.left #[both])
      edges := edges.push (a.appArg!, b, ← mkAppM ``And.right #[both])
  return edges

private partial def withFiniteSubsets (edges : Array (Expr × Expr × Expr))
    (k : MetaM (Option Expr)) : MetaM (Option Expr) := do
  for i in [:edges.size] do
    let (a, b, sub) := edges[i]!
    let some hb ← finiteInstance? b | continue
    if (← finiteInstance? a).isSome then continue
    let ha ← mkAppM ``_root_.Set.Finite.subset #[hb, sub]
    let inst ← mkAppM ``_root_.Set.Finite.to_subtype #[ha]
    return ← withFiniteInstances [inst] (withFiniteSubsets (edges.eraseIdx! i) k)
  k

private def finiteProof? (s : Expr) : MetaM (Option Expr) := do
  let facts ← cardFacts
  let mut insts := []
  for (p, h) in facts do
    if p.isAppOf ``Finite then insts := h :: insts
    unless p.isAppOf ``_root_.Set.Finite do continue
    if p.appArg! == s then return some h
    insts := (← mkAppM ``_root_.Set.Finite.to_subtype #[h]) :: insts
    if p.appArg!.isAppOf ``_root_.Set.univ then
      insts := (← mkAppM ``finiteUniv #[h]) :: insts
  withFiniteInstances insts do
    if let some h ← finiteInstance? s then return some h
    let edges ← inclusions facts
    withFiniteSubsets edges do
      unless edges.isEmpty do
        if let some h ← finiteInstance? s then return some h
      let goal ← mkAppM ``_root_.Set.Finite #[s]
      let rules := if s.isAppOf ``_root_.Set.prod then [``finiteProd]
        else if s.isAppOf ``_root_.Set.ofPred then [``finitePowerset, ``finiteFunspace]
        else if s.isAppOf ``_root_.Set.sUnion then [``finiteSUnion]
        else if s.isAppOf ``_root_.Set.iUnion then [``finiteBiUnion]
        else []
      for rule in rules do
        if let some h ← viaFiniteRule? goal facts rule then return some h
      if facts.any (fun (p, _) => p.isAppOf ``_root_.Set.BijOn) then
        if let some h ← viaFiniteRule? goal facts ``finiteOfBijOn then return some h
      if facts.any (fun (p, _) => p.isAppOf ``Or) then
        if let some h ← viaFiniteRule? goal facts ``finiteOfInverses then return some h
      if facts.any (fun (p, _) => p.isForall && p.containsConst
          (fun c => c == ``Exists || c == ``ExistsUnique)) then
        return ← viaFiniteRule? goal facts ``finiteOfCover
      return none

private def rewriteCard (e : Expr) : SimpM Simp.Step := do
  unless e.isAppOfArity ``card 3 do return .continue
  let some h ← finiteProof? e.appArg! | return .continue
  -- Reuse the Nonempty argument of CARD before fixBinders runs.
  let pf := mkApp (mkAppN (.const ``card_eq_ncard []) e.getAppArgs) h
  return .visit { expr := ← mkAppM ``_root_.Set.ncard #[e.appArg!], proof? := some pf }

private def guardedCard (e : Expr) : SimpM Simp.Step := do
  unless e.containsConst (· == ``card) do return .continue
  let congr ← mkSimpCongrTheorem ``andCardCongr 1000
  let congrs ← getSimpCongrTheorems
  let ctx ← Simp.mkContext (config := { failIfUnchanged := false, contextual := true })
    (congrTheorems := { congrs with lemmas := congrs.lemmas.insert ``And [congr] })
  let (r, _) ← Simp.main e ctx (methods := {
    pre := fun t => if t.containsConst (· == ``card) then pure .continue else pure (.done { expr := t })
    post := rewriteCard })
  if r.proof?.isNone then return .continue
  return .visit r

simproc_decl finiteCard (∀ _, _) := fun e => do
  let .forallE _ p q _ := e | return .continue
  if q.hasLooseBVars || !q.containsConst (· == ``card) || !(← isProp p) then return .continue
  guardedCard e

simproc_decl finiteCardAnd (_ ∧ _) := guardedCard
simproc_decl finiteCardClosed (card _) := rewriteCard
attribute [hol_native_proc] finiteCard finiteCardAnd finiteCardClosed
end HOL.Mathlib
