import HOL.Mathlib.RecTree

namespace HOL.Mathlib.RecTree
variable {A B : Type}

-- The public induction and recursion principles use Mathlib's constructor
-- and its dependent family of children, independently of the code embedding.
local notation "Branches" => (fun a : Option (ℕ × A) => a.elim Empty (fun _ => ℕ))
local notation "Tree" => WType Branches
local notation "branch" => (fun p : ℕ × A × (ℕ → Tree) =>
  WType.mk (β := Branches) (some (Prod.fst p, Prod.fst (Prod.snd p))) (Prod.snd (Prod.snd p)))

open _root_.Set (range)

theorem node_injective :
    (∀ c (i : A) r d j s, node c i r = node d j s ↔ c = d ∧ i = j ∧ r = s) =
      Function.Injective branch := by
  apply propext
  constructor
  · rintro h ⟨c, i, r⟩ ⟨d, j, s⟩ e
    obtain ⟨rfl, rfl, rfl⟩ := (h c i r d j s).mp e
    rfl
  · intro h c i r d j s
    exact (h.eq_iff (a := (c, i, r)) (b := (d, j, s))).trans (by simp only [Prod.mk.injEq])

theorem leaf_not_mem :
    (∀ c (i : A) r, ¬node c i r = empty) =
      (WType.mk (β := Branches) none Empty.elim ∉ range branch) := by
  apply propext
  exact ⟨fun h ⟨⟨c, i, r⟩, e⟩ => h c i r e, fun h c i r e => h ⟨(c, i, r), e⟩⟩


theorem induction_law :
    (∀ P : RecTree A → Prop, (P empty ∧ ∀ c i r, (∀ n, P (r n)) → P (node c i r)) → ∀ t, P t) =
    (∀ P : Tree → Prop, (∀ a r, (∀ j, P (r j)) → P (WType.mk a r)) → ∀ t, P t) := by
  apply propext
  constructor
  · intro h P step
    exact h P ⟨step none Empty.elim (fun j => Empty.elim j), fun c i => step (some (c, i))⟩
  · rintro h P ⟨leaf, step⟩
    apply h P
    rintro (_ | ⟨c, i⟩) r ih
    · have e : r = Empty.elim := funext fun j => Empty.elim j
      exact e.symm ▸ leaf
    · exact step c i r ih

-- HOL specifies only the node clause. To prescribe the missing leaf value,
-- first feed it to F at every leaf child, then update the solution at the
-- leaf itself. Updating just the root would change F's recursive arguments.
theorem recursion_law [Nonempty B] :
    (∀ F : ℕ → A → (ℕ → RecTree A) → (ℕ → B) → B,
      ∃ f : RecTree A → B, ∀ c i r, f (node c i r) = F c i r (fun n => f (r n))) =
    (∀ (b : B) (F : ℕ → A → (ℕ → Tree) → (ℕ → B) → B),
      ∃! f : Tree → B, f (WType.mk none Empty.elim) = b ∧
        ∀ c i (r : ℕ → Tree), f (WType.mk (some (c, i)) r) = F c i r (fun n => f (r n))) := by
  classical
  apply propext
  constructor
  · intro h b F
    obtain ⟨f, hf⟩ := h fun c i r v => F c i r fun n => if r n = empty then b else v n
    let g := Function.update f empty b
    have leaf : g empty = b := Function.update_self ..
    have step (c : ℕ) (i : A) (r : ℕ → RecTree A) :
        g (node c i r) = F c i r (fun n => g (r n)) := by
      have ne : node c i r ≠ empty := fun h => nomatch congrArg (fun t => t.toSigma.1) h
      rw [show g (node c i r) = f (node c i r) from Function.update_of_ne ne _ _, hf]
      congr 1
      funext n
      by_cases e : r n = empty
      · rw [ite_eq_left e, e, leaf]
      · rw [ite_eq_right e, show g (r n) = f (r n) from Function.update_of_ne e _ _]
    refine ⟨g, ⟨leaf, step⟩, ?_⟩
    rintro k ⟨hk, hs⟩
    funext t
    induction t with
    | mk a r ih =>
      rcases a with _ | ⟨c, i⟩
      · have e : r = Empty.elim := funext fun j => Empty.elim j
        rw [e, hk]; exact leaf.symm
      · exact (hs c i r).trans ((congrArg (F c i r) (funext ih)).trans (step c i r).symm)
  · intro h F
    obtain ⟨f, ⟨_, hf⟩, _⟩ := h (Classical.ofNonempty : B) F
    exact ⟨f, hf⟩

-- A fold that does not inspect the subtrees is exactly WType.elim.
theorem elim_unique (G : (Σ a : Option (ℕ × A), arity a → B) → B) (f : RecTree A → B)
    (leaf : f empty = G ⟨none, Empty.elim⟩)
    (step : ∀ c i r, f (node c i r) = G ⟨some (c, i), fun n => f (r n)⟩) :
    f = WType.elim B G := by
  funext t
  induction t with
  | mk a r ih =>
    rcases a with _ | ⟨c, i⟩
    · have e : r = Empty.elim := funext fun j => Empty.elim j
      rw [e]
      exact leaf.trans (congrArg G (congrArg (Sigma.mk none)
        (show Empty.elim = (fun j : Empty => WType.elim B G (Empty.elim j)) from
          funext fun j => Empty.elim j)))
    · exact (step c i r).trans (congrArg G (congrArg (Sigma.mk (some (c, i))) (funext ih)))

variable [Nonempty A]

theorem image_rules :
    (encode (empty : RecTree A) ∈ range encode ∧
      ∀ c (i : A) r, encode (node c i r) ∈ range encode) =
    (∀ {C : Type} (f : Tree → C),
      Insert.insert (f (WType.mk none Empty.elim)) (range (f ∘ branch)) ⊆ range f) := by
  apply propext
  constructor
  · intro h C f
    have transfer : ∀ t : Tree, encode t ∈ range encode → f t ∈ range f := by
      rintro t ⟨u, e⟩
      exact ⟨u, congrArg f (encode.injective e)⟩
    rw [_root_.Set.insert_subset_iff, _root_.Set.range_subset_iff]
    exact ⟨transfer _ h.1, fun ⟨c, i, r⟩ => transfer _ (h.2 c i r)⟩
  · intro h
    have hs := h encode
    rw [_root_.Set.insert_subset_iff, _root_.Set.range_subset_iff] at hs
    exact ⟨hs.1, fun c i r => hs.2 (c, i, r)⟩

-- A property of the image of any observation can be pulled back to the
-- encoded trees. The inverse is used only on the image of the embedding;
-- the observation itself need not distinguish trees.
theorem image_induction :
    (∀ s : _root_.Set (ℕ → A → Prop),
      (encode empty ∈ s ∧ ∀ c i r, (∀ n, encode (r n) ∈ s) → encode (node c i r) ∈ s) →
      range encode ⊆ s) =
    (∀ {C : Type} (f : Tree → C) (s : _root_.Set C),
      (f (WType.mk none Empty.elim) ∈ s ∧ ∀ c i (r : ℕ → Tree),
        (∀ n, f (r n) ∈ s) → f (WType.mk (some (c, i)) r) ∈ s) → range f ⊆ s) := by
  apply propext
  constructor
  · intro h C f s hs
    have lift := h ((f ∘ Function.invFun encode) ⁻¹' s)
    rw [_root_.Set.range_subset_iff] at lift ⊢
    simp only [_root_.Set.mem_preimage, Function.comp_apply,
      Function.leftInverse_invFun encode.injective _] at lift
    exact lift hs
  · exact fun h => h encode

theorem image_cases :
    (∀ z : ℕ → A → Prop, z ∈ range encode ↔
      z = encode empty ∨ ∃ c i t, z = encode (node c i t)) =
    (∀ {C : Type} (f : Tree → C), range f =
      Insert.insert (f (WType.mk none Empty.elim)) (range (f ∘ branch))) := by
  apply propext
  constructor
  · intro h C f
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      rcases (h (encode t)).mp ⟨t, rfl⟩ with e | ⟨c, i, r, e⟩
      · exact Or.inl (congrArg f (encode.injective e))
      · exact Or.inr ⟨(c, i, r), congrArg f (encode.injective e).symm⟩
    · rintro (rfl | ⟨p, rfl⟩)
      · exact ⟨empty, rfl⟩
      · exact ⟨branch p, rfl⟩
  · intro h z
    rw [h encode, _root_.Set.mem_insert_iff]
    apply or_congr_right
    exact ⟨fun ⟨⟨c, i, r⟩, e⟩ => ⟨c, i, r, e.symm⟩,
      fun ⟨c, i, r, e⟩ => ⟨(c, i, r), e.symm⟩⟩

-- Translate complete principles together. The HOL tactic deliberately
-- leaves beta-redexes intact; changing its binders one at a time would
-- strand conversions inside the predicate and the step function.
theorem induction_bridge :
    (∀ P : Types.recspace A → Prop, (P Const.BOTTOM ∧
      ∀ c i r, (∀ n, P (r n)) → P (Const.CONSTR c i r)) → ∀ t, P t) =
    (∀ P : Tree → Prop, (∀ a r, (∀ j, P (r j)) → P (WType.mk a r)) → ∀ t, P t) := by
  simp only [native_predicate, native_children, native_forall, native_node, native_empty,
    native_apply_symm]
  exact induction_law

theorem recursion_bridge [Nonempty B] :
    (∀ F : ℕ → A → (ℕ → Types.recspace A) → (ℕ → B) → B,
      ∃ f : Types.recspace A → B, ∀ c i r, f (Const.CONSTR c i r) = F c i r (fun n => f (r n))) =
    (∀ (b : B) (F : ℕ → A → (ℕ → Tree) → (ℕ → B) → B),
      ∃! f : Tree → B, f (WType.mk none Empty.elim) = b ∧
        ∀ c i (r : ℕ → Tree), f (WType.mk (some (c, i)) r) = F c i r (fun n => f (r n))) := by
  simp only [native_step, native_fold, native_children, native_node, native_apply_symm]
  exact recursion_law

-- `Nonempty B` is a nondependent premise of the exported HOL statement.
-- Keep it in scope when choosing a leaf to recover the original theorem.
theorem recursion_export :
    (∀ [Nonempty B] (F : ℕ → A → (ℕ → Types.recspace A) → (ℕ → B) → B),
      ∃ f : Types.recspace A → B, ∀ c i r, f (Const.CONSTR c i r) = F c i r (fun n => f (r n))) =
    (∀ [Nonempty B] (b : B) (F : ℕ → A → (ℕ → Tree) → (ℕ → B) → B),
      ∃! f : Tree → B, f (WType.mk none Empty.elim) = b ∧
        ∀ c i (r : ℕ → Tree), f (WType.mk (some (c, i)) r) = F c i r (fun n => f (r n))) := by
  apply forall_congr
  intro inst
  exact recursion_bridge

run_meta
  for thm in [``node_injective, ``leaf_not_mem, ``image_rules, ``image_induction, ``image_cases] do
    Lean.Meta.addSimpTheorem Export.nativeExt thm true false .global (eval_prio high)
    Lean.Meta.addSimpTheorem Export.holLightSimpExt thm false true .global (eval_prio high)
  for thm in [``induction_bridge, ``recursion_export] do
    Lean.Meta.addSimpTheorem Export.nativeExt thm false false .global (eval_prio high)
  for thm in [``induction_bridge, ``recursion_bridge] do
    Lean.Meta.addSimpTheorem Export.holLightSimpExt thm false true .global (eval_prio high)

end HOL.Mathlib.RecTree
