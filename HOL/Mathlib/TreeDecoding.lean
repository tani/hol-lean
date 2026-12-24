import HOL.Mathlib.TreePrinciples

namespace HOL.Mathlib.RecTree
open Function (Injective invFun partialInv IsPartialInv LeftInverse)
open _root_.Set (range InjOn BijOn)

section Fold
variable {ι : Type*} {κ : ι → Type*} {C : Type*} (f : (Σ a, κ a → C) → C)

-- A fold never inspects a layer with an unreachable child. This permits
-- collisions on malformed inputs, unlike `WType.elim_injective`.
theorem elim_injective_iff :
    Injective (WType.elim C f) ↔ InjOn f {p | ∀ i, p.2 i ∈ range (WType.elim C f)} := by
  constructor
  · rintro h ⟨a, x⟩ hx ⟨b, y⟩ hy e
    change ∀ i, x i ∈ range (WType.elim C f) at hx
    change ∀ i, y i ∈ range (WType.elim C f) at hy
    choose r hr using hx
    choose s hs using hy
    rw [← funext hr, ← funext hs] at e ⊢
    have eq : WType.mk a r = WType.mk b s := h e
    cases eq
    rfl
  · intro h t
    induction t with
    | mk a r ih =>
      rintro ⟨b, s⟩ e
      have eq := h (x₁ := ⟨a, fun i => WType.elim C f (r i)⟩)
        (x₂ := ⟨b, fun i => WType.elim C f (s i)⟩)
        (fun i => ⟨r i, rfl⟩) (fun i => ⟨s i, rfl⟩) e
      obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.mp eq
      exact congrArg (WType.mk a) (funext fun i => ih i (congrFun (eq_of_heq he) i))

theorem mem_elim_range (z : C) :
    z ∈ range (WType.elim C f) ↔ ∃ p, f p = z ∧ ∀ i, p.2 i ∈ range (WType.elim C f) := by
  constructor
  · rintro ⟨⟨a, r⟩, rfl⟩
    exact ⟨⟨a, fun i => WType.elim C f (r i)⟩, rfl, fun i => ⟨r i, rfl⟩⟩
  · rintro ⟨⟨a, x⟩, rfl, hx⟩
    change ∀ i, x i ∈ range (WType.elim C f) at hx
    choose r hr using hx
    exact ⟨WType.mk a r, congrArg (fun y => f ⟨a, y⟩) (funext hr)⟩
end Fold

section Inverse
variable {T C : Type*} {e : T → C}

theorem partial_isSome (h : Injective e) (z : C) :
    (partialInv e z).isSome ↔ z ∈ range e := by
  rw [Option.isSome_iff_exists]
  exact exists_congr fun _ => h.isPartialInv _ _

/-- An input layer decodes exactly when every child decodes. No common
    bound on the number of layers below the children is required. -/
theorem partial_layer_iff {ι : Type*} {κ : ι → Type*} (f : (Σ a, κ a → C) ↪ C) (p) :
    (partialInv (WType.elim C f) (f p)).isSome ↔
      ∀ i, (partialInv (WType.elim C f) (p.2 i)).isSome := by
  simp only [partial_isSome (WType.elim_injective C f f.injective)]
  rw [mem_elim_range]
  exact ⟨fun ⟨q, e, h⟩ => f.injective e ▸ h, fun h => ⟨p, rfl, h⟩⟩
end Inverse

variable {A : Type} [Nonempty A]

open Classical in
/-- Only successful lookups agree with the total HOL abstraction. -/
theorem partial_decode (z : ℕ → A → Prop) :
    partialInv encode z = if z ∈ range encode then some (decode z) else none := by
  split
  · next h => exact (encode.injective.isPartialInv _ _).mpr (by
      obtain ⟨t, rfl⟩ := h
      rw [decode_encode])
  · next h => exact Option.not_isSome_iff_eq_none.mp (mt (partial_isSome encode.injective z).mp h)

-- `algebra` is the specialization to actual HOL codes. Keep choices off
-- its range out of the interface: they are not failed decodes of other folds.
local notation "B" => (fun a : Option (ℕ × A) => a.elim Empty (fun _ => ℕ))
local notation "Tree" => WType B
local notation "Layer" C:max => (Σ a : Option (ℕ × A), Option.elim a Empty (fun _ => ℕ) → C)

private theorem partial_at_code (t : RecTree A) :
    partialInv encode (encode t) = some (invFun encode (encode t)) := by
  rw [partial_decode, ite_eq_left (_root_.Set.mem_range_self t), native_retract]

-- Re-encoding the same tree with any injective algebra commutes with
-- successful decoding. There is no map required on malformed codes.
private theorem change_code {C : Type} (f : Layer C ↪ C) (t : Tree) :
    partialInv (WType.elim C f) (WType.elim C f t) = some (invFun encode (encode t)) :=
  ((WType.elim_injective C f f.injective).isPartialInv.eq t).trans
    ((encode.injective.isPartialInv.eq t).symm.trans (partial_at_code t))

theorem leaf_code :
    ((empty : RecTree A) = invFun encode (encode empty)) =
    (∀ {C : Type} (f : Layer C ↪ C), partialInv (WType.elim C f) (f ⟨none, Empty.elim⟩) =
      some (WType.mk none Empty.elim)) := by
  apply propext
  constructor
  · intro h C f
    have e : WType.elim C f empty = f ⟨none, Empty.elim⟩ := by
      change f ⟨none, fun i => WType.elim C f (Empty.elim i)⟩ = _
      exact congrArg (fun r => f ⟨none, r⟩) (funext fun i => Empty.elim i)
    rw [← e]
    exact (change_code f empty).trans (congrArg some h.symm)
  · intro h
    exact Option.some.inj ((h algebra).symm.trans (partial_at_code empty))

theorem node_code :
    (∀ c (i : A) r, node c i r = invFun encode (encode (node c i r))) =
    (∀ {C : Type} (f : Layer C ↪ C) (c : ℕ) (i : A) (r : ℕ → Tree),
      partialInv (WType.elim C f) (f ⟨some (c, i), WType.elim C f ∘ r⟩) =
        some (WType.mk (some (c, i)) r)) := by
  apply propext
  constructor
  · intro h C f c i r
    exact (change_code f (node c i r)).trans (congrArg some (h c i r).symm)
  · intro h c i r
    exact Option.some.inj ((h algebra c i r).symm.trans (partial_at_code (node c i r)))

theorem encode_injective :
    (∀ x y : RecTree A, encode x = encode y ↔ x = y) =
    (∀ {C : Type} (f : Layer C → C), Injective (WType.elim C f) ↔
      InjOn f {p | ∀ i, p.2 i ∈ range (WType.elim C f)}) := by
  apply propext
  exact ⟨fun _ _ f => elim_injective_iff f, fun h _ _ =>
    ((h algebra).mpr algebra.injective.injOn).eq_iff⟩

theorem left_inverse :
    LeftInverse (invFun encode) (encode (A := A)) =
    (∀ {C : Type} (f : Layer C ↪ C), IsPartialInv (WType.elim C f) (partialInv (WType.elim C f))) := by
  apply propext
  constructor
  · intro h C f t z
    refine ⟨((WType.elim_injective C f f.injective).isPartialInv t z).mp, ?_⟩
    rintro rfl
    exact (change_code f t).trans (congrArg some (h t))
  · exact fun h t => Option.some.inj ((partial_at_code t).symm.trans ((h algebra).eq t))

theorem valid_code :
    (∀ z : ℕ → A → Prop, z ∈ range encode ↔ Function.IsFixedPt (encode ∘ invFun encode) z) =
    (∀ {C : Type} (f : Layer C ↪ C) (z : C), (partialInv (WType.elim C f) z).isSome ↔
      ∃ p, f p = z ∧ ∀ i, p.2 i ∈ range (WType.elim C f)) := by
  apply propext
  constructor
  · intro _ C f z
    exact (partial_isSome (WType.elim_injective C f f.injective) z).trans (mem_elim_range f z)
  · intro h z
    refine ⟨fun hz => ?_, fun e => ⟨_, e⟩⟩
    have hs := (h algebra z).mpr ((mem_elim_range algebra z).mp hz)
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hs
    change encode (invFun encode z) = z
    rw [← (encode.injective.isPartialInv t z).mp ht, Function.leftInverse_invFun encode.injective t]

theorem decode_injective :
    InjOn (invFun encode) (range (encode (A := A))) =
    (∀ {C : Type} (f : Layer C ↪ C), BijOn (partialInv (WType.elim C f))
      (range (WType.elim C f)) (range some)) := by
  apply propext
  constructor
  · intro h C f
    have hi := (WType.elim_injective C f f.injective).isPartialInv
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨t, (hi.eq t).symm⟩
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ eq
      rw [change_code f x, change_code f y, Option.some.injEq] at eq
      exact congrArg (WType.elim C f) (encode.injective (h ⟨x, rfl⟩ ⟨y, rfl⟩ eq))
    · rintro _ ⟨t, rfl⟩
      exact ⟨_, ⟨t, rfl⟩, hi.eq t⟩
  · rintro h _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ e
    apply (h algebra).injOn ⟨x, rfl⟩ ⟨y, rfl⟩
    exact (partial_at_code x).trans ((congrArg some e).trans (partial_at_code y).symm)

-- Restore the constructor equation itself (not `_mk_rec ∘ _dest_rec`).
-- The tactic intentionally does not beta-reduce under the children binder.
theorem hol_leaf_code :
    ((Const.BOTTOM : Types.recspace A) = Const._mk_rec Const.ZBOT) =
    (∀ {C : Type} (f : Layer C ↪ C), partialInv (WType.elim C f) (f ⟨none, Empty.elim⟩) =
      some (WType.mk none Empty.elim)) := by
  rw [← leaf_code, native_eq, native_empty, native_mk, native_leaf, native_retract]

theorem hol_node_code :
    (∀ c (i : A) r, Const.CONSTR c i r =
      Const._mk_rec (Const.ZCONSTR c i (fun n => Const._dest_rec (r n)))) =
    (∀ {C : Type} (f : Layer C ↪ C) (c : ℕ) (i : A) (r : ℕ → Tree),
      partialInv (WType.elim C f) (f ⟨some (c, i), WType.elim C f ∘ r⟩) =
        some (WType.mk (some (c, i)) r)) := by
  rw [← node_code]
  simp only [native_children, native_eq, native_node, native_mk, native_dest,
    native_apply_symm, native_branch, native_retract]

run_meta
  for thm in [``encode_injective, ``left_inverse, ``valid_code, ``decode_injective] do
    Lean.Meta.addSimpTheorem Export.nativeExt thm true false .global (eval_prio high)
    Lean.Meta.addSimpTheorem Export.holLightSimpExt thm false true .global (eval_prio high)
  for thm in [``hol_leaf_code, ``hol_node_code] do
    Lean.Meta.addSimpTheorem Export.nativeExt thm false false .global (eval_prio high)
    Lean.Meta.addSimpTheorem Export.holLightSimpExt thm false true .global (eval_prio high)

end HOL.Mathlib.RecTree
