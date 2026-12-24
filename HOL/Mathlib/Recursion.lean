import HOL.Mathlib.Cart
import HOL.Frontend.Commands

namespace HOL.Mathlib
open Classical
variable {α β γ δ σ : Type}

-- The definitions also occur expanded in HOL statements. Match the
-- certificate fields rather than arbitrary pointwise function equations.
@[hol_native] theorem admissible_locality (r : α → β → Prop) (s : σ → β)
    (p : (α → γ) → σ → Prop) (f g : α → γ) (a : σ) :
    (p f a ∧ p g a ∧ ∀ z, r z (s a) → f z = g z) =
      (p f a ∧ p g a ∧ _root_.Set.EqOn f g {z | r z (s a)}) := rfl

@[hol_native] theorem tail_domain (r : α → α → Prop) (s : σ → α)
    (P : (α → γ) → σ → Prop) (G : (α → γ) → σ → α) :
    (∀ f a y, P f a ∧ r y (G f a) → r y (s a)) =
      (∀ f a, P f a → {y | r y (G f a)} ⊆ {y | r y (s a)}) :=
  propext ⟨fun h f a hp _ hy => h f a _ ⟨hp, hy⟩, fun h f a _ hy => h f a hy.1 hy.2⟩

@[hol_native] theorem tail_call_domain (r : α → α → Prop) (s : σ → α)
    (P : (α → γ) → σ → Prop) (G : (α → γ) → σ → α) :
    (∀ f a, P f a → ∀ y, r y (G f a) → r y (s a)) =
      (∀ f a, P f a → {y | r y (G f a)} ⊆ {y | r y (s a)}) := rfl

@[hol_native] theorem tail_locality (r : α → α → Prop) (s : σ → α)
    (P : (α → γ) → σ → Prop) (G : (α → γ) → σ → α) (H : (α → γ) → σ → γ) :
    (∀ f g a, (∀ z, r z (s a) → f z = g z) →
      (P f a ↔ P g a) ∧ G f a = G g a ∧ H f a = H g a) =
    (∀ f g a, _root_.Set.EqOn f g {z | r z (s a)} →
      (P f a ↔ P g a) ∧ G f a = G g a ∧ H f a = H g a) := rfl

@[hol_native] theorem tail_step (p P : (α → γ) → σ → Prop) (G : (α → γ) → σ → α)
    (t H : (α → γ) → σ → γ) :
    (∀ f a, p f a → t f a = if P f a then f (G f a) else H f a) =
      (∀ f, _root_.Set.EqOn (t f) (fun a => if P f a then f (G f a) else H f a)
        {a | p f a}) := rfl

-- In WF_REC_CASES' the precondition is True; expose the same equation
-- as in WF_REC_CASES, without a redundant premise.
@[hol_native] theorem unconditional_step (f g : α → γ) :
    _root_.Set.EqOn f g {_a | True} = (∀ a, f a = g a) :=
  propext ⟨fun h _ => h trivial, fun h a _ => h a⟩

@[hol_native] theorem clause_consistency (c : (α → β) × (γ → α → δ)) (f : γ) :
    (∀ x y, c.1 x = c.1 y → c.2 f x = c.2 f y) = Function.FactorsThrough (c.2 f) c.1 := rfl

@[hol_native] theorem clause_miss (cs : List ((α → β) × (γ → α → δ))) (x : β) :
    (¬∃ s t a, (s, t) ∈ cs ∧ s a = x) = (∀ c ∈ cs, x ∉ _root_.Set.range c.1) :=
  propext ⟨fun h c hc ⟨a, ha⟩ => h ⟨c.1, c.2, a, hc, ha⟩,
    fun h ⟨s, t, a, hc, ha⟩ => h (s, t) hc ⟨a, ha⟩⟩

variable [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] [Nonempty σ]

-- Two recursive calls may be substituted when the functions agree on
-- precisely the permitted predecessors. The relation need not be homogeneous.
@[hol_native] theorem native_admissible (r : α → β → Prop) (p : (α → γ) → σ → Prop)
    (s : σ → β) (t : (α → γ) → σ → δ) :
    Const.admissible r p s t = (∀ f g a, p f a ∧ p g a ∧
      _root_.Set.EqOn f g {z | r z (s a)} → t f a = t g a) := rfl

@[hol_native] theorem native_tailadmissible (r : α → α → Prop) (p : (α → γ) → σ → Prop)
    (s : σ → α) (t : (α → γ) → σ → γ) :
    Const.tailadmissible r p s t =
      (∃ (P : (α → γ) → σ → Prop) (G : (α → γ) → σ → α) (H : (α → γ) → σ → γ),
        (∀ f a, P f a → {y | r y (G f a)} ⊆ {y | r y (s a)}) ∧
        (∀ f g a, _root_.Set.EqOn f g {z | r z (s a)} →
          (P f a ↔ P g a) ∧ G f a = G g a ∧ H f a = H g a) ∧
        ∀ f, _root_.Set.EqOn (t f) (fun a => if P f a then f (G f a) else H f a)
          {a | p f a}) := by
  apply propext
  constructor
  · rintro ⟨P, G, H, sub, ext, step⟩
    exact ⟨P, G, H, fun f a h _ hy => sub f a _ ⟨h, hy⟩,
      fun f g a h => (ext f g a h).imp_left Iff.of_eq, step⟩
  · rintro ⟨P, G, H, sub, ext, step⟩
    exact ⟨P, G, H, fun f a _ h => sub f a h.1 h.2,
      fun f g a h => (ext f g a h).imp_left propext, step⟩

@[hol_native] theorem native_superadmissible (r : α → α → Prop) (p : (α → γ) → σ → Prop)
    (s : σ → α) (t : (α → γ) → σ → γ) :
    Const.superadmissible r p s t = ((∀ f g a, _root_.Set.EqOn f g {z | r z (s a)} →
      (p f a ↔ p g a)) → Const.tailadmissible r p s t) := by
  change (Const.admissible r (fun _ _ => True) s p → _) = _
  rw [native_admissible]
  simp only [true_and, eq_iff_iff]

@[hol_native high] theorem unconditional_superadmissible (r : α → α → Prop)
    (s : σ → α) (t : (α → γ) → σ → γ) :
    Const.superadmissible r (fun _ _ => True) s t = Const.tailadmissible r (fun _ _ => True) s t := by
  rw [native_superadmissible]
  exact propext ⟨fun h => h (fun _ _ _ _ => Iff.rfl), fun h _ => h⟩

hol_export CASEWISE_DEF as casewise_spec

-- invFun makes exactly the HOL choice even on a non-singleton fibre.
-- The no-match value instead chooses from True, not an empty fibre.
omit [Nonempty β] [Nonempty δ] in
@[hol_native] theorem casewise_branch (s : α → β) (t : α → δ) (x : β) (d : δ) :
    (if ∃ y, s y = x then t (epsilon fun y => s y = x) else d) =
      if x ∈ _root_.Set.range s then t (Function.invFun s x) else d := by
  rw [epsilon_invFun]
  rfl

theorem native_casewise (cs : List ((α → β) × (γ → α → δ))) (f : γ) (x : β) :
    Const.CASEWISE cs f x = (cs.findSome? fun c =>
      if x ∈ _root_.Set.range c.1 then some (c.2 f (Function.invFun c.1 x)) else none).getD
      (epsilon fun _ => True) := by
  induction cs with
  | nil => exact (casewise_spec f (ofNonempty : (α → β) × (γ → α → δ)) [] x).1
  | cons c cs ih =>
    rw [(casewise_spec f c cs x).2, casewise_branch, ih, List.findSome?_cons]
    by_cases h : x ∈ _root_.Set.range c.1 <;> simp only [h, ↓reduceIte]
    rfl

@[hol_native] theorem casewise_operator :
    (Const.CASEWISE : List ((α → β) × (γ → α → δ)) → γ → β → δ) = fun cs f x =>
    (cs.findSome? fun c =>
      if x ∈ _root_.Set.range c.1 then some (c.2 f (Function.invFun c.1 x)) else none).getD
      (epsilon fun _ => True) :=
  funext fun cs => funext fun f => funext (native_casewise cs f)

theorem casewise_fixed (cs : List ((σ → α) × ((α → γ) → σ → γ))) (f : α → γ) :
    (∀ x, f x = Const.CASEWISE cs f x) = Function.IsFixedPt (Const.CASEWISE cs) f :=
  fixed_function _ _

-- Recognize the equation before CASEWISE expands, and the reverse lookup
-- before the generic set rules turn range into an image of univ.
run_meta
  Lean.Meta.addSimpTheorem Export.nativeExt ``casewise_fixed
    (post := false) (inv := false) .global (eval_prio high)
  for thm in [``native_casewise, ``casewise_branch, ``clause_miss, ``tail_domain] do
    Lean.Meta.addSimpTheorem Export.holLightSimpExt thm
      (post := false) (inv := true) .global (eval_prio high)

end HOL.Mathlib
