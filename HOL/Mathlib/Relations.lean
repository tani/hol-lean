import HOL.Mathlib.Structural

namespace HOL.Mathlib
variable {α β γ : Type}

@[hol_light_simp] theorem prod_rel (r : α → α → Prop) (s : β → β → Prop) :
    Prod.RProd r s = fun a b => r a.1 b.1 ∧ s a.2 b.2 := by
  funext a b
  exact propext ⟨by rintro ⟨h, k⟩; exact ⟨h, k⟩, fun h => .intro h.1 h.2⟩

@[hol_native] theorem wf_prod (r : α → α → Prop) (s : β → β → Prop) :
    WellFounded (fun a b : α × β => r a.1 b.1 ∧ s a.2 b.2) = WellFounded (Prod.RProd r s) :=
  congrArg WellFounded (prod_rel r s).symm

@[hol_native] theorem wf_preimage (r : β → β → Prop) (f : α → β) :
    WellFounded (fun a b => r (f a) (f b)) = WellFounded (InvImage r f) := rfl
@[hol_light_simp] theorem inv_image (r : β → β → Prop) (f : α → β) :
    InvImage r f = fun a b => r (f a) (f b) := rfl

@[hol_light_simp] theorem prod_lex (r : α → α → Prop) (s : β → β → Prop) :
    Prod.Lex r s = fun p q => r p.1 q.1 ∨ p.1 = q.1 ∧ s p.2 q.2 :=
  funext fun _ => funext fun _ => propext Prod.lex_def

-- The fibre type is constant in HOL, but the order on it depends on the first coordinate.
@[hol_native] theorem wf_lex_dependent (r : α → α → Prop) (s : α → β → β → Prop) :
    WellFounded (fun p q : α × β => r p.1 q.1 ∨ p.1 = q.1 ∧ s p.1 p.2 q.2) =
      WellFounded (Sigma.Lex (α := fun _ => β) r s) := by
  apply propext
  apply (Equiv.sigmaEquivProd α β).symm.surjective.wellFounded_iff
  rintro ⟨a, b⟩ ⟨c, d⟩
  rw [Sigma.lex_iff]
  by_cases h : a = c
  · subst c; simp
  · simp [h]
@[hol_light_simp] theorem wf_lex_dependent_hol (r : α → α → Prop) (s : α → β → β → Prop) :
    WellFounded (Sigma.Lex (α := fun _ => β) r s) =
      WellFounded (fun p q : α × β => r p.1 q.1 ∨ p.1 = q.1 ∧ s p.1 p.2 q.2) :=
  (wf_lex_dependent r s).symm

@[hol_native] theorem wf_restrict (r : α → α → Prop) (p : α → Prop) :
    WellFounded (fun x y => p x ∧ p y ∧ r x y) = _root_.Set.WellFoundedOn {x | p x} r := by
  rw [_root_.Set.wellFoundedOn_iff]
  exact congrArg WellFounded (funext fun _ => funext fun _ => propext
    ⟨fun h => ⟨h.2.2, h.1, h.2.1⟩, fun h => ⟨h.2.1, h.2.2, h.1⟩⟩)
@[hol_light_simp] theorem wf_restrict_hol (r : α → α → Prop) (s : _root_.Set α) :
    s.WellFoundedOn r = WellFounded (fun x y => x ∈ s ∧ y ∈ s ∧ r x y) :=
  (wf_restrict r (· ∈ s)).symm

@[hol_native] theorem descending_chain (r : α → α → Prop) :
    (¬∃ f : ℕ → α, ∀ n, r (f (n + 1)) (f n)) =
      IsEmpty { f : ℕ → α // ∀ n, r (f (n + 1)) (f n) } :=
  propext (not_exists.trans (isEmpty_subtype _).symm)
@[hol_light_simp] theorem descending_chain_hol (r : α → α → Prop) :
    IsEmpty { f : ℕ → α // ∀ n, r (f (n + 1)) (f n) } =
      (¬∃ f : ℕ → α, ∀ n, r (f (Nat.succ n)) (f n)) := (descending_chain r).symm

-- A homomorphism out of (ℕ, >), not an embedding: transitivity alone need not
-- make the sequence injective.
@[hol_native] theorem descending_hom (r : α → α → Prop) :
    (¬∃ f : ℕ → α, ∀ i j, i < j → r (f j) (f i)) =
      IsEmpty (((· > ·) : ℕ → ℕ → Prop) →r r) := by
  apply propext
  exact ⟨fun h => ⟨fun f => h ⟨f, fun _ _ hij => f.map_rel hij⟩⟩,
    fun h ⟨f, hf⟩ => h.false ⟨f, fun {_ _} hij => hf _ _ hij⟩⟩
@[hol_light_simp] theorem descending_hom_hol (r : α → α → Prop) :
    IsEmpty (((· > ·) : ℕ → ℕ → Prop) →r r) =
      (¬∃ f : ℕ → α, ∀ i j, i < j → r (f j) (f i)) := (descending_hom r).symm

theorem native_refl (r : α → α → Prop) :
    (∀ x, r x x) = Std.Refl r := propext ⟨fun h => ⟨h⟩, fun h => h.refl⟩
@[hol_light_simp] theorem refl (r : α → α → Prop) :
    Std.Refl r = (∀ x, r x x) := (native_refl r).symm
theorem native_symm (r : α → α → Prop) :
    (∀ x y, r x y → r y x) = Std.Symm r := propext ⟨fun h => ⟨h⟩, fun h => h.symm⟩
@[hol_light_simp] theorem symm (r : α → α → Prop) :
    Std.Symm r = (∀ x y, r x y → r y x) := (native_symm r).symm
theorem native_total (r : α → α → Prop) :
    (∀ x y, r x y ∨ r y x) = Std.Total r := propext ⟨fun h => ⟨h⟩, fun h => h.total⟩
@[hol_light_simp] theorem total (r : α → α → Prop) :
    Std.Total r = (∀ x y, r x y ∨ r y x) := (native_total r).symm
theorem native_subrelation (r s : α → α → Prop) :
    (∀ x y, r x y → s x y) = Subrelation r s := rfl
@[hol_light_simp] theorem subrelation (r s : α → α → Prop) :
    Subrelation r s = (∀ x y, r x y → s x y) := rfl
theorem native_antisymm (r : α → α → Prop) :
    (∀ x y, r x y ∧ r y x → x = y) = Std.Antisymm r :=
  propext ⟨fun h => ⟨fun x y a b => h x y ⟨a, b⟩⟩, fun h x y e => h.antisymm x y e.1 e.2⟩
@[hol_light_simp] theorem antisymm (r : α → α → Prop) :
    Std.Antisymm r = (∀ x y, r x y ∧ r y x → x = y) := (native_antisymm r).symm
theorem native_asymm (r : α → α → Prop) :
    (∀ x y, ¬(r x y ∧ r y x)) = Std.Asymm r :=
  propext ⟨fun h => ⟨fun x y a b => h x y ⟨a, b⟩⟩, fun h x y e => h.asymm x y e.1 e.2⟩
@[hol_light_simp] theorem asymm (r : α → α → Prop) :
    Std.Asymm r = (∀ x y, ¬(r x y ∧ r y x)) := (native_asymm r).symm

@[hol_native] theorem wf_asymm (r : α → α → Prop) :
    (∀ x y, WellFounded r → ¬(r x y ∧ r y x)) = (WellFounded r → Std.Asymm r) := by
  rw [asymm]
  exact propext ⟨fun h w x y => h x y w, fun h x y w => h w x y⟩
@[hol_native] theorem wf_irrefl (r : α → α → Prop) :
    (∀ x, WellFounded r → ¬r x x) = (WellFounded r → Std.Irrefl r) :=
  propext ⟨fun h w => ⟨fun x => h x w⟩, fun h x w => (h w).irrefl x⟩

theorem native_transitive (r : α → α → Prop) :
    (∀ x y z, r x y ∧ r y z → r x z) = IsTrans α r :=
  propext ⟨fun h => ⟨fun x y z h₁ h₂ => h x y z ⟨h₁, h₂⟩⟩, fun h x y z e => h.trans x y z e.1 e.2⟩
@[hol_light_simp] theorem transitive (r : α → α → Prop) :
    IsTrans α r = (∀ x y z, r x y ∧ r y z → r x z) := (native_transitive r).symm
theorem native_irrefl (r : α → α → Prop) :
    (∀ x, ¬ r x x) = Std.Irrefl r := propext ⟨fun h => ⟨h⟩, fun h => h.irrefl⟩
@[hol_light_simp] theorem irrefl (r : α → α → Prop) :
    Std.Irrefl r = (∀ x, ¬ r x x) := (native_irrefl r).symm

-- Bundle laws of a relation parameter, not concrete rewrite lemmas such
-- as REAL_LE_TRANS or LT_REFL, whose arguments must stay applicable.
open Lean Meta in
simproc_decl relationLaw (∀ _, _) := fun e => do
  let b := e.bindingBody!
  let (lemmaName, args) ← if b.isAppOfArity ``Not 1 then
      pure (``native_irrefl, #[b.appArg!.getAppFn])
    else if b.isApp && b.appFn!.isApp && b.appFn!.appFn!.isFVar then
      pure (``native_refl, #[b.getAppFn])
    else if b.isForall then do
      let c := b.bindingBody!
      if c.isAppOfArity ``Or 2 then
        pure (``native_total, #[c.appArg!.getAppFn])
      else if c.isAppOfArity ``Not 1 && c.appArg!.isAppOfArity ``And 2 then
        pure (``native_asymm, #[c.appArg!.appArg!.getAppFn])
      else if c.isForall then do
        let p := c.bindingDomain!
        let q := c.bindingBody!
        if q.isForall then
          pure (``native_transitive, #[q.bindingBody!.getAppFn])
        else if p.isAppOfArity ``And 2 then
          pure (``native_antisymm, #[p.appArg!.getAppFn])
        else if p.getAppFn == q.getAppFn then
          pure (``native_symm, #[p.getAppFn])
        else if p.isApp && p.appFn!.isApp then do
          -- The source of a stepwise implication may be < or ≤, but its
          -- target must be a parameter, not another arithmetic comparison.
          let r := p.appFn!.appFn!
          unless r.isFVar || (!r.hasLooseBVars &&
              (r.isAppOfArity ``LT.lt 2 || r.isAppOfArity ``LE.le 2)) do return .continue
          pure (``native_subrelation, #[r, q.getAppFn])
        else return .continue
      else return .continue
    else return .continue
  unless args.back!.isFVar do return .continue
  let ty := e.bindingDomain!
  let relTy ← mkArrow ty (← mkArrow ty (mkSort .zero))
  for r in args do
    unless (← inferType r) == relTy do return .continue
  let pf := mkAppN (mkApp (mkConst lemmaName) ty) args
  let some (_, lhs, rhs) := (← inferType pf).eq? | return .continue
  unless ← isDefEq lhs e do return .continue
  return .visit { expr := rhs, proof? := some pf }
attribute [hol_native_proc] relationLaw

theorem on_initial_segment (n : ℕ) (f g : ℕ → β) :
    (∀ m < n, f m = g m) = _root_.Set.EqOn f g (_root_.Set.Iio n) := rfl
@[hol_light_simp high] theorem initial_segment (n : ℕ) (f g : ℕ → β) :
    _root_.Set.EqOn f g (_root_.Set.Iio n) = (∀ m < n, f m = g m) := rfl

theorem on_pred_predecessors (r : α → α → Prop) (x : α) (f g : α → Prop) :
    (∀ z, r z x → (f z ↔ g z)) = _root_.Set.EqOn f g {z | r z x} :=
  propext ⟨fun h z hz => propext (h z hz), fun h _ hz => Iff.of_eq (h hz)⟩

theorem on_predecessors (r : α → α → Prop) (x : α) (f g : α → β) :
    (∀ z, r z x → f z = g z) = _root_.Set.EqOn f g {z | r z x} := rfl
@[hol_light_simp] theorem predecessors (r : α → α → Prop) (x : α) (f g : α → β) :
    _root_.Set.EqOn f g {z | r z x} = (∀ z, r z x → f z = g z) := rfl

@[hol_native] theorem fixed_function (H : (α → β) → α → β) (f : α → β) :
    (∀ x, f x = H f x) = Function.IsFixedPt H f :=
  propext ⟨fun h => (funext h).symm, fun h x => (congrFun h x).symm⟩
@[hol_light_simp] theorem fixed_function_hol (H : (α → β) → α → β) (f : α → β) :
    Function.IsFixedPt H f = (∀ x, f x = H f x) := (fixed_function H f).symm

theorem fixed_predicate (H : (α → Prop) → α → Prop) (f : α → Prop) :
    (∀ x, f x ↔ H f x) = Function.IsFixedPt H f :=
  propext ⟨fun h => (funext fun x => propext (h x)).symm, fun h x => Iff.of_eq (congrFun h x).symm⟩

theorem factors_left (f : α → β) (g : α → γ) :
    (∀ x y, g x = g y → f x = f y) = Function.FactorsThrough f g := rfl
@[hol_light_simp] theorem factors_left_hol (f : α → β) (g : α → γ) :
    Function.FactorsThrough f g = (∀ x y, g x = g y → f x = f y) := rfl
theorem factors_right (f : α → γ) (g : β → γ) :
    (∀ x, ∃ y, g y = f x) = (_root_.Set.range f ⊆ _root_.Set.range g) :=
  propext (_root_.Set.range_subset_iff (f := f) (s := _root_.Set.range g)).symm

-- Only factor actual function parameters. Higher-order simp matching can
-- otherwise turn an ordinary theorem ∀ x, ∃ y, ... into range inclusion,
-- or even specialize a premise independent of z to a constant relation.
open Lean Meta in
simproc_decl functionLaws (∀ _, _) := fun e => do
  let body := e.bindingBody!
  let (thm, args) ← if body.isAppOfArity ``Exists 2 && body.appArg!.isLambda then do
      let some (_, a, b) := body.appArg!.bindingBody!.eq? | return .continue
      unless a.isApp && b.isApp do return .continue
      pure (``factors_right, #[b.appFn!, a.appFn!])
    else if body.isAppOfArity ``Iff 2 then do
      let a := body.appFn!.appArg!
      let b := body.appArg!
      unless a.isApp && b.isApp && b.appFn!.isApp do return .continue
      pure (``fixed_predicate, #[b.appFn!.appFn!, a.appFn!])
    else if body.isForall && (body.bindingBody!.isAppOf ``Eq || body.bindingBody!.isAppOf ``Iff) then do
      let p := body.bindingDomain!
      let q := body.bindingBody!
      let a := q.appFn!.appArg!
      let b := q.appArg!
      unless p.isApp && p.appFn!.isApp && p.appFn!.appArg! == mkBVar 0 &&
          a.isApp && b.isApp do return .continue
      if p.isAppOfArity ``LT.lt 4 && e.bindingDomain!.isConstOf ``Nat then
        pure (``on_initial_segment, #[p.appArg!, a.appFn!, b.appFn!])
      else
        let thm := if q.isAppOf ``Iff then ``on_pred_predecessors else ``on_predecessors
        pure (thm, #[p.appFn!.appFn!, p.appArg!, a.appFn!, b.appFn!])
    else if body.isForall && body.bindingBody!.isForall then do
      let some (_, a, _) := body.bindingBody!.bindingDomain!.eq? | return .continue
      let some (_, b, _) := body.bindingBody!.bindingBody!.eq? | return .continue
      unless a.isApp && b.isApp do return .continue
      pure (``factors_left, #[b.appFn!, a.appFn!])
    else return .continue
  unless args.all (·.isFVar) do return .continue
  let some pf ← (observing? (mkAppM thm args) : MetaM (Option Expr)) | return .continue
  let some (_, lhs, rhs) := (← inferType pf).eq? | return .continue
  unless ← isDefEq lhs e do return .continue
  return .visit { expr := rhs, proof? := some pf }
attribute [hol_native_proc] functionLaws

end HOL.Mathlib
