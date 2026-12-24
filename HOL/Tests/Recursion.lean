import HOL

namespace CasewiseIntegration
open HOL.Native Classical
variable {α β γ σ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty σ]

private noncomputable def firstMatch (cs : List ((σ → α) × (γ → σ → β))) (f : γ) (x : α) :=
  (cs.findSome? fun c => if x ∈ Set.range c.1 then some (c.2 f (Function.invFun c.1 x))
    else none).getD (epsilon fun _ => True)

section
variable (c : (σ → α) × (γ → σ → β)) (cs : List ((σ → α) × (γ → σ → β))) (f : γ) (x : α)

example : firstMatch (c :: cs) f x =
    if x ∈ Set.range c.1 then c.2 f (Function.invFun c.1 x) else firstMatch cs f x :=
  (CASEWISE_DEF f c cs x).2
example : firstMatch (c :: cs) f x =
    if x ∈ Set.range c.1 then c.2 f (Function.invFun c.1 x) else firstMatch cs f x := by
  unfold firstMatch
  hol_light "REWRITE_TAC[CASEWISE_DEF]"

-- The first clause misses; the two overlapping clauses disagree on every
-- witness. No assumption about which Bool is chosen is needed.
example : HOL.Const.CASEWISE
    [(fun _ : Bool => 0, fun _ : Unit => id), (fun _ => 1, fun _ => id),
     (fun _ => 1, fun _ => Bool.not)] () 1 = Function.invFun (fun _ : Bool => 1) 1 := by
  rw [HOL.Mathlib.native_casewise]
  simp

example (h : ∀ d ∈ cs, x ∉ Set.range d.1) : firstMatch cs f x = epsilon (fun _ => True) := by
  rcases CASEWISE_CASES cs f x with ⟨s, t, a, hc, ha, _⟩ | ⟨_, e⟩
  · exact (h (s, t) hc ⟨a, ha⟩).elim
  · exact e
example (h : ∀ d ∈ cs, x ∉ Set.range d.1) : firstMatch cs f x = epsilon (fun _ => True) := by
  unfold firstMatch
  hol_light "ASM_MESON_TAC[CASEWISE_CASES]" using h

example (agree : ∀ s t u v a b, (s, t) ∈ cs ∧ (u, v) ∈ cs ∧ s a = u b → t f a = v f b)
    (hc : c ∈ cs) (a : σ) : firstMatch cs f (c.1 a) = c.2 f a := CASEWISE_WORKS cs f agree c hc a
end

section
variable (r : α → α → Prop) (cs : List ((σ → α) × ((α → β) → σ → β)))

-- Non-tail recursive calls may inspect any predecessor, and need not
-- give consistent results on different clauses to get a first-match fixpoint.
example (wf : WellFounded r)
    (locality : ∀ c ∈ cs, ∀ f g a, Set.EqOn f g {z | r z (c.1 a)} → c.2 f a = c.2 g a) :
    ∃ f, Function.IsFixedPt (fun f x => firstMatch cs f x) f := by
  refine WF_REC_CASES r cs ⟨wf, fun c hc => ⟨fun _ _ => False, fun _ => c.1, c.2, ?_, ?_, ?_⟩⟩
  · exact fun _ _ h => h.elim
  · exact fun f g a h => ⟨Iff.rfl, rfl, locality c hc f g a h⟩
  · simp

private def certificate (c : (σ → α) × ((α → β) → σ → β)) : Prop :=
  ∃ (P : (α → β) → σ → Prop) (G : (α → β) → σ → α) (H : (α → β) → σ → β),
    (∀ f a, P f a → {y | r y (G f a)} ⊆ {y | r y (c.1 a)}) ∧
    (∀ f g a, Set.EqOn f g {z | r z (c.1 a)} →
      (P f a ↔ P g a) ∧ G f a = G g a ∧ H f a = H g a) ∧
    ∀ f a, c.2 f a = if P f a then f (G f a) else H f a

example : WellFounded r ∧ (∀ c ∈ cs, certificate r c) →
    ∃ f, Function.IsFixedPt (fun f x => firstMatch cs f x) f := WF_REC_CASES' r cs
example : WellFounded r ∧ (∀ c ∈ cs, certificate r c) →
    ∃ f, Function.IsFixedPt (fun f x => firstMatch cs f x) f := by
  unfold certificate firstMatch
  hol_light "MATCH_ACCEPT_TAC (REWRITE_RULE[LAMBDA_PAIR; GSYM ALL_MEM] WF_REC_CASES)"

-- Factoring through each pattern also handles non-injective patterns.
example (wf : WellFounded r) (cert : ∀ c ∈ cs, certificate r c)
    (self : ∀ c ∈ cs, ∀ f, Function.FactorsThrough (c.2 f) c.1)
    (cross : cs.Pairwise fun c d => ∀ f a b, c.1 a = d.1 b → c.2 f a = d.2 f b) :
    ∃ f, ∀ c ∈ cs, ∀ a, f (c.1 a) = c.2 f a :=
  RECURSION_CASEWISE_PAIRWISE cs ⟨⟨r, wf, cert⟩, self, cross⟩

example (p : (α → β) → σ → Prop) (s : σ → α) (t : (α → β) → σ → α)
    (locality : ∀ f g a, p f a ∧ p g a ∧ Set.EqOn f g {z | r z (s a)} → t f a = t g a)
    (sub : ∀ f a, p f a → {z | r z (t f a)} ⊆ {z | r z (s a)})
    (guard : ∀ f g a, Set.EqOn f g {z | r z (s a)} → (p f a ↔ p g a)) :
    ∃ (P : (α → β) → σ → Prop) (G : (α → β) → σ → α) (H : (α → β) → σ → β),
      (∀ f a, P f a → {y | r y (G f a)} ⊆ {y | r y (s a)}) ∧
      (∀ f g a, Set.EqOn f g {z | r z (s a)} →
        (P f a ↔ P g a) ∧ G f a = G g a ∧ H f a = H g a) ∧
      ∀ f, Set.EqOn (fun a => f (t f a)) (fun a => if P f a then f (G f a) else H f a)
        {a | p f a} := SUPERADMISSIBLE_TAIL r p s t ⟨locality, sub⟩ guard
end
end CasewiseIntegration
