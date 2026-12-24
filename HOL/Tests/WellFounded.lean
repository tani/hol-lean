import HOL

namespace RecursionIntegration
open HOL.Native
variable {α β : Type} [Nonempty α] [Nonempty β]

example (r : α → α → Prop) (s : β → β → Prop) (hr : WellFounded r) (hs : WellFounded s) :
    WellFounded (Prod.Lex r s) := WF_LEX r s ⟨hr, hs⟩
example (m : α → ℕ) : WellFounded (measure m).rel := WF_MEASURE m
example (m : α → ℕ) : WellFounded (measure m).rel := by hol_light "MATCH_ACCEPT_TAC WF_MEASURE"
example (r : α → α → Prop) (h : WellFounded r) (P : α → Prop)
    (step : ∀ x, (∀ y, r y x → P y) → P x) : ∀ x, P x := (WF_IND r).mp h P step

-- The function produced by WellFounded.fix satisfies the total HOL recursion equation.
example (r : α → α → Prop) (h : WellFounded r) (H : (α → β) → α → β)
    (step : ∀ f g x, (∀ y, r y x → f y = g y) → H f x = H g x) :
    ∃ f, ∀ x, f x = H f x := ⟨_, HOL.Mathlib.fix_eq h H step⟩
open Classical in
example (P : ℕ → Prop) (h : ∃ i, P i) (n : ℕ) : Nat.find h ≤ n ↔ ∃ i ≤ n, P i := MINIMAL_LE P n h
example (P : ℕ → Prop) [DecidablePred P] (n : ℕ) (hn : P n) :
    Nat.find (show ∃ i, P i from ⟨n, hn⟩) ≤ n := by
  hol_light "MATCH_MP_TAC MINIMAL_UBOUND THEN ASM_REWRITE_TAC[]" using hn
open Classical in
example (P : ℕ → Prop) (n : ℕ) (h : P n) : Nat.find (show ∃ i, P i from ⟨n, h⟩) ≤ n :=
  MINIMAL_UBOUND P n h
open Classical in
example (P Q : ℕ → Prop) (h : (∃ i, P i) ∧ ∀ i, P i → Q i) :
    Nat.find (h.1.imp h.2) ≤ Nat.find h.1 := MINIMAL_MONO P Q h
example (r : α → α → Prop) (s : β → β → Prop) :
    WellFounded r ∧ WellFounded s → WellFounded (Prod.RProd r s) := WF_POINTWISE r s
example (r : β → β → Prop) (f : α → β) :
    WellFounded r → WellFounded (InvImage r f) := WF_MEASURE_GEN r f
example (r : α → α → Prop) (hr : Std.Irrefl r) (ht : IsTrans α r)
    (hf : ∀ x, {y | r y x}.Finite) : WellFounded r := WF_FINITE r ⟨hr, ht, hf⟩
example (r : α → α → Prop) (wf : WellFounded r) (H : (α → β) → α → β)
    (h : ∀ f g x, Set.EqOn f g {z | r z x} → H f x = H g x) :
    ∃! f, Function.IsFixedPt H f := WF_EREC r wf H h
example (r : α → α → Prop) (wf : WellFounded r) (H : (α → β) → α → β)
    (h : ∀ f g x, Set.EqOn f g {z | r z x} → H f x = H g x) :
    ∃ f, Function.IsFixedPt H f := WF_REC r wf H h

example (r : α → α → Prop) (s : α → β → β → Prop) (hr : WellFounded r)
    (hs : ∀ a, WellFounded (s a)) : WellFounded (Sigma.Lex (α := fun _ => β) r s) :=
  WF_LEX_DEPENDENT r s ⟨hr, hs⟩
example (r : α → α → Prop) (s : α → β → β → Prop) :
    (WellFounded r ∧ ∀ a, WellFounded (s a)) → WellFounded (Sigma.Lex (α := fun _ => β) r s) := by
  hol_light "MATCH_ACCEPT_TAC (REWRITE_RULE[LAMBDA_PAIR] WF_LEX_DEPENDENT)"
example (r : α → α → Prop) (s : β → β → Prop) :
    WellFounded r ∧ WellFounded s → WellFounded (Prod.Lex r s) := by
  hol_light "MATCH_ACCEPT_TAC (REWRITE_RULE[LAMBDA_PAIR] WF_LEX)"
example (r s : α → α → Prop) (h : Subrelation r s) (hs : WellFounded s) : WellFounded r :=
  WF_SUBSET r s ⟨h, hs⟩
example (r : α → α → Prop) (s : Set α) (h : WellFounded r) : s.WellFoundedOn r :=
  WF_RESTRICT r (· ∈ s) h
example (r : α → α → Prop) (s : Set α) : WellFounded r → s.WellFoundedOn r := by
  hol_light "MATCH_ACCEPT_TAC WF_RESTRICT"

example (P : ℕ → Prop) : (∃ n, P n) ↔ ∃ n, IsLeast {i | P i} n := num_WOP P
example (P : ℕ → Prop) : (∃ n, P n) ↔ ∃ n, IsLeast {i | P i} n := by
  hol_light "MATCH_ACCEPT_TAC num_WOP"
example (P : ℕ → Prop) :
    {i | P i}.Nonempty ∧ BddAbove {i | P i} ↔ ∃ n, IsGreatest {i | P i} n := num_MAX P
example (P : ℕ → Prop) :
    {i | P i}.Nonempty ∧ BddAbove {i | P i} ↔ ∃ n, IsGreatest {i | P i} n := by
  hol_light "MATCH_ACCEPT_TAC num_MAX"
open Classical in
example (P : ℕ → Prop) :
    (∃ n, P n) ↔ ∃ h : ∃ n, P n, IsLeast {i | P i} (Nat.find h) := MINIMAL P
open Classical in
example (P : ℕ → Prop) (n : ℕ) (h : IsLeast {i | P i} n) :
    Nat.find (show ∃ i, P i from ⟨n, h.1⟩) = n := MINIMAL_UNIQUE P n h

-- The next index must be related to the current one, not conversely.
example (r : α → α → Prop) : WellFounded r ↔ IsEmpty {f : ℕ → α // ∀ n, r (f (n + 1)) (f n)} :=
  WF_DCHAIN r
example (r : α → α → Prop) : WellFounded r ↔ IsEmpty {f : ℕ → α // ∀ n, r (f (n + 1)) (f n)} := by
  hol_light "MATCH_ACCEPT_TAC WF_DCHAIN"
example (r : α → α → Prop) (ht : IsTrans α r) :
    WellFounded r ↔ IsEmpty (((· > ·) : ℕ → ℕ → Prop) →r r) := WF_DHAIN_TRANSITIVE r ht
example (r : α → α → Prop) :
    IsTrans α r → (WellFounded r ↔ IsEmpty (((· > ·) : ℕ → ℕ → Prop) →r r)) := by
  hol_light "MATCH_ACCEPT_TAC WF_DHAIN_TRANSITIVE"

example (r : α → α → Prop) (h : WellFounded r) : Std.Asymm r := WF_ANTISYM r h
example (r : α → α → Prop) (h : WellFounded r) : Std.Irrefl r := WF_REFL r h
example (r : α → α → Prop) : WellFounded r → Std.Asymm r := by
  hol_light "MESON_TAC[WF_ANTISYM]"
example (r : α → α → Prop) : Std.Asymm r → Std.Antisymm r := by hol_light "MESON_TAC[]"
open Classical in
example (r : α → α → Prop) (ha : Std.Antisymm r) (ht : IsTrans α r) (s : Set α) (hs : s.Finite) :
    ∃ f : ℕ → α, s = ↑((Finset.Icc 1 s.ncard).image f) := by
  obtain ⟨f, he, -⟩ := TOPOLOGICAL_SORT r ⟨ha, ht⟩ s.ncard s ⟨hs, rfl⟩
  exact ⟨f, he⟩
example (r p : α → α → Prop) (hs : Std.Symm p) (ht : Std.Total r) (h : Subrelation r p) :
    ∀ x y, p x y := WLOG_RELATION r p ⟨hs, ht, h⟩
example (r p : α → α → Prop) : Std.Symm p ∧ Std.Total r ∧ Subrelation r p → ∀ x y, p x y := by
  hol_light "MATCH_ACCEPT_TAC WLOG_RELATION"
example (r : ℕ → ℕ → Prop) (hr : Std.Refl r) (ht : IsTrans ℕ r) :
    Subrelation (· ≤ ·) r ↔ ∀ n, r n (n + 1) := TRANSITIVE_STEPWISE_LE_EQ r ⟨hr, ht⟩
example (r : ℕ → ℕ → Prop) :
    Std.Refl r ∧ IsTrans ℕ r → (Subrelation (· ≤ ·) r ↔ ∀ n, r n (n + 1)) := by
  hol_light "REWRITE_TAC[GSYM ADD1] THEN MATCH_ACCEPT_TAC TRANSITIVE_STEPWISE_LE_EQ"
example (r : ℕ → ℕ → Prop) (ht : IsTrans ℕ r) (h : ∀ n, r n (n + 1)) :
    Subrelation (· < ·) r := TRANSITIVE_STEPWISE_LT r ⟨ht, h⟩

-- Concrete order laws and logical implications remain applicable pointwise.
example (m n : ℕ) : m ≤ n ∨ n ≤ m := LE_CASES m n
example (m n : ℕ) : ¬(m < n ∧ n < m) := LT_ANTISYM m n
example (m n : ℕ) : m < n → m ≤ n := LT_IMP_LE m n
example (p q r : Prop) : (p ∧ q → r) ↔ (p → q → r) := IMP_CONJ p q r

example (H : (ℕ → α) → ℕ → α) :
    (∀ f g n, Set.EqOn f g (Set.Iio n) → H f n = H g n) → ∃ f, Function.IsFixedPt H f := WF_REC_num H
example (H : (ℕ → α) → ℕ → α) :
    (∀ f g n, Set.EqOn f g (Set.Iio n) → H f n = H g n) → ∃ f, Function.IsFixedPt H f := by
  hol_light "MATCH_ACCEPT_TAC WF_REC_num"
example (r : α → α → Prop) :
    (∀ H : (α → Prop) → α → Prop,
      (∀ f g x, Set.EqOn f g {z | r z x} → (H f x ↔ H g x)) →
      ∀ f g, Function.IsFixedPt H f ∧ Function.IsFixedPt H g → f = g) → WellFounded r :=
  WF_UREC_WF r
end RecursionIntegration
