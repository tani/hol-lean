import HOL

namespace StructuralIntegration
open HOL.Native Classical
variable {α β : Type} [Nonempty α] [Nonempty β]

example (a : α) : ∃! x, x = a := EXISTS_UNIQUE_REFL a
example (a : α) : ∃! x, x = a := by hol_light "MATCH_ACCEPT_TAC EXISTS_UNIQUE_REFL"
example (n : ℕ) : Nat.bit false (n + 1) = Nat.bit false n + 1 + 1 := BIT0_DEF.2 n
example (p : Prop) (n : ℕ) : ((Nat.bit (decide p) n).bodd = true ↔ p) ∧
    (Nat.bit (decide p) n).div2 = n := NUMSUM_DEST p n
example (x : α) : (Sum.inl x : α ⊕ β).getLeft rfl = x := OUTL (B := β) x
example (y : β) : (Sum.inr y : α ⊕ β).getRight rfl = y := OUTR (A := α) y

example (f : α → β) : Function.Injective f ↔ ∃ g, Function.LeftInverse g f :=
  INJECTIVE_LEFT_INVERSE f
example (f : α → β) : Function.Surjective f ↔ ∃ g, Function.RightInverse g f :=
  SURJECTIVE_RIGHT_INVERSE f
example (f : α → β) : Function.Bijective f ↔ ∃ g, Function.RightInverse g f ∧ Function.LeftInverse g f :=
  BIJECTIVE_LEFT_RIGHT_INVERSE f
example (f : α → β) : Function.Injective f ↔ ∃ g, Function.LeftInverse g f := by
  hol_light "MATCH_ACCEPT_TAC INJECTIVE_LEFT_INVERSE"
example (s : Set ℕ) : s.Infinite ↔ ∃ f : ℕ → ℕ, StrictMono f ∧ Set.range f = s :=
  INFINITE_ENUMERATE_EQ s
example (f : α → β) (s : Set α) : Set.InjOn f s ↔ ∃ g, Set.LeftInvOn g f s :=
  INJECTIVE_ON_LEFT_INVERSE f s
example (f : α → β) (s : Set α) : Set.InjOn f s ↔ ∃ g, Set.LeftInvOn g f s := by
  hol_light "MATCH_ACCEPT_TAC (REWRITE_RULE[IN] INJECTIVE_ON_LEFT_INVERSE)"
example (f : α → β) (s : Set α) (t : Set β) : Set.MapsTo f s t →
    (Set.InjOn f s ∧ Set.SurjOn f s t ↔ ∃ g, Set.MapsTo g t s ∧ Set.RightInvOn g f t ∧ Set.LeftInvOn g f s) :=
  BIJECTIVE_ON_LEFT_RIGHT_INVERSE f s t
example (a : α) (s t : Set α) : insert a s ∪ t = if a ∈ t then s ∪ t else insert a (s ∪ t) :=
  INSERT_UNION a s t
example (s : Set α) : s.Nonempty → (Classical.epsilon fun x => x ∈ s) ∈ s := CHOICE_DEF s

example (k : Set α) (s t : α → Set β) :
    {z : α × β | z.1 ∈ k ∧ z.2 ∈ s z.1} = {z | z.1 ∈ k ∧ z.2 ∈ t z.1} ↔ Set.EqOn s t k :=
  DISJOINT_UNION_EQ k s t

example (r : α → α → Prop) (p : (α → β) → ℕ → Prop) (s t : ℕ → α)
    (h : ∀ f a, p f a → r (t a) (s a)) (f g : α → β) (a : ℕ)
    (hp : p f a ∧ p g a ∧ Set.EqOn f g {z | r z (s a)}) : f (t a) = g (t a) :=
  ADMISSIBLE_BASE r p s t h f g a hp

example (n : ℕ) : Finite α ∧ Nat.card α = n → max (Nat.card α) 1 = n := DIMINDEX_UNIQUE n
example (n m : ℕ) [NeZero n] :
    Finite α ∧ Nat.card α = m → Finite (Fin n → α) ∧ Nat.card (Fin n → α) = m ^ n :=
  HAS_SIZE_CART_UNIV m

example (x y : ℕ) :
    (2 ^ x * Nat.bit true y).factorization 2 = x ∧
    (2 ^ x * Nat.bit true y / 2 ^ (2 ^ x * Nat.bit true y).factorization 2).div2 = y :=
  NUMPAIR_DEST x y
example (z : ℝ) (i : ℤ) : z ^ i = if 0 ≤ i then z ^ i.natAbs else (z ^ i.natAbs)⁻¹ :=
  real_zpow z i
example (f : α → β) (g : α → ℕ) : Function.FactorsThrough f g ↔ ∃ h, f = h ∘ g :=
  FUNCTION_FACTORS_LEFT f g
example (f : α → ℕ) (g : β → ℕ) : Set.range f ⊆ Set.range g ↔ ∃ h, f = g ∘ h :=
  FUNCTION_FACTORS_RIGHT f g
example (x : α) (y : β) :
    (x, y) = Function.invFun (fun p => Function.curry (fun q => q = p))
      (Function.curry (fun p => p = (x, y))) := COMMA_DEF x y

open HOL.Mathlib.Individuals

section
local notation "chosenStep" A:max =>
  (Classical.epsilon fun f : A → A => Function.Injective f ∧ ¬Function.Surjective f)
local notation "chosenPoint" f:max => (Classical.epsilon fun z => z ∉ Set.range f)

example : Infinite α ↔ ∃ f : α ↪ α, ¬Function.Surjective f := INFINITY_AX
example [Infinite α] (z : α) : ∃ f : α ↪ α, Set.range f = {z}ᶜ := IND_SUC_0_EXISTS z
example [Infinite α] : Function.Injective (chosenStep α) ∧
    chosenPoint (chosenStep α) ∉ Set.range (chosenStep α) := IND_SUC_SPEC
example [Infinite α] : Function.Injective (chosenStep α) := IND_SUC_INJ
example [Infinite α] : chosenPoint (chosenStep α) ∉ Set.range (chosenStep α) := IND_SUC_0

example : ∀ {A : Type}, Infinite A ↔ ∃ f : A ↪ A, ¬Function.Surjective f := by
  hol_light "MESON_TAC[INFINITY_AX; ONE_ONE; ONTO]"
example : ∀ {A : Type} [Infinite A] (z : A), ∃ f : A ↪ A, Set.range f = {z}ᶜ := by
  hol_light "MATCH_ACCEPT_TAC IND_SUC_0_EXISTS"
example : ∀ {A : Type} [Infinite A], Function.Injective (chosenStep A) ∧
    chosenPoint (chosenStep A) ∉ Set.range (chosenStep A) := by
  hol_light "MATCH_ACCEPT_TAC IND_SUC_SPEC"
example : ∀ {A : Type} [Infinite A], Function.Injective (chosenStep A) := by
  hol_light "MATCH_ACCEPT_TAC IND_SUC_INJ"
example : ∀ {A : Type} [Infinite A], chosenPoint (chosenStep A) ∉ Set.range (chosenStep A) := by
  hol_light "MATCH_ACCEPT_TAC IND_SUC_0"

-- Specializing the two choices recovers the constants, not just a pair
-- satisfying the same specification.
example : HOL.Export.Num.IND_SUC = chosenStep HOL.Export.Individual := step_eq_choice
example : HOL.Export.Num.IND_0 = chosenPoint (chosenStep HOL.Export.Individual) := origin_eq_choice
example : Function.Injective step ∧ origin.val ∉ Set.range step := by
  have := individual_infinite
  rw [origin_eq_choice, step_eq_choice]
  exact IND_SUC_SPEC
end

-- The set laws transport even to orbits with repetitions.
section
variable (g : α → α) (w : α)
local notation "points" => Set.range (fun n => g^[n] w)

example : w ∈ points ∧ Set.MapsTo g points points := NUM_REP_RULES g w
example (s : Set α) : w ∈ s ∧ Set.MapsTo g s s → points ⊆ s := NUM_REP_INDUCT g w s
example : points = insert w (g '' points) := NUM_REP_CASES g w
example : ∀ {A : Type} (f : A → A) (z : A),
    Set.range (fun n => f^[n] z) = insert z (f '' Set.range (fun n => f^[n] z)) := by
  hol_light "MATCH_ACCEPT_TAC NUM_REP_CASES"
end

section
variable (f : α ↪ α) (z : α) (hz : z ∉ Set.range f)
local notation "point" => (fun n : ℕ => f^[n] z)

example : Function.LeftInverse (Function.invFun point) point := num_tydef_1 f z hz
example (x : α) : x ∈ Set.range point ↔ Function.IsFixedPt (point ∘ Function.invFun point) x :=
  num_tydef_2 f z hz x
example : 0 = Function.invFun point z := ZERO_DEF f z hz
example (n : ℕ) : n + 1 = Function.invFun point (f (point n)) := SUC_DEF f z hz n
example (n : ℕ) : (Orbit.equiv hz (n + 1)).val = f (Orbit.equiv hz n).val := Orbit.equiv_succ hz n
example (x : α) (hx : x ∈ Set.range point) :
    Orbit.lift f z Bool.not true (f x) = !Orbit.lift f z Bool.not true x :=
  Orbit.lift_step hz Bool.not true hx
example : ∀ {A : Type} (e : A ↪ A) (a : A), a ∉ Set.range e →
    Function.LeftInverse (Function.invFun (fun n => e^[n] a)) (fun n => e^[n] a) := by
  hol_light "REWRITE_TAC[num_tydef_1]"
end

-- Three has a predecessor under (+2), but not in the orbit of zero.
example :
    let f : ℕ ↪ ℕ := ⟨(· + 2), fun _ _ h => Nat.add_right_cancel h⟩
    let p := fun n => f^[n] 0
    ¬Function.IsFixedPt (p ∘ Function.invFun p) 3 := by
  intro f p
  have hz : 0 ∉ Set.range f := by rintro ⟨n, hn⟩; change n + 2 = 0 at hn; omega
  apply mt (num_tydef_2 f 0 hz 3).mpr
  have h := NUM_REP_INDUCT f 0 {n | n ≠ 1 ∧ n ≠ 3} (by
    refine ⟨by decide, ?_⟩
    rintro n ⟨hn, _⟩
    change n + 2 ≠ 1 ∧ n + 2 ≠ 3
    omega)
  exact fun hx => (h hx).2 rfl

open HOL.Export (Individual)
local notation "orbitFn" => (fun n : ℕ => step^[n] origin.val)
local notation "orbitSet" => Set.range orbitFn

example : Infinite Individual := individual_infinite
example : ∃ f : Individual ↪ Individual, ¬Function.Surjective f := exists_embedding
example : Function.Injective step ∧ origin.val ∉ Set.range step := step_spec
example : Function.Injective step := step_injective
example : origin.val ∉ Set.range step := step_misses_origin

example : origin.val ∈ orbitSet ∧ Set.MapsTo step orbitSet orbitSet := orbit_rules
example (s : Set Individual) (h : origin.val ∈ s) (hs : Set.MapsTo step s s) :
    orbitSet ⊆ s := orbit_subset s ⟨h, hs⟩
example : orbitSet = insert origin.val (step '' orbitSet) := orbit_eq_insert
example (n : ℕ) : (orbitEquiv (n + 1)).val = step (orbitEquiv n).val := orbit_succ n
example : Function.LeftInverse (Function.invFun orbitFn) orbitFn := orbit_invFun_left
example (x : Individual) :
    x ∈ orbitSet ↔ Function.IsFixedPt (orbitFn ∘ Function.invFun orbitFn) x := mem_orbit_iff_fixed x
example (x : Individual) (hx : x ∉ orbitSet) :
    orbitFn (Function.invFun orbitFn x) ≠ x := mt (mem_orbit_iff_fixed x).mpr hx
example : 0 = Function.invFun orbitFn origin.val := orbit_zero_index
example (n : ℕ) : n + 1 = Function.invFun orbitFn (step (orbitFn n)) := orbit_succ_index n
example (x : Individual) (hx : x ∉ orbitSet) :
    HOL.Export.Num.mk_num x = Classical.choice (inferInstance : Nonempty ℕ) := by
  rw [HOL.Mathlib.mk_inv, HOL.Mathlib.dest_iterate, native_step, native_origin]
  exact inverse_off_orbit hx

example : Infinite Individual := by
  hol_light "MESON_TAC[INFINITY_AX; ONE_ONE; ONTO]"
example : ∃ f : Individual ↪ Individual, ¬Function.Surjective f := by
  hol_light "MATCH_ACCEPT_TAC IND_SUC_0_EXISTS"
example : Function.Injective step ∧ origin.val ∉ Set.range step := by
  hol_light "MATCH_ACCEPT_TAC IND_SUC_SPEC"
example : origin.val ∈ orbitSet ∧ Set.MapsTo step orbitSet orbitSet := by
  hol_light "MATCH_ACCEPT_TAC NUM_REP_RULES"
example : ∀ s : Set Individual, origin.val ∈ s ∧ Set.MapsTo step s s → orbitSet ⊆ s := by
  hol_light "MATCH_ACCEPT_TAC NUM_REP_INDUCT"
example : orbitSet = insert origin.val (step '' orbitSet) := by
  hol_light "MATCH_ACCEPT_TAC NUM_REP_CASES"
example : Function.LeftInverse (Function.invFun orbitFn) orbitFn := by
  hol_light "REWRITE_TAC[num_tydef_1]"
example (x : Individual) :
    x ∈ orbitSet ↔ Function.IsFixedPt (orbitFn ∘ Function.invFun orbitFn) x := by
  hol_light "REWRITE_TAC[num_tydef_2]"
example : 0 = Function.invFun orbitFn origin.val := by
  hol_light "REWRITE_TAC[NUMERAL; ZERO_DEF]"
example (n : ℕ) : n + 1 = Function.invFun orbitFn (step (orbitFn n)) := by
  hol_light "REWRITE_TAC[GSYM ADD1; SUC_DEF]"
-- The orbit index is a HOL num but the arguments of the injection are ind.
example (n : ℕ) : Function.invFun (fun i => step^[i] origin.val) (step^[n] origin.val) = n := by
  hol_light "REWRITE_TAC[num_tydef_1]"
example (x y : Individual) : step x = step y ↔ x = y := by
  hol_light "MATCH_ACCEPT_TAC IND_SUC_INJ"
example (n : ℕ) : step (step^[n] origin.val) ≠ origin.val := by
  hol_light "REWRITE_TAC[IND_SUC_0]"
end StructuralIntegration
