import HOL.Mathlib.Coding

namespace HOL.Mathlib.RecCoding
open Classical

-- The specification chooses entire families, not an arbitrary pair at
-- zero. Constrain them exactly on the image of the positive pairing.
private abbrev Tag := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

noncomputable def zeroCode : ℕ × ℕ :=
  ((epsilon fun f : Tag → ℕ → ℕ => ∀ t (n : ℕ+), f t n = (numPairEquiv.symm n).1) (tag% "NUMFST") 0,
   (epsilon fun g : Tag → ℕ → ℕ => ∀ t (n : ℕ+), g t n = (numPairEquiv.symm n).2) (tag% "NUMSND") 0)

private theorem projections (f g : ℕ → ℕ) :
    (∀ x y, f (Const.NUMPAIR x y) = x ∧ g (Const.NUMPAIR x y) = y) ↔
      (∀ n : ℕ+, f n = (numPairEquiv.symm n).1) ∧ (∀ n : ℕ+, g n = (numPairEquiv.symm n).2) := by
  rw [← forall_and, numPairEquiv.surjective.forall]
  simp only [Equiv.symm_apply_apply, Prod.forall]
  rfl

private theorem fst_spec (f : ℕ → ℕ) :
    (∃ g : ℕ → ℕ, ∀ x y, f (Const.NUMPAIR x y) = x ∧ g (Const.NUMPAIR x y) = y) ↔
      ∀ n : ℕ+, f n = (numPairEquiv.symm n).1 := by
  simp only [projections]
  exact ⟨fun ⟨_, hf, _⟩ => hf, fun hf => ⟨fun n => (n / 2 ^ n.factorization 2).div2, hf, fun _ => rfl⟩⟩

private theorem snd_spec (g : ℕ → ℕ) :
    (∀ x y, Const.NUMFST (Const.NUMPAIR x y) = x ∧ g (Const.NUMPAIR x y) = y) ↔
      ∀ n : ℕ+, g n = (numPairEquiv.symm n).2 := by
  rw [projections]
  exact and_iff_right (fun n => numfst n n.ne_zero)

theorem zeroCode_spec : (Const.NUMFST 0, Const.NUMSND 0) = zeroCode := by
  apply Prod.ext
  · simp only [Const.NUMFST, Export.All, fst_spec, zeroCode]
    rfl
  · simp only [Const.NUMSND, Export.All, snd_spec, zeroCode]
    rfl

@[hol_native_final] theorem fst (n : ℕ) :
    Const.NUMFST n = Function.update (fun m : ℕ => m.factorization 2) 0 zeroCode.1 n := by
  by_cases hn : n = 0
  · rw [hn, Function.update_self, ← zeroCode_spec]
  · rw [Function.update_of_ne hn, numfst n hn]

@[hol_native_final] theorem snd (n : ℕ) :
    Const.NUMSND n = Function.update (fun m : ℕ => (m / 2 ^ m.factorization 2).div2) 0 zeroCode.2 n := by
  by_cases hn : n = 0
  · rw [hn, Function.update_self, ← zeroCode_spec]
  · rw [Function.update_of_ne hn, numsnd n hn]

variable {α : Type} [Nonempty α]

@[hol_native_final] theorem label (a : α) :
    Const.INJA a = Function.const ℕ (fun x => x ∈ ({a} : _root_.Set α)) := rfl

@[hol_native_final] theorem tag (c : ℕ) :
    (Const.INJN c : ℕ → α → Prop) = fun n => Function.const α (n = c) := rfl

theorem children_update {β : Type*} (f : ℕ → ℕ → β) :
    Function.uncurry f ∘ Function.update
      (fun n : ℕ => (n.factorization 2, (n / 2 ^ n.factorization 2).div2)) 0 zeroCode =
    fun n => f (Function.update (fun m : ℕ => m.factorization 2) 0 zeroCode.1 n)
      (Function.update (fun m : ℕ => (m / 2 ^ m.factorization 2).div2) 0 zeroCode.2 n) := by
  funext n
  by_cases hn : n = 0
  · simp only [hn, Function.comp_apply, Function.update_self]; rfl
  · simp only [Function.comp_apply, Function.update_of_ne hn]; rfl

@[hol_native_final] theorem children (f : ℕ → ℕ → α → Prop) :
    Const.INJF f = Function.uncurry f ∘ Function.update
      (fun n : ℕ => (n.factorization 2, (n / 2 ^ n.factorization 2).div2)) 0 zeroCode := by
  rw [children_update]
  funext n
  rw [← fst, ← snd]
  rfl

/-- Restricting the encoding to positive arguments loses no information. -/
def positiveEquiv (β : Type*) : (ℕ → ℕ → β) ≃ (ℕ+ → β) :=
  (Equiv.curry ℕ ℕ β).symm.trans (numPairEquiv.arrowCongr (Equiv.refl β))

theorem children_pos (r : ℕ → ℕ → α → Prop) (n : ℕ+) :
    Const.INJF r n = positiveEquiv _ r n := by
  rw [children, Function.comp_apply, Function.update_of_ne n.ne_zero]
  rfl

theorem positive_eq_iff {β : Type*} (f g : ℕ → ℕ → β) :
    Function.uncurry f ∘ numPairEquiv.symm = Function.uncurry g ∘ numPairEquiv.symm ↔ f = g :=
  (positiveEquiv β).injective.eq_iff

theorem children_eq (f g : ℕ → ℕ → α → Prop) :
    (Const.INJF f = Const.INJF g) =
      (Function.uncurry f ∘ numPairEquiv.symm = Function.uncurry g ∘ numPairEquiv.symm) := by
  apply propext
  constructor
  · intro h
    funext n
    exact (children_pos f n).symm.trans ((congrFun h n).trans (children_pos g n))
  · exact fun h => congrArg Const.INJF ((positive_eq_iff f g).mp h)

theorem hol_children_eq (f g : ℕ → ℕ → α → Prop) :
    (Function.uncurry f ∘ numPairEquiv.symm = Function.uncurry g ∘ numPairEquiv.symm) =
      (Const.INJF f = Const.INJF g) := (children_eq f g).symm

run_meta
  Lean.Meta.addSimpTheorem Export.holLightSimpExt ``hol_children_eq false false .global (eval_prio default)

-- Every table is a pullback along the positive pairing. In the other
-- direction, the round trip only replaces the missing entry at zero.
private theorem pullback_children : Function.LeftInverse
    (fun (f : ℕ → α → Prop) x y => f (2 ^ x * Nat.bit true y)) Const.INJF := by
  intro r
  funext x y
  change r (Const.NUMFST _) (Const.NUMSND _) = _
  rw [(numpair_spec x y).1, (numpair_spec x y).2]

theorem children_pullback (f : ℕ → α → Prop) :
    Const.INJF (fun x y => f (2 ^ x * Nat.bit true y)) =
      Function.update f 0 (f (2 ^ zeroCode.1 * Nat.bit true zeroCode.2)) := by
  funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [children, Function.comp_apply, Function.update_self, Function.update_self]; rfl
  · rw [Function.update_of_ne hn.ne']
    exact (children_pos (fun x y => f (2 ^ x * Nat.bit true y)) ⟨n, hn⟩).trans
      (congrArg (fun k : ℕ+ => f k) (numPairEquiv.apply_symm_apply ⟨n, hn⟩))

theorem mem_range_children (f : ℕ → α → Prop) :
    f ∈ _root_.Set.range Const.INJF ↔ f 0 = f (2 ^ zeroCode.1 * Nat.bit true zeroCode.2) := by
  rw [eq_comm (a := f 0), ← Function.update_eq_self_iff (f := f) (a := 0), ← children_pullback]
  constructor
  · rintro ⟨r, rfl⟩
    exact congrArg Const.INJF (pullback_children r)
  · exact fun h => ⟨_, h⟩

-- On the pullback, the defining equation at zero just reads back the
-- selected projections. Only its positive part imposes an arithmetic law.
private theorem pullback_def (f : ℕ → α → Prop) :
    (Const.INJF (fun x y => f (Const.NUMPAIR x y)) =
      fun n => f (Const.NUMPAIR (Const.NUMFST n) (Const.NUMSND n))) =
    (∀ n : ℕ+, f n =
      f (2 ^ (n : ℕ).factorization 2 * Nat.bit true ((n : ℕ) / 2 ^ (n : ℕ).factorization 2).div2)) := by
  simp only [native_numpair]
  rw [children_pullback, Function.update_eq_iff]
  apply propext
  constructor
  · intro h n
    simpa only [numfst n n.ne_zero, numsnd n n.ne_zero] using h.2 n n.ne_zero
  · intro h
    refine ⟨?_, fun n hn => ?_⟩
    · rw [← zeroCode_spec]
    · rw [numfst n hn, numsnd n hn]
      exact h ⟨n, Nat.pos_of_ne_zero hn⟩

-- The equations are polymorphic in the result type. Embed any value as
-- its equality predicate for the forward transfer; specialize back to
-- predicates for the reverse transfer.
theorem hol_children_def (f : ℕ → α) :
    (∀ n : ℕ+, f n =
      f (2 ^ (n : ℕ).factorization 2 * Nat.bit true ((n : ℕ) / 2 ^ (n : ℕ).factorization 2).div2)) =
    (Const.INJF (fun x y => Eq (f (Const.NUMPAIR x y))) =
      fun n => Eq (f (Const.NUMPAIR (Const.NUMFST n) (Const.NUMSND n)))) := by
  refine Eq.trans ?_ (pullback_def (Eq ∘ f)).symm
  simp only [funext_iff, Function.comp_apply, eq_iff_iff, eq_iff_eq_cancel_right]

@[hol_native] theorem children_def :
    (∀ {A : Type} [Nonempty A] (r : ℕ → ℕ → A → Prop),
      Const.INJF r = fun n => r (Const.NUMFST n) (Const.NUMSND n)) =
    (∀ {A : Type} (f : ℕ → A) (n : ℕ+), f n =
      f (2 ^ (n : ℕ).factorization 2 * Nat.bit true ((n : ℕ) / 2 ^ (n : ℕ).factorization 2).div2)) := by
  apply propext
  constructor
  · intro h A f
    let : Nonempty A := ⟨f 0⟩
    rw [hol_children_def]
    exact h _
  · intro h A _
    rw [(pullback_children (α := A)).surjective.forall]
    exact fun f => (pullback_def f).mpr (h f)

private theorem pullback_eq (f g : ℕ → α → Prop) :
    (Const.INJF (fun x y => f (2 ^ x * Nat.bit true y)) =
      Const.INJF (fun x y => g (2 ^ x * Nat.bit true y))) = _root_.Set.EqOn f g (_root_.Set.Ioi 0) := by
  rw [children_pullback, children_pullback]
  apply propext
  constructor
  · intro h n hn
    have ne : n ≠ 0 := (show 0 < n from hn).ne'
    simpa only [Function.update_of_ne ne] using congrFun h n
  · intro h
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Function.update_self, Function.update_self]
      exact h (numPairEquiv zeroCode).pos
    · rw [Function.update_of_ne hn.ne', Function.update_of_ne hn.ne']
      exact h hn

theorem hol_pullback_eq (f g : ℕ → α) :
    (_root_.Set.EqOn f g (_root_.Set.Ioi 0) ↔
      (fun x y => f (2 ^ x * Nat.bit true y)) = (fun x y => g (2 ^ x * Nat.bit true y))) =
    (Const.INJF (fun x y => Eq (f (Const.NUMPAIR x y))) =
      Const.INJF (fun x y => Eq (g (Const.NUMPAIR x y))) ↔
      (fun x y => Eq (f (Const.NUMPAIR x y))) = (fun x y => Eq (g (Const.NUMPAIR x y)))) := by
  refine Eq.trans ?_ (congrArg (· ↔ _) (pullback_eq (Eq ∘ f) (Eq ∘ g)).symm)
  simp only [_root_.Set.EqOn, funext_iff, Function.comp_apply, eq_iff_iff, eq_iff_eq_cancel_right,
    native_numpair]

@[hol_native] theorem children_inj :
    (∀ {A : Type} [Nonempty A] (r s : ℕ → ℕ → A → Prop), Const.INJF r = Const.INJF s ↔ r = s) =
    (∀ {A : Type} (f g : ℕ → A), _root_.Set.EqOn f g (_root_.Set.Ioi 0) ↔
      (fun x y => f (2 ^ x * Nat.bit true y)) = (fun x y => g (2 ^ x * Nat.bit true y))) := by
  apply propext
  constructor
  · intro h A f g
    let : Nonempty A := ⟨f 0⟩
    rw [hol_pullback_eq]
    exact h _ _
  · intro h A _
    have hs := (pullback_children (α := A)).surjective
    rw [hs.forall]
    intro f
    rw [hs.forall]
    intro g
    rw [pullback_eq]
    exact h f g

run_meta do
  Lean.Meta.addSimpTheorem Export.holLightSimpExt ``hol_children_def false false .global (eval_prio default)
  Lean.Meta.addSimpTheorem Export.holLightSimpExt ``hol_pullback_eq false false .global (eval_prio default)

-- Interleaving uses the low bit, not Nat.pair (which enumerates diagonals).
@[hol_native_final] theorem interleave (f g : ℕ → α → Prop) :
    Const.INJP f g = {n : ℕ | n.bodd = true}.piecewise (f ∘ Nat.div2) (g ∘ Nat.div2) := by
  funext n a
  unfold Const.INJP Export.Cond
  rw [native_numleft, native_numright]
  by_cases h : n.bodd = true
  · rw [ite_eq_left h, _root_.Set.piecewise_eq_of_mem _ _ _ h]; rfl
  · rw [ite_eq_right h, _root_.Set.piecewise_eq_of_notMem _ _ _ h]; rfl

@[hol_native_final] theorem branch (c : ℕ) (a : α) (r : ℕ → ℕ → α → Prop) :
    Const.ZCONSTR c a r = Const.INJP (Const.INJN (c + 1)) (Const.INJP (Const.INJA a) (Const.INJF r)) := rfl

private theorem branch_bits (c : ℕ) (a : α) (f : ℕ → α → Prop) :
    Const.INJP (Const.INJN (c + 1)) (Const.INJP (Const.INJA a) f) =
      fun n b => if n.bodd then n.div2 = c + 1 else if n.div2.bodd then b = a else f n.div2.div2 b := by
  funext n b
  unfold Const.INJP Export.Cond
  simp only [native_numleft, native_numright]
  rfl

-- The pullback provides the law away from child index zero. At that
-- index decode directly, since the table need not be in the image of INJF.
@[hol_native] theorem branch_def (c : ℕ) (a : α) :
    (∀ r, Const.ZCONSTR c a r =
      Const.INJP (Const.INJN (c + 1)) (Const.INJP (Const.INJA a) (Const.INJF r))) =
    (∀ f : ℕ → α → Prop,
      (fun n b => if n.bodd then n.div2 = c + 1 else if n.div2.bodd then b = a else f n.div2.div2 b) =
        {n : ℕ | n.bodd = true}.piecewise ((fun n => Function.const α (n = c + 1)) ∘ Nat.div2)
          ({n : ℕ | n.bodd = true}.piecewise ((Function.const ℕ fun x => x ∈ ({a} : _root_.Set α)) ∘ Nat.div2)
            (f ∘ Nat.div2) ∘ Nat.div2)) := by
  simp only [← label, ← tag, ← interleave]
  apply propext
  constructor
  · intro h f
    funext n b
    by_cases hn : n.div2.div2 = 0
    · exact congrFun (congrFun (branch_bits c a f).symm n) b
    have e := h (fun x y => f (2 ^ x * Nat.bit true y))
    rw [branch, children_pullback] at e
    conv_lhs at e => rw [branch_bits]
    simpa only [Const.INJP, Export.Cond, native_numleft, native_numright,
      Function.update_of_ne hn] using congrFun (congrFun e n) b
  · intro h r
    exact (branch_bits c a (Const.INJF r)).trans (h _)

-- At index one only the tag is visible; neither table can affect it.
theorem branch_ne_bottom (c : ℕ) (a : α) :
    (∀ r, ¬Const.ZCONSTR c a r = Const.ZBOT) =
    (∀ f g : ℕ → α → Prop,
      ¬(fun n b => if n.bodd then n.div2 = c + 1 else if n.div2.bodd then b = a else f n.div2.div2 b) =
        {n : ℕ | n.bodd = true}.piecewise ((fun n => Function.const α (n = 0)) ∘ Nat.div2)
          (g ∘ Nat.div2)) := by
  simp only [← tag, ← interleave]
  apply propext
  constructor
  · intro _ f g e
    have h := congrFun (congrFun e 1) a
    simp only [Const.INJP, Export.Cond, native_numleft, native_numright] at h
    exact Nat.succ_ne_zero c (show 0 = c + 1 from h.mpr (Eq.refl 0)).symm
  · intro h r
    rw [branch, branch_bits]
    exact h _ (epsilon fun _ => True)

-- Split the entire defining equation before tree normalization can
-- replace ZBOT alone. Even positions use the very same selected table.
theorem bottom_def :
    ((Const.ZBOT : ℕ → α → Prop) = Const.INJP (Const.INJN 0) (epsilon fun _ => True)) =
    (∀ n : ℕ,
      {k : ℕ | k.bodd = true}.piecewise ((fun k => Function.const α (k = 0)) ∘ Nat.div2)
        ((epsilon fun _ => True) ∘ Nat.div2) (Nat.bit true n) = Function.const α (n = 0) ∧
      {k : ℕ | k.bodd = true}.piecewise ((fun k => Function.const α (k = 0)) ∘ Nat.div2)
        ((epsilon fun _ => True) ∘ Nat.div2) (Nat.bit false n) =
          (epsilon fun _ : ℕ → α → Prop => True) n) := by
  have bits (b : Bool) (n : ℕ) :
      (Const.ZBOT : ℕ → α → Prop) (Nat.bit b n) =
        if b then Function.const α (n = 0) else (epsilon fun _ : ℕ → α → Prop => True) n := by
    funext a
    unfold Const.ZBOT Const.INJP Export.Cond
    simp only [native_numleft, native_numright, Nat.bodd_bit, Nat.div2_bit]
    cases b <;> rfl
  simp only [← tag, ← interleave]
  apply propext
  constructor
  · intro h n
    rw [← h]
    exact ⟨bits true n, bits false n⟩
  · intro h
    funext k
    cases k using Nat.bitCasesOn with
    | bit b n =>
      rw [bits]
      cases b
      · exact (h n).2.symm
      · exact (h n).1.symm

run_meta do
  for thm in [``branch_ne_bottom, ``bottom_def] do
    Lean.Meta.addSimpTheorem Export.nativeExt thm false false .global (eval_prio high)
  for thm in [``branch_def, ``branch_ne_bottom, ``bottom_def] do
    Lean.Meta.addSimpTheorem Export.holLightSimpExt thm false true .global (eval_prio default)

end HOL.Mathlib.RecCoding
