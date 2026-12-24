import HOL.Export.Builtin
/-
The type `num` of `nums.ml` and the constants of `arith.ml` correspond to `Nat`
and its operations.

So do pairs, the type with one element and some functions of `trivia.ml` and `pair.ml` to
those of Lean.  For every constant its HOL *definition* is proved for the Lean
counterpart; the definitions by recursion determine their function uniquely.
HOL Light is by John Harrison and others; see its LICENSE.
-/
open Classical (epsilon)
namespace HOL.Export.Num

/-! ### Individuals

`IND_SUC` and `IND_0` are chosen by `ε` as in `nums.ml`. -/

noncomputable def IND_SUC : Individual → Individual := epsilon fun f : Individual → Individual =>
  ∃ z, (∀ x1 x2, (f x1 = f x2) = (x1 = x2)) ∧ ∀ x, ¬ f x = z
noncomputable def IND_0 : Individual := epsilon fun z =>
  (∀ x1 x2, (IND_SUC x1 = IND_SUC x2) = (x1 = x2)) ∧ ∀ x, ¬ IND_SUC x = z

theorem ind_suc_def : IND_SUC = epsilon (fun f : Individual → Individual =>
    ∃ z, (∀ x1 x2, (f x1 = f x2) = (x1 = x2)) ∧ ∀ x, ¬ f x = z) := rfl

theorem ind_0_def : IND_0 = epsilon (fun z : Individual =>
    (∀ x1 x2, (IND_SUC x1 = IND_SUC x2) = (x1 = x2)) ∧ ∀ x, ¬ IND_SUC x = z) := rfl

theorem ind_spec : (∀ x1 x2, (IND_SUC x1 = IND_SUC x2) = (x1 = x2)) ∧ ∀ x, ¬ IND_SUC x = IND_0 := by
  have h : ∃ z, (∀ x1 x2, (IND_SUC x1 = IND_SUC x2) = (x1 = x2)) ∧ ∀ x, ¬ IND_SUC x = z :=
    Classical.epsilon_spec (p := fun f : Individual → Individual =>
      ∃ z, (∀ x1 x2, (f x1 = f x2) = (x1 = x2)) ∧ ∀ x, ¬ f x = z)
      ⟨.next, ⟨0⟩, fun _ _ => propext ⟨Individual.next_inj, congrArg _⟩, Individual.next_ne⟩
  exact Classical.epsilon_spec h

/-- The inductive predicate `NUM_REP`, as defined by `new_inductive_definition`. -/
def NUM_REP (a : Individual) : Prop := ∀ NUM_REP' : Individual → Prop,
  (∀ a, (a = IND_0 ∨ ∃ i, a = IND_SUC i ∧ NUM_REP' i) → NUM_REP' a) → NUM_REP' a

theorem num_rep_def : NUM_REP = fun a : Individual => ∀ R : Individual → Prop,
    (∀ a, (a = IND_0 ∨ ∃ i, a = IND_SUC i ∧ R i) → R a) → R a := rfl

/-! ### The bijections between `num` and `NUM_REP` -/

noncomputable def dest_num : Nat → Individual
  | 0 => IND_0
  | n + 1 => IND_SUC (dest_num n)
noncomputable def mk_num (r : Individual) : Nat := epsilon fun n => dest_num n = r

theorem dest_num_inj : ∀ {m n : Nat}, dest_num m = dest_num n → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => (ind_spec.2 _ h.symm).elim
  | _ + 1, 0, h => (ind_spec.2 _ h).elim
  | _ + 1, _ + 1, h => congrArg (· + 1) (dest_num_inj ((ind_spec.1 _ _).mp h))

theorem mk_dest (a : Nat) : mk_num (dest_num a) = a :=
  dest_num_inj (Classical.epsilon_spec (p := fun n => dest_num n = dest_num a) ⟨a, rfl⟩)

theorem num_rep_iff (r : Individual) : NUM_REP r ↔ ∃ n, dest_num n = r := by
  refine ⟨fun h => h (fun r => ∃ n, dest_num n = r) fun a ha => ?_, ?_⟩
  · rcases ha with rfl | ⟨i, rfl, n, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨n + 1, rfl⟩
  · rintro ⟨n, rfl⟩ R hR
    induction n with
    | zero => exact hR _ (.inl rfl)
    | succ n ih => exact hR _ (.inr ⟨_, rfl, ih⟩)

theorem dest_mk (r : Individual) : NUM_REP r = (dest_num (mk_num r) = r) :=
  propext <| (num_rep_iff r).trans ⟨fun h => Classical.epsilon_spec h, fun h => ⟨_, h⟩⟩

theorem zero_def : 0 = mk_num IND_0 := (mk_dest 0).symm
theorem suc_def : (fun n => n + 1) = fun n => mk_num (IND_SUC (dest_num n)) :=
  funext fun n => (mk_dest (n + 1)).symm

theorem bit0_def : BIT0 = epsilon fun fn : Nat → Nat =>
    fn (NUMERAL 0) = NUMERAL 0 ∧ ∀ n, fn (n + 1) = fn n + 1 + 1 := by
  have h := Classical.epsilon_spec (p := fun fn : Nat → Nat =>
    fn (NUMERAL 0) = NUMERAL 0 ∧ ∀ n, fn (n + 1) = fn n + 1 + 1)
    ⟨BIT0, rfl, fun n => by simp only [BIT0]; omega⟩
  funext n
  induction n with
  | zero => exact h.1.symm
  | succ n ih => rw [h.2, ← ih]; simp only [BIT0]; omega

end Num

hol_map_type "num" := Nat
hol_map_const "IND_SUC" := Num.IND_SUC using Num.ind_suc_def
hol_map_const "IND_0" := Num.IND_0 using Num.ind_0_def
hol_map_const "NUM_REP" := Num.NUM_REP using Num.num_rep_def
hol_map_const "mk_num" := Num.mk_num using Num.mk_dest
hol_map_const "dest_num" := Num.dest_num using Num.dest_mk
hol_map_const "_0" := (0 : Nat) using Num.zero_def
hol_map_const "SUC" := fun n : Nat => n + 1 using Num.suc_def
hol_map_const "NUMERAL" := NUMERAL using (rfl : NUMERAL = fun n => n)
hol_map_const "BIT0" := BIT0 using Num.bit0_def
hol_map_const "BIT1" := BIT1 using (rfl : BIT1 = fun n => BIT0 n + 1)

/-! ### Pairs

`prod` is defined in `pair.ml` as the type of the relations `mk_pair a b`. -/

namespace Pair
variable (A B : Type) [Nonempty A] [Nonempty B]

def mk_pair (x : A) (y : B) : A → B → Prop := fun a b => a = x ∧ b = y
def REP_prod (p : A × B) : A → B → Prop := mk_pair A B p.1 p.2
noncomputable def ABS_prod (r : A → B → Prop) : A × B := epsilon fun p => REP_prod A B p = r

omit [Nonempty A] [Nonempty B] in
theorem rep_inj {p q : A × B} (h : REP_prod A B p = REP_prod A B q) : p = q :=
  have ⟨h₁, h₂⟩ := (congrFun (congrFun h p.1) p.2).mp ⟨rfl, rfl⟩
  Prod.ext h₁ h₂

theorem abs_rep (a : A × B) : ABS_prod A B (REP_prod A B a) = a :=
  rep_inj A B (Classical.epsilon_spec (p := fun p => REP_prod A B p = REP_prod A B a) ⟨a, rfl⟩)

theorem rep_abs (r : A → B → Prop) :
    (∃ a b, r = mk_pair A B a b) = (REP_prod A B (ABS_prod A B r) = r) :=
  propext ⟨fun ⟨a, b, h⟩ => Classical.epsilon_spec (p := fun p => REP_prod A B p = r) ⟨(a, b), h.symm⟩,
    fun h => ⟨_, _, h.symm⟩⟩

theorem comma_def : @Prod.mk A B = fun x y => ABS_prod A B (mk_pair A B x y) :=
  funext fun x => funext fun y => (abs_rep A B (x, y)).symm

set_option linter.unusedSectionVars false in
theorem fst_def : @Prod.fst A B = fun p => epsilon fun x => ∃ y, p = (x, y) := by
  funext p
  obtain ⟨_, h⟩ := Classical.epsilon_spec (p := fun x => ∃ y, p = (x, y)) ⟨p.1, p.2, rfl⟩
  exact congrArg Prod.fst h
set_option linter.unusedSectionVars false in
theorem snd_def : @Prod.snd A B = fun p => epsilon fun y => ∃ x, p = (x, y) := by
  funext p
  obtain ⟨_, h⟩ := Classical.epsilon_spec (p := fun y => ∃ x, p = (x, y)) ⟨p.2, p.1, rfl⟩
  exact congrArg Prod.snd h
end Pair

hol_map_type "prod" := fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] => A × B
hol_map_const "mk_pair" := fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] => Pair.mk_pair A B
  using fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] =>
    (rfl : Pair.mk_pair A B = fun x y a b => a = x ∧ b = y)
hol_map_const "ABS_prod" := fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] => Pair.ABS_prod A B
  using fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] => Pair.abs_rep A B
hol_map_const "REP_prod" := fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] => Pair.REP_prod A B
  using fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] => Pair.rep_abs A B
hol_map_const "," := fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] => @Prod.mk A B
  using fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] => Pair.comma_def A B
hol_map_const "FST" := fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] => @Prod.fst A B
  using fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] => Pair.fst_def A B
hol_map_const "SND" := fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] => @Prod.snd A B
  using fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] => Pair.snd_def A B

/-! ### The type `1` of `trivia.ml` -/

namespace One
def one_REP (_ : Unit) : Prop := True
def one_ABS (_ : Prop) : Unit := ()
theorem rep_abs (r : Prop) : r = (one_REP (one_ABS r) = r) :=
  propext ⟨fun h => (eq_true h).symm, fun h => h.mp trivial⟩
end One

hol_map_type "1" := Unit
hol_map_const "one_ABS" := One.one_ABS using fun a : Unit => (rfl : One.one_ABS (One.one_REP a) = a)
hol_map_const "one_REP" := One.one_REP using One.rep_abs
hol_map_const "one" := () using (rfl : () = epsilon fun _ : Unit => True)

/-! ### Functions defined by recursion

`new_recursive_definition` and `new_specification` define a constant by `(@f. !tag. P (f tag)) t`,
where `t` is a triple etc. of the codes of the characters of its name.  The function of Lean
satisfies `P`, and it is the only one that does. -/

namespace Num

theorem of_unique {T A : Type} [Nonempty A] {P : A → Prop} {f : A} (hf : P f)
    (h : ∀ g, P g → g = f) (t : T) : f = epsilon (fun g : T → A => ∀ t, P (g t)) t :=
  (h _ (Classical.epsilon_spec (p := fun g : T → A => ∀ t, P (g t)) ⟨fun _ => f, fun _ => hf⟩ t)).symm

theorem pre_def : (fun n => n - 1) = epsilon (fun f : Nat × Nat × Nat → Nat → Nat =>
    ∀ t, f t 0 = 0 ∧ ∀ n, f t (n + 1) = n) (80, 82, 69) :=
  of_unique (P := fun f : Nat → Nat => f 0 = 0 ∧ ∀ n, f (n + 1) = n) ⟨rfl, fun _ => rfl⟩
    (fun _ h => funext fun | 0 => h.1 | n + 1 => h.2 n) _

theorem add_def : (fun m n => m + n) = epsilon (fun f : Nat → Nat → Nat → Nat =>
    ∀ t, (∀ n, f t 0 n = n) ∧ ∀ m n, f t (m + 1) n = f t m n + 1) 43 :=
  of_unique (P := fun f : Nat → Nat → Nat => (∀ n, f 0 n = n) ∧ ∀ m n, f (m + 1) n = f m n + 1)
    ⟨Nat.zero_add, Nat.succ_add⟩ (fun g h => funext fun m => funext fun n => by
      induction m with
      | zero => rw [h.1, Nat.zero_add]
      | succ m ih => rw [h.2, ih, Nat.succ_add]) _

theorem mul_def : (fun m n => m * n) = epsilon (fun f : Nat → Nat → Nat → Nat =>
    ∀ t, (∀ n, f t 0 n = 0) ∧ ∀ m n, f t (m + 1) n = f t m n + n) 42 :=
  of_unique (P := fun f : Nat → Nat → Nat => (∀ n, f 0 n = 0) ∧ ∀ m n, f (m + 1) n = f m n + n)
    ⟨Nat.zero_mul, Nat.succ_mul⟩ (fun g h => funext fun m => funext fun n => by
      induction m with
      | zero => rw [h.1, Nat.zero_mul]
      | succ m ih => rw [h.2, ih, Nat.succ_mul]) _

theorem exp_def : (fun m n => m ^ n) = epsilon (fun f : Nat × Nat × Nat → Nat → Nat → Nat =>
    ∀ t, (∀ m, f t m 0 = 1) ∧ ∀ m n, f t m (n + 1) = m * f t m n) (69, 88, 80) :=
  of_unique (P := fun f : Nat → Nat → Nat => (∀ m, f m 0 = 1) ∧ ∀ m n, f m (n + 1) = m * f m n)
    ⟨Nat.pow_zero, fun _ _ => Nat.pow_succ'⟩ (fun g h => funext fun m => funext fun n => by
      induction n with
      | zero => rw [h.1, Nat.pow_zero]
      | succ n ih => rw [h.2, ih, Nat.pow_succ']) _

theorem le_def : (fun m n => m ≤ n) = epsilon (fun f : Nat × Nat → Nat → Nat → Prop =>
    ∀ t, (∀ m, f t m 0 ↔ m = 0) ∧ ∀ m n, f t m (n + 1) ↔ m = n + 1 ∨ f t m n) (60, 61) :=
  of_unique (P := fun f : Nat → Nat → Prop => (∀ m, f m 0 ↔ m = 0) ∧
      ∀ m n, f m (n + 1) ↔ m = n + 1 ∨ f m n)
    ⟨fun _ => Nat.le_zero, fun _ _ => by omega⟩ (fun g h => funext fun m => funext fun n => by
      induction n with
      | zero => exact propext ((h.1 m).trans Nat.le_zero.symm)
      | succ n ih => rw [h.2, ih, eq_iff]; omega) _

theorem lt_def : (fun m n => m < n) = epsilon (fun f : Nat → Nat → Nat → Prop =>
    ∀ t, (∀ m, f t m 0 ↔ False) ∧ ∀ m n, f t m (n + 1) ↔ m = n ∨ f t m n) 60 :=
  of_unique (P := fun f : Nat → Nat → Prop => (∀ m, f m 0 ↔ False) ∧
      ∀ m n, f m (n + 1) ↔ m = n ∨ f m n)
    ⟨fun _ => ⟨Nat.not_lt_zero _, False.elim⟩, fun _ _ => by omega⟩
    (fun g h => funext fun m => funext fun n => by
      induction n with
      | zero => exact propext ((h.1 m).trans ⟨False.elim, Nat.not_lt_zero _⟩)
      | succ n ih => rw [h.2, ih, eq_iff]; omega) _

theorem sub_def : (fun m n => m - n) = epsilon (fun f : Nat → Nat → Nat → Nat =>
    ∀ t, (∀ m, f t m 0 = m) ∧ ∀ m n, f t m (n + 1) = f t m n - 1) 45 :=
  of_unique (P := fun f : Nat → Nat → Nat => (∀ m, f m 0 = m) ∧ ∀ m n, f m (n + 1) = f m n - 1)
    ⟨Nat.sub_zero, fun _ _ => rfl⟩ (fun g h => funext fun m => funext fun n => by
      induction n with
      | zero => exact h.1 m
      | succ n ih => rw [h.2, ih]; rfl) _

theorem even_def : (fun n => n % 2 = 0) = epsilon (fun f : Nat × Nat × Nat × Nat → Nat → Prop =>
    ∀ t, (f t 0 ↔ True) ∧ ∀ n, f t (n + 1) ↔ ¬ f t n) (69, 86, 69, 78) :=
  of_unique (P := fun f : Nat → Prop => (f 0 ↔ True) ∧ ∀ n, f (n + 1) ↔ ¬ f n)
    ⟨by simp, fun _ => by omega⟩ (fun g h => funext fun n => by
      induction n with
      | zero => exact propext (h.1.trans (by simp))
      | succ n ih => rw [h.2, ih, eq_iff]; omega) _

theorem odd_def : (fun n => n % 2 = 1) = epsilon (fun f : Nat × Nat × Nat → Nat → Prop =>
    ∀ t, (f t 0 ↔ False) ∧ ∀ n, f t (n + 1) ↔ ¬ f t n) (79, 68, 68) :=
  of_unique (P := fun f : Nat → Prop => (f 0 ↔ False) ∧ ∀ n, f (n + 1) ↔ ¬ f n)
    ⟨by simp, fun _ => by omega⟩ (fun g h => funext fun n => by
      induction n with
      | zero => exact propext (h.1.trans (by simp))
      | succ n ih => rw [h.2, ih, eq_iff]; omega) _

/-- The factorial, which is not in Lean's core library. -/
def FACT : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * FACT n

theorem fact_def : FACT = epsilon (fun f : Nat × Nat × Nat × Nat → Nat → Nat =>
    ∀ t, f t 0 = 1 ∧ ∀ n, f t (n + 1) = (n + 1) * f t n) (70, 65, 67, 84) :=
  of_unique (P := fun f : Nat → Nat => f 0 = 1 ∧ ∀ n, f (n + 1) = (n + 1) * f n)
    ⟨rfl, fun _ => rfl⟩ (fun g h => funext fun n => by
      induction n with
      | zero => exact h.1
      | succ n ih => rw [h.2, ih]; rfl) _

theorem cond_iff {t p q : Prop} : Cond t p q ↔ (t → p) ∧ (¬ t → q) := by
  unfold Cond; by_cases h : t <;> simp [h]

theorem div_def : (fun m n => m / n) = epsilon (fun q : Nat × Nat × Nat → Nat → Nat → Nat =>
    ∀ t, ∃ r : Nat → Nat → Nat, ∀ m n, Cond (n = 0) (q t m n = 0 ∧ r m n = m)
      (m = q t m n * n + r m n ∧ r m n < n)) (68, 73, 86) :=
  of_unique (P := fun q : Nat → Nat → Nat => ∃ r : Nat → Nat → Nat, ∀ m n,
      Cond (n = 0) (q m n = 0 ∧ r m n = m) (m = q m n * n + r m n ∧ r m n < n))
    ⟨fun m n => m % n, fun m n => cond_iff.2 ⟨fun h => by simp [h], fun h =>
      ⟨(Nat.div_add_mod' m n).symm, Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩⟩⟩
    (fun g ⟨r, h⟩ => funext fun m => funext fun n => by
      have ⟨h₀, h₁⟩ := cond_iff.1 (h m n)
      by_cases hn : n = 0
      · rw [(h₀ hn).1, hn, Nat.div_zero]
      · have ⟨h₂, h₃⟩ := h₁ hn
        refine ((Nat.div_eq_iff (Nat.pos_of_ne_zero hn)).2 ?_).symm
        omega) _

theorem mod_def : (fun m n => m % n) = epsilon (fun r : Nat × Nat × Nat → Nat → Nat → Nat =>
    ∀ t, ∀ m n, Cond (n = 0) (m / n = 0 ∧ r t m n = m)
      (m = m / n * n + r t m n ∧ r t m n < n)) (77, 79, 68) :=
  of_unique (P := fun r : Nat → Nat → Nat => ∀ m n,
      Cond (n = 0) (m / n = 0 ∧ r m n = m) (m = m / n * n + r m n ∧ r m n < n))
    (fun m n => cond_iff.2 ⟨fun h => by simp [h], fun h =>
      ⟨(Nat.div_add_mod' m n).symm, Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩⟩)
    (fun g h => funext fun m => funext fun n => by
      have ⟨h₀, h₁⟩ := cond_iff.1 (h m n)
      by_cases hn : n = 0
      · rw [(h₀ hn).2, hn, Nat.mod_zero]
      · have := (h₁ hn).1
        have := Nat.div_add_mod' m n
        omega) _

theorem max_def : (fun m n : Nat => max m n) = fun m n => Cond (m ≤ n) n m := by
  funext m n; unfold Cond; split <;> omega
theorem min_def : (fun m n : Nat => min m n) = fun m n => Cond (m ≤ n) m n := by
  funext m n; unfold Cond; split <;> omega

end Num

hol_map_const "PRE" := fun n : Nat => n - 1 using Num.pre_def
hol_map_const "+" := fun m n : Nat => m + n using Num.add_def
hol_map_const "*" := fun m n : Nat => m * n using Num.mul_def
hol_map_const "EXP" := fun m n : Nat => m ^ n using Num.exp_def
hol_map_const "<=" := fun m n : Nat => m ≤ n using Num.le_def
hol_map_const "<" := fun m n : Nat => m < n using Num.lt_def
hol_map_const ">=" := fun m n : Nat => m ≥ n using (rfl : (fun m n : Nat => m ≥ n) = fun m n => n ≤ m)
hol_map_const ">" := fun m n : Nat => m > n using (rfl : (fun m n : Nat => m > n) = fun m n => n < m)
hol_map_const "-" := fun m n : Nat => m - n using Num.sub_def
hol_map_const "EVEN" := fun n : Nat => n % 2 = 0 using Num.even_def
hol_map_const "ODD" := fun n : Nat => n % 2 = 1 using Num.odd_def
hol_map_const "FACT" := Num.FACT using Num.fact_def
hol_map_const "DIV" := fun m n : Nat => m / n using Num.div_def
hol_map_const "MOD" := fun m n : Nat => m % n using Num.mod_def
hol_map_const "MAX" := fun m n : Nat => max m n using Num.max_def
hol_map_const "MIN" := fun m n : Nat => min m n using Num.min_def

/-! ### Other functions of `trivia.ml` and `pair.ml` -/

hol_map_const "o" := fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] (C : Type) [Nonempty C] =>
    fun (f : B → C) (g : A → B) => f ∘ g
  using fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] (C : Type) [Nonempty C] =>
    (rfl : (fun (f : B → C) (g : A → B) => f ∘ g) = fun f g x => f (g x))
hol_map_const "I" := fun (A : Type) [Nonempty A] => @id A
  using fun (A : Type) [Nonempty A] => (rfl : @id A = fun x => x)
hol_map_const "CURRY" := fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] (C : Type) [Nonempty C] =>
    @Function.curry A B C
  using fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] (C : Type) [Nonempty C] =>
    (rfl : @Function.curry A B C = fun f x y => f (x, y))
hol_map_const "UNCURRY" := fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] (C : Type) [Nonempty C] =>
    @Function.uncurry A B C
  using fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] (C : Type) [Nonempty C] =>
    (rfl : @Function.uncurry A B C = fun f p => f p.1 p.2)

/-- `FILTER`, natively `l.filter fun x => decide (P x)` -/
noncomputable def filter {A : Type} (P : A → Prop) (l : List A) : List A :=
  l.filter fun x => @decide (P x) (Classical.propDecidable _)
attribute [hol_unfold] filter

end HOL.Export
