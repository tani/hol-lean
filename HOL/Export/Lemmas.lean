/-
The Lean side of the translation of theorems: the meaning of the constants of
`bool.ml` and `class.ml`, proofs of their defining equations and of the three
axioms, and the inference rules in the form in which translated proofs use them.
HOL Light is by John Harrison and others; see its LICENSE.
-/
namespace HOL.Export

/-! ### Constants

These definitions stand for logical connectives inside translated proofs; they are
unfolded in the final statements. -/

/-- `!`, natively `∀ x, P x` -/
def All {A : Type} (P : A → Prop) : Prop := ∀ x, P x
/-- `==>`, natively `p → q` -/
def Imp (p q : Prop) : Prop := p → q
/-- `?!`, natively `∃ x, P x ∧ ∀ y, P y → y = x` -/
def ExUnique {A : Type} (P : A → Prop) : Prop := ∃ x, P x ∧ ∀ y, P y → y = x
/-- `COND`, natively `if t then a else b` -/
noncomputable def Cond {A : Type} (t : Prop) (a b : A) : A :=
  @ite A t (Classical.propDecidable t) a b

/-! ### Nonempty types -/

theorem ne_prop : Nonempty Prop := ⟨True⟩
theorem ne_fun {A B : Type} (h : Nonempty B) : Nonempty (A → B) := h.elim fun b => ⟨fun _ => b⟩

/-! ### Rules -/

theorem deduct {p q : Prop} (h₁ : p → q) (h₂ : q → p) : p = q := propext ⟨h₁, h₂⟩
theorem abs {A B : Type} {f g : A → B} (h : ∀ x, f x = g x) : f = g := funext h

/-! ### Defining equations, as in `bool.ml`, `class.ml` and `nums.ml` -/

theorem T_def : True = ((fun p : Prop => p) = fun p => p) := by simp
theorem and_def : And = fun p q => (fun f : Prop → Prop → Prop => f p q) = fun f => f True True := by
  funext p q
  refine deduct (fun ⟨hp, hq⟩ => by rw [eq_true hp, eq_true hq]) fun h => ?_
  exact (congrFun h And).mpr ⟨trivial, trivial⟩
theorem imp_def : Imp = fun p q => (p ∧ q) = p := by
  funext p q
  exact deduct (fun h => propext ⟨And.left, fun hp => ⟨hp, h hp⟩⟩) fun h hp => (h.mpr hp).2
theorem all_def (A : Type) : @All A = fun P => P = fun _ => True := by
  funext P
  exact deduct (fun h => funext fun x => eq_true (h x)) fun h x => (congrFun h x).mpr trivial
theorem ex_def (A : Type) :
    @Exists A = fun P => All fun q => Imp (All fun x => Imp (P x) q) q := by
  funext P
  exact deduct (fun ⟨x, hx⟩ _ h => h x hx) fun h => h _ fun x hx => ⟨x, hx⟩
theorem or_def : Or = fun p q => All fun r => Imp (Imp p r) (Imp (Imp q r) r) := by
  funext p q
  exact deduct (fun h _ hp hq => h.elim hp hq) fun h => h _ .inl .inr
theorem F_def : False = All fun p => p := deduct False.elim fun h => h False
theorem not_def : Not = fun p => Imp p False := rfl
theorem exUnique_def (A : Type) :
    @ExUnique A = fun P => Exists P ∧ All fun x => All fun y => Imp (P x ∧ P y) (x = y) := by
  funext P
  refine deduct (fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, fun a b hab => ?_⟩) fun ⟨⟨x, hx⟩, h⟩ => ?_
  · rw [h a hab.1, h b hab.2]
  · exact ⟨x, hx, fun y hy => h y x ⟨hy, hx⟩⟩
theorem oneOne_def (A B : Type) : @Function.Injective A B =
    fun f => All fun x₁ => All fun x₂ => Imp (f x₁ = f x₂) (x₁ = x₂) := rfl
theorem onto_def (A B : Type) : @Function.Surjective A B =
    fun f => All fun y => ∃ x, y = f x := by
  funext f
  exact deduct (fun h y => (h y).imp fun _ => Eq.symm) fun h y => (h y).imp fun _ => Eq.symm
theorem cond_def (A : Type) [Nonempty A] : @Cond A = fun t t₁ t₂ => Classical.epsilon fun x =>
    Imp (t = True) (x = t₁) ∧ Imp (t = False) (x = t₂) := by
  funext t a b
  by_cases h : t
  · have e : (fun x => Imp (t = True) (x = a) ∧ Imp (t = False) (x = b)) = (· = a) :=
      funext fun x => propext ⟨fun h' => h'.1 (eq_true h),
        fun e => ⟨fun _ => e, fun h' => (h'.mp h).elim⟩⟩
    rw [e, Classical.epsilon_singleton, Cond, ite_eq_left h]
  · have e : (fun x => Imp (t = True) (x = a) ∧ Imp (t = False) (x = b)) = (· = b) :=
      funext fun x => propext ⟨fun h' => h'.2 (eq_false h),
        fun e => ⟨fun h' => (h (h'.mpr trivial)).elim, fun _ => e⟩⟩
    rw [e, Classical.epsilon_singleton, Cond, ite_eq_right h]

/-! ### Axioms -/

theorem eta_ax (A B : Type) : All fun t : A → B => (fun x => t x) = t := fun _ => rfl
theorem select_ax (A : Type) [Nonempty A] :
    All fun P : A → Prop => All fun x => Imp (P x) (P (Classical.epsilon P)) :=
  fun P x hx => Classical.epsilon_spec (p := P) ⟨x, hx⟩
/-- HOL's type `ind`. A structure, so that Lean does not identify it with `Nat`, the counterpart of `num`. -/
structure Individual where
  index : Nat
instance : Nonempty Individual := ⟨⟨0⟩⟩
def Individual.next (i : Individual) : Individual := ⟨i.index + 1⟩
theorem Individual.next_inj {i j : Individual} (h : i.next = j.next) : i = j :=
  congrArg mk (Nat.succ.inj (congrArg index h))
theorem Individual.next_ne (i : Individual) : i.next ≠ ⟨0⟩ :=
  fun h => Nat.succ_ne_zero _ (congrArg index h)

theorem infinity_ax : ∃ f : Individual → Individual, Function.Injective f ∧ ¬ Function.Surjective f :=
  ⟨.next, fun _ _ => Individual.next_inj, fun h => (h ⟨0⟩).elim fun _ => Individual.next_ne _⟩

/-! ### Type definitions

A type definition from `⊢ P x` becomes the subtype `{r // P r}`. -/

theorem ne_sub {A : Type} {P : A → Prop} (h : ∃ x, P x) : Nonempty { r // P r } :=
  h.elim fun x hx => ⟨⟨x, hx⟩⟩
noncomputable def absSub {A : Type} (P : A → Prop) (h : ∃ x, P x) (r : A) : { r // P r } :=
  @dite _ (P r) (Classical.propDecidable _) (fun hr => ⟨r, hr⟩) fun _ => Classical.choice (ne_sub h)
theorem abs_rep_sub {A : Type} {P : A → Prop} (h : ∃ x, P x) (a : { r // P r }) :
    absSub P h a.1 = a := by rw [absSub, dite_eq_left a.2]
theorem rep_abs_sub {A : Type} {P : A → Prop} (h : ∃ x, P x) (r : A) :
    P r = ((absSub P h r).1 = r) := by
  refine deduct (fun hr => by rw [absSub, dite_eq_left hr]) fun e => ?_
  rw [← e]; exact (absSub P h r).2

/-! ### Final statements -/

/-- Binary numerals, as in `nums.ml`; the export of a theorem turns numerals into literals. -/
def NUMERAL (n : Nat) : Nat := n
def BIT0 (n : Nat) : Nat := 2 * n
def BIT1 (n : Nat) : Nat := 2 * n + 1

theorem eq_iff (p q : Prop) : (p = q) = (p ↔ q) := propext eq_iff_iff

end HOL.Export
