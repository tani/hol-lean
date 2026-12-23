import HOL.Library.Counterparts.Ints
/-
Sets.  A set of HOL Light of elements of `A` is a predicate, so in Lean it is a function `A → Prop`:
`x IN s` is `s x`, and `{x | P x}` is `fun x => P x`.  The operations on sets become the functions of
the namespace `HOL.Set`, which are defined here in the way that is usual in Lean; as for all
counterparts, the HOL definitions are proved for them.  In particular `FINITE s` says that some list
has all elements of `s`.

`ITSET` and `CARD` are not specified for infinite sets; they are automatic definitions, and
`HOL.Set.CARD_mem` says what `CARD` is for finite ones.
HOL Light is by John Harrison and others; see its LICENSE.
-/
namespace HOL.Set
open Classical (epsilon)
variable {A B : Type}

/-- Keep explicit `IN` distinguishable from ordinary predicate application. -/
def mem (x : A) (s : A → Prop) : Prop := s x
/-- `{}` -/
def empty : A → Prop := fun _ => False
/-- `(:A)` -/
def univ : A → Prop := fun _ => True
/-- `x INSERT s` -/
def insert (x : A) (s : A → Prop) : A → Prop := fun y => s y ∨ y = x
/-- `s DELETE x` -/
def delete (s : A → Prop) (x : A) : A → Prop := fun y => s y ∧ y ≠ x
/-- `s UNION t` -/
def union (s t : A → Prop) : A → Prop := fun x => s x ∨ t x
/-- `s INTER t` -/
def inter (s t : A → Prop) : A → Prop := fun x => s x ∧ t x
/-- `s DIFF t` -/
def diff (s t : A → Prop) : A → Prop := fun x => s x ∧ ¬ t x
/-- `UNIONS s` -/
def unions (s : (A → Prop) → Prop) : A → Prop := fun x => ∃ u, s u ∧ u x
/-- `INTERS s` -/
def inters (s : (A → Prop) → Prop) : A → Prop := fun x => ∀ u, s u → u x
/-- `s SUBSET t` -/
def Subset (s t : A → Prop) : Prop := ∀ x, s x → t x
/-- `s PSUBSET t` -/
def PSubset (s t : A → Prop) : Prop := Subset s t ∧ s ≠ t
/-- `DISJOINT s t` -/
def Disjoint (s t : A → Prop) : Prop := inter s t = empty
/-- `SING s` -/
def Singleton (s : A → Prop) : Prop := ∃ x, s = insert x empty
/-- `FINITE s` -/
def Finite (s : A → Prop) : Prop := ∃ l : List A, ∀ x, s x → x ∈ l
/-- `INFINITE s` -/
def Infinite (s : A → Prop) : Prop := ¬ Finite s
/-- `IMAGE f s` -/
def image (f : A → B) (s : A → Prop) : B → Prop := fun y => ∃ x, s x ∧ y = f x
/-- `INJ f s t` -/
def InjOn (f : A → B) (s : A → Prop) (t : B → Prop) : Prop :=
  (∀ x, s x → t (f x)) ∧ ∀ x y, s x ∧ s y ∧ f x = f y → x = y
/-- `SURJ f s t` -/
def SurjOn (f : A → B) (s : A → Prop) (t : B → Prop) : Prop :=
  (∀ x, s x → t (f x)) ∧ ∀ y, t y → ∃ x, s x ∧ f x = y
/-- `BIJ f s t` -/
def BijOn (f : A → B) (s : A → Prop) (t : B → Prop) : Prop := InjOn f s t ∧ SurjOn f s t
/-- `s CROSS t` -/
def prod (s : A → Prop) (t : B → Prop) : A × B → Prop := fun p => s p.1 ∧ t p.2
/-- `pairwise r s` -/
def Pairwise (r : A → A → Prop) (s : A → Prop) : Prop := ∀ x y, s x ∧ s y ∧ x ≠ y → r x y

/-! ### Finite sets -/

theorem finite_def : @Finite A = fun a => ∀ F : (A → Prop) → Prop,
    (∀ a, (a = empty ∨ ∃ x s, a = insert x s ∧ F s) → F a) → F a := by
  funext a
  refine propext ⟨fun h F hF => ?_, fun h => h Finite fun a ha => ?_⟩
  · obtain ⟨l, hl⟩ := h
    induction l generalizing a with
    | nil => exact hF a (.inl (funext fun x => eq_false fun hx => List.not_mem_nil (hl x hx)))
    | cons y l ih =>
      by_cases hy : a y
      · refine hF a (.inr ⟨y, delete a y, funext fun x => propext ⟨fun hx => ?_, ?_⟩, ih _ fun x hx => ?_⟩)
        · by_cases e : x = y
          · exact .inr e
          · exact .inl ⟨hx, e⟩
        · rintro (hx | rfl)
          · exact hx.1
          · exact hy
        · exact (List.mem_cons.mp (hl x hx.1)).resolve_left hx.2
      · exact ih a fun x hx => (List.mem_cons.mp (hl x hx)).resolve_left fun e => hy (e ▸ hx)
  · rcases ha with rfl | ⟨x, s, rfl, l, hl⟩
    · exact ⟨[], fun _ h => h.elim⟩
    · exact ⟨x :: l, fun y hy => List.mem_cons.mpr (hy.elim (.inr <| hl y ·) .inl)⟩

/-- A finite set has a list of its elements without repetitions. -/
theorem Finite.exists_nodup {s : A → Prop} (h : Finite s) : ∃ l : List A, l.Nodup ∧ ∀ x, x ∈ l ↔ s x := by
  obtain ⟨l, hl⟩ := h
  induction l generalizing s with
  | nil => exact ⟨[], .nil, fun x => ⟨fun h => (List.not_mem_nil h).elim, fun h => hl x h⟩⟩
  | cons y l ih =>
    obtain ⟨m, hm, hm'⟩ := ih (s := delete s y) fun x hx => (List.mem_cons.mp (hl x hx.1)).resolve_left hx.2
    by_cases hy : s y
    · refine ⟨y :: m, List.nodup_cons.mpr ⟨fun h => ((hm' y).mp h).2 rfl, hm⟩, fun x => ?_⟩
      rw [List.mem_cons, hm']
      by_cases e : x = y
      · simp [e, hy]
      · simp [delete, e]
    · refine ⟨m, hm, fun x => (hm' x).trans ⟨And.left, fun hx => ⟨hx, fun e => hy (e ▸ hx)⟩⟩⟩

/-- A list of the elements of a set without repetitions; `[]` if the set is infinite. -/
noncomputable def elems (s : A → Prop) : List A :=
  @dite _ (Finite s) (Classical.propDecidable _) (fun h => Classical.choose h.exists_nodup) fun _ => []

theorem elems_spec {s : A → Prop} (h : Finite s) : (elems s).Nodup ∧ ∀ x, x ∈ elems s ↔ s x := by
  unfold elems; rw [dite_eq_left h]; exact Classical.choose_spec h.exists_nodup
theorem elems_infinite {s : A → Prop} (h : ¬ Finite s) : elems s = [] := by
  unfold elems; rw [dite_eq_right h]

/-- The elements of the set given by a list without repetitions are that list, in some order. -/
theorem elems_mem {l : List A} (hl : l.Nodup) : (elems (· ∈ l)).Perm l :=
  have h := elems_spec (s := (· ∈ l)) ⟨l, fun _ h => h⟩
  (List.perm_ext_iff_of_nodup h.1 hl).mpr h.2

/-! ### Iteration over finite sets -/

/-- The function that `ITSET` chooses is iteration over the elements. -/
theorem itset_unique [Nonempty B] {f : A → B → B} (comm : ∀ x y z, f x (f y z) = f y (f x z)) (b : B)
    {s : A → Prop} (hs : Finite s) : epsilon (fun g : (A → Prop) → B => g empty = b ∧
      ∀ x s, Finite s → g (insert x s) = Export.Cond (s x) (g s) (f x (g s))) s = (elems s).foldr f b := by
  have perm {l m : List A} (h : l.Perm m) : l.foldr f b = m.foldr f b :=
    h.foldr_eq' (fun x _ y _ z => comm y x z) b
  have ex : ∃ g : (A → Prop) → B, g empty = b ∧
      ∀ x s, Finite s → g (insert x s) = Export.Cond (s x) (g s) (f x (g s)) := by
    refine ⟨fun s => (elems s).foldr f b, ?_, fun x s hs => ?_⟩
    · have := (elems_spec (s := @empty A) ⟨[], fun _ h => h.elim⟩).2
      show (elems empty).foldr f b = b
      rw [List.eq_nil_iff_forall_not_mem.mpr fun x h => (this x).mp h]; rfl
    · unfold Export.Cond; split
      · next h =>
        show (elems (insert x s)).foldr f b = _
        rw [show insert x s = s from funext fun y => propext ⟨fun h' => h'.elim id fun e => e ▸ h, .inl⟩]
      · next h =>
        have h₁ := elems_spec hs
        have hf : Finite (insert x s) := hs.imp' (x :: ·) fun l hl y hy =>
          List.mem_cons.mpr (hy.elim (.inr <| hl y ·) .inl)
        have h₂ := elems_spec hf
        refine perm (m := x :: elems s) ((List.perm_ext_iff_of_nodup h₂.1
          (List.nodup_cons.mpr ⟨fun h' => h ((h₁.2 x).mp h'), h₁.1⟩)).mpr fun y => ?_)
        rw [h₂.2, List.mem_cons, h₁.2]; exact Or.comm
  obtain ⟨h₀, h₁⟩ := Classical.epsilon_spec ex
  generalize @epsilon ((A → Prop) → B) _ _ = g at h₀ h₁ ⊢
  obtain ⟨hn, hm⟩ := elems_spec hs
  generalize elems s = l at hn hm
  induction l generalizing s with
  | nil =>
    rw [show s = empty from funext fun x => eq_false fun hx => List.not_mem_nil ((hm x).mpr hx), h₀]; rfl
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.nodup_cons.mp hn
    have hf : Finite (· ∈ l) := ⟨l, fun _ h => h⟩
    have e : s = insert x (· ∈ l) := funext fun y => propext <| by
      rw [← hm, List.mem_cons]; exact Or.comm
    rw [e, h₁ _ _ hf, Export.Cond, ite_eq_right hx, ih hf hl fun _ => Iff.rfl]; rfl

end HOL.Set

open HOL
namespace HOL.Export

-- `{x | P x}` is translated as `fun x => ∃ x', P x' ∧ x = x'`
attribute [hol_clean] exists_eq_right'

namespace St
variable (A B : Type)
theorem single {P : A → Prop} : P = fun v => ∃ x, P x ∧ v = x :=
  funext fun _ => propext exists_eq_right'.symm
theorem prod_def (s : A → Prop) (t : B → Prop) :
    Set.prod s t = fun p => ∃ x y, (s x ∧ t y) ∧ p = (x, y) :=
  funext fun p => propext ⟨fun h => ⟨_, _, h, rfl⟩, by rintro ⟨x, y, h, rfl⟩; exact h⟩
theorem set_of_list_def : (fun (l : List A) x => x ∈ l) = Classical.epsilon
    (fun f : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat → List A → A → Prop =>
    ∀ t, f t [] = Set.empty ∧ ∀ h l, f t (h :: l) = Set.insert h (f t l)) (tag% "set_of_list") :=
  Num.of_unique (P := fun f : List A → A → Prop => f [] = Set.empty ∧ ∀ h l, f (h :: l) = Set.insert h (f l))
    ⟨funext fun _ => eq_false List.not_mem_nil, fun _ _ => funext fun _ => propext <| List.mem_cons.trans Or.comm⟩
    (fun g h => funext fun l => by
      induction l with
      | nil => rw [h.1]; exact (funext fun _ => eq_false List.not_mem_nil).symm
      | cons a l ih => rw [h.2, ih]; exact (funext fun _ => propext <| List.mem_cons.trans Or.comm).symm) _
end St

hol_map_const "IN" := fun (A : Type) [Nonempty A] => @Set.mem A
  using fun (A : Type) [Nonempty A] => (rfl : (fun (x : A) (s : A → Prop) => s x) = fun x P => P x)
hol_map_const "GSPEC" := fun (A : Type) [Nonempty A] => fun p : A → Prop => p
  using fun (A : Type) [Nonempty A] => (rfl : (fun p : A → Prop => p) = fun p => p)
hol_map_const "SETSPEC" := fun (A : Type) [Nonempty A] => fun (v : A) (P : Prop) (t : A) => P ∧ v = t
  using fun (A : Type) [Nonempty A] => (rfl : (fun (v : A) (P : Prop) (t : A) => P ∧ v = t) = fun v P t => P ∧ v = t)
hol_map_const "EMPTY" := fun (A : Type) [Nonempty A] => @Set.empty A
  using fun (A : Type) [Nonempty A] => (rfl : @Set.empty A = fun _ => False)
hol_map_const "INSERT" := fun (A : Type) [Nonempty A] => @Set.insert A
  using fun (A : Type) [Nonempty A] => (rfl : @Set.insert A = fun x s y => s y ∨ y = x)
hol_map_const "UNIV" := fun (A : Type) [Nonempty A] => @Set.univ A
  using fun (A : Type) [Nonempty A] => (rfl : @Set.univ A = fun _ => True)
hol_map_const "UNION" := fun (A : Type) [Nonempty A] => @Set.union A
  using fun (A : Type) [Nonempty A] => (rfl : @Set.union A = fun s t v => s v ∨ t v)
hol_map_const "UNIONS" := fun (A : Type) [Nonempty A] => @Set.unions A
  using fun (A : Type) [Nonempty A] => (rfl : @Set.unions A = fun s x => ∃ u, s u ∧ u x)
hol_map_const "INTER" := fun (A : Type) [Nonempty A] => @Set.inter A
  using fun (A : Type) [Nonempty A] => (rfl : @Set.inter A = fun s t v => s v ∧ t v)
hol_map_const "INTERS" := fun (A : Type) [Nonempty A] => @Set.inters A
  using fun (A : Type) [Nonempty A] => (rfl : @Set.inters A = fun s x => ∀ u, s u → u x)
hol_map_const "DIFF" := fun (A : Type) [Nonempty A] => @Set.diff A
  using fun (A : Type) [Nonempty A] => (rfl : @Set.diff A = fun s t v => s v ∧ ¬ t v)
hol_map_const "DELETE" := fun (A : Type) [Nonempty A] => @Set.delete A
  using fun (A : Type) [Nonempty A] => (rfl : @Set.delete A = fun s x v => s v ∧ ¬ v = x)
hol_map_const "SUBSET" := fun (A : Type) [Nonempty A] => @Set.Subset A
  using fun (A : Type) [Nonempty A] => (rfl : @Set.Subset A = fun s t => ∀ x, s x → t x)
hol_map_const "PSUBSET" := fun (A : Type) [Nonempty A] => @Set.PSubset A
  using fun (A : Type) [Nonempty A] => (rfl : @Set.PSubset A = fun s t => Set.Subset s t ∧ ¬ s = t)
hol_map_const "DISJOINT" := fun (A : Type) [Nonempty A] => @Set.Disjoint A
  using fun (A : Type) [Nonempty A] => (rfl : @Set.Disjoint A = fun s t => Set.inter s t = Set.empty)
hol_map_const "SING" := fun (A : Type) [Nonempty A] => @Set.Singleton A
  using fun (A : Type) [Nonempty A] => (rfl : @Set.Singleton A = fun s => ∃ x, s = Set.insert x Set.empty)
hol_map_const "FINITE" := fun (A : Type) [Nonempty A] => @Set.Finite A
  using fun (A : Type) [Nonempty A] => @Set.finite_def A
hol_map_const "INFINITE" := fun (A : Type) [Nonempty A] => @Set.Infinite A
  using fun (A : Type) [Nonempty A] => (rfl : @Set.Infinite A = fun s => ¬ Set.Finite s)
hol_map_const "IMAGE" := fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] => @Set.image A B
  using fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] => (rfl : @Set.image A B = fun f s y => ∃ x, s x ∧ y = f x)
hol_map_const "INJ" := fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] => @Set.InjOn A B
  using fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] => (rfl : @Set.InjOn A B = fun f s t =>
    (∀ x, s x → t (f x)) ∧ ∀ x y, s x ∧ s y ∧ f x = f y → x = y)
hol_map_const "SURJ" := fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] => @Set.SurjOn A B
  using fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] => (rfl : @Set.SurjOn A B = fun f s t =>
    (∀ x, s x → t (f x)) ∧ ∀ x, t x → ∃ y, s y ∧ f y = x)
hol_map_const "BIJ" := fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] => @Set.BijOn A B
  using fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] =>
    (rfl : @Set.BijOn A B = fun f s t => Set.InjOn f s t ∧ Set.SurjOn f s t)
hol_map_const "CROSS" := fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] => @Set.prod A B
  using fun (A : Type) [Nonempty A] (B : Type) [Nonempty B] => funext fun s => funext fun t => St.prod_def A B s t
hol_map_const "set_of_list" := fun (A : Type) [Nonempty A] => fun (l : List A) x => x ∈ l
  using fun (A : Type) [Nonempty A] => St.set_of_list_def A
hol_map_const "pairwise" := fun (A : Type) [Nonempty A] => @Set.Pairwise A
  using fun (A : Type) [Nonempty A] => (rfl : @Set.Pairwise A = fun r s => ∀ x y, s x ∧ s y ∧ ¬ x = y → r x y)

end HOL.Export

set_option maxHeartbeats 0 in
run_meta HOL.Library.exportDeclsBefore ".."
