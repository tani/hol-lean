import HOL

namespace SelectionIntegration
open Classical HOL.Native
variable {α β : Type} [Nonempty α] [Nonempty β]

-- A witness permits Nat.find; no witness still selects the HOL value.
example (p : ℕ → Prop) :
    (if h : ∃ n, p n then Nat.find h else ofNonempty) =
      epsilon (fun n => IsLeast {i | p i} n) := minimal p
example : HOL.Const.minimal (fun _ => False) = ofNonempty := by
  rw [HOL.Mathlib.total_minimal, dite_eq_right (by simp)]
example (i : ℤ) (hi : i < 0) : ofNonempty = epsilon (fun n : ℕ => (n : ℤ) = i) := by
  simpa only [ite_eq_right (not_le.mpr hi)] using num_of_int i
example (p : α → Prop) : (if h : ∃ x, p x then h.choose else ofNonempty) = epsilon p := GABS_DEF p

example (r s : α → β → Prop) (x : α) (h : ∃ y, r x y) :
    {x | ∃ y, r x y}.piecewise r s x = r x := by
  have eq := congrFun (congrFun (congrFun (_SEQPATTERN (A := α) (B := β)) r) s) x
  exact eq.trans (ite_eq_left h)
example (r : α → β → Prop) (x : α) (h : ¬∃! y, r x y) :
    HOL.Const._MATCH x r = ofNonempty := by
  rw [HOL.Mathlib.match_operator]
  exact ite_eq_right h

open HOL.Mathlib (numPairEquiv)
open HOL.Mathlib.RecCoding (zeroCode)

-- The sampled values determine an arbitrary function only on positive inputs.
example {γ : Type} (f g : ℕ → γ) :
    Set.EqOn f g (Set.Ioi 0) ↔
      (fun x y => f (2 ^ x * Nat.bit true y)) = (fun x y => g (2 ^ x * Nat.bit true y)) :=
  INJF_INJ f g
example (f g : ℕ → α) : type_of% (INJF_INJ f g) := by
  hol_light "MATCH_ACCEPT_TAC INJF_INJ"
example {γ : Type} (f : ℕ → γ) (n : ℕ+) :
    f n = f (2 ^ (n : ℕ).factorization 2 * Nat.bit true ((n : ℕ) / 2 ^ (n : ℕ).factorization 2).div2) :=
  INJF f n
example (f : ℕ → α) : type_of% (INJF f) := by
  hol_light "MATCH_ACCEPT_TAC INJF"

example (f g : ℕ → ℕ → α → Prop) :
    Function.uncurry f ∘ numPairEquiv.symm = Function.uncurry g ∘ numPairEquiv.symm ↔ f = g :=
  HOL.Mathlib.RecCoding.positive_eq_iff f g
example (f g : ℕ → ℕ → α → Prop) :
    Function.uncurry f ∘ numPairEquiv.symm = Function.uncurry g ∘ numPairEquiv.symm ↔ f = g := by
  hol_light "MATCH_ACCEPT_TAC INJF_INJ"
example (n : ℕ+) : numPairEquiv (numPairEquiv.symm n) = n := numPairEquiv.apply_symm_apply n
example : numPairEquiv.symm 1 = (0, 0) := numPairEquiv.symm_apply_eq.mpr (Subtype.ext rfl)
example : numPairEquiv.symm 12 = (2, 1) := numPairEquiv.symm_apply_eq.mpr (Subtype.ext rfl)
example (f : ℕ → ℕ → α → Prop) : HOL.Const.INJF f 0 =
    Function.uncurry f zeroCode := by
  rw [HOL.Mathlib.RecCoding.children, Function.comp_apply, Function.update_self]
example (f : ℕ → ℕ → α → Prop) : HOL.Const.INJF f 12 = f 2 1 := by
  change f (HOL.Const.NUMFST (2 ^ 2 * Nat.bit true 1)) (HOL.Const.NUMSND (2 ^ 2 * Nat.bit true 1)) = _
  rw [(HOL.Mathlib.numpair_spec 2 1).1, (HOL.Mathlib.numpair_spec 2 1).2]

-- A table true only at zero cannot be an encoding, whatever the selected pair.
example : (fun n (_ : Unit) => n = 0) ∉ Set.range HOL.Const.INJF := by
  rw [HOL.Mathlib.RecCoding.mem_range_children]
  exact fun h => (numPairEquiv zeroCode).ne_zero ((congrFun h ()).mp rfl)

-- Decoding at zero works even for that non-encodable table.
example (c : ℕ) :
    {n : ℕ | n.bodd = true}.piecewise ((fun n => Function.const Unit (n = c + 1)) ∘ Nat.div2)
      ({n : ℕ | n.bodd = true}.piecewise ((Function.const ℕ fun x => x ∈ ({()} : Set Unit)) ∘ Nat.div2)
        ((fun n (_ : Unit) => n = 0) ∘ Nat.div2) ∘ Nat.div2) 0 () := by
  rw [← ZCONSTR c () (fun n _ => n = 0)]
  exact Eq.refl 0
example (c : ℕ) (a : α) (r : ℕ → ℕ → α → Prop) :
    {n : ℕ | n.bodd = true}.piecewise ((fun n => Function.const α (n = c + 1)) ∘ Nat.div2)
      ({n : ℕ | n.bodd = true}.piecewise ((Function.const ℕ fun x => x ∈ ({a} : Set α)) ∘ Nat.div2)
        (HOL.Const.INJF r ∘ Nat.div2) ∘ Nat.div2) 0 = Function.uncurry r zeroCode := by
  rw [← ZCONSTR c a (HOL.Const.INJF r)]
  change HOL.Const.INJF r 0 = _
  rw [HOL.Mathlib.RecCoding.children, Function.comp_apply, Function.update_self]
example (c : ℕ) (a : α) (f : ℕ → α → Prop) :
    ¬(fun n b => if n.bodd then n.div2 = c + 1 else if n.div2.bodd then b = a else f n.div2.div2 b) =
      {n : ℕ | n.bodd = true}.piecewise ((fun n => Function.const α (n = 0)) ∘ Nat.div2)
        ((epsilon fun _ => True) ∘ Nat.div2) :=
  ZCONSTR_ZBOT c a f (epsilon fun _ => True)
example (c : ℕ) (a : α) (f : ℕ → α → Prop) :
    ¬(fun n b => if n.bodd then n.div2 = c + 1 else if n.div2.bodd then b = a else f n.div2.div2 b) =
      {n : ℕ | n.bodd = true}.piecewise ((fun n => Function.const α (n = 0)) ∘ Nat.div2)
        (f ∘ Nat.div2) :=
  ZCONSTR_ZBOT c a f f

-- Empty code: the odd tag starts at one, and zero retains the whole-table choice.
example :
    {n : ℕ | n.bodd = true}.piecewise ((fun n => Function.const α (n = 0)) ∘ Nat.div2)
      ((epsilon fun _ => True) ∘ Nat.div2) 0 = (epsilon fun _ : ℕ → α → Prop => True) 0 :=
  (ZBOT (A := α) 0).2
example (a : α) :
    {n : ℕ | n.bodd = true}.piecewise ((fun n => Function.const α (n = 0)) ∘ Nat.div2)
      ((epsilon fun _ => True) ∘ Nat.div2) 1 a :=
  (congrFun (ZBOT (A := α) 0).1 a).mpr rfl
example : type_of% (@ZBOT α inferInstance) := by
  hol_light "MATCH_ACCEPT_TAC ZBOT"
example (c : ℕ) (a : α) : type_of% (ZCONSTR c a) := by
  hol_light "REWRITE_TAC [ZCONSTR; ADD1]"
example (c : ℕ) (a : α) : type_of% (ZCONSTR_ZBOT c a) := by
  hol_light "MATCH_ACCEPT_TAC ZCONSTR_ZBOT"

-- Reassembling the two projections gives exactly the original empty-tree code.
example : HOL.Mathlib.RecTree.encode (HOL.Mathlib.RecTree.empty : HOL.Mathlib.RecTree α) =
    {n : ℕ | n.bodd = true}.piecewise ((fun n => Function.const α (n = 0)) ∘ Nat.div2)
      ((epsilon fun _ => True) ∘ Nat.div2) := by
  rw [HOL.Mathlib.RecTree.encode_empty, ← HOL.Mathlib.RecCoding.tag, ← HOL.Mathlib.RecCoding.interleave,
    HOL.Mathlib.RecCoding.bottom_def]
  exact ZBOT

example (s : Set α) :
    (epsilon fun l : List α => l.Nodup ∧ (l.toFinset : Set α) = s) =
      epsilon (fun l => {x | x ∈ l} = s ∧ l.length = s.ncard) := list_of_set s
example (f : ℕ → β → β) (b : β) : HOL.Const.ITSET f (fun _ => True) b =
    (epsilon fun g : (ℕ → Prop) → β => ∀ l : List ℕ, l.Nodup → g (· ∈ l) = l.foldr f b)
      (fun _ => True) := by
  rw [HOL.Mathlib.total_itset, dite_eq_right]
  exact Set.infinite_univ (α := ℕ)

-- Even the empty set uses the fallback when the recursion has no solution.
example : HOL.Const.ITSET (fun x _ : Bool => x) (fun _ => False) false =
    (ofNonempty : (Bool → Prop) → Bool) (fun _ => False) := by
  rw [HOL.Mathlib.total_itset, dite_eq_left (Set.toFinite _), ite_eq_right]
  intro h
  exact Bool.false_ne_true (h [false, true] [true, false] (by decide) (List.Perm.swap _ _ []))

-- Left commutativity fails away from the seed, but every enumeration
-- computes zero, so this recursion is solvable.
example (s : Finset ℕ) :
    HOL.Const.ITSET (fun i n => if n = 0 then 0 else i) (· ∈ s) 0 = 0 := by
  have hz (l : List ℕ) : l.foldr (fun i n => if n = 0 then 0 else i) 0 = 0 := by
    induction l with
    | nil => rfl
    | cons i l ih => simp only [List.foldr_cons, ih, ite_true]
  refine (HOL.Mathlib.itset_of_finite _ _ _ s.finite_toSet).trans ?_
  rw [ite_eq_left, hz]
  exact fun l m _ _ => (hz l).trans (hz m).symm

end SelectionIntegration
