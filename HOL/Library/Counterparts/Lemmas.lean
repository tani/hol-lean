import HOL.Library.Export.Cart
/-
What the constants that have no counterpart in Lean, but only an automatic definition, are for the arguments
for which HOL Light specifies them: `HD l` is `l.head h` for a list that is not empty, `CARD s` is
the length of a list of the elements of `s`, and so on.
HOL Light is by John Harrison and others; see its LICENSE.
-/
namespace HOL
local notation "HD" => HOL.Const.HD
local notation "TL" => HOL.Const.TL
local notation "EL" => HOL.Const.EL
local notation "LAST" => HOL.Const.LAST
local notation "ZIP" => HOL.Const.ZIP
local notation "MAP2" => HOL.Const.MAP2
local notation "CARD" => HOL.Const.CARD
local notation "ITSET" => HOL.Const.ITSET
variable {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C]

/-! ### Lists -/

theorem HD_eq_head {l : List A} (h : l ≠ []) : HD l = l.head h := by
  cases l with
  | nil => exact (h rfl).elim
  | cons x l => exact HOL.Native.HD ..

theorem TL_eq_tail {l : List A} (h : l ≠ []) : TL l = l.tail := by
  cases l with
  | nil => exact (h rfl).elim
  | cons x l => exact HOL.Native.TL ..

theorem LAST_eq_getLast {l : List A} (h : l ≠ []) : LAST l = l.getLast h := by
  induction l with
  | nil => exact (h rfl).elim
  | cons x l ih =>
    rw [HOL.Native.LAST]
    cases l with
    | nil => rw [ite_eq_left rfl]; rfl
    | cons y l => rw [ite_eq_right (List.cons_ne_nil y l), ih (List.cons_ne_nil y l)]; rfl

theorem EL_eq_getElem {l : List A} {n : Nat} (h : n < l.length) : EL n l = l[n] := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => exact (Nat.not_lt_zero _ h).elim
    | cons x l => rw [(HOL.Native.EL _ 0).1, HOL.Native.HD]; rfl
  | succ n ih =>
    cases l with
    | nil => exact (Nat.not_lt_zero _ h).elim
    | cons x l => rw [(HOL.Native.EL _ n).2, HOL.Native.TL, ih (Nat.lt_of_succ_lt_succ h)]; rfl

theorem ZIP_eq_zip {l : List A} {m : List B} (h : l.length = m.length) : ZIP l m = l.zip m := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => exact (HOL.Native.ZIP (Classical.ofNonempty : A) (Classical.ofNonempty : B) [] []).1
    | cons y m => cases h
  | cons x l ih =>
    cases m with
    | nil => cases h
    | cons y m => rw [(HOL.Native.ZIP x y l m).2, ih (Nat.succ.inj h)]; rfl

theorem MAP2_eq_zipWith {f : A → B → C} {l : List A} {m : List B} (h : l.length = m.length) :
    MAP2 f l m = List.zipWith f l m := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => exact (HOL.Native.MAP2 f Classical.ofNonempty Classical.ofNonempty [] []).1
    | cons y m => cases h
  | cons x l ih =>
    cases m with
    | nil => cases h
    | cons y m => rw [(HOL.Native.MAP2 f x y l m).2, ih (Nat.succ.inj h)]; rfl

/-! ### Finite sets -/

namespace Set

theorem CARD_eq {s : A → Prop} (h : Finite s) : CARD s = (elems s).length := by
  have h' : CARD s = (elems s).foldr (fun _ n => n + 1) 0 := itset_unique (fun _ _ _ => rfl) 0 h
  rw [h']; generalize elems s = l
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.foldr_cons, ih]; rfl

/-- The cardinality of the set of the elements of a list -/
theorem CARD_mem {l : List A} (h : l.Nodup) : CARD (· ∈ l) = l.length :=
  (CARD_eq ⟨l, fun _ h => h⟩).trans (elems_mem h).length_eq

theorem ITSET_eq {f : A → B → B} (comm : ∀ x y z, f x (f y z) = f y (f x z)) (b : B) {s : A → Prop}
    (h : Finite s) : ITSET f s b = (elems s).foldr f b := itset_unique comm b h

/-- A sum of real numbers over the elements of a list -/
theorem sum_mem {l : List A} (h : l.Nodup) (f : A → HOL.Types.real) :
    HOL.Const.sum (· ∈ l) f = l.foldr (fun x a => HOL.Const.real_add (f x) a) (HOL.Const.real_of_num 0) := by
  induction l with
  | nil =>
    rw [show (fun x : A => x ∈ []) = empty from funext fun _ => eq_false List.not_mem_nil]
    exact (HOL.Native.SUM_CLAUSES (B := A)).1 f
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.nodup_cons.mp h
    rw [show (fun y => y ∈ x :: l) = insert x (· ∈ l) from
      funext fun _ => propext <| List.mem_cons.trans Or.comm]
    rw [(HOL.Native.SUM_CLAUSES (A := A)).2 x f _ ⟨l, fun _ h => h⟩, ite_eq_right hx, ih hl]; rfl

end Set

/-- `Fin n` has dimension `n`. -/
theorem Vec.dim_fin (n : Nat) : Vec.dim (Fin (n + 1)) = n + 1 := by
  have e : (fun i => i ∈ List.finRange (n + 1)) = @Set.univ (Fin (n + 1)) :=
    funext fun i => eq_true (List.mem_finRange i)
  have hf : Set.Finite (@Set.univ (Fin (n + 1))) := ⟨List.finRange (n + 1), fun i _ => List.mem_finRange i⟩
  show Export.Cond (Set.Finite Set.univ) (CARD Set.univ) 1 = _
  rw [Export.Cond, ite_eq_left hf, ← e, Set.CARD_mem (List.nodup_finRange _), List.length_finRange]

end HOL
