import HOL.Library.Counterparts.Lists
import HOL.Frontend.Commands
import HOL.Mathlib.Guarded

namespace HOL

/- Export the defining equations before installing any list presentation rules. -/
namespace Mathlib.ListOps
hol_export HD as rawHD
hol_export TL as rawTL
hol_export EL as rawEL
hol_export LAST as rawLAST
hol_export ZIP as rawZIP
hol_export MAP2 as rawMAP2
hol_export EL_MAP2 as rawELMap2
hol_export ITLIST2 as rawITLIST2
hol_export ALL2 as rawALL2
hol_export ASSOC as rawASSOC
hol_export OUTL as rawOUTL
hol_export OUTR as rawOUTR
end Mathlib.ListOps

open Mathlib.ListOps
local notation "HD" => HOL.Const.HD
local notation "TL" => HOL.Const.TL
local notation "EL" => HOL.Const.EL
local notation "LAST" => HOL.Const.LAST
local notation "ZIP" => HOL.Const.ZIP
local notation "MAP2" => HOL.Const.MAP2
variable {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C]

/-! ### Lists -/

theorem HD_eq_head {l : List A} (h : l ≠ []) : HD l = l.head h := by
  cases l with
  | nil => exact (h rfl).elim
  | cons x l => exact rawHD ..

theorem TL_eq_tail {l : List A} (h : l ≠ []) : TL l = l.tail := by
  cases l with
  | nil => exact (h rfl).elim
  | cons x l => exact rawTL ..

theorem LAST_eq_getLast {l : List A} (h : l ≠ []) : LAST l = l.getLast h := by
  induction l with
  | nil => exact (h rfl).elim
  | cons x l ih =>
    rw [rawLAST]
    cases l with
    | nil => rw [ite_eq_left rfl]; rfl
    | cons y l => rw [ite_eq_right (List.cons_ne_nil y l), ih (List.cons_ne_nil y l)]; rfl

theorem EL_eq_getElem {l : List A} {n : Nat} (h : n < l.length) : EL n l = l[n] := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => exact (Nat.not_lt_zero _ h).elim
    | cons x l => rw [(rawEL _ 0).1, rawHD]; rfl
  | succ n ih =>
    cases l with
    | nil => exact (Nat.not_lt_zero _ h).elim
    | cons x l => rw [(rawEL _ n).2, rawTL, ih (Nat.lt_of_succ_lt_succ h)]; rfl

theorem ZIP_eq_zip {l : List A} {m : List B} (h : l.length = m.length) : ZIP l m = l.zip m := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => exact (rawZIP (Classical.ofNonempty : A) (Classical.ofNonempty : B) [] []).1
    | cons y m => cases h
  | cons x l ih =>
    cases m with
    | nil => cases h
    | cons y m => rw [(rawZIP x y l m).2, ih (Nat.succ.inj h)]; rfl

theorem MAP2_eq_zipWith {f : A → B → C} {l : List A} {m : List B} (h : l.length = m.length) :
    MAP2 f l m = List.zipWith f l m := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => exact (rawMAP2 f Classical.ofNonempty Classical.ofNonempty [] []).1
    | cons y m => cases h
  | cons x l ih =>
    cases m with
    | nil => cases h
    | cons y m => rw [(rawMAP2 f x y l m).2, ih (Nat.succ.inj h)]; rfl

theorem ITLIST2_eq_foldr {f : A → B → C → C} {l : List A} {m : List B} (b : C)
    (h : l.length = m.length) :
    Const.ITLIST2 f l m b = (l.zip m).foldr (Function.uncurry f) b := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => exact (rawITLIST2 b f Classical.ofNonempty Classical.ofNonempty [] []).1
    | cons y m => cases h
  | cons x l ih =>
    cases m with
    | nil => cases h
    | cons y m => rw [(rawITLIST2 b f x y l m).2, ih (Nat.succ.inj h)]; rfl

@[hol_native] theorem ALL2_eq_forall₂ (P : A → B → Prop) : Const.ALL2 P = List.Forall₂ P := by
  funext l m
  apply propext
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => exact iff_of_true ((rawALL2 P Classical.ofNonempty Classical.ofNonempty [] []).1.mpr trivial) .nil
    | cons y m =>
      rw [(rawALL2 P Classical.ofNonempty y [] m).2.2.1]
      exact ⟨False.elim, fun h => nomatch h⟩
  | cons x l ih =>
    cases m with
    | nil =>
      rw [(rawALL2 P x Classical.ofNonempty l []).2.1]
      exact ⟨False.elim, fun h => nomatch h⟩
    | cons y m => rw [(rawALL2 P x y l m).2.2.2, ih, List.forall₂_cons]

open scoped Classical in
theorem ASSOC_eq_lookup {a : A} {l : List (A × B)} (h : (l.lookup a).isSome) :
    Const.ASSOC a l = (l.lookup a).get h := by
  induction l with
  | nil => cases h
  | cons p l ih =>
    rw [rawASSOC]
    by_cases e : p.1 = a
    · simp [List.lookup, e]
    · have ne : (a == p.1) = false := by simp [Ne.symm e]
      simp only [List.lookup, e, ne, ↓reduceIte] at h ⊢
      exact ih h

attribute [hol_guarded] HD_eq_head TL_eq_tail LAST_eq_getLast EL_eq_getElem
  ZIP_eq_zip MAP2_eq_zipWith ITLIST2_eq_foldr ASSOC_eq_lookup

namespace Mathlib.ListOps

-- Only the matching projection is specified for each summand.
@[hol_native] theorem native_outl (x : A) :
    Const.OUTL (Sum.inl x : A ⊕ B) = (Sum.inl x : A ⊕ B).getLeft rfl := rawOUTL x
@[hol_native] theorem native_outr (y : B) :
    Const.OUTR (Sum.inr y : A ⊕ B) = (Sum.inr y : A ⊕ B).getRight rfl := rawOUTR y

@[hol_native] theorem native_iso (f : A → B) (g : B → A) :
    Const.ISO f g = (Function.RightInverse g f ∧ Function.LeftInverse g f) := rfl

omit [Nonempty A] in
@[hol_guarded] theorem el_map (f : A → B) (l : List A) (n : Nat) (h : n < l.length) :
    EL n (l.map f) = (l.map f)[n]'(by simpa using h) := EL_eq_getElem _

omit [Nonempty A] in
@[hol_guarded] theorem el_range (f : Nat → B) (n i : Nat) (h : i < n) :
    EL i ((List.range n).map f) = ((List.range n).map f)[i]'(by simpa using h) :=
  EL_eq_getElem _

@[hol_guarded] theorem el_last (l : List A) (h : l ≠ []) :
    EL (l.length - 1) l = l[l.length - 1]'(by cases l <;> simp_all) :=
  EL_eq_getElem _

-- The entire MAP2 needs equal lengths; an individual entry only needs
-- to exist in both arguments.
@[hol_guarded] theorem el_map2 (f : A → B → C) (l : List A) (m : List B) (i : Nat)
    (hl : i < l.length) (hm : i < m.length) :
    EL i (Const.MAP2 f l m) = (List.zipWith f l m)[i]'(by simp [hl, hm]) := by
  rw [rawELMap2 f l m i ⟨hl, hm⟩, EL_eq_getElem hl, EL_eq_getElem hm, List.getElem_zipWith]

@[hol_native] theorem exists_el (l : List A) (x : A) :
    (∃ i < l.length, x = EL i l) = (∃ i : Fin l.length, x = l.get i) := by
  apply propext
  exact ⟨fun ⟨i, h, hp⟩ => ⟨⟨i, h⟩, hp.trans (EL_eq_getElem h)⟩,
    fun ⟨i, hp⟩ => ⟨i.val, i.isLt, hp.trans (EL_eq_getElem i.isLt).symm⟩⟩

@[hol_guarded] theorem hd_reverse (l : List A) (h : l ≠ []) :
    HD l.reverse = l.reverse.head (by simpa using h) := HD_eq_head _

@[hol_guarded] theorem last_reverse (l : List A) (h : l ≠ []) :
    LAST l.reverse = l.reverse.getLast (by simpa using h) := LAST_eq_getLast _

open scoped Classical in
@[hol_guarded] theorem assoc_mem (a : A) (l : List (A × B)) (h : a ∈ l.map Prod.fst) :
    Const.ASSOC a l = (l.lookup a).get (by simpa [List.mem_map] using h) := ASSOC_eq_lookup _

@[hol_light_simp] theorem forall₂ (P : A → B → Prop) :
    List.Forall₂ P = Const.ALL2 P := (ALL2_eq_forall₂ P).symm

@[hol_light_simp] theorem head (l : List A) (h : l ≠ []) :
    l.head h = HD l := (HD_eq_head h).symm

@[hol_light_simp] theorem tail (l : List A) (h : l ≠ []) :
    l.tail = TL l := (TL_eq_tail h).symm

@[hol_light_simp] theorem getLast (l : List A) (h : l ≠ []) :
    l.getLast h = LAST l := (LAST_eq_getLast h).symm

@[hol_light_simp] theorem getElem (l : List A) (n : Nat) (h : n < l.length) :
    l[n] = EL n l := (EL_eq_getElem h).symm

@[hol_light_simp] theorem zip (l : List A) (m : List B) (h : l.length = m.length) :
    l.zip m = ZIP l m := (ZIP_eq_zip h).symm

@[hol_light_simp] theorem zipWith (f : A → B → C) (l : List A) (m : List B)
    (h : l.length = m.length) : List.zipWith f l m = MAP2 f l m := (MAP2_eq_zipWith h).symm

@[hol_light_simp] theorem foldr (f : A → B → C → C) (l : List A) (m : List B) (b : C)
    (h : l.length = m.length) :
    (l.zip m).foldr (Function.uncurry f) b = Const.ITLIST2 f l m b := (ITLIST2_eq_foldr b h).symm

open scoped Classical in
@[hol_light_simp] theorem lookup (a : A) (l : List (A × B)) (h : (l.lookup a).isSome) :
    (l.lookup a).get h = Const.ASSOC a l := (ASSOC_eq_lookup h).symm

end Mathlib.ListOps

end HOL
