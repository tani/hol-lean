import HOL

namespace HOL.Tests.ListOps
variable {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C]

example (P : B → A → Prop) (f : A → B) (l : List A) :
    List.Forall₂ P (l.map f) l ↔ ∀ x ∈ l, P (f x) x := Native.ALL2_MAP P f l

example (l : List A) (m : List B) (h : l.length = m.length) :
    (l.zip m).length = m.length := Native.LENGTH_ZIP l m h

example (f : A → B → C) (l : List A) (m : List B) (h : l.length = m.length) :
    (List.zipWith f l m).length = m.length := Native.LENGTH_MAP2 f l m h

example (f : A → B → C → C) (l : List A) (m : List B) (b : C) (h : l.length = m.length) :
    Const.ITLIST2 f l m b = (l.zip m).foldr (Function.uncurry f) b := ITLIST2_eq_foldr b h

hol_export CONS_HD_TL as consHeadTail
example (l : List A) (h : l ≠ []) : l = l.head h :: l.tail := consHeadTail l h

example (l : List A) (h : l ≠ []) : l.dropLast ++ [l.getLast h] = l := Native.APPEND_BUTLAST_LAST l h

example (f : A → B) (n : Nat) (l : List A) (h : n < l.length) :
    (l.map f)[n]'(by simpa using h) = f l[n] := Native.EL_MAP f n l h

example (f : A → B → C) (l : List A) (m : List B) (i : Nat)
    (hl : i < l.length) (hm : i < m.length) :
    (List.zipWith f l m)[i]'(by simp [hl, hm]) = f l[i] m[i] := Native.EL_MAP2 f l m i ⟨hl, hm⟩
example (l : List A) (x : A) : x ∈ l ↔ ∃ i : Fin l.length, x = l.get i := Native.MEM_EXISTS_EL l x
example (l : List A) (h : l ≠ []) :
    l.getLast h = l[l.length - 1]'(by cases l <;> simp_all) :=
  Native.LAST_EL l h

example (a : A) (x y : B) : Const.ASSOC a [(a, x), (a, y)] = x := by
  rw [ASSOC_eq_lookup (by simp)]
  simp [List.lookup]

end HOL.Tests.ListOps
