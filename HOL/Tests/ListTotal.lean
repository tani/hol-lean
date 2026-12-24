import HOL

namespace HOL.Tests.ListTotal
open Mathlib.ListTotal
open scoped Classical
variable {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C]

example (a : A) (l : List A) : (a :: l).tail = l := Native.TL a l
example (a : A) (l : List A) :
    (a :: l).getLast (by simp) = if h : l = [] then a else l.getLast h := Native.LAST a l
example (l m : List A) : (l ++ m).head? = l.head?.or m.head? := Native.HD_APPEND l m
example (l m : List A) : (l ++ m).getLast? = m.getLast?.or l.getLast? := Native.LAST_APPEND l m
example (l m : List A) (n : ℕ) :
    (l ++ m)[n]? = if n < l.length then l[n]? else m[n - l.length]? := Native.EL_APPEND n l m
example (x : A) (l : List A) (n : ℕ) :
    (x :: l)[n]? = if n = 0 then some x else l[n-1]? := Native.EL_CONS n x l
example (l : List A) (n : ℕ) : l[0]? = l.head? ∧ l[n + 1]? = l.tail[n]? := Native.EL l n
example (l : List A) (n : ℕ) : l.tail[n]? = l[n + 1]? := Native.EL_TL l n

example (p : A → Bool) (x : A) (l : List A) :
    (x :: l).filter p = if p x then x :: l.filter p else l.filter p := (Native.FILTER p x l).2
example (p : B → Bool) (f : A → B) (l : List A) :
    (l.map f).filter p = (l.filter (p ∘ f)).map f := Native.FILTER_MAP p f l
example (p : A → Bool) (l m : List A) :
    (l ++ m).filter p = l.filter p ++ m.filter p := Native.FILTER_APPEND p l m
example (p : A → Bool) (l : List A) : (l.filter p).length ≤ l.length := Native.LENGTH_FILTER p l
example (p : A → Bool) (l : List A) (x : A) :
    x ∈ l.filter p ↔ p x ∧ x ∈ l := Native.MEM_FILTER p l x
example (P : A → Prop) (p : A → Bool) (l : List A) :
    (∀ x ∈ l.filter p, P x) ↔ ∀ x ∈ l, p x → P x := Native.ALL_FILTER P p l

example (l m : List A) : l = m ↔ l.length = m.length ∧
    ∀ i (hl : i < l.length) (hm : i < m.length), l[i] = m[i] := Native.LIST_EQ l m
example (l : List A) : List.ofFn l.get = l :=
  Native.LIST_OF_SEQ_EQ_SELF l
example (l : List A) (n : ℕ) : l.length = n ↔ ∃ f : Fin n → A, l = List.ofFn f :=
  Native.LENGTH_EQ_LIST_OF_SEQ l n
example [BEq A] [LawfulBEq A] (a : A) (p : A × B) (l : List (A × B)) :
    (p :: l).lookup a = if a == p.1 then some p.2 else l.lookup a := Native.ASSOC a p l
example [BEq A] [LawfulBEq A] (l : List (A × B)) (a : A) :
    (∃ b, l.lookup a = some b ∧ (a, b) ∈ l) ↔ a ∈ l.map Prod.fst := Native.MEM_ASSOC l a
example (l : List (A × B)) (a : A) :
    (a, (l.lookup a).getD (missing a)) ∈ l ↔ a ∈ l.map Prod.fst := by
  rw [← Mathlib.ListTotal.assoc, mem_assoc]
  exact Native.MEM_ASSOC l a
example (l m : List (A × B)) (a : A) :
    a ∉ l.map Prod.fst ∧ a ∉ m.map Prod.fst → Const.ASSOC a l = Const.ASSOC a m := by
  simp only [hol_native]
  exact fun _ => trivial

-- The first failed index returns HD []; later failures continue at TL [].
example (l : List A) : Const.EL l.length l = (emptyHead : A) := by
  simp only [hol_native]
example (n : ℕ) : (overflow (n + 1) : A) =
    emptyTail.getD n (overflow (n - (emptyTail : List A).length)) :=
  Mathlib.ListObservations.overflow_succ n
example (l m : List A) (i j : ℕ) : l.length ≤ i ∧ m.length ≤ j →
    i - l.length = j - m.length → Const.EL i l = Const.EL j m := by
  simp only [hol_native]
  intro _ h
  rw [h]

example (P : A → B → Prop) (x : A) (l : List A) (m : List B) :
    List.Forall₂ P (x :: l) m ↔ if h : m = [] then False else P x (m.head h) ∧ List.Forall₂ P l m.tail :=
  (Native.ALL2_DEF P x m l).2

example (x : A) (y : B) (l : List A) (m : List B) :
    (x :: l).zip (y :: m) = (x, y) :: l.zip m := (Native.ZIP x y l m).2
example (f : A → B → C) (x : A) (y : B) (l : List A) (m : List B) :
    List.zipWith f (x :: l) (y :: m) = f x y :: List.zipWith f l m := (Native.MAP2 f x y l m).2
example (f : A → B → C → C) (b : C) (x : A) (y : B) (l : List A) (m : List B) :
    ((x :: l).zip (y :: m)).foldr (Function.uncurry f) b =
      f x y ((l.zip m).foldr (Function.uncurry f) b) := (Native.ITLIST2 b f x y l m).2

-- The defining equations consume successive entries of any stream.
example (x : A) (l : List A) (s : ℕ → B) :
    (x :: l).zip (List.ofFn fun i : Fin (l.length + 1) => s i) =
      (x, s 0) :: l.zip (List.ofFn fun i : Fin l.length => s (i.val + 1)) :=
  (Native.ZIP_DEF x l s).2
example (f : A → B → C) (x : A) (l : List A) (s : ℕ → B) :
    List.zipWith f (x :: l) (List.ofFn fun i : Fin (l.length + 1) => s i) =
      f x (s 0) :: List.zipWith f l (List.ofFn fun i : Fin l.length => s (i.val + 1)) :=
  (Native.MAP2_DEF f x l s).2
example (b : C) (f : A → B → C → C) (x : A) (l : List A) (s : ℕ → B) :
    ((x :: l).zip (List.ofFn fun i : Fin (l.length + 1) => s i)).foldr (Function.uncurry f) b =
      f x (s 0) ((l.zip (List.ofFn fun i : Fin l.length => s (i.val + 1))).foldr
        (Function.uncurry f) b) :=
  (Native.ITLIST2_DEF b f x l s).2

-- Specializing the stream to EL on [] recovers the actual HOL tail.
example (x : A) (l : List A) : Const.ZIP (x :: l) ([] : List B) =
    (x, Const.HD []) :: Const.ZIP l (Const.TL []) := by
  have h := (Native.ZIP_DEF x l (fun i => Const.EL i ([] : List B))).2
  simp only [(Mathlib.ListOps.rawEL [] 0).1, (Mathlib.ListOps.rawEL [] _).2] at h
  rw [zip_indices, zip_indices]
  exact h

example (l : List A) (m : List B) : (Const.ZIP l m).take m.length = l.zip m := by
  simp only [hol_native]
example (f : A → B → C) (l : List A) (m : List B) :
    (Const.MAP2 f l m).take m.length = List.zipWith f l m := by simp only [hol_native]
example (f : A → B → C → C) (b : C) (l : List A) (m : List B) :
    Const.ITLIST2 f (l.take m.length) m b = (l.zip m).foldr (Function.uncurry f) b := by
  simp only [hol_native]

-- A missing right suffix is neither truncated nor filled by repeating HD [].
example (x y z : A) (b : B) : Const.ZIP [x, y, z] [b] =
    [(x, b), (y, Const.HD []), (z, Const.HD (Const.TL []))] := by
  rw [Mathlib.ListTotal.zip, head_nil, tail_nil, Mathlib.ListTotal.head]
  rfl

-- Projecting the left side never needs padding. The right side is a
-- prefix when it is longer, and a common index needs no length equality.
example (l : List A) (m : List B) : (Const.ZIP l m).length = l.length := by
  simpa using congrArg List.length (zip_fst l m)
example (x : A) (y z : B) : (Const.ZIP [x] [y, z]).map Prod.snd = [y] := by
  rw [zip_snd _ _ (by simp)]
  rfl
example (l : List A) (m : List B) (i : ℕ) :
    i < l.length ∧ i < m.length → (Const.EL i (Const.ZIP l m)).1 ∈ l := by
  simp only [hol_native]
  intro h
  rw [List.getElem_zip]
  exact List.getElem_mem h.1
example (l : List A) (n : ℕ) :
    n ≤ l.length → (List.range n).map (fun i => Const.EL i l) = l.take n := by
  simp only [hol_native]
  intro h
  apply List.ext_getElem (by simp [h])
  intro i h₁ h₂
  rw [List.getElem_ofFn, List.getElem_take]

example (l : List A) (n : ℕ) : l.length = n ↔ ∃ f : Fin n → A, l = List.ofFn f := by
  hol_light "MATCH_ACCEPT_TAC LENGTH_EQ_LIST_OF_SEQ"
example (s : ℕ → A) (i n : ℕ) : i < n → ((List.range n).map s)[i]? = some (s i) := by
  hol_light "SIMP_TAC[LENGTH_LIST_OF_SEQ; EL_LIST_OF_SEQ]"
example (a : A) (x y : B) (l : List (A × B)) : ((a, x) :: (a, y) :: l).lookup a = some x := by
  hol_light "REWRITE_TAC[ASSOC; MEM; MAP; FST; SND]"
example (l : List (A × B)) (a : A) :
    (∃ b, l.lookup a = some b ∧ (a, b) ∈ l) ↔ a ∈ l.map Prod.fst := by
  hol_light "MATCH_ACCEPT_TAC MEM_ASSOC"
example (l : List A) (m : List B) : l.length = m.length → (l.zip m).map Prod.fst = l := by
  hol_light "DISCH_TAC THEN ASM_REWRITE_TAC[LE_REFL] THEN MATCH_MP_TAC MAP_FST_ZIP THEN ASM_REWRITE_TAC[]"
example (f : A → B → C → C) (b : C) (x : A) (y : B) :
    ([x].zip [y]).foldr (Function.uncurry f) b = f x y b := by
  hol_light "REWRITE_TAC[LENGTH; LE_REFL; ITLIST2]"
example (l : List A) : ∀ h : l ≠ [], l = l.head h :: l.tail := by
  hol_light "DISCH_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONS_HD_TL THEN ASM_REWRITE_TAC[]"
example (x : A) (l : List A) : (x :: l).head? = some x ∧ (x :: l).tail? = some l := by
  hol_light "REWRITE_TAC[HD; TL; NOT_CONS_NIL]"

example (l m : List A) : (l ++ m).head? = l.head?.or m.head? := by
  hol_light "MATCH_ACCEPT_TAC HD_APPEND"
example (l m : List A) : (l ++ m).getLast? = m.getLast?.or l.getLast? := by
  hol_light "MATCH_ACCEPT_TAC LAST_APPEND"
example (l m : List A) (i : ℕ) :
    (l ++ m)[i]? = if i < l.length then l[i]? else m[i - l.length]? := by
  hol_light "MATCH_ACCEPT_TAC EL_APPEND"
example (l : List A) (i : ℕ) : l.tail[i]? = l[i + 1]? := by
  hol_light "MATCH_ACCEPT_TAC EL_TL"
example (x : A) (l : List A) (i : ℕ) :
    (x :: l)[i]? = if i = 0 then some x else l[i - 1]? := by
  hol_light "MATCH_ACCEPT_TAC EL_CONS"
example [BEq A] [LawfulBEq A] (a : A) (p : A × B) (l : List (A × B)) :
    (p :: l).lookup a = if a == p.1 then some p.2 else l.lookup a := by
  hol_light "MATCH_ACCEPT_TAC ASSOC"
example (p : B → Bool) (f : A → B) (l : List A) :
    (l.map f).filter p = (l.filter (p ∘ f)).map f := by
  hol_light "REWRITE_TAC[FILTER_MAP; o_DEF]"
example (x : A) (y : B) : ∀ (l : List A) (m : List B), ([] : List A).zip ([] : List B) = [] ∧
    (x :: l).zip (y :: m) = (x, y) :: l.zip m := by
  hol_light "REWRITE_TAC[ZIP]"

example (x : A) : ∀ (l : List A) (s : ℕ → B), ([] : List A).zip ([] : List B) = [] ∧
    (x :: l).zip (List.ofFn fun i : Fin (l.length + 1) => s i) =
      (x, s 0) :: l.zip (List.ofFn fun i : Fin l.length => s (i.val + 1)) := by
  hol_light "REWRITE_TAC[ZIP_DEF]"
example (f : A → B → C) (x : A) : ∀ (l : List A) (s : ℕ → B), List.zipWith f [] [] = [] ∧
    List.zipWith f (x :: l) (List.ofFn fun i : Fin (l.length + 1) => s i) =
      f x (s 0) :: List.zipWith f l (List.ofFn fun i : Fin l.length => s (i.val + 1)) := by
  hol_light "REWRITE_TAC[MAP2_DEF]"
example (b : C) (f : A → B → C → C) (x : A) : ∀ (l : List A) (s : ℕ → B),
    (([] : List A).zip ([] : List B)).foldr (Function.uncurry f) b = b ∧
    ((x :: l).zip (List.ofFn fun i : Fin (l.length + 1) => s i)).foldr (Function.uncurry f) b =
      f x (s 0) ((l.zip (List.ofFn fun i : Fin l.length => s (i.val + 1))).foldr
        (Function.uncurry f) b) := by
  hol_light "REWRITE_TAC[ITLIST2_DEF]"

-- Neither the missing keys nor the overflow offsets need to agree.
example (a b : A) (l m : List (A × B)) :
    a ∉ l.map Prod.fst → b ∉ m.map Prod.fst → l.lookup a = m.lookup b := by
  hol_light "REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]"
example (l m : List A) (i j : ℕ) :
    ¬ i < l.length → ¬ j < m.length → l[i]? = m[j]? := by
  hol_light "REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]"

-- The exact exceptional values translate back even when they occur alone.
example (n : ℕ) : (overflow (n + 1) : A) =
    emptyTail.getD n (overflow (n - (emptyTail : List A).length)) := by
  hol_light "REWRITE_TAC[GSYM ADD1; EL]"
example (l : List A) : l ≠ [] → l = l.headD emptyHead :: l.tail?.getD emptyTail := by
  hol_light "MATCH_ACCEPT_TAC CONS_HD_TL"
example (l : List A) : l ≠ [] → l.dropLast ++ [l.getLastD emptyLast] = l := by
  hol_light "MATCH_ACCEPT_TAC APPEND_BUTLAST_LAST"
example (a b : A) (y : B) :
    b ≠ a → ([(b, y)].lookup a).getD (missing a) = (missing a : B) := by
  hol_light "DISCH_TAC THEN ASM_REWRITE_TAC[ASSOC; FST; SND]"

-- Supplied defaults are used only on failure; do not equate them to HOL's.
example (d x : A) (l : List A) : (x :: l).head?.getD d = x ∧
    (x :: l).tail?.getD [d] = l ∧ [x].getLast?.getD d = x := by
  hol_light "REWRITE_TAC[NOT_CONS_NIL; HD; TL; LAST]"
example (d : A) (l : List A) : l[l.length]?.getD d = d := by
  hol_light "REWRITE_TAC[LT_REFL]"
example (a b : A) (y d : B) : b ≠ a → ([(b, y)].lookup a).getD d = d := by
  hol_light "DISCH_TAC THEN ASM_REWRITE_TAC[MAP; FST; MEM; EQ_SYM_EQ]"

end HOL.Tests.ListTotal
