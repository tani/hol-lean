import HOL.Mathlib.ListTotal

namespace HOL.Mathlib.ListObservations
open ListTotal
open ListOps (rawEL rawTL)
variable {A B : Type}

-- Reading a default cannot in general distinguish `none` from `some d`.
-- Cancel it only after proving that the two observations fail together.
private theorem observe {a b : Option A} (d : A) (h : a = none ↔ b = none) :
    (a.getD d = b.getD d) = (a = b) := by
  cases a <;> cases b <;> simp_all

private theorem or_getD (a b : Option A) (d : A) (p : Prop) [Decidable p] (h : a = none ↔ p) :
    (a.or b).getD d = if p then b.getD d else a.getD d := by
  cases a <;> simp_all

variable [Nonempty A] [Nonempty B]

theorem head_append (l m : List A) [Decidable (l = [])] :
    (Const.HD (l ++ m) = if l = [] then Const.HD m else Const.HD l) =
      ((l ++ m).head? = l.head?.or m.head?) := by
  rw [← observe emptyHead (by simp only [List.head?_eq_none_iff, Option.or_eq_none_iff,
    List.append_eq_nil_iff]), or_getD _ _ _ (l = []) List.head?_eq_none_iff]
  simp only [← List.headD_eq_head?_getD, ListTotal.head]

theorem last_append (l m : List A) [Decidable (m = [])] :
    (Const.LAST (l ++ m) = if m = [] then Const.LAST l else Const.LAST m) =
      ((l ++ m).getLast? = m.getLast?.or l.getLast?) := by
  rw [← observe emptyLast (by simp only [List.getLast?_eq_none_iff, Option.or_eq_none_iff,
    List.append_eq_nil_iff, and_comm]), or_getD _ _ _ (m = []) List.getLast?_eq_none_iff]
  simp only [last?_getD, ListTotal.last]

-- At equal offsets past the end, even the exact exceptional values agree.
private theorem index_eq (l m : List A) (i j : ℕ) (bounds : i < l.length ↔ j < m.length)
    (offset : i - l.length = j - m.length) :
    (Const.EL i l = Const.EL j m) = (l[i]? = m[j]?) := by
  rw [ListTotal.el, ListTotal.el, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, offset]
  exact observe _ (by simp only [List.getElem?_eq_none_iff, ← not_lt, bounds])

theorem index_append (i : ℕ) (l m : List A) [Decidable (i < l.length)] :
    (Const.EL i (l ++ m) = if i < l.length then Const.EL i l else Const.EL (i - l.length) m) =
      ((l ++ m)[i]? = if i < l.length then l[i]? else m[i - l.length]?) := by
  split <;> apply index_eq <;> simp only [List.length_append] <;> omega

theorem index_cons (i : ℕ) (a : A) (l : List A) [Decidable (i = 0)] :
    (Const.EL i (a :: l) = if i = 0 then a else Const.EL (i - 1) l) =
      ((a :: l)[i]? = if i = 0 then some a else l[i - 1]?) := by
  split
  · subst i; simp [el_cons_zero]
  · apply index_eq <;> simp only [List.length_cons] <;> omega

theorem index_zero (l : List A) :
    (Const.EL 0 l = Const.HD l) = (l[0]? = l.head?) := by
  rw [ListTotal.el, ListTotal.head, List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, Nat.zero_sub]
  exact observe emptyHead (by rw [List.head?_eq_getElem?])

theorem overflow_succ (i : ℕ) : (overflow (i + 1) : A) =
    emptyTail.getD i (overflow (i - (emptyTail : List A).length)) := by
  rw [← ListTotal.el, ← tail_nil, ← el_nil]
  exact (rawEL [] i).2

theorem index_tail (l : List A) (i : ℕ) :
    (Const.EL i (Const.TL l) = Const.EL (i + 1) l) = (l.tail[i]? = l[i + 1]?) := by
  cases l with
  | nil =>
    -- TL [] need not be []. The recurrence still gives the same failure.
    rw [← (rawEL [] i).2]
    simp
  | cons a l =>
    rw [rawTL, List.tail_cons]
    apply index_eq <;> simp

theorem index_succ (l : List A) (i : ℕ) :
    (Const.EL (i + 1) l = Const.EL i (Const.TL l)) = (l[i + 1]? = l.tail[i]?) := by
  rw [eq_comm (a := Const.EL (i + 1) l), index_tail, eq_comm (a := l.tail[i]?)]

open Classical in
theorem lookup_step [BEq A] [LawfulBEq A] (a : A) (p : A × B) (l : List (A × B)) :
    (Const.ASSOC a (p :: l) = if p.1 = a then p.2 else Const.ASSOC a l) =
      ((p :: l).lookup a = if a == p.1 then some p.2 else l.lookup a) := by
  have fail : (p :: l).lookup a = none ↔ (if a == p.1 then some p.2 else l.lookup a) = none := by
    by_cases h : a = p.1 <;> simp [h]
  rw [← observe (missing a) fail, assoc_lookup, assoc_lookup]
  by_cases h : a = p.1 <;> simp [h, Ne.symm]

open Classical in
theorem lookup_all :
    (∀ (a : A) (p : A × B) l,
      Const.ASSOC a (p :: l) = if p.1 = a then p.2 else Const.ASSOC a l) =
    (∀ [BEq A] [LawfulBEq A] (a : A) (p : A × B) l,
      (p :: l).lookup a = if a == p.1 then some p.2 else l.lookup a) := by
  apply propext
  exact ⟨fun h _ _ a p l => (lookup_step a p l).mp (h a p l),
    fun h a p l => (lookup_step a p l).mpr (h a p l)⟩

open Classical in
theorem mem_all :
    (∀ (l : List (A × B)) (a : A), (a, Const.ASSOC a l) ∈ l ↔ a ∈ l.map Prod.fst) =
    (∀ [BEq A] [LawfulBEq A] (l : List (A × B)) (a : A),
      (∃ b, l.lookup a = some b ∧ (a, b) ∈ l) ↔ a ∈ l.map Prod.fst) := by
  apply propext
  constructor
  · intro h _ _ l a
    rw [← mem_assoc a l]
    exact h l a
  · intro h l a
    rw [mem_assoc a l]
    exact h l a

-- Comparing independent observations cannot assume synchronized failure.
-- Equality of the success graphs also covers the case of two missing values.
section
omit [Nonempty A] [Nonempty B]

private theorem graph_eq (a b : Option A) :
    a = b ↔ ∀ x, a = some x ↔ b = some x := by
  cases a <;> cases b <;> simp

@[hol_light_simp low] theorem compare_index (l m : List A) (i j : ℕ) :
    l[i]? = m[j]? ↔ ∀ x, l[i]? = some x ↔ m[j]? = some x := graph_eq _ _

@[hol_light_simp low] theorem compare_head (l m : List A) :
    l.head? = m.head? ↔ ∀ x, l.head? = some x ↔ m.head? = some x := graph_eq _ _

@[hol_light_simp low] theorem compare_last (l m : List A) :
    l.getLast? = m.getLast? ↔ ∀ x, l.getLast? = some x ↔ m.getLast? = some x := graph_eq _ _

@[hol_light_simp low] theorem compare_tail (l m : List A) :
    l.tail? = m.tail? ↔ ∀ xs, l.tail? = some xs ↔ m.tail? = some xs := graph_eq _ _

@[hol_light_simp low] theorem compare_lookup [BEq A] (l m : List (A × B)) (a b : A) :
    l.lookup a = m.lookup b ↔ ∀ v, l.lookup a = some v ↔ m.lookup b = some v := graph_eq _ _

end

-- Quantify over the actual Boolean argument accepted by List.filter, not
-- a proposition wrapped in a noncomputable `decide` at each call site.
omit [Nonempty A] in
private theorem forall_filter (F : (A → Prop) → Prop) :
    (∀ p, F p) = (∀ p : A → Bool, F fun x => p x = true) := by
  classical
  apply propext
  refine ⟨fun h p => h _, fun h p => ?_⟩
  simpa only [decide_eq_true_eq] using h (fun x => decide (p x))

omit [Nonempty A] in
@[hol_native] theorem filter_bool (p : A → Bool) (l : List A) :
    l.filter (fun x => @decide (p x = true) (Classical.propDecidable _)) = l.filter p := by
  simp only [Bool.decide_eq_true]

omit [Nonempty A] [Nonempty B] in
@[hol_native] theorem filter_comp (p : B → Bool) (f : A → B) (l : List A) :
    l.filter (fun x => @decide (((fun y => p y = true) ∘ f) x) (Classical.propDecidable _)) =
      l.filter (p ∘ f) := by
  simp only [Function.comp_def, Bool.decide_eq_true]

open Lean Meta in
simproc ↓ [hol_native] filterBinder (∀ _, _) := fun e => do
  let .forallE n t b bi := e | return .continue
  unless t.isArrow && t.bindingBody!.isProp && b.containsConst (· == ``List.filter) do
    return .continue
  let p := Expr.fvar (← mkFreshFVarId)
  unless ((b.instantiate1 p).find? fun a =>
      a.isAppOfArity ``List.filter 3 && a.appFn!.appArg!.containsFVar p.fvarId!).isSome do
    return .continue
  let h ← mkAppM ``forall_filter #[.lam n t b bi]
  return .visit { expr := (← inferType h).appArg!, proof? := some h }

omit [Nonempty A] [Nonempty B] in
private theorem cut (u : List A) (v : List B) : (u.take v.length).zip v = u.zip v := by
  calc
    _ = (u.zip v).take v.length := by
      rw [List.zip_eq_zipWith, List.zip_eq_zipWith, List.take_zipWith, List.take_length]
    _ = _ := List.take_of_length_le (by simp)

-- A universally quantified pair of tails can be shortened on the left
-- or extended on the right. This works for *any* joint observation of
-- the two zips; it does not equate the operations on fixed unequal inputs.
theorem forall_zip_cons (x : A) (y : B) (P : List (A × B) → List (A × B) → Prop) :
    (∀ l m, P (Const.ZIP (x :: l) (y :: m)) (Const.ZIP l m)) =
    (∀ l m, P ((x :: l).zip (y :: m)) (l.zip m)) := by
  apply propext
  constructor
  · intro h l m
    have le : (l.take m.length).length ≤ m.length := by simp
    have e := h (l.take m.length) m
    rw [zip_of_le _ _ (by simp), zip_of_le _ _ le, cut,
        ← List.take_succ_cons, ← List.length_cons (a := y), cut] at e
    exact e
  · intro h l m
    rw [ListTotal.zip, ListTotal.zip, pad_cons]
    exact h l _

variable {C : Type} [Nonempty C]

-- Taking the common prefix discards exactly the exceptional suffix. The
-- fold must truncate its input, not attempt to remove values from its result.
theorem zip_take (l : List A) (m : List B) :
    (Const.ZIP l m).take m.length = l.zip m := by
  rw [ListTotal.zip, List.zip_eq_zipWith, List.take_zipWith, List.take_left]
  exact cut l m

theorem map_take (f : A → B → C) (l : List A) (m : List B) :
    (Const.MAP2 f l m).take m.length = List.zipWith f l m := by
  rw [map₂, ← List.map_uncurry_zip_eq_zipWith, ← ListTotal.zip, ← List.map_take,
    zip_take, List.map_uncurry_zip_eq_zipWith]

theorem fold_take (f : A → B → C → C) (b : C) (l : List A) (m : List B) :
    Const.ITLIST2 f (l.take m.length) m b = (l.zip m).foldr (Function.uncurry f) b := by
  rw [fold₂_of_le _ _ _ _ (by simp), cut]

theorem zip_step (x : A) (y : B) :
    (∀ l m, Const.ZIP ([] : List A) ([] : List B) = [] ∧
      Const.ZIP (x :: l) (y :: m) = (x, y) :: Const.ZIP l m) =
    (∀ l m, ([] : List A).zip ([] : List B) = [] ∧
      (x :: l).zip (y :: m) = (x, y) :: l.zip m) := by
  rw [zip_of_le [] [] (by simp)]
  exact forall_zip_cons x y fun u v => ([] : List A).zip ([] : List B) = [] ∧ u = (x, y) :: v

private theorem map_zip (f : A → B → C) (l : List A) (m : List B) :
    (Const.ZIP l m).map (Function.uncurry f) = Const.MAP2 f l m := by
  rw [ListTotal.zip, map₂, List.map_uncurry_zip_eq_zipWith]

private theorem fold_zip (f : A → B → C → C) (b : C) (l : List A) (m : List B) :
    (Const.ZIP l m).foldr (Function.uncurry f) b = Const.ITLIST2 f l m b := by
  rw [ListTotal.zip, fold₂]

theorem map_step (f : A → B → C) (x : A) (y : B) :
    (∀ l m, Const.MAP2 f [] [] = [] ∧
      Const.MAP2 f (x :: l) (y :: m) = f x y :: Const.MAP2 f l m) =
    (∀ l m, List.zipWith f [] [] = [] ∧
      List.zipWith f (x :: l) (y :: m) = f x y :: List.zipWith f l m) := by
  simp only [map₂_of_le f [] [] (by simp), ← map_zip, ← List.map_uncurry_zip_eq_zipWith]
  exact forall_zip_cons x y fun u v => ([] : List C) = [] ∧
    u.map (Function.uncurry f) = f x y :: v.map (Function.uncurry f)

theorem fold_step (b : C) (f : A → B → C → C) (x : A) (y : B) :
    (∀ l m, Const.ITLIST2 f [] [] b = b ∧
      Const.ITLIST2 f (x :: l) (y :: m) b = f x y (Const.ITLIST2 f l m b)) =
    (∀ l m, (([] : List A).zip ([] : List B)).foldr (Function.uncurry f) b = b ∧
      ((x :: l).zip (y :: m)).foldr (Function.uncurry f) b =
        f x y ((l.zip m).foldr (Function.uncurry f) b)) := by
  simp only [← fold_zip, zip_of_le ([] : List A) ([] : List B) (by simp)]
  exact forall_zip_cons x y fun u v => b = b ∧
    u.foldr (Function.uncurry f) b = f x y (v.foldr (Function.uncurry f) b)

-- For each left tail, only a finite window of the right input is observed.
-- Every stream realizes such a window on an actual list, and EL gives a
-- stream for every list (including []), with TL acting as the shift.
theorem forall_zip_window (x : A)
    (P : List A → List (A × B) → List (A × B) → B → List (A × B) → Prop) :
    (∀ m l, P l (Const.ZIP [] m) (Const.ZIP (x :: l) m) (Const.HD m)
      (Const.ZIP l (Const.TL m))) =
    (∀ (l : List A) (s : ℕ → B), P l ([].zip ([] : List B))
      ((x :: l).zip (List.ofFn fun i : Fin (l.length + 1) => s i)) (s 0)
      (l.zip (List.ofFn fun i : Fin l.length => s (i.val + 1)))) := by
  apply propext
  constructor
  · intro h l s
    have e := h (List.ofFn fun i : Fin (l.length + 1) => s i) l
    rw [zip_of_le [] _ (by simp), List.zip_nil_left, zip_of_le _ _ (by simp),
      List.ofFn_succ, ListOps.rawHD, rawTL, zip_of_le _ _ (by simp)] at e
    rw [List.ofFn_succ]
    exact e
  · intro h m l
    have e := h l (fun i => Const.EL i m)
    simp only [(rawEL m 0).1, (rawEL m _).2] at e
    rw [zip_of_le [] _ (by simp), List.zip_nil_left, zip_indices, zip_indices]
    exact e

theorem zip_window (x : A) :
    (∀ m l, Const.ZIP ([] : List A) (m : List B) = [] ∧
      Const.ZIP (x :: l) m = (x, Const.HD m) :: Const.ZIP l (Const.TL m)) =
    (∀ (l : List A) (s : ℕ → B), ([] : List A).zip ([] : List B) = [] ∧
      (x :: l).zip (List.ofFn fun i : Fin (l.length + 1) => s i) =
        (x, s 0) :: l.zip (List.ofFn fun i : Fin l.length => s (i.val + 1))) :=
  forall_zip_window x fun _ z u y v => z = [] ∧ u = (x, y) :: v

theorem map_window (f : A → B → C) (x : A) :
    (∀ m l, Const.MAP2 f [] m = [] ∧
      Const.MAP2 f (x :: l) m = f x (Const.HD m) :: Const.MAP2 f l (Const.TL m)) =
    (∀ (l : List A) (s : ℕ → B), List.zipWith f [] [] = [] ∧
      List.zipWith f (x :: l) (List.ofFn fun i : Fin (l.length + 1) => s i) =
        f x (s 0) :: List.zipWith f l (List.ofFn fun i : Fin l.length => s (i.val + 1))) := by
  simp only [← map_zip, ← List.map_uncurry_zip_eq_zipWith]
  exact forall_zip_window x fun _ z u y v => z.map (Function.uncurry f) = [] ∧
    u.map (Function.uncurry f) = f x y :: v.map (Function.uncurry f)

theorem fold_window (b : C) (f : A → B → C → C) (x : A) :
    (∀ m l, Const.ITLIST2 f [] m b = b ∧
      Const.ITLIST2 f (x :: l) m b = f x (Const.HD m) (Const.ITLIST2 f l (Const.TL m) b)) =
    (∀ (l : List A) (s : ℕ → B), (([] : List A).zip ([] : List B)).foldr (Function.uncurry f) b = b ∧
      ((x :: l).zip (List.ofFn fun i : Fin (l.length + 1) => s i)).foldr (Function.uncurry f) b =
        f x (s 0) ((l.zip (List.ofFn fun i : Fin l.length => s (i.val + 1))).foldr
          (Function.uncurry f) b)) := by
  simp only [← fold_zip]
  exact forall_zip_window x fun _ z u y v => z.foldr (Function.uncurry f) b = b ∧
    u.foldr (Function.uncurry f) b = f x y (v.foldr (Function.uncurry f) b)

-- Match whole equations before HD, TL and EL are made total.
run_meta
  for thm in [``head_append, ``last_append, ``index_zero, ``index_tail, ``index_succ,
      ``index_append, ``index_cons, ``lookup_all, ``mem_all, ``zip_step, ``map_step, ``fold_step,
      ``zip_window, ``map_window, ``fold_window, ``zip_take, ``map_take, ``fold_take] do
    Lean.Meta.addSimpTheorem Export.nativeExt thm false false .global (eval_prio high)
  for thm in [``head_append, ``last_append, ``index_zero, ``index_tail, ``index_succ,
      ``index_append, ``index_cons, ``lookup_step, ``zip_step, ``map_step, ``fold_step,
      ``zip_window, ``map_window, ``fold_window] do
    Lean.Meta.addSimpTheorem Export.holLightSimpExt thm false true .global (eval_prio high)

end HOL.Mathlib.ListObservations
