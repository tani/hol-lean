import HOL.Mathlib.ListOps

namespace HOL.Mathlib.ListTotal
open ListOps
variable {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C]

-- HOL character arguments are bits, most significant first.
open Classical in
@[hol_native] theorem byte (b₇ b₆ b₅ b₄ b₃ b₂ b₁ b₀ : Prop) :
    Export.byte b₇ b₆ b₅ b₄ b₃ b₂ b₁ b₀ =
      UInt8.ofNat ((if b₇ then 128 else 0) + (if b₆ then 64 else 0) +
        (if b₅ then 32 else 0) + (if b₄ then 16 else 0) + (if b₃ then 8 else 0) +
        (if b₂ then 4 else 0) + (if b₁ then 2 else 0) + (if b₀ then 1 else 0)) := rfl

hol_export ZIP_DEF as zipDef
hol_export MAP2_DEF as mapDef
hol_export ITLIST2_DEF as foldDef

-- Use the stronger conversions from ListOps before visiting an unguarded
-- subterm. In particular EL_MAP2 needs only two index bounds, not equal lengths.
private def hasListOp (e : Lean.Expr) : Bool :=
  e.containsConst fun n => n == ``Const.EL || n == ``Const.HD || n == ``Const.TL ||
    n == ``Const.LAST || n == ``Const.ASSOC || n == ``Const.ZIP || n == ``Const.MAP2 ||
    n == ``Const.ITLIST2

simproc ↓ [hol_native] listArrow (∀ _, _) := fun e => do
  unless e.isArrow && hasListOp e.bindingBody! do return .continue
  guardedArrow e

simproc ↓ [hol_native] listAnd (_ ∧ _) := fun e => do
  unless hasListOp e.appArg! do return .continue
  guardedAnd e

-- The equality of lengths supplies both index bounds in List.ext_getElem.
theorem eq_indices (l m : List A) :
    (l.length = m.length ∧ ∀ i, i < m.length → Const.EL i l = Const.EL i m) =
    (l.length = m.length ∧ ∀ i (hl : i < l.length) (hm : i < m.length), l[i] = m[i]) := by
  apply propext
  refine and_congr_right fun h => ⟨?_, ?_⟩
  · intro e i hl hm
    rw [← EL_eq_getElem hl, ← EL_eq_getElem hm, e i hm]
  · intro e i hm
    have hl : i < l.length := h.symm ▸ hm
    rw [EL_eq_getElem hl, EL_eq_getElem hm, e i hl hm]

run_meta
  for thm in [``ListOps.exists_el, ``eq_indices] do
    Lean.Meta.addSimpTheorem Export.nativeExt thm
      (post := false) (inv := false) .global (eval_prio default)

-- HOL chooses an entire family of functions, then selects its component
-- by name. Keep that choice space and tag: choosing an arbitrary element
-- of A instead need not give the same value. The predicates below specify
-- the families using only standard list operations.
noncomputable def emptyHead : A :=
  Classical.epsilon (fun f : ℕ × ℕ → List A → A =>
    ∀ t l, f t l = l.headD (f t [])) (tag% "HD") []

noncomputable def emptyTail : List A :=
  Classical.epsilon (fun f : ℕ × ℕ → List A → List A =>
    ∀ t l, f t l = l.tail?.getD (f t [])) (tag% "TL") []

noncomputable def emptyLast : A :=
  Classical.epsilon (fun f : ℕ × ℕ × ℕ × ℕ → List A → A =>
    ∀ t l, f t l = l.getLastD (f t [])) (tag% "LAST") []

open scoped Classical in
noncomputable def missing (a : A) : B :=
  Classical.epsilon (fun f : ℕ × ℕ × ℕ × ℕ × ℕ → A → List (A × B) → B =>
    ∀ t k l, f t k l = (l.lookup k).getD (f t k [])) (tag% "ASSOC") a []

-- Equivalent solution sets, not just agreement on successful inputs, are
-- needed to transport Classical.epsilon. In particular all failed lookups
-- at a given key must return the *same* result.
section
open scoped Classical
omit [Nonempty A] [Nonempty B]

private theorem head_spec (f : List A → A) :
    (∀ l a, f (a :: l) = a) ↔ ∀ l, f l = l.headD (f []) := by
  constructor
  · rintro h (_ | ⟨a, l⟩)
    · rfl
    · exact h l a
  · exact fun h l a => h (a :: l)

private theorem tail_spec (f : List A → List A) :
    (∀ a l, f (a :: l) = l) ↔ ∀ l, f l = l.tail?.getD (f []) := by
  constructor
  · rintro h (_ | ⟨a, l⟩)
    · rfl
    · exact h a l
  · exact fun h a l => h (a :: l)

private theorem last_spec (f : List A → A) :
    (∀ a l, f (a :: l) = Export.Cond (l = []) a (f l)) ↔
      ∀ l, f l = l.getLastD (f []) := by
  constructor
  · intro h l
    induction l with
    | nil => rfl
    | cons a l ih => rw [h, ih]; cases l <;> simp [Export.Cond]
  · intro h a l
    rw [h (a :: l), h l]
    cases l <;> simp [Export.Cond]

private theorem assoc_spec [BEq A] [LawfulBEq A] (f : A → List (A × B) → B) :
    (∀ (p : A × B) a l, f a (p :: l) = if p.1 = a then p.2 else f a l) ↔
      ∀ a l, f a l = (l.lookup a).getD (f a []) := by
  have cons (p : A × B) (a : A) (l : List (A × B)) :
      ((p :: l).lookup a).getD (f a []) =
        if p.1 = a then p.2 else (l.lookup a).getD (f a []) := by
    by_cases e : p.1 = a
    · simp [List.lookup, e]
    · have ne : (a == p.1) = false := by simp [Ne.symm e]
      simp [List.lookup, e, ne]
  constructor
  · intro h a l
    induction l with
    | nil => rfl
    | cons p l ih => rw [h, ih, cons]
  · intro h p a l
    rw [h a (p :: l), h a l, cons]

end

@[hol_native high] theorem head_nil : Const.HD ([] : List A) = emptyHead := by
  simp only [Const.HD, Export.All, head_spec, emptyHead]
  rfl

@[hol_native high] theorem tail_nil : Const.TL ([] : List A) = emptyTail := by
  simp only [Const.TL, Export.All, tail_spec, emptyTail]
  rfl

@[hol_native high] theorem last_nil : Const.LAST ([] : List A) = emptyLast := by
  simp only [Const.LAST, Export.All, last_spec, emptyLast]
  rfl

open scoped Classical in
@[hol_native high] theorem assoc_nil (a : A) :
    Const.ASSOC a ([] : List (A × B)) = missing a := by
  simp only [Const.ASSOC, Export.All, Export.Cond, assoc_spec, missing]
  rfl

@[hol_native high] theorem head_cons (a : A) (l : List A) :
    Const.HD (a :: l) = (a :: l).head (List.cons_ne_nil a l) := HD_eq_head _

@[hol_native high] theorem tail_cons (a : A) (l : List A) :
    Const.TL (a :: l) = (a :: l).tail := TL_eq_tail (List.cons_ne_nil a l)

@[hol_native high] theorem last_cons (a : A) (l : List A) :
    Const.LAST (a :: l) = (a :: l).getLast (List.cons_ne_nil a l) := LAST_eq_getLast _

@[hol_native high] theorem el_cons_zero (a : A) (l : List A) :
    Const.EL 0 (a :: l) = (a :: l)[0] := EL_eq_getElem (by simp)

@[hol_native] theorem head (l : List A) : Const.HD l = l.headD emptyHead := by
  rw [← head_nil]
  exact (head_spec Const.HD).mp (fun t h => rawHD h t) l

@[hol_native] theorem tail (l : List A) : Const.TL l = l.tail?.getD emptyTail := by
  rw [← tail_nil]
  exact (tail_spec Const.TL).mp rawTL l

@[hol_native] theorem last (l : List A) : Const.LAST l = l.getLastD emptyLast := by
  rw [← last_nil]
  exact (last_spec Const.LAST).mp rawLAST.raw l

-- EL is determined even beyond the end: keep stepping from the selected
-- empty tail. In particular the first and second failures can differ.
theorem el_iterate (n : ℕ) (l : List A) :
    Const.EL n l = ((fun xs : List A => xs.tail?.getD emptyTail)^[n] l).headD emptyHead := by
  induction n generalizing l with
  | zero => exact (rawEL l 0).1.trans (head l)
  | succ n ih => rw [(rawEL l n).2, ih, tail, Function.iterate_succ_apply]

noncomputable def overflow (n : ℕ) : A :=
  ((fun xs : List A => xs.tail?.getD emptyTail)^[n] []).headD emptyHead

@[hol_native high] theorem el_nil (n : ℕ) : Const.EL n ([] : List A) = overflow n :=
  el_iterate n []

@[hol_native] theorem el (n : ℕ) (l : List A) :
    Const.EL n l = l.getD n (overflow (n - l.length)) := by
  induction l generalizing n with
  | nil => simp [el_nil, List.getD_eq_getElem?_getD]
  | cons a l ih =>
    cases n with
    | zero => exact el_cons_zero a l
    | succ n =>
      rw [(rawEL _ n).2, rawTL, ih, List.getD_cons_succ, List.length_cons, Nat.add_sub_add_right]

@[hol_guarded] theorem el_of_ge (l : List A) (n : ℕ) (h : l.length ≤ n) :
    Const.EL n l = overflow (n - l.length) := by
  rw [el, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

@[hol_native high] theorem el_length (l : List A) : Const.EL l.length l = emptyHead := by
  rw [el_of_ge l _ le_rfl, Nat.sub_self]
  rfl

theorem assoc_lookup [BEq A] [LawfulBEq A] (a : A) (l : List (A × B)) :
    Const.ASSOC a l = (l.lookup a).getD (missing a) := by
  rw [← assoc_nil]
  exact (assoc_spec Const.ASSOC).mp (fun p k => rawASSOC k p) a l

open scoped Classical in
@[hol_native] theorem assoc (a : A) (l : List (A × B)) :
    Const.ASSOC a l = (l.lookup a).getD (missing a) := assoc_lookup a l

omit [Nonempty A] [Nonempty B] in
@[hol_light_simp] theorem lookup_isSome [BEq A] [LawfulBEq A] (a : A) (l : List (A × B)) :
    (l.lookup a).isSome ↔ a ∈ l.map Prod.fst := by simp [List.mem_map]

-- A successful observation needs both the key and the first matching value:
-- equality to ASSOC alone could also hold for the exceptional value.
@[hol_light_simp] theorem lookup_some [BEq A] [LawfulBEq A] (a : A) (b : B) (l : List (A × B)) :
    l.lookup a = some b ↔ a ∈ l.map Prod.fst ∧ Const.ASSOC a l = b := by
  rw [← lookup_isSome, assoc_lookup]
  cases l.lookup a <;> simp

omit [Nonempty A] [Nonempty B] in
@[hol_light_simp] theorem lookup_none [BEq A] [LawfulBEq A] (a : A) (l : List (A × B)) :
    l.lookup a = none ↔ a ∉ l.map Prod.fst := by
  rw [← lookup_isSome]
  cases l.lookup a <;> simp

open scoped Classical in
@[hol_guarded] theorem assoc_of_not_mem (a : A) (l : List (A × B)) (h : a ∉ l.map Prod.fst) :
    Const.ASSOC a l = missing a := by
  rw [assoc, (lookup_none a l).mpr h]
  rfl

theorem mem_assoc [BEq A] [LawfulBEq A] (a : A) (l : List (A × B)) :
    ((a, Const.ASSOC a l) ∈ l) = (∃ b, l.lookup a = some b ∧ (a, b) ∈ l) := by
  apply propext
  constructor
  · intro h
    exact ⟨_, (lookup_some ..).mpr ⟨List.mem_map_of_mem (f := Prod.fst) h, rfl⟩, h⟩
  · rintro ⟨b, hb, h⟩
    rwa [((lookup_some ..).mp hb).2]

open scoped Classical in
@[hol_native high] theorem assoc_cons (a : A) (b : B) (l : List (A × B)) :
    Const.ASSOC a ((a, b) :: l) = (((a, b) :: l).lookup a).get (by simp [List.lookup]) :=
  ASSOC_eq_lookup _

-- An if-branch can establish the same side conditions as a hypothesis.
section
open Classical

@[hol_native] theorem if_head (l : List A) (x : A) [Decidable (l = [])] :
    (if l = [] then x else l.headD emptyHead) =
      if h : l = [] then x else l.head h := by
  cases l <;> simp

@[hol_native] theorem if_tail (l m : List A) [Decidable (l = [])] :
    (if l = [] then m else l.tail?.getD emptyTail) =
      if l = [] then m else l.tail := by
  cases l <;> simp

@[hol_native] theorem if_last (l : List A) (x : A) [Decidable (l = [])] :
    (if l = [] then x else l.getLastD emptyLast) =
      if h : l = [] then x else l.getLast h := by
  cases l <;> simp [List.getLastD]

@[hol_native] theorem if_el (l : List A) (n : ℕ) (x : A) [Decidable (n < l.length)] :
    (if n < l.length then l.getD n (overflow (n - l.length)) else x) =
      if h : n < l.length then l[n] else x := by
  by_cases h : n < l.length
  · rw [ite_eq_left h, dite_eq_left h, ← el, EL_eq_getElem h]
  · rw [ite_eq_right h, dite_eq_right h]

@[hol_native] theorem if_head_tail (l : List A) (P : A → Prop) (Q : List A → Prop)
    [Decidable (l = [])] :
    (if l = [] then False else P (l.headD emptyHead) ∧ Q (l.tail?.getD emptyTail)) =
      if h : l = [] then False else P (l.head h) ∧ Q l.tail := by
  cases l <;> simp

end

-- A range bounded by the list length needs no default value.
@[hol_guarded] theorem map_prefix (l : List A) (n : ℕ) (h : n ≤ l.length) :
    (List.range n).map (fun i => Const.EL i l) =
      List.ofFn fun i : Fin n => l[i.val]'(i.isLt.trans_le h) := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.length_map, List.length_range] at hi
  rw [List.getElem_map, List.getElem_range, List.getElem_ofFn, EL_eq_getElem (hi.trans_le h)]

@[hol_native] theorem map_indices (l : List A) :
    (List.range l.length).map (fun i => l.getD i (overflow (i - l.length))) =
      List.ofFn l.get := by
  simpa only [el] using! map_prefix l l.length le_rfl

-- When the range is not known to be in bounds, equality of the two lists
-- itself forces the lengths to agree. Expose a finite sequence as witness.
theorem eq_seq (l : List A) (n : ℕ) :
    (l = (List.range n).map (fun i => Const.EL i l)) =
    (∃ f : Fin n → A, l = List.ofFn f) := by
  apply propext
  constructor
  · intro e
    have h : l.length = n := by simpa using congrArg List.length e
    subst n
    exact ⟨l.get, (List.ofFn_get l).symm⟩
  · rintro ⟨f, rfl⟩
    rw [map_prefix _ _ (by simp)]
    simp

-- Match observations before the total conversions introduce defaults.
run_meta
  for thm in [``mem_assoc, ``eq_seq] do
    Lean.Meta.addSimpTheorem Export.nativeExt thm
      (post := false) (inv := false) .global (eval_prio default)

-- All three binary recursions stop only when the *left* list is empty.
-- Thus a longer right list is fine, and a shorter one must be extended by
-- the appropriate sequence of exceptional entries, not a constant default.
theorem zip_indices (l : List A) (m : List B) :
    Const.ZIP l m = l.zip (List.ofFn fun i : Fin l.length => Const.EL i.val m) := by
  induction l generalizing m with
  | nil => exact (zipDef Classical.ofNonempty m []).1
  | cons a l ih =>
    rw [(zipDef a m l).2, ih, List.length_cons, List.ofFn_succ, List.zip_cons_cons]
    simp only [Fin.val_zero, Fin.val_succ, (rawEL m 0).1, (rawEL m _).2]

@[hol_native] theorem zip (l : List A) (m : List B) :
    Const.ZIP l m = l.zip (m ++ (List.range (l.length - m.length)).map overflow) := by
  rw [zip_indices]
  apply List.ext_getElem (by simp; omega)
  intro i hi _
  rw [List.getElem_zip, List.getElem_zip, List.getElem_ofFn]
  by_cases h : i < m.length
  · rw [List.getElem_append_left h, EL_eq_getElem h]
  · rw [List.getElem_append_right (Nat.le_of_not_gt h), List.getElem_map, List.getElem_range,
        el, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]
    rfl

@[hol_native] theorem map₂ (f : A → B → C) (l : List A) (m : List B) :
    Const.MAP2 f l m = List.zipWith f l (m ++ (List.range (l.length - m.length)).map overflow) := by
  rw [← List.map_uncurry_zip_eq_zipWith, ← zip]
  induction l generalizing m with
  | nil => rw [(mapDef f Classical.ofNonempty m []).1, (zipDef Classical.ofNonempty m []).1]; rfl
  | cons a l ih => rw [(mapDef f a m l).2, (zipDef a m l).2, ih]; rfl

@[hol_native] theorem fold₂ (f : A → B → C → C) (l : List A) (m : List B) (b : C) :
    Const.ITLIST2 f l m b =
      (l.zip (m ++ (List.range (l.length - m.length)).map overflow)).foldr (Function.uncurry f) b := by
  rw [← zip]
  induction l generalizing m with
  | nil => rw [(foldDef b f Classical.ofNonempty m []).1, (zipDef Classical.ofNonempty m []).1]; rfl
  | cons a l ih => rw [(foldDef b f a m l).2, (zipDef a m l).2, ih]; rfl

-- Remove padding on matched constructors, including the base case of
-- each recursion. Do not assume anything about two unmatched tails.
omit [Nonempty A] in
@[hol_native] theorem pad_nil (m : List B) :
    m ++ (List.range (([] : List A).length - m.length)).map overflow = m := by simp

omit [Nonempty A] in
@[hol_native] theorem pad_cons (a : A) (b : B) (l : List A) (m : List B) :
    (b :: m) ++ (List.range ((a :: l).length - (b :: m).length)).map overflow =
      b :: (m ++ (List.range (l.length - m.length)).map overflow) := by simp

@[hol_native] theorem pad_self (l : List A) :
    l ++ (List.range (l.length - l.length)).map overflow = l := by simp

omit [Nonempty A] in
@[hol_guarded] theorem pad_of_le (l : List A) (m : List B) (h : l.length ≤ m.length) :
    m ++ (List.range (l.length - m.length)).map overflow = m := by simp [Nat.sub_eq_zero_of_le h]

@[hol_guarded] theorem zip_of_le (l : List A) (m : List B) (h : l.length ≤ m.length) :
    Const.ZIP l m = l.zip m := by rw [zip, pad_of_le l m h]

@[hol_guarded] theorem map₂_of_le (f : A → B → C) (l : List A) (m : List B)
    (h : l.length ≤ m.length) :
    Const.MAP2 f l m = List.zipWith f l m := by rw [map₂, pad_of_le l m h]

@[hol_guarded] theorem fold₂_of_le (f : A → B → C → C) (l : List A) (m : List B) (b : C)
    (h : l.length ≤ m.length) :
    Const.ITLIST2 f l m b = (l.zip m).foldr (Function.uncurry f) b := by
  rw [fold₂, pad_of_le l m h]

theorem zip_fst (l : List A) (m : List B) : (Const.ZIP l m).map Prod.fst = l := by
  rw [zip_indices, List.map_fst_zip (by simp)]

theorem zip_snd (l : List A) (m : List B) (h : l.length ≤ m.length) :
    (Const.ZIP l m).map Prod.snd = m.take l.length := by
  rw [zip_of_le _ _ h, List.zip_eq_zip_take_min, min_eq_left h, List.take_length,
    List.map_snd_zip (by simp)]

@[hol_guarded] theorem el_zip (l : List A) (m : List B) (i : ℕ)
    (hl : i < l.length) (hm : i < m.length) :
    Const.EL i (Const.ZIP l m) = (l.zip m)[i]'(by simp [hl, hm]) := by
  rw [zip_indices, EL_eq_getElem (by simp [hl]), List.getElem_zip, List.getElem_zip,
    List.getElem_ofFn, EL_eq_getElem hm]

-- For tactic goals, preserve the failure case of optional operations.
attribute [hol_light_simp] List.head?_eq_none_iff List.getLast?_eq_none_iff List.getElem?_eq_none_iff

omit [Nonempty A] in
@[hol_light_simp] theorem tail_none (l : List A) : l.tail? = none ↔ l = [] := by
  cases l <;> simp

@[hol_light_simp] theorem head_some (l : List A) (a : A) :
    l.head? = some a ↔ l ≠ [] ∧ Const.HD l = a := by
  cases l <;> simp [rawHD]

@[hol_light_simp] theorem tail_some (l m : List A) :
    l.tail? = some m ↔ l ≠ [] ∧ Const.TL l = m := by
  cases l <;> simp [rawTL]

@[hol_light_simp] theorem last_some (l : List A) (a : A) :
    l.getLast? = some a ↔ l ≠ [] ∧ Const.LAST l = a := by
  cases l with
  | nil => simp
  | cons x l => simp [last_cons, List.getLast?_eq_some_getLast]

@[hol_light_simp] theorem getElem_some (l : List A) (i : ℕ) (a : A) :
    l[i]? = some a ↔ i < l.length ∧ Const.EL i l = a := by
  rw [List.getElem?_eq_some_iff]
  exact ⟨fun ⟨h, e⟩ => ⟨h, (EL_eq_getElem h).trans e⟩,
    fun ⟨h, e⟩ => ⟨h, (EL_eq_getElem h).symm.trans e⟩⟩

@[hol_light_simp] theorem get (l : List A) (i : Fin l.length) :
    l.get i = Const.EL i.val l := (EL_eq_getElem i.isLt).symm

-- For a user-supplied default, guard the HOL application explicitly.
-- The exact HOL defaults are recognized earlier, without a conditional.
@[hol_light_simp] theorem headD_cases (l : List A) (d : A) :
    l.headD d = if l = [] then d else Const.HD l := by
  cases l <;> simp [rawHD]

@[hol_light_simp] theorem tailD_cases (l d : List A) :
    l.tail?.getD d = if l = [] then d else Const.TL l := by
  cases l <;> simp [rawTL]

@[hol_light_simp] theorem lastD_cases (l : List A) (d : A) :
    l.getLastD d = if l = [] then d else Const.LAST l := by
  cases l with
  | nil => rfl
  | cons a l => exact (last_cons a l).symm

@[hol_light_simp] theorem getD_cases (l : List A) (n : ℕ) (d : A) :
    l.getD n d = if n < l.length then Const.EL n l else d := by
  rw [List.getD_eq_getElem?_getD]
  split
  · rw [List.getElem?_eq_getElem ‹_›, EL_eq_getElem ‹_›]; rfl
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt ‹_›)]; rfl

@[hol_light_simp] theorem lookupD_cases [BEq A] [LawfulBEq A] (a : A) (l : List (A × B)) (d : B) :
    (l.lookup a).getD d = if a ∈ l.map Prod.fst then Const.ASSOC a l else d := by
  split
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((lookup_isSome a l).mpr ‹_›)
    rw [assoc_lookup, hb]
    rfl
  · rw [(lookup_none a l).mpr ‹_›]; rfl

omit [Nonempty A] in
theorem last?_getD (l : List A) (d : A) : l.getLast?.getD d = l.getLastD d := by
  cases l with
  | nil => rfl
  | cons a l => rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a l)]; rfl

open scoped Classical in
@[hol_light_simp low] theorem tail_cases (l : List A) :
    l.tail = if l = [] then [] else Const.TL l := by
  cases l <;> simp [rawTL]

-- Lean truncates at the shorter input. In the reverse direction choose
-- that input as the recursion argument rather than guessing a HOL default.
@[hol_light_simp low] theorem zip_cases (l : List A) (m : List B) :
    l.zip m = if l.length ≤ m.length then Const.ZIP l m
      else Const.MAP2 (fun y x => (x, y)) m l := by
  split
  · exact (zip_of_le _ _ ‹_›).symm
  · rw [map₂_of_le _ _ _ (by omega)]
    exact List.zipWith_comm (f := Prod.mk)

@[hol_light_simp low] theorem zipWith_cases (f : A → B → C) (l : List A) (m : List B) :
    List.zipWith f l m = if l.length ≤ m.length then Const.MAP2 f l m
      else Const.MAP2 (fun y x => f x y) m l := by
  split
  · exact (map₂_of_le _ _ _ ‹_›).symm
  · rw [map₂_of_le _ _ _ (by omega)]
    exact List.zipWith_comm

theorem foldr_cases (f : A → B → C → C) (l : List A) (m : List B) (b : C) :
    (l.zip m).foldr (Function.uncurry f) b =
      if l.length ≤ m.length then Const.ITLIST2 f l m b
      else Const.ITLIST2 (fun y x => f x y) m l b := by
  split
  · exact (fold₂_of_le _ _ _ _ ‹_›).symm
  · have e : l.zip m = (m.zip l).map (Function.uncurry fun y x => (x, y)) := by
      rw [List.map_uncurry_zip_eq_zipWith]
      exact List.zipWith_comm (f := Prod.mk)
    rw [fold₂_of_le _ _ _ _ (by omega), e, List.foldr_map]
    rfl

-- Recognize the exact total representations before descending into `zip`,
-- index proofs or the fallback terms. A generic fold needs the shorter side.
run_meta
  Lean.Meta.addSimpTheorem Export.holLightSimpExt ``foldr_cases
    (post := false) (inv := false) .global (eval_prio low)
  Lean.Meta.addSimpTheorem Export.holLightSimpExt ``last?_getD
    (post := false) (inv := false) .global (eval_prio default)
  for thm in [``List.headD_eq_head?_getD, ``List.getD_eq_getElem?_getD,
      ``ListOps.exists_el, ``eq_indices, ``mem_assoc, ``eq_seq, ``map_indices,
      ``head_nil, ``tail_nil, ``last_nil, ``assoc_nil, ``el_nil, ``el_iterate,
      ``head, ``tail, ``last, ``el, ``assoc_lookup, ``zip, ``map₂, ``fold₂] do
    Lean.Meta.addSimpTheorem Export.holLightSimpExt thm
      (post := false) (inv := true) .global (eval_prio default)

end HOL.Mathlib.ListTotal
