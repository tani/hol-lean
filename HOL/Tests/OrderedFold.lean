import HOL

namespace OrderedFoldIntegration
open Classical HOL.Native
open HOL.Mathlib (orderedElems unorderedFold)
variable {α β : Type} [Nonempty α]

local macro "pick" r:term:max t:term:max : term =>
  `(if h : {i ∈ $t | {j | $r j i} ∩ $t ⊆ {i}}.Nonempty then h.some else epsilon ($t).Mem)

-- No order laws on r, and no algebraic laws on op.
section
-- Outside the support the update need not commute with anything.
example (r : α → α → Prop) (s : Set α) (hs : s.Finite) (g : α → β → β) (b : β)
    (hc : s.Pairwise fun i j => ∀ a, g i (g j a) = g j (g i a)) :
    (orderedElems r s).foldr g b = hs.toFinset.val.noncommFoldr g
      (fun _ hi _ hj => hc (hs.mem_toFinset.mp hi) (hs.mem_toFinset.mp hj)) b :=
  HOL.Mathlib.orderedElems_noncommFoldr r g b hs hc

variable [Nonempty β] (d : Set β) (b : β) (op : β → β → β)

example (r : α → α → Prop) (s : Set α) (f g : α → β) (h : Set.EqOn f g s) :
    let indices := fun t : Set α =>
      (List.iterate (fun u => u \ {pick r u}) t t.ncard).map (fun u => pick r u)
    (indices (s ∩ f ⁻¹' (d \ {b}))).foldr (fun i a => op (f i) a) b =
      (indices (s ∩ g ⁻¹' (d \ {b}))).foldr (fun i a => op (g i) a) b :=
  ITERATO_EQ d b op r s f g h

example (r : α → α → Prop) (s : Set α) (f g : α → β) :
    Set.EqOn f g s →
    ((List.iterate (fun t => t \ {pick r t}) (s ∩ f ⁻¹' (d \ {b}))
      (s ∩ f ⁻¹' (d \ {b})).ncard).map (fun t => pick r t)).foldr (fun i a => op (f i) a) b =
    ((List.iterate (fun t => t \ {pick r t}) (s ∩ g ⁻¹' (d \ {b}))
      (s ∩ g ⁻¹' (d \ {b})).ncard).map (fun t => pick r t)).foldr (fun i a => op (g i) a) b := by
  hol_light "MATCH_ACCEPT_TAC (REWRITE_RULE[IN] ITERATO_EQ)"

example (r : α → α → Prop) (s : Set α) (f : α → β) (h : (s ∩ f ⁻¹' (d \ {b})).Infinite) :
    let t := s ∩ f ⁻¹' (d \ {b})
    ((List.iterate (fun u => u \ {pick r u}) t t.ncard).map (fun u => pick r u)).foldr
      (fun i a => op (f i) a) b = b :=
  (ITERATO_EXPAND_CASES d b op r s f).trans (ite_eq_right h)

example (r : α → α → Prop) (f : α → β) :
    let t := ∅ ∩ f ⁻¹' (d \ {b})
    ((List.iterate (fun u => u \ {pick r u}) t t.ncard).map (fun u => pick r u)).foldr
      (fun i a => op (f i) a) b = b :=
  (ITERATO_CLAUSES d b op r f).1

example (f : ℕ → β) (m n : ℕ) (hm : m ≤ n) (hf : f m ∈ d \ {b}) :
    let fold := fun k => ((Finset.Icc k n).filter (fun i => f i ∈ d \ {b})).sort.foldr
      (fun i a => op (f i) a) b
    fold m = op (f m) (fold (m + 1)) := by
  have h := ITERATO_CLAUSES_NUMSEG_LEFT d b op f m n
  rw [ite_eq_left hm, ite_eq_right (show ¬(f m ∈ d → f m = b) from fun e => hf.2 (e hf.1))] at h
  exact h

example (f : α → β) (s : Set α) :
    let e := epsilon fun x => ∀ y, op x y = y ∧ op y x = y
    let g := fun i a => op (f i) a
    let fold := fun t : Set α =>
      if ht : t.Finite then
        if ∀ l m : List α, l.Nodup → l.Perm m → l.foldr g e = m.foldr g e then
          ht.toFinset.toList.foldr g e
        else (ofNonempty : (α → Prop) → β) t.Mem
      else e
    let support := {x | f x ≠ e}
    fold (s ∩ support ∩ support) = fold (s ∩ support) := ITERATE_SUPPORT op f s
end

example (r : α → α → Prop) {s : Set α} (hs : s.Finite) :
    ((List.iterate (fun t => t \ {pick r t}) s s.ncard).map (fun t => pick r t)).Nodup :=
  (HOL.Mathlib.iterate_erase_perm r hs).symm.nodup hs.toFinset.nodup_toList

-- No total order is needed: even incomparable elements may be enumerated.
example [PartialOrder α] {s : Set α} (hs : s.Finite) :
    ((List.iterate (fun t => t \ {pick (· ≤ ·) t}) s s.ncard).map (fun t => pick (· ≤ ·) t)).Pairwise
      (fun i j => ¬j ≤ i) := by
  apply HOL.Mathlib.iterate_erase_pairwise
  simpa only [lt_iff_le_and_ne] using (hs.wellFoundedOn (r := (· < ·)))

-- Both 0 and 1 are minimal; 2 must not participate in the tie break.
example : (fun t : Set ℕ => pick (fun i j : ℕ => i = 0 ∧ j = 2) t) {0, 1, 2} =
    epsilon (fun i : ℕ => i ∈ ({0, 1} : Set ℕ)) := by
  rw [← HOL.Mathlib.firstIndex_eq]
  unfold HOL.Mathlib.firstIndex
  rw [ite_eq_left (by exact ⟨0, by simp, by simp⟩)]
  congr 1
  funext i
  simp
  grind

-- A two-cycle has no minimum. HOL first chooses from the entire set and
-- then must take the other index, even for an order-sensitive consumer.
example :
    let s : Set Bool := Set.univ
    let i := epsilon (fun x => x ∈ s)
    let next := fun t : Set Bool => pick (· ≠ ·) t
    (List.iterate (fun t => t \ {next t}) s s.ncard).map next = [i, !i] := by
  intro s i next
  have h : next s = i := by
    refine dite_eq_right ?_
    rintro ⟨x, _, hx⟩
    exact Bool.not_ne_self x (hx ⟨Bool.not_ne_self x, Set.mem_univ _⟩)
  have k : next (s \ {i}) = !i := by
    have hm := HOL.Mathlib.firstIndex_mem (· ≠ ·)
      (show (s \ {i}).Nonempty from ⟨!i, Set.mem_univ _, Bool.not_ne_self i⟩)
    rw [HOL.Mathlib.firstIndex_eq] at hm
    exact Bool.eq_not_of_ne hm.2
  rw [show s.ncard = 2 by simp [s], List.iterate, List.iterate, List.iterate,
    List.map_cons, List.map_cons, List.map_nil, h, k]

example [CommMonoid β] (r : α → α → Prop) (s : Set α) (f : α → β) :
    (if hs : (s ∩ Function.mulSupport f).Finite then hs.toFinset.prod f else 1) =
      ∏ᶠ i ∈ s, f i := ITERATO_ITERATE r s f

-- A lawful relation allows sorting even when the domain itself may be infinite.
hol_prove ORDERED_SUM_INDUCT : `!s:num->bool f:num->num P:num->bool.
    FINITE {i | i IN s /\ f i IN UNIV DIFF {0}} ==>
    P 0 /\ (!i x. i IN s /\ f i IN UNIV /\ ~(f i = 0) /\ P x ==> P (f i + x)) ==>
    P (iterato UNIV 0 (+) (<=) s f)` by
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_ACCEPT_TAC ITERATO_INDUCT
hol_export ORDERED_SUM_INDUCT as orderedSumInduct

example (s : Set ℕ) (f : ℕ → ℕ) (P : ℕ → Prop) (hs : (s ∩ Function.support f).Finite)
    (h : P 0) (step : ∀ i ∈ s, f i ≠ 0 → ∀ x, P x → P (f i + x)) :
    P ((hs.toFinset.sort.map f).sum) :=
  orderedSumInduct s f P hs ⟨h, fun i x hi => step i hi.1 hi.2.2.1 x hi.2.2.2⟩

-- A strict order still sorts a genuinely order-sensitive operation.
hol_prove STRICT_FOLD_INDUCT : `!dom neut (op:B->B->B) k (f:num->B) P.
    P neut /\ (!i x. i IN k /\ f i IN dom /\ ~(f i = neut) /\ P x ==> P (op (f i) x))
    ==> P (iterato dom neut op (<) k f)` by
  MATCH_ACCEPT_TAC ITERATO_INDUCT
hol_export STRICT_FOLD_INDUCT as strictFoldInduct

example [Nonempty β] (d : Set β) (b : β) (op : β → β → β) (s : Set ℕ) (f : ℕ → β)
    (P : β → Prop) (h : P b) (step : ∀ i ∈ s, f i ∈ d → f i ≠ b → ∀ x, P x → P (op (f i) x)) :
    P ((if hs : (s ∩ f ⁻¹' (d \ {b})).Finite then hs.toFinset.sort else []).foldr
      (fun i a => op (f i) a) b) :=
  strictFoldInduct d b op s f P ⟨h, fun i x hi => step i hi.1 hi.2.1 hi.2.2.1 x hi.2.2.2⟩

-- In the absence of an order law, changing enumeration requires commutation.
hol_prove COMMUTING_FOLD_INDUCT : `!dom neut (op:B->B->B) (r:A->A->bool) k (f:A->B) P.
    (!i j x. op i (op j x) = op j (op i x)) ==>
    P neut /\ (!i x. i IN k /\ f i IN dom /\ ~(f i = neut) /\ P x ==> P (op (f i) x))
    ==> P (iterato dom neut op r k f)` by
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_ACCEPT_TAC ITERATO_INDUCT
hol_export COMMUTING_FOLD_INDUCT as commutingFoldInduct

example [Nonempty β] (d : Set β) (b : β) (op : β → β → β) (r : α → α → Prop)
    (s : Set α) (f : α → β) (P : β → Prop) (hc : LeftCommutative op) (h : P b)
    (step : ∀ i ∈ s, f i ∈ d → f i ≠ b → ∀ x, P x → P (op (f i) x)) :
    P (if hs : (s ∩ f ⁻¹' (d \ {b})).Finite then
      hs.toFinset.toList.foldr (fun i a => op (f i) a) b else b) :=
  commutingFoldInduct d b op r s f P hc ⟨h, fun i x hi => step i hi.1 hi.2.1 hi.2.2.1 x hi.2.2.2⟩

hol_prove COMP_FOLD_INDUCT : `!dom neut (op:B->B->B) (r:A->A->bool) k (f:A->B) P.
    (!i j x. (op o f) i ((op o f) j x) = (op o f) j ((op o f) i x)) /\ FINITE k ==>
    P neut /\ (!i x. i IN k /\ f i IN dom /\ ~(f i = neut) /\ P x ==> P (op (f i) x))
    ==> P (iterato dom neut op r k f)` by
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_ACCEPT_TAC ITERATO_INDUCT
hol_export COMP_FOLD_INDUCT as compFoldInduct

example [Nonempty β] (d : Set β) (b : β) (op : β → β → β) (r : α → α → Prop)
    (s : Set α) (f : α → β) (P : β → Prop) (hc : LeftCommutative (op ∘ f)) (hs : s.Finite)
    (h : P b) (step : ∀ i ∈ s, f i ∈ d → f i ≠ b → ∀ x, P x → P (op (f i) x)) :
    P ((hs.toFinset.filter (· ∈ f ⁻¹' (d \ {b}))).toList.foldr (op ∘ f) b) :=
  compFoldInduct d b op r s f P ⟨hc, hs⟩ ⟨h, fun i x hi =>
    step i hi.1 hi.2.1 hi.2.2.1 x hi.2.2.2⟩

example (r : α → α → Prop) (s : Set α) (hs : s.Finite) (g : α → β → β)
    (hc : LeftCommutative g) (b : β) :
    (orderedElems r s).foldr g b = hs.toFinset.toList.foldr g b :=
  HOL.Mathlib.orderedElems_foldr r g b hc hs

section
variable [Nonempty β] (op : β → β → β) (f : α → β)

-- Neither associativity nor a genuine identity is assumed.
hol_prove SINGLE_SUPPORT_FOLD : `!op:B->B->B f:A->B s x.
    (!i j a. ~(i = j) ==> (op o f) i ((op o f) j a) = (op o f) j ((op o f) i a)) /\
    FINITE (support op f s) /\ support op f s = {x} ==>
    iterate op s f = op (f x) (neutral op)` by
  REWRITE_TAC[o_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`\i:A a:B. (op:B->B->B) (f i) a`; `neutral (op:B->B->B)`] FINITE_RECURSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[iterate; FINITE_SING; FINITE_EMPTY; NOT_IN_EMPTY]
hol_export SINGLE_SUPPORT_FOLD as singleSupportFold

example (s : Set α) (x : α) (hc : LeftCommutative (op ∘ f)) :
    let e := epsilon fun x => ∀ y, op x y = y ∧ op y x = y
    ∀ hs : (s ∩ {i | f i ≠ e}).Finite, s ∩ {i | f i ≠ e} = {x} →
      hs.toFinset.toList.foldr (op ∘ f) e = op (f x) e :=
  fun hs hx => singleSupportFold op f s x ⟨hc, hs, by simpa only [insert_empty_eq] using hx⟩

hol_prove SINGLE_SUPPORT_OP : `!op:B->B->B f:A->B s x.
    (!i j a. op i (op j a) = op j (op i a)) /\
    FINITE s /\ support op f s = {x} ==> iterate op s f = op (f x) (neutral op)` by
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SINGLE_SUPPORT_FOLD THEN
  ASM_REWRITE_TAC[o_THM; FINITE_SING] THEN ASM_MESON_TAC[]
hol_export SINGLE_SUPPORT_OP as singleSupportOp

example (s : Set α) (x : α) (hc : LeftCommutative op) (hs : s.Finite) :
    let e := epsilon fun x => ∀ y, op x y = y ∧ op y x = y
    s ∩ {i | f i ≠ e} = {x} →
      (hs.toFinset.filter fun i => f i ≠ e).toList.foldr (fun i a => op (f i) a) e = op (f x) e :=
  fun hx => singleSupportOp op f s x ⟨hc, hs, by simpa only [insert_empty_eq] using hx⟩

example (s : Finset α) (hc : LeftCommutative (op ∘ f)) :
    let e := epsilon fun x => ∀ y, op x y = y ∧ op y x = y
    unorderedFold op ↑s f = (s.filter fun i => f i ≠ e).toList.foldr (op ∘ f) e :=
  HOL.Mathlib.unorderedFold_finset op s f hc
end

end OrderedFoldIntegration
