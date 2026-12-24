import HOL

namespace MathlibIntegration
open HOL.Native

example (x y : ℝ) : 0 ≤ x ∧ 0 ≤ y → 0 ≤ x * y := REAL_LE_MUL x y
example (x : Real) (hx : 0 ≤ x) : HOL.Const.sqrt x = Real.sqrt x := HOL.Mathlib.sqrt_eq x hx
example (x y : Real) : |x + y| ≤ |x| + |y| := REAL_ABS_TRIANGLE x y
example (i j : ℤ) : (i : ℝ) = j ↔ i = j := REAL_OF_INT_CLAUSES.1 i j

hol_prove REAL_DOUBLE : `!x:real. x + x = &2 * x` by REAL_ARITH_TAC
hol_export REAL_DOUBLE as realDouble
example (x : Real) : x + x = 2 * x := realDouble x
example (x y z : ℝ) : |x - z| ≤ |x - y| + |y - z| := by hol_light "REAL_ARITH_TAC"
example (x y : ℝ) : (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by hol_light "CONV_TAC REAL_RING"
example : ∀ x : ℝ, ∃ n : ℕ, x < n := by hol_light "MESON_TAC[REAL_ARCH_LT]"

variable {α : Type} [Nonempty α]
example (s t : Set α) : s ∩ t = t ∩ s := by hol_light "SET_TAC[]"
example (s t : Set α) (x : α) : x ∈ s \ t → x ∈ s := by hol_light "SET_TAC[]"
example (s t : Set α) : t.Finite ∧ s ⊆ t → s.Finite := by hol_light "MATCH_ACCEPT_TAC FINITE_SUBSET"
example (s t : Set α) : s.Finite ∧ t.Finite → (s ∪ t).Finite := by hol_light "SIMP_TAC[FINITE_UNION]"
example (s : Finset α) : (∑ _i ∈ s, (0 : ℕ)) = 0 := by hol_light "REWRITE_TAC[NSUM_0]"
example (s : Finset α) : (∑ _i ∈ s, (0 : ℝ)) = 0 := by hol_light "REWRITE_TAC[SUM_0]"
example (s : Finset α) (f : α → ℤ) : (∑ i ∈ s, f i) = ∑ᶠ i ∈ (s : Set α), f i := by
  hol_light "REWRITE_TAC[ETA_AX]"

example (s : Set α) : (∑ᶠ _i ∈ s, (0 : ℝ)) = 0 := by hol_light "REWRITE_TAC[SUM_0]"

-- Infinite domain, finite support, and infinite support respectively.
example : (∑ᶠ i ∈ (Set.univ : Set ℕ), if i = 3 then (7 : ℕ) else 0) = 7 := by
  have h := NSUM_DELTA 7 (Set.univ : Set ℕ) 3
  simp only [Set.mem_univ, ite_true] at h
  refine Eq.trans ?_ h
  congr 1
  funext i
  congr 1
  funext hi
  by_cases he : i = 3 <;> simp [he]
example : (∑ᶠ _i ∈ (Set.univ : Set ℕ), (1 : ℕ)) = 0 := by
  apply NSUM_DEGENERATE
  simpa [Function.support] using Set.infinite_univ (α := ℕ)

example (n : ℕ) : 0 < n.factorial := by hol_light "REWRITE_TAC[FACT_LT]"
example (m n : ℕ) : Even (m + n) ↔ (Even m ↔ Even n) := by hol_light "REWRITE_TAC[EVEN_ADD]"
example (m n : ℕ) : Odd (m + n) ↔ ¬(Odd m ↔ Odd n) := by hol_light "REWRITE_TAC[ODD_ADD]"
example (p : ℕ) : p.Prime ↔ ∀ n, p.Coprime n ↔ ¬p ∣ n := by
  hol_light "REWRITE_TAC[PRIME_COPRIME_EQ_NONDIVISIBLE]"
example (x y n : ℕ) : Nat.ModEq n (x % n) y ↔ Nat.ModEq n x y := by
  hol_light "REWRITE_TAC[CONG_LMOD]"
example (x y n : ℤ) : Int.ModEq n x y → Int.ModEq n (x + 1) (y + 1) := by
  hol_light "INTEGER_TAC"

example (s : Set α) : s.Finite ∧ s.ncard = 0 ↔ s = ∅ := by hol_light "REWRITE_TAC[HAS_SIZE_0]"
example (s : Set α) : s.Countable ↔ Cardinal.mk ↥s ≤ Cardinal.aleph0 := by
  hol_light "REWRITE_TAC[COUNTABLE; ge_c]"

example : Infinite ℕ := by hol_light "MATCH_ACCEPT_TAC num_INFINITE"
example : Finite Prop ∧ Nat.card Prop = 2 := by hol_light "MATCH_ACCEPT_TAC HAS_SIZE_BOOL"
example : Nat.card Prop = 2 := by hol_light "MATCH_ACCEPT_TAC CARD_BOOL"
example : Infinite α → Nat.card α = 0 := by hol_light "SIMP_TAC[INFINITE]"
example (s : Set α) : s.Infinite → s.ncard = 0 := by hol_light "SIMP_TAC[INFINITE]"
open Classical in
example (s : Set α) (a : α) :
    s.Finite → (insert a s).ncard = if a ∈ s then s.ncard else s.ncard + 1 := by
  hol_light "SIMP_TAC[FINITE_INSERT; CARD_CLAUSES; ADD1; IN]"
example : Countable α ↔ Cardinal.mk α ≤ Cardinal.aleph0 := by
  hol_light "REWRITE_TAC[COUNTABLE; ge_c]"
example {β : Type} [Nonempty β] :
    Finite α ∧ Finite β → Nat.card (α → β) = Nat.card β ^ Nat.card α := by
  hol_light "SIMP_TAC[CARD_FUNSPACE_UNIV; FINITE_FUNSPACE_UNIV]"
example {β : Type} [Nonempty β] :
    Finite (α × β) ↔ Finite α ∧ Finite β := FINITE_CROSS_UNIV
example {β : Type} [Nonempty β] :
    Infinite (α × β) ↔ Infinite α ∨ Infinite β := INFINITE_CROSS_UNIV
example {β : Type} [Nonempty β] :
    Finite α ∧ Finite β → Nat.card (α → β) = Nat.card β ^ Nat.card α :=
  CARD_FUNSPACE_UNIV
example {β : Type} [Nonempty β] (m n : ℕ) :
    (Finite α ∧ Nat.card α = m) ∧ Finite β ∧ Nat.card β = n →
      Finite (α → β) ∧ Nat.card (α → β) = n ^ m := HAS_SIZE_FUNSPACE_UNIV m n

hol_prove CARDINAL_STRICT : `!s:A->bool t:B->bool. s <_c t <=> (s <=_c t /\ ~(t <=_c s))` by
  REWRITE_TAC[lt_c]
hol_export CARDINAL_STRICT as cardinalStrict
example {β : Type} [Nonempty β] (s : Set α) (t : Set β) :
    Cardinal.mk ↥s < Cardinal.mk ↥t ↔ Cardinal.mk ↥s ≤ Cardinal.mk ↥t ∧ ¬Cardinal.mk ↥t ≤ Cardinal.mk ↥s :=
  cardinalStrict s t
example {β : Type} [Nonempty β] (s : Set α) (t : Set β) :
    Cardinal.mk s > Cardinal.mk t ↔ Cardinal.mk t < Cardinal.mk s := by
  hol_light "REWRITE_TAC[gt_c]"

hol_prove CARDINAL_EQ_SELF : `!s:A->bool. s =_c s` by
  REWRITE_TAC[eq_c] THEN GEN_TAC THEN EXISTS_TAC `\x:A. x` THEN SET_TAC[]
hol_export CARDINAL_EQ_SELF as cardinalEqSelf
example (s : Set α) : Cardinal.mk s = Cardinal.mk s := cardinalEqSelf s

example (S T : Set (Set α)) : ⋃₀ (S ∪ T) = ⋃₀ S ∪ ⋃₀ T := by
  hol_light "REWRITE_TAC[UNIONS_UNION]"
example (s : Set α) (S : Set (Set α)) : ⋂₀ insert s S = s ∩ ⋂₀ S := by
  hol_light "REWRITE_TAC[INTERS_INSERT]"
example (x : α) (S : Set (Set α)) : x ∈ ⋃₀ S ↔ ∃ s ∈ S, x ∈ s := by
  hol_light "REWRITE_TAC[IN_UNIONS; IN]"
example (x : α) (S : Set (Set α)) : x ∈ ⋂₀ S ↔ ∀ s ∈ S, x ∈ s := by
  hol_light "REWRITE_TAC[IN_INTERS; IN]"

hol_prove PRODUCT_MUL : `!f g s:A->bool.
    FINITE s ==> product s (\x. f x * g x) = product s f * product s g` by
  SIMP_TAC[product; ITERATE_OP; MONOIDAL_REAL_MUL]
hol_export PRODUCT_MUL as productMul

example (s : Finset α) (f g : α → ℝ) :
    (∏ i ∈ s, (f i * g i)) = s.prod f * s.prod g := productMul f g s
example (m n : ℕ) (f g : ℕ → ℝ) :
    (∏ i ∈ Finset.Icc m n, (f i * g i)) =
      (Finset.Icc m n).prod f * (Finset.Icc m n).prod g := by
  hol_light "SIMP_TAC[PRODUCT_MUL; FINITE_NUMSEG]"
example (s : Finset α) (f : α → ℤ) : s.prod f = ∏ᶠ i ∈ (s : Set α), f i := by
  hol_light "REWRITE_TAC[ETA_AX]"
example (f : α → ℕ) : (∅ : Finset α).prod f = 1 := by
  hol_light "REWRITE_TAC[NPRODUCT_CLAUSES]"

open Classical in
example (x : α) (s : Finset α) (f : α → ℝ) :
    (insert x s).prod f = if x ∈ s then s.prod f else f x * s.prod f := by
  rw [(PRODUCT_CLAUSES (A := α)).2 x f s]
  by_cases hx : x ∈ s <;> simp [hx]

-- On the same infinite domain, a single exceptional factor contributes to
-- the product, whereas infinitely many zero factors give the HOL default 1.
example : (∏ᶠ i ∈ (Set.univ : Set ℕ), if i = 3 then (7 : ℕ) else 1) = 7 := by
  hol_light "REWRITE_TAC[nproduct; GSYM NEUTRAL_MUL] THEN SIMP_TAC[ITERATE_DELTA; MONOIDAL_MUL; IN_UNIV]"

hol_prove NPRODUCT_DEGENERATE : `!f s:A->bool.
    ~(FINITE {x | x IN s /\ ~(f x = 1)}) ==> nproduct s f = 1` by
  REPEAT GEN_TAC THEN REWRITE_TAC[nproduct] THEN SIMP_TAC[iterate; support; NEUTRAL_MUL]
hol_export NPRODUCT_DEGENERATE as nproductDegenerate
example : (∏ᶠ _i ∈ (Set.univ : Set ℕ), (0 : ℕ)) = 1 := by
  apply nproductDegenerate
  simpa [Function.mulSupport] using Set.infinite_univ (α := ℕ)

-- Numeral dimensions are read from the HOL type, not supplied by the caller.
hol_prove TUPLE_EQ_3 : `!x y:real^3. x = y <=> !i. 1 <= i /\ i <= dimindex(:3) ==> x$i = y$i` by
  REWRITE_TAC[CART_EQ]
hol_export TUPLE_EQ_3 as tupleEq3
example (x y : Fin 3 → ℝ) : x = y ↔ ∀ i, x i = y i := tupleEq3 x y

hol_prove TUPLE_LEFT : `!x:real^2 y:real^3. fstcart (pastecart x y) = x` by
  REWRITE_TAC[FSTCART_PASTECART]
hol_export TUPLE_LEFT as tupleLeft
example (x : Fin 2 → ℝ) (y : Fin 3 → ℝ) :
    (fun i => Fin.append x y (Fin.castAdd 3 i)) = x := tupleLeft x y

example [Fintype α] : 1 ≤ Fintype.card α := by hol_light "REWRITE_TAC[DIMINDEX_GE_1]"
section
variable {m n : ℕ} [NeZero m] [NeZero n] (x : Fin m → ℝ) (y : Fin n → ℝ)

example : (fun i => Fin.append x y (Fin.castAdd n i)) = x := by
  hol_light "REWRITE_TAC[FSTCART_PASTECART]"
example : (fun i => Fin.append x y (Fin.natAdd m i)) = y := by
  hol_light "REWRITE_TAC[SNDCART_PASTECART]"
example (z : Fin (m + n) → ℝ) :
    Fin.append (fun i => z (Fin.castAdd n i)) (fun i => z (Fin.natAdd m i)) = z := by
  hol_light "REWRITE_TAC[PASTECART_FST_SND]"
example (w : Fin m → ℝ) (z : Fin n → ℝ) : Fin.append x y = Fin.append w z ↔ x = w ∧ y = z := by
  hol_light "REWRITE_TAC[PASTECART_INJ]"
end

-- HOL replay uses the first component for an out-of-range index, not wraparound.
example :
    HOL.Vec.Seg.abs 3 (by decide) 0 = 0 ∧ HOL.Vec.Seg.abs 3 (by decide) 1 = 0 ∧
    HOL.Vec.Seg.abs 3 (by decide) 3 = 2 ∧ HOL.Vec.Seg.abs 3 (by decide) 5 = 0 := by
  simp only [HOL.Mathlib.total_index]
  decide

run_meta HOL.Export.checkAxioms [``REAL_LE_MUL, ``realDouble, ``HOL.Mathlib.sqrt_eq, ``HOL.Mathlib.finite,
  ``HOL.Mathlib.card_eq_ncard, ``HOL.Export.St.sum_def, ``HOL.Mathlib.finset_sum,
  ``HOL.Export.St.product_def, ``productMul, ``nproductDegenerate, ``cardinalStrict, ``cardinalEqSelf,
  ``tupleEq3, ``tupleLeft, ``HOL.Mathlib.forallDim]
end MathlibIntegration
