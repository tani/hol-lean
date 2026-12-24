import HOL.Library.Export
/-
Statements of theorems of the library after the export (`HOL/Library/Export`): the counterparts of the
types and constants in `HOL/Library/Counterparts` appear in them.
-/
namespace ExportLibraryTests
open HOL.Native
variable {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C]

/-! ### Each statement is what is written here, up to reducible definitions -/

-- Arithmetic predicates are not confused with literal remainder equations.
example (n : ℕ) : 0 < n.factorial := FACT_LT n
example (n : ℕ) : Even n ↔ n % 2 = 0 := EVEN_MOD n
example (n : ℕ) : Odd n ↔ n % 2 = 1 := ODD_MOD n
example (p : ℕ) : p.Prime ↔ ∀ n, p.Coprime n ↔ ¬p ∣ n := PRIME_COPRIME_EQ_NONDIVISIBLE p
example (x y n : ℕ) : Nat.ModEq n x y ↔ x % n = y % n := CONG x y n
example (x y n : ℤ) : x % n = y % n ↔ Int.ModEq n x y := INT_REM_EQ x y n

-- lists.ml, ind_types.ml
example (l m : List A) : (l ++ m).length = l.length + m.length := LENGTH_APPEND l m
example (f : A → B) (l m : List A) : (l ++ m).map f = l.map f ++ m.map f := MAP_APPEND f l m
example (P : List A → Prop) : (P [] ∧ ∀ h t, P t → P (h :: t)) → ∀ l, P l := list_INDUCT P
example (x : A) (l m : List A) : x ∈ l ++ m ↔ x ∈ l ∨ x ∈ m := MEM_APPEND x l m
example (h : A) (t : List A) : (h :: t).head (by simp) = h := HD h t
example (P : Option A → Prop) : (P none ∧ ∀ a, P (some a)) → ∀ x, P x := option_INDUCT P
example (P : A ⊕ B → Prop) : (∀ a, P (.inl a)) ∧ (∀ a, P (.inr a)) → ∀ x, P x := sum_INDUCT P

-- realax.ml, real.ml: theorems are directly about Mathlib's real numbers
section
example (x y : ℝ) : x + y = y + x := REAL_ADD_SYM x y
example (x y : ℝ) : |x + y| ≤ |x| + |y| := REAL_ABS_TRIANGLE x y
example (x : ℝ) : ¬x = 0 → x⁻¹ * x = 1 := REAL_MUL_LINV x
example (m n : Nat) : (m : ℝ) + n = (m + n : Nat) := REAL_OF_NUM_ADD m n
end

-- int.ml
example (x y z : Int) : x * (y + z) = x * y + x * z := INT_ADD_LDISTRIB x y z
example (m n : Int) : ¬n = 0 → m = m / n * n + m % n ∧ m % n ∈ Set.Ico 0 |n| := INT_DIVISION m n
example (a b : Int) : 0 ≤ (Int.gcd a b : Int) ∧
    Ideal.span {a, b} = Ideal.span {(Int.gcd a b : Int)} := int_gcd a b
example (a b : Nat) : a ∣ b ↔ ∃ x, b = a * x := divides a b

-- sets.ml: set arguments are distinct from ordinary predicates
example (s : Set A) : s.Finite ∧ s.ncard = 0 ↔ s = ∅ := HAS_SIZE_0 s
example (s : Set A) : s.Countable ↔ Cardinal.mk ↥s ≤ Cardinal.aleph0 :=
  COUNTABLE s
example (s t : Set A) : s ⊆ t ↔ ∀ x ∈ s, x ∈ t := SUBSET s t
example (s t : Set A) : s ∩ t = t ∩ s := INTER_COMM s t
example (s t : Set A) : t.Finite ∧ s ⊆ t → s.Finite := FINITE_SUBSET s t
example (s t : Set A) : s ⊆ t ∧ t.Finite → s.ncard ≤ t.ncard := CARD_SUBSET s t
example (S : Set (Set A)) (x : A) : x ∈ ⋃₀ S ↔ ∃ s ∈ S, x ∈ s := IN_UNIONS S x
example (S : Set (Set A)) (x : A) : x ∈ ⋂₀ S ↔ ∀ s ∈ S, x ∈ s := IN_INTERS S x
example (S : Set (Set A)) : (⋃₀ S).Finite ↔ S.Finite ∧ ∀ s ∈ S, s.Finite := FINITE_UNIONS S
example (s : Set A) (S : Set (Set A)) : ⋃₀ insert s S = s ∪ ⋃₀ S := UNIONS_INSERT s S

-- iterate.ml
example (f g : A → Nat) (s : Finset A) :
    (∑ x ∈ s, (f x + g x)) = s.sum f + s.sum g := NSUM_ADD f g s
example (f g : A → ℝ) (s : Finset A) :
    (∑ x ∈ s, (f x + g x)) = s.sum f + s.sum g := SUM_ADD f g s
example (m : Nat) (f : Nat → Nat) : (Finset.Icc m 0).sum f = if m = 0 then f 0 else 0 :=
  (NSUM_CLAUSES_NUMSEG f).1 m

-- cart.ml: tuple lengths are inferred from the arguments.
section
variable {m n : ℕ} [NeZero m] [NeZero n]

example (x y : Fin n → A) : x = y ↔ ∀ i, x i = y i := CART_EQ x y
example (x : Fin n → A) (g : ℕ → A) :
    (∀ i, x i = g (i.val + 1)) ↔ (fun i => g (i.val + 1)) = x := LAMBDA_UNIQUE x g
example (x : Fin m → A) (y : Fin n → A) :
    (fun i => Fin.append x y (Fin.castAdd n i)) = x := FSTCART_PASTECART x y
example (x : Fin m → A) (y : Fin n → A) :
    (fun i => Fin.append x y (Fin.natAdd m i)) = y := SNDCART_PASTECART x y
example (z : Fin (m + n) → A) :
    Fin.append (fun i => z (Fin.castAdd n i)) (fun i => z (Fin.natAdd m i)) = z :=
  PASTECART_FST_SND (M := m) (N := n) z
example (s : Set (Fin m → A)) (t : Set (Fin n → A)) (x : Fin m → A) (y : Fin n → A) :
    Fin.append x y ∈ Set.image2 Fin.append s t ↔ x ∈ s ∧ y ∈ t :=
  PASTECART_IN_PCROSS s t x y
end

/-! ### Constants that are specified for a part of the arguments only (`Counterparts/Lemmas.lean`) -/

example : HOL.Const.HD [1, 2, 3] = 1 := HOL.HD_eq_head (l := [1, 2, 3]) (by simp)
example : HOL.Const.EL 2 [4, 5, 6] = 6 := HOL.EL_eq_getElem (l := [4, 5, 6]) (by decide)
example : HOL.Const.CARD (· ∈ [1, 2, 3]) = 3 := HOL.Set.CARD_mem (by decide)
example : HOL.Vec.dim (Fin 3) = 3 := HOL.Vec.dim_fin 3
example (N : Type) [Nonempty N] [Fintype N] : HOL.Vec.dim N = Fintype.card N := HOL.Vec.dim_fintype N
example : HOL.Vec.dim ℕ = 1 := by rw [HOL.Vec.dim_eq, Nat.card_eq_zero_of_infinite]; rfl
example : (Finset.Icc 3 5 : Set ℕ).Finite := FINITE_NUMSEG 3 5

/-! ### The theorems in tables of lemmas have kept their proofs -/

run_meta do
  let st ← HOL.Frontend.getHol
  for (n, t) in st.thm_tables do
    for th in t.full, i in [0:t.full.size] do
      if th.prf = .stored s!"{n}#{i}" then throwError "the proof of {n}#{i} is lost"

/-! ### How they are printed -/

/-- info: HOL.Native.REVERSE_APPEND {A : Type} [Nonempty A] (l m : List A) : (l ++ m).reverse = m.reverse ++ l.reverse -/
#guard_msgs in #check REVERSE_APPEND
/-- info: HOL.Native.INT_REM_REM (m n : ℤ) : m % n % n = m % n -/
#guard_msgs in #check INT_REM_REM
/-- info: HOL.Native.INT_LT_01 : 0 < 1 -/
#guard_msgs in #check INT_LT_01
/-- info: HOL.Native.IN_INTER {A : Type} [Nonempty A] (s t : Set A) (x : A) : x ∈ s ∩ t ↔ x ∈ s ∧ x ∈ t -/
#guard_msgs in #check IN_INTER

end ExportLibraryTests

/-! ### Which theorems are exported

They are those at the toplevel of upstream (`test/names`).  Lemmas inside of phrases have names with a dot. -/

open Lean in
set_option maxHeartbeats 0 in
run_meta do
  let st ← HOL.Frontend.getHol
  let names := st.theorems.keys.filter HOL.Library.isPublic
  unless names.length = 3006 do throwError "{names.length} public theorems"
  let env ← getEnv
  for n in names do
    let some th := st.theorems[n]? | throwError "missing source {n}"
    let name := `HOL.Native ++ .mkSimple n
    unless (HOL.Export.Statement.validated env th name).isSome do
      throwError "imported export for {n} failed independent validation"
    -- The proof and `.raw` may use the HOL representation, but clients of
    -- the native statement should only need Lean and Mathlib vocabulary.
    let sig := (← getConstInfo name).type
    if let some c := sig.getUsedConstants.find? (`HOL).isPrefixOf then
      throwError "{name} exposes {c} in its public type: {sig}"
  for n in ["simp1", "eq_refl", "pth_0", "pth_eq'", "elemma0", "INT_GCD_EXISTS_CASES", "NOT_SUC_0"] do
    if st.theorems.contains n then throwError "{n} is the name of a lemma"
  for n in ["SIMPLIFY_WELLDEFINEDNESS_CONV.simp1", "MATCH_CONV.pth_0", "GEN_NNF_CONV.pth_eq'", "NOT_SUC.basic"] do
    unless st.theorems.contains n do throwError "there is no {n}"
