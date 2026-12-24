import HOL.Library.Export
/-
Statements of theorems of the library after the export (`HOL/Library/Export`): the counterparts of the
types and constants in `HOL/Library/Counterparts` appear in them.
-/
namespace ExportLibraryTests
open HOL.Native
variable {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C]

/-! ### Each statement is what is written here, up to reducible definitions -/

-- lists.ml, ind_types.ml
example (l m : List A) : (l ++ m).length = l.length + m.length := LENGTH_APPEND l m
example (f : A → B) (l m : List A) : (l ++ m).map f = l.map f ++ m.map f := MAP_APPEND f l m
example (P : List A → Prop) : (P [] ∧ ∀ h t, P t → P (h :: t)) → ∀ l, P l := list_INDUCT P
example (x : A) (l m : List A) : x ∈ l ++ m ↔ x ∈ l ∨ x ∈ m := MEM_APPEND x l m
example (h : A) (t : List A) : HOL.Const.HD (h :: t) = h := HD h t
example (P : Option A → Prop) : (P none ∧ ∀ a, P (some a)) → ∀ x, P x := option_INDUCT P
example (P : A ⊕ B → Prop) : (∀ a, P (.inl a)) ∧ (∀ a, P (.inr a)) → ∀ x, P x := sum_INDUCT P

-- realax.ml, real.ml: the reals are the type constructed there, with the notation of Lean
section
open scoped HOL.Reals
example (x y : ℝ) : x + y = y + x := REAL_ADD_SYM x y
example (x y : ℝ) : HOL.Const.real_abs (x + y) ≤ HOL.Const.real_abs x + HOL.Const.real_abs y := REAL_ABS_TRIANGLE x y
example (x : ℝ) : ¬x = 0 → x⁻¹ * x = 1 := REAL_MUL_LINV x
example (m n : Nat) : (m : ℝ) + n = (m + n : Nat) := REAL_OF_NUM_ADD m n
end

-- int.ml
example (x y z : Int) : x * (y + z) = x * y + x * z := INT_ADD_LDISTRIB x y z
example (m n : Int) : ¬n = 0 → m = m / n * n + m % n ∧ 0 ≤ m % n ∧ m % n < n.natAbs := INT_DIVISION m n
example (a b : Int) : 0 ≤ (Int.gcd a b : Int) ∧ (Int.gcd a b : Int) ∣ a ∧ (Int.gcd a b : Int) ∣ b ∧
    ∃ x y, (Int.gcd a b : Int) = a * x + b * y := int_gcd a b
example (a b : Nat) : a ∣ b ↔ ∃ x, b = a * x := divides a b

-- sets.ml: sets are predicates
example (s t : A → Prop) : HOL.Set.Subset s t ↔ ∀ x, s x → t x := SUBSET s t
example (s t : A → Prop) : HOL.Set.Finite t ∧ HOL.Set.Subset s t → HOL.Set.Finite s := FINITE_SUBSET s t
example (s t : A → Prop) : HOL.Set.Subset s t ∧ HOL.Set.Finite t → HOL.Const.CARD s ≤ HOL.Const.CARD t :=
  CARD_SUBSET s t

-- iterate.ml
example (f g : A → Nat) (s : A → Prop) : HOL.Set.Finite s →
    HOL.Set.nsum s (fun x => f x + g x) = HOL.Set.nsum s f + HOL.Set.nsum s g := NSUM_ADD f g s
example (m : Nat) (f : Nat → Nat) : HOL.Set.nsum (HOL.Set.segment m 0) f = if m = 0 then f 0 else 0 :=
  by rw [(NSUM_CLAUSES_NUMSEG f).1 m]; congr

-- cart.ml: `A^N` is `Fin (dim N) → A`
example (x y : Fin (HOL.Vec.dim B) → A) :
    x = y ↔ ∀ i, 1 ≤ i ∧ i ≤ HOL.Vec.dim B → HOL.Vec.nth x i = HOL.Vec.nth y i := CART_EQ x y

/-! ### Constants that are specified for a part of the arguments only (`Counterparts/Lemmas.lean`) -/

example : HOL.Const.HD [1, 2, 3] = 1 := HOL.HD_eq_head (l := [1, 2, 3]) (by simp)
example : HOL.Const.EL 2 [4, 5, 6] = 6 := HOL.EL_eq_getElem (l := [4, 5, 6]) (by decide)
example : HOL.Const.CARD (· ∈ [1, 2, 3]) = 3 := HOL.Set.CARD_mem (by decide)
example : HOL.Vec.dim (Fin 3) = 3 := HOL.Vec.dim_fin 2
example : HOL.Set.Finite (HOL.Set.segment 3 5) := FINITE_NUMSEG 3 5

/-! ### The theorems in tables of lemmas have kept their proofs -/

run_meta do
  let st ← HOL.Frontend.getHol
  for (n, t) in st.thm_tables do
    for th in t.full, i in [0:t.full.size] do
      if th.prf = .stored s!"{n}#{i}" then throwError "the proof of {n}#{i} is lost"

/-! ### How they are printed -/

/-- info: HOL.Native.REVERSE_APPEND {A : Type} [Nonempty A] (l m : List A) : (l ++ m).reverse = m.reverse ++ l.reverse -/
#guard_msgs in #check REVERSE_APPEND
/-- info: HOL.Native.INT_REM_REM (m n : Int) : m % n % n = m % n -/
#guard_msgs in #check INT_REM_REM
/-- info: HOL.Native.INT_LT_01 : 0 < 1 -/
#guard_msgs in #check INT_LT_01
/-- info: HOL.Native.IN_INTER {A : Type} [Nonempty A] (s t : A → Prop) (x : A) : HOL.Set.inter s t x ↔ s x ∧ t x -/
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
  for n in ["simp1", "eq_refl", "pth_0", "pth_eq'", "elemma0", "INT_GCD_EXISTS_CASES", "NOT_SUC_0"] do
    if st.theorems.contains n then throwError "{n} is the name of a lemma"
  for n in ["SIMPLIFY_WELLDEFINEDNESS_CONV.simp1", "MATCH_CONV.pth_0", "GEN_NNF_CONV.pth_eq'", "NOT_SUC.basic"] do
    unless st.theorems.contains n do throwError "there is no {n}"
