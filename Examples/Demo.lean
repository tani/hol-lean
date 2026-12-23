import HOL
/-
A tour of HOLLight4.  Everything is checked when the file is built.
-/

/-! ## 1. Proofs in the style of HOL Light

Terms are written in backquotes in the syntax of HOL Light, tactics as there.  The proof
is done by the LCF kernel in `HOL/Kernel`. -/

hol_prove ID_IMP : `!p:bool. p ==> p` by
  GEN_TAC THEN
  DISCH_TAC THEN
  ACCEPT_TAC (ASSUME `p:bool`)

/-- info: |- forall p. p ==> p -/
#guard_msgs in hol_thm ID_IMP

hol_prove DRINKER : `?x:A. P x ==> !y. P y` by MESON_TAC[]

/-- info: `\x. x + 1` : num->num -/
#guard_msgs in hol_check `\x. x + 1`

-- conversions and functions on syntax can be applied to quotations
/-- info: |- 2 EXP 64 = 18446744073709551616 -/
#guard_msgs in hol_eval NUM_REDUCE_CONV `2 EXP 64`

/-! ## 2. Commutativity of addition

The library has it as `ADD_SYM`; this is its proof from the clauses for `+`. -/

hol_prove ADD_COMM_AGAIN : `!m n. m + n = n + m` by
  INDUCT_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES]

/-! ## 3. HOL theorems as Lean theorems

`num` is `Nat`, `+` is the addition of `Nat`, and so on. -/

hol_export ADD_COMM_AGAIN as add_comm_again
/-- info: add_comm_again (m n : Nat) : m + n = n + m -/
#guard_msgs in #check add_comm_again
/-- info: 'add_comm_again' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms add_comm_again

-- the theorems of the library have been exported already
/-- info: HOL.ADD_COMM (m n : Nat) : m + n = n + m -/
#guard_msgs in #check HOL.ADD_COMM
/-- info: HOL.Native.DIVISION (m n : Nat) : ¬n = 0 → m = m / n * n + m % n ∧ m % n < n -/
#guard_msgs in #check HOL.Native.DIVISION

-- so have those about lists, integers, sets and sums, with the types of Lean
/-- info: HOL.Native.MAP_APPEND {A : Type} [Nonempty A] {B : Type} [Nonempty B] (f : A → B) (l1 l2 : List A) :
  List.map f (l1 ++ l2) = List.map f l1 ++ List.map f l2 -/
#guard_msgs in #check HOL.Native.MAP_APPEND
/-- info: HOL.Native.INT_DIV_LE_EQ (a b c : Int) : 0 < a → (b / a ≤ c ↔ b < a * (c + 1)) -/
#guard_msgs in #check HOL.Native.INT_DIV_LE_EQ
/-- info: HOL.Native.FINITE_SUBSET {A : Type} [Nonempty A] (s t : A → Prop) :
  HOL.Set.Finite t ∧ HOL.Set.Subset s t → HOL.Set.Finite s -/
#guard_msgs in #check HOL.Native.FINITE_SUBSET

/-! ## 4. Definitions -/

hol_new_recursive_definition SUMTO num_RECURSION :
  `sumto 0 = 0 /\ (!n. sumto (SUC n) = SUC n + sumto n)`

hol_prove SUMTO_FORMULA : `!n. 2 * sumto n = n * (n + 1)` by
  INDUCT_TAC THEN ASM_REWRITE_TAC[SUMTO; MULT_CLAUSES; LEFT_ADD_DISTRIB] THEN
  REWRITE_TAC[TWO; ONE; MULT_CLAUSES; ADD_CLAUSES] THEN REWRITE_TAC[ADD_AC]

hol_export SUMTO_FORMULA as sumto_formula
/-- info: sumto_formula (n : Nat) : 2 * HOL.Const.sumto n = n * (n + 1) -/
#guard_msgs in #check sumto_formula

hol_new_inductive_definition (EV_RULES, EV_INDUCT, EV_CASES) :
  `EV 0 /\ (!n. EV n ==> EV (n + 2))`

-- a type, and a function on it by recursion
hol_define_type (tree_INDUCT, tree_RECURSION) : "tree = Leaf A | Node tree tree"

hol_new_recursive_definition LEAVES tree_RECURSION :
  `(!x:A. leaves (Leaf x) = 1) /\ (!l r. leaves (Node l r) = leaves l + leaves r)`

hol_prove LEAVES_NZ : `!t:(A)tree. ~(leaves t = 0)` by
  MATCH_MP_TAC tree_INDUCT THEN REWRITE_TAC[LEAVES; ADD_EQ_0; ONE; NOT_SUC] THEN
  MESON_TAC[]

-- a function by general recursion, whose termination `define` proves
hol_define_rec FIB : `fib 0 = 0 /\ fib 1 = 1 /\ !n. fib (n + 2) = fib (n + 1) + fib n`

hol_prove FIB_POS : `!n. 0 < fib (n + 1)` by
  MATCH_MP_TAC num_INDUCTION THEN REWRITE_TAC[ADD_CLAUSES; FIB; ADD1; ARITH] THEN
  REWRITE_TAC[ARITH_RULE `(n + 1) + 1 = n + 2`; FIB] THEN ARITH_TAC

/-! ## 5. HOL Light as a tactic for Lean goals -/

example (P Q : Prop) : (P ∧ Q) → (Q ∧ P) := by
  hol_light "MESON_TAC[]"

example (α β : Type) [Nonempty α] [Nonempty β] (R : α → β → Prop) :
    (∀ x, ∃ y, R x y) ↔ ∃ f : α → β, ∀ x, R x (f x) := by
  hol_light "MESON_TAC[]"

-- lists, integers and sets
example (l m : List Nat) : (l ++ m).length = m.length + l.length := by
  hol_light "REWRITE_TAC[LENGTH_APPEND; ADD_SYM]"
example (f : Nat → Int) : ∀ l : List Nat, (l.map f).length = l.length := by
  hol_light "LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP; LENGTH]"
example (x y : Int) : max x y + min x y = x + y := by
  hol_light "INT_ARITH_TAC"
example (m n : Nat) (h : 2 * m = 2 * n) : m = n := by
  hol_light "ASM_ARITH_TAC" using h
example (a b c : Int) : a ∣ b → a ∣ c → a ∣ b * 5 + c := by
  hol_light "INTEGER_TAC"
example (a b c : Int) (h : Int.gcd a b = 1) (h' : a ∣ b * c) : a ∣ c := by
  hol_light "REPEAT(POP_ASSUM MP_TAC) THEN INTEGER_TAC" using h, h'
example (a b c n : Int) : a % n = b % n → (a * c) % n = (b * c) % n := by
  hol_light "INTEGER_TAC"
example (s t u : Nat → Prop) :
    HOL.Set.inter s (HOL.Set.union t u) = HOL.Set.union (HOL.Set.inter s t) (HOL.Set.inter s u) := by
  hol_light "SET_TAC[]"

theorem mod_lt' (m n : Nat) (h : n ≠ 0) : m % n < n := by
  hol_light "ASM_MESON_TAC[DIVISION]" using h
/-- info: 'mod_lt'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mod_lt'
