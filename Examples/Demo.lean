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
hol_let (tree_INDUCT, tree_RECURSION) := define_type "tree = Leaf A | Node tree tree"

hol_new_recursive_definition LEAVES tree_RECURSION :
  `(!x:A. leaves (Leaf x) = 1) /\ (!l r. leaves (Node l r) = leaves l + leaves r)`

hol_prove LEAVES_NZ : `!t:(A)tree. ~(leaves t = 0)` by
  MATCH_MP_TAC tree_INDUCT THEN REWRITE_TAC[LEAVES; ADD_EQ_0; ONE; NOT_SUC] THEN
  MESON_TAC[]

-- a function by general recursion, whose termination `define` proves
hol_let FIB := define `fib 0 = 0 /\ fib 1 = 1 /\ !n. fib (n + 2) = fib (n + 1) + fib n`

hol_prove FIB_POS : `!n. 0 < fib (n + 1)` by
  MATCH_MP_TAC num_INDUCTION THEN REWRITE_TAC[ADD_CLAUSES; FIB; ADD1; ARITH] THEN
  REWRITE_TAC[ARITH_RULE `(n + 1) + 1 = n + 2`; FIB] THEN ARITH_TAC

/-! ## 5. HOL Light as a tactic for Lean goals -/

example (P Q : Prop) : (P ∧ Q) → (Q ∧ P) := by
  hol_light "MESON_TAC[]"

example (α β : Type) [Nonempty α] [Nonempty β] (R : α → β → Prop) :
    (∀ x, ∃ y, R x y) ↔ ∃ f : α → β, ∀ x, R x (f x) := by
  hol_light "MESON_TAC[]"

theorem mod_lt' (m n : Nat) (h : n ≠ 0) : m % n < n := by
  hol_light "ASM_MESON_TAC[DIVISION]" using h
/-- info: 'mod_lt'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mod_lt'
