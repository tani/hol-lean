import HOL.Library.Export
import HOL.Frontend.Commands
/-
Tests of the commands of `HOL/Frontend/Commands.lean` and of the syntax of HOL blocks.
-/

-- the namespace `HOL` is not open here
hol_prove ID_IMP : `!p:bool. p ==> p` by
  GEN_TAC THEN
  DISCH_TAC THEN
  ACCEPT_TAC (ASSUME `p:bool`)

/-- info: |- forall p. p ==> p -/
#guard_msgs in hol_thm ID_IMP
/-- info: ID_IMP : HOL.HolM HOL.Thm -/
#guard_msgs in #check ID_IMP

/-! ### Other uses of backquotes in Lean are as before -/

#guard `foo = Lean.Name.mkSimple "foo"
#guard `a.b != `«a.b»
#guard [`x, `y, ``Nat].length = 3
macro "one_plus " t:term:max : term => `(1 + $t)
#guard one_plus 1 == 2
def quoted (x : Lean.Name) : Bool := x == `foo && x != `bar
#guard quoted `foo
example : [1, 2][0] = 1 := rfl
example (f : List Nat → Nat) : f [1] = f [1] := by rfl

namespace HOL.Tests.Frontend

/-! ### The syntax of blocks -/

hol_prove T1 : `!P. (!n:num. P n ==> P(SUC n)) /\ P 0 ==> !n. P n` by
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(fun th -> INDUCT_TAC THEN REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]
hol_prove T2 : `!m n. m + n = n + (m:num)` by
  REPEAT INDUCT_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
  ASM_MESON_TAC[ADD_CLAUSES; ADD_SYM]
hol_prove T3 : `p /\ q ==> q /\ p` by
  DISCH_THEN(MP_TAC o ONCE_REWRITE_RULE[CONJ_SYM]) THEN DISCH_THEN ACCEPT_TAC
hol_prove T4 : `!x y:A. x = y /\ T ==> y = x` by
  REPEAT GEN_TAC THEN STRIP_TAC THENL [ASM_REWRITE_TAC[]] ORELSE FAIL_TAC "no"
hol_prove T5 : `?x y. x < y /\ y < 2` by
  MAP_EVERY EXISTS_TAC [`0`; `1`] THEN REWRITE_TAC[TWO; ONE; LT_SUC; LT_0]
hol_prove T6 : `(p ==> q) /\ p ==> q` by CONV_TAC TAUT
hol_prove T7 : `p \/ ~p` by (CONV_TAC(REWRITE_CONV[EXCLUDED_MIDDLE]))

/-- info: |- 1 + n = n + 1 -/
#guard_msgs in hol_eval SPECL [`1`; `n:num`] ADD_SYM
/-- info: |- p /\ q ==> p -/
#guard_msgs in hol_eval (DISCH_ALL o CONJUNCT1 o ASSUME) `p /\ q`
/-- info: A->bool -/
#guard_msgs in hol_eval `:A->bool`

/-! ### Definitions -/

/-- twice a number -/
hol_define DOUBLE : `double n = n + n`
hol_new_recursive_definition TRI num_RECURSION : `tri 0 = 0 /\ (!n. tri (SUC n) = tri n + SUC n)`
hol_new_inductive_definition (EV_RULES, EV_INDUCT, EV_CASES) :
  `EV 0 /\ !n. EV n ==> EV (n + 2)`
/-- info: |- EV 0 /\ (forall n. EV n ==> EV (n + 2)) -/
#guard_msgs in hol_thm EV_RULES
hol_let DOUBLE_ONE := SPEC `1` DOUBLE
hol_let (C1, C2) := CONJ_PAIR (ASSUME `p /\ q`)
/-- info: p /\ q
|- q -/
#guard_msgs in hol_thm C2
hol_prove DOUBLE_ADD : `!m n. double(m + n) = double m + double n` by
  REWRITE_TAC[DOUBLE; ADD_AC]
hol_prove TRI_LE : `!n. n <= tri n` by
  INDUCT_TAC THEN ASM_REWRITE_TAC[TRI; LE_REFL] THEN REWRITE_TAC[LE_ADDR]
hol_do parse_as_infix ("++", (16, "right"))

hol_let TWO_TYDEF := new_type_definition "two" ("mk_two", "dest_two")
  (prove(`?n. n < 2`, EXISTS_TAC `0` THEN REWRITE_TAC[TWO; LT_0]))

/-! ### Export -/

/-- `double` is additive -/
hol_export DOUBLE_ADD as double_add
/-- info: HOL.Tests.Frontend.double_add (m n : Nat) : Const.double (m + n) = Const.double m + Const.double n -/
#guard_msgs in #check double_add
/-- info: def HOL.Const.double : Nat → Nat :=
fun n => (fun m n => m + n) n n -/
#guard_msgs in #print HOL.Const.double
hol_export EV_INDUCT as ev_induct
/-- info: HOL.Tests.Frontend.ev_induct (EV' : Nat → Prop) :
  (EV' 0 ∧ ∀ (n : Nat), EV' n → EV' (n + 2)) → ∀ (a : Nat), Const.EV a → EV' a -/
#guard_msgs in #check ev_induct
hol_export TWO_TYDEF as two_tydef
/-- info: HOL.Tests.Frontend.two_tydef :
  (∀ (a : Types.two), Const.mk_two (Const.dest_two a) = a) ∧
    ∀ (r : Nat), r < 2 ↔ Const.dest_two (Const.mk_two r) = r -/
#guard_msgs (whitespace := lax) in #check two_tydef
hol_export C1 as _root_.HOL.Tests.c1
/-- info: HOL.Tests.c1 (p q : Prop) (h : p ∧ q) : p -/
#guard_msgs in #check HOL.Tests.c1

/-! ### Errors -/

/-- @ +2:31...38
error: GEN_TAC
The goal was
  0 [`p`]
  1 [`q`]

`q` -/
#guard_msgs (positions := true) in
hol_prove BAD : `p /\ q ==> q /\ r` by
  STRIP_TAC THEN CONJ_TAC THEN GEN_TAC
/-- @ +1:10...13
error: unsolved goals (1)
  0 [`p`]
  1 [`q`]

`r` -/
#guard_msgs (positions := true) in
hol_prove BAD : `p /\ q ==> q /\ r /\ p` by
  STRIP_TAC THEN ASM_REWRITE_TAC[]
/-- @ +1:16...29
error: typechecking error (initial type assignment): 1 cannot have type num and bool simultaneously -/
#guard_msgs (positions := true) in
hol_prove BAD : `p ==> x + 1` by STRIP_TAC
/-- @ +1:16...23
error: the type of this term is num, not bool -/
#guard_msgs (positions := true) in
hol_prove BAD : `x + 1` by STRIP_TAC
/-- @ +1:39...45
error: term after binary operator expected -/
#guard_msgs (positions := true) in
hol_prove BAD : `p ==> p` by X_GEN_TAC `p /\` THEN STRIP_TAC
/-- @ +1:44...55
error: Unknown identifier `NO_SUCH_TAC` -/
#guard_msgs (positions := true) in
hol_prove BAD : `p ==> p` by STRIP_TAC THEN NO_SUCH_TAC[]
/-- @ +1:44...55
error: Type mismatch
  REWRITE_TAC
has type
  List (HolM Thm) → Tactic
but is expected to have type
  Tactic -/
#guard_msgs (positions := true) in
hol_prove BAD : `p ==> p` by STRIP_TAC THEN REWRITE_TAC
/-- @ +1:10...13
error: prove: additional assumptions in result -/
#guard_msgs (positions := true) in
hol_prove BAD : `p /\ q` by ASM_REWRITE_TAC[ASSUME `q:bool`; ASSUME `p:bool`]
/-- @ +1:10...17
error: there is already another theorem ADD_SYM in HOL Light -/
#guard_msgs (positions := true) in
hol_prove ADD_SYM : `p ==> p` by STRIP_TAC
/-- @ +1:10...20
error: there is already another theorem DOUBLE_ADD in HOL Light -/
#guard_msgs (positions := true) in
hol_prove DOUBLE_ADD : `p ==> p` by STRIP_TAC
/-- @ +1:21...35
error: new_basic_definition: 'double' is already defined -/
#guard_msgs (positions := true) in
hol_define BAD_DEF : `double n = n`
/-- @ +1:21...36
error: new_definition: term not closed: k -/
#guard_msgs (positions := true) in
hol_define BAD_DEF : `foo n = n + k`
/-- @ +1:18...33
error: there is already another theorem MULT in HOL Light
  |- (forall n. 0 * n = 0) /\ (forall m n. SUC m * n = m * n + n) -/
#guard_msgs (positions := true) in
hol_define MULT : `foo n = n + 0`
/-- @ +1:11...15
error: there is no theorem NOPE in HOL Light -/
#guard_msgs (positions := true) in
hol_export NOPE as nope
/-- @ +1:8...12
error: there is no theorem NOPE in HOL Light -/
#guard_msgs (positions := true) in
hol_thm NOPE
/-- info: `f x` : B#num -/
#guard_msgs in hol_check `f (x:A) : B#num`
/-- error: Unparsed input following term -/
#guard_msgs in hol_check `f x)`
/-- @ +1:0...17
info: `:nope` -/
#guard_msgs (positions := true) in
hol_check `:nope`
/-- @ +1:9...25
error: SPEC -/
#guard_msgs (positions := true) in
hol_eval SPEC `T` ADD_SYM

/-- @ +1:10...13
error: the proof makes declarations -/
#guard_msgs (positions := true) in
hol_prove BAD : `F` by CHEAT_TAC
/-- warning: the axiom false is not one of HOL Light's three; the consistency proof does not cover the theory any more -/
#guard_msgs in
hol_let OOPS := new_axiom `F`
/-- error: hol export: unknown axiom; register a proof with `hol_map_axiom`
  False -/
#guard_msgs in
hol_export OOPS as oops

/-! ### Types and functions by general recursion -/

/-- binary trees -/
hol_define_type (btree_INDUCT, btree_RECURSION) : "btree = Tip | Bin btree A btree"
/-- info: |- forall P.
       P Tip /\ (forall a0 a1 a2. P a0 /\ P a2 ==> P (Bin a0 a1 a2))
       ==> (forall x. P x) -/
#guard_msgs in hol_thm btree_INDUCT
/-- info: HOL.Tests.Frontend.btree_INDUCT : HolM Thm -/
#guard_msgs in #check btree_INDUCT

hol_new_recursive_definition SIZE btree_RECURSION :
  `size Tip = 0 /\ (!l (x:A) r. size (Bin l x r) = size l + size r + 1)`
hol_new_recursive_definition FLIP btree_RECURSION :
  `flip Tip = Tip /\ (!l (x:A) r. flip (Bin l x r) = Bin (flip r) x (flip l))`
hol_prove SIZE_FLIP : `!t:(A)btree. size (flip t) = size t` by
  MATCH_MP_TAC btree_INDUCT THEN SIMP_TAC[SIZE; FLIP; ADD_AC]
hol_prove BIN_NE_TIP : `!l (x:A) r. ~(Bin l x r = Tip)` by REWRITE_TAC[distinctness "btree"]
hol_export SIZE_FLIP as size_flip
/-- info: HOL.Tests.Frontend.size_flip {A : Type} [Nonempty A] (t : Types.btree A) : Const.size (Const.flip t) = Const.size t -/
#guard_msgs in #check size_flip

-- error messages are at the specification
/-- @ +1:40...46
error: Noparse -/
#guard_msgs (positions := true) in
hol_define_type (BAD_INDUCT, BAD_REC) : "oops"

/-- the greatest common divisor by subtraction -/
hol_define_rec SUBGCD :
  `subgcd(m,n) = if m = 0 then n else if n = 0 then m
                 else if m <= n then subgcd(m,n - m) else subgcd(m - n,n)`
hol_prove SUBGCD_0 : `subgcd(0,n) = n` by ONCE_REWRITE_TAC[SUBGCD] THEN REWRITE_TAC[]
hol_export SUBGCD_0 as subgcd_zero
/-- info: HOL.Tests.Frontend.subgcd_zero (n : Nat) : Const.subgcd (0, n) = n -/
#guard_msgs in #check subgcd_zero

/-! ### Conversions and functions on syntax, applied to quotations -/

/-- info: |- 2 EXP 64 = 18446744073709551616 -/
#guard_msgs in hol_eval NUM_REDUCE_CONV `2 EXP 64`
hol_let POWER := NUM_REDUCE_CONV `2 EXP 64`
/-- info: |- 0 + x = x -/
#guard_msgs in hol_eval REWRITE_CONV[ADD_CLAUSES] `0 + x`
/-- info: |- (1 + 1) + 0 = 2 -/
#guard_msgs in hol_eval (NUM_REDUCE_CONV THENC REWRITE_CONV[ADD_CLAUSES]) `(1 + 1) + 0`
/-- info: |- SUC (1 + 1) = SUC 2 -/
#guard_msgs in hol_eval RAND_CONV NUM_ADD_CONV `SUC(1 + 1)`
/-- info: num -/
#guard_msgs in hol_eval type_of `x + 1`
/-- info: 1 + 1 = 2 -/
#guard_msgs in hol_eval concl(NUM_REDUCE_CONV `1 + 1`)
/-- info: (x, 1) -/
#guard_msgs in hol_eval dest_eq `x = 1`
/-- info: x = y -/
#guard_msgs in hol_eval mk_eq(`x:num`,`y:num`)
/-- info: p /\ q -/
#guard_msgs in hol_eval list_mk_conj [`p:bool`; `q:bool`]
/-- info: A->num -/
#guard_msgs in hol_eval mk_fun_ty `:A` `:num`
hol_prove ONE_ONE_TWO : `1 + 1 = 2` by REWRITE_TAC[NUM_ADD_CONV `1 + 1`]
hol_prove ONE_ONE_TWO' : `1 + 1 = 2` by ACCEPT_TAC(NUM_REDUCE_CONV `1 + 1`)
/-- warning: the axiom p ==> q is not one of HOL Light's three; the consistency proof does not cover the theory any more -/
#guard_msgs in hol_let MADE_UP := mk_thm ([`p:bool`], `q:bool`)
/-- info: p
|- q -/
#guard_msgs in hol_thm MADE_UP
/-- @ +1:25...31
error: term after binary operator expected -/
#guard_msgs (positions := true) in
hol_eval NUM_REDUCE_CONV `p /\`
/-- @ +1:9...32
error: SPEC -/
#guard_msgs (positions := true) in
hol_eval concl(SPEC `T` ADD_SYM)

-- several arguments without spaces, and lists of pairs without parentheses
/-- info: |- forall n. 1 + n = n + 1 -/
#guard_msgs in hol_eval SPEC(`1`)(ADD_SYM)
/-- info: |- 1 + 2 = 2 + 1 -/
#guard_msgs in hol_eval SPEC(`2`)(SPEC(`1`)(ADD_SYM))
/-- info: |- true -/
#guard_msgs in hol_eval MP(TAUT `T ==> T`)(TRUTH)
/-- info: |- 0 + x = x -/
#guard_msgs in hol_eval (REWRITE_CONV)[ADD_CLAUSES](`0 + x`)
/-- info: |- 1 + n = n + 1 -/
#guard_msgs in hol_eval INST[`1`,`m:num`](SPEC_ALL ADD_SYM)
/-- info: |- 1 + 2 = 2 + 1 -/
#guard_msgs in hol_eval INST[`1`,`m:num`; `2`,`n:num`](SPEC_ALL ADD_SYM)
/-- info: |- forall x. x = x -/
#guard_msgs in hol_eval INST_TYPE[`:num`,`:A`](EQ_REFL)
/-- info: 1 + 1 -/
#guard_msgs in hol_eval subst [`1`,`x:num`] `x + x`
/-- info: 1 + 2 -/
#guard_msgs in hol_eval subst [`1`,`x:num`; `2`,`y:num`] `x + y`
/-- info: num->num -/
#guard_msgs in hol_eval type_subst [`:num`,`:A`] `:A->A`
-- `,` between elements of other lists, and between pairs, is as in Lean
/-- info: |- 1 + 2 = 2 + 1 -/
#guard_msgs in hol_eval SPECL [`1`, `2`] ADD_SYM
/-- info: 1 + 2 -/
#guard_msgs in hol_eval subst [(`1`,`x:num`), (`2`,`y:num`)] `x + y`
/-- info: 2 + 1 -/
#guard_msgs in hol_eval subst [dest_eq `1 = y`, dest_eq `2 = x`] `x + y`
hol_prove COMMAS : `T /\ T` by CONJ_TAC THENL [ACCEPT_TAC TRUTH, ACCEPT_TAC(TRUTH)]
-- the time does not double with each level
/-- info: SUC 0 -/
#guard_msgs in
hol_eval rand(rand(rand(rand(rand(rand(rand(rand(rand(rand(rand(rand(rand(rand(rand(rand(rand(rand(rand(rand(rand(rand(rand(rand(`SUC(SUC(SUC(SUC(SUC(SUC(SUC(SUC(SUC(SUC(SUC(SUC(SUC(SUC(SUC(SUC(SUC(SUC(SUC(SUC(SUC(SUC(SUC(SUC(SUC 0))))))))))))))))))))))))`))))))))))))))))))))))))
/-- @ +1:34...40
error: term after binary operator expected -/
#guard_msgs (positions := true) in
hol_eval rand(rand(rand(rand(rand(`p /\`)))))

/-! ### The same theorem again under its name -/

/-- the first proof -/
hol_prove AGAIN : `!p. p ==> p` by MESON_TAC[]
hol_prove AGAIN : `!p. p ==> p` by CONV_TAC TAUT
hol_let AGAIN := prove(`!p. p ==> p`, REPEAT STRIP_TAC)
/-- @ +1:10...15
error: there is already another theorem AGAIN in HOL Light -/
#guard_msgs (positions := true) in
hol_prove AGAIN : `!p. p ==> p \/ q` by MESON_TAC[]
/-- @ +1:17...22
error: there is already another theorem AGAIN in HOL Light
  |- forall p. p ==> p -/
#guard_msgs (positions := true) in
hol_let AGAIN := TRUTH
/-- @ +1:10...15
error: unsolved goals (1)
`forall p. p ==> p` -/
#guard_msgs (positions := true) in
hol_prove AGAIN : `!p. p ==> p` by ALL_TAC
/-- warning: Benign redefinition -/
#guard_msgs in hol_define DOUBLE : `double n = n + n`
/-- @ +1:20...38
error: new_basic_definition: 'double' is already defined -/
#guard_msgs (positions := true) in
hol_define DOUBLE : `double n = 2 * n`
/-- warning: Benign redefinition of recursive function -/
#guard_msgs in
hol_new_recursive_definition TRI num_RECURSION : `tri 0 = 0 /\ (!n. tri (SUC n) = tri n + SUC n)`
/-- warning: Benign redefinition of inductive predicate -/
#guard_msgs in
hol_new_inductive_definition (EV_RULES, EV_INDUCT, EV_CASES) :
  `EV 0 /\ !n. EV n ==> EV (n + 2)`
/-- warning: Benign redefinition of inductive type -/
#guard_msgs in
hol_define_type (btree_INDUCT, btree_RECURSION) : "btree = Tip | Bin btree A btree"
/-- warning: Benign redefinition -/
#guard_msgs in
hol_define_rec SUBGCD :
  `subgcd(m,n) = if m = 0 then n else if n = 0 then m
                 else if m <= n then subgcd(m,n - m) else subgcd(m - n,n)`
hol_export AGAIN as again
/-- info: HOL.Tests.Frontend.again (p : Prop) : p → p -/
#guard_msgs in #check again
-- a name that something else has in Lean
def TAKEN : Nat := 0
/-- @ +1:10...15
error: 'HOL.Tests.Frontend.TAKEN' has already been declared -/
#guard_msgs (positions := true) in
hol_prove TAKEN : `T` by REWRITE_TAC[]
/-- @ +1:12...13
error: the name X is given twice -/
#guard_msgs (positions := true) in
hol_let (X, X) := CONJ_PAIR (ASSUME `p /\ q`)

/-! ### Names of lemmas inside of phrases are free for users -/

hol_prove simp1 : `T` by REWRITE_TAC[]
hol_prove eq_refl : `(x:A) = x` by REFL_TAC
hol_prove pth_0 : `T \/ F` by REWRITE_TAC[]
hol_prove INT_GCD_EXISTS_CASES : `~F` by REWRITE_TAC[]
hol_export simp1 as simp_one
example : True := simp_one

/-! ### Letters beyond ASCII -/

/-- info: `forall x₁. f x₁ = x₁` : bool -/
#guard_msgs in hol_check `!x₁:α. f x₁ = x₁`
hol_define ΔDEF : `Δ₁ (n₁:num) = n₁ + 1`
hol_prove Δ_POS : `!m. 0 < Δ₁ m` by REWRITE_TAC[ΔDEF] THEN ARITH_TAC
hol_export Δ_POS as delta_pos
/-- info: HOL.Tests.Frontend.delta_pos (m : Nat) : 0 < Const.Δ₁ m -/
#guard_msgs in #check delta_pos
/-- error: Unparsed input -/
#guard_msgs in hol_check `λx. x`

end HOL.Tests.Frontend
