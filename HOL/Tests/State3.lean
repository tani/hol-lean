import HOL.Tests.State.A
import HOL.Tests.State.C
import HOL.Tests.State.F
/- Modules with declarations, with theorems by `hol_prove`, and with theorems by `hol_let`. -/

/-- info: |- forall n. 1 + n = n + 1 -/
#guard_msgs in hol_thm ADD_SYM_1
/-- info: |- forall n. n + 0 = 0 + n -/
#guard_msgs in hol_thm SHARED
/-- info: |- forall n. twice n = n + n -/
#guard_msgs in hol_thm TWICE_DEF

/-! ### Proving a theorem again from itself keeps the first proof -/

hol_prove BASE : `!n. n <= n + 1` by REWRITE_TAC[LE_ADD]
hol_prove USE : `3 <= 3 + 1` by REWRITE_TAC[BASE]
namespace B
hol_prove BASE : `!n. n <= n + 1` by REWRITE_TAC[_root_.BASE]
end B
namespace C
hol_let BASE := _root_.BASE
end C
hol_export USE as use
example : 3 ≤ 3 + 1 := use
hol_export BASE as base
example : ∀ n, n ≤ n + 1 := base

/-! ### A name keeps its theorem -/

/--
error: there is already another theorem ADD_SYM in HOL Light
  |- forall m n. m + n = n + m
-/
#guard_msgs in hol_do (do let _ ← HOL.save_thm "ADD_SYM" (← HOL.REFL `x:num`); return ())

/-! ### Lean axioms and `sorry` in HOL blocks -/

axiom cheat (P : Prop) : P
/-- error: HOL Light cannot use code that depends on the Lean axiom 'cheat' -/
#guard_msgs in
hol_let BAD := (do return { (← HOL.TRUTH) with concl := .const "F" .bool, valid := cheat _ })
def badThm : HOL.HolM HOL.Thm := do
  return { (← HOL.TRUTH) with concl := .const "F" .bool, valid := cheat _ }
/-- error: HOL Light cannot use code that depends on the Lean axiom 'cheat' -/
#guard_msgs in hol_prove BAD : `F` by ACCEPT_TAC badThm
/-- error: HOL Light cannot use code that depends on 'sorry' -/
#guard_msgs (error) in
hol_let BAD := (do return { (← HOL.TRUTH) with concl := .const "F" .bool, valid := sorry })

/-! ### Each new axiom gives a warning -/

/-- warning: the axiom x = x is not one of HOL Light's three; the consistency proof does not cover the theory any more -/
#guard_msgs in hol_let AX1 := new_axiom `x:num = x`
/-- warning: the axiom false is not one of HOL Light's three; the consistency proof does not cover the theory any more -/
#guard_msgs in hol_let AX2 := new_axiom `F`
