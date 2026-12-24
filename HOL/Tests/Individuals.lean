import HOL.Library.Export
import HOL.Frontend.Tactic

namespace HOL.Tests.Individuals
open HOL.Export

-- These goals require the reverse translation to preserve `ind` rather than
-- identifying it with `num`, including when both sorts occur in one goal.
example (x : Individual) : Num.IND_SUC x ≠ Num.IND_0 := by
  hol_light "REWRITE_TAC[IND_SUC_0]"

example (x y : Individual) : Num.IND_SUC x = Num.IND_SUC y ↔ x = y := by
  hol_light "REWRITE_TAC[IND_SUC_INJ]"

example : Num.NUM_REP Num.IND_0 := by
  hol_light "REWRITE_TAC[NUM_REP_RULES]"

example (x : Individual) : Num.NUM_REP x → Num.NUM_REP (Num.IND_SUC x) := by
  hol_light "MESON_TAC[NUM_REP_RULES]"

example (n : Nat) : Num.mk_num (Num.dest_num n) = n := by
  hol_light "REWRITE_TAC[num_tydef_1]"

example (n : Nat) : Num.mk_num (Num.IND_SUC (Num.dest_num n)) = n + 1 := by
  hol_light "REWRITE_TAC[GSYM SUC_DEF; ADD1]"

example (m n : Nat) : m + n = n + m := by
  hol_light "MATCH_ACCEPT_TAC ADD_SYM"

-- Lean itself keeps the two sorts apart, so a goal cannot mix them.
example : True := by
  fail_if_success have : Num.IND_0 = (0 : Nat) := sorry
  fail_if_success have (n : Nat) : Num.IND_SUC n = Num.IND_SUC n := rfl
  trivial

end HOL.Tests.Individuals
