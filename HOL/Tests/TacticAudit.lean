import HOL.Port
import HOL.Library.Export

namespace HOL.Tests.TacticAudit
open Lean Elab Tactic

-- Inspect the environment before restoring tactic state, so rollback by the test
-- harness cannot conceal declarations leaked by the failing tactic.
elab "check_bridge_failure " t:tactic : tactic => do
  let saved ← saveState
  let before := (← getEnv).constants.fold (fun n _ _ => n + 1) 0
  let err ← try
    evalTactic t
    pure none
  catch ex => pure (some ex)
  let after := (← getEnv).constants.fold (fun n _ _ => n + 1) 0
  saved.restore
  let some ex := err | throwError "expected bridge audit to fail"
  let msg ← ex.toMessageData.toString
  unless msg.contains "bridge depends on the Lean axiom" do
    throwError "unexpected failure: {msg}"
  unless before == after do throwError "failed bridge audit leaked declarations"

opaque simpPredicate : Nat → Prop := fun n => n = n
axiom simpBridge (n : Nat) : simpPredicate n = True

section
attribute [local hol_light_simp] simpBridge

-- The rejected bridge occurs in the goal, not in the exported HOL proof.
example (n : Nat) (h : simpPredicate n) : simpPredicate n := by
  check_bridge_failure hol_light "MESON_TAC[]"
  exact h

-- The bridge for a using-hypothesis must be checked even if HOL ignores it.
example (n : Nat) (h : simpPredicate n) : n = n := by
  check_bridge_failure hol_light "REFL_TAC" using h
  hol_light "REFL_TAC"
end

opaque portPredicate : Nat → Prop := fun n => n = n
axiom portBridge (n : Nat) : portPredicate n = True

section
attribute [local hol_port] portBridge

example (n : Nat) (h : portPredicate n) : portPredicate n := by
  check_bridge_failure hol_light "MESON_TAC[]"
  exact h

example (n : Nat) (h : portPredicate n) : n = n := by
  check_bridge_failure hol_light "REFL_TAC" using h
  hol_light "REFL_TAC"
end

-- A caller's proof is not part of the tactic-generated bridge.
axiom callerProof : True
example : True := by
  hol_light "ASM_REWRITE_TAC[]" using callerProof

end HOL.Tests.TacticAudit
