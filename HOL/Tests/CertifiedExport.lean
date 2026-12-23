import HOL.Core

namespace HOL.Tests.CertifiedExport

-- The public name is free, but its raw declaration cannot be installed.
hol_let NAME_TEST := REFL `x:bool`
def occupied.raw : Nat := 0
/-- error: (kernel) constant has already been declared 'HOL.Tests.CertifiedExport.occupied.raw' -/
#guard_msgs in
hol_export NAME_TEST as occupied
hol_export NAME_TEST as available
example (x : Prop) : x ↔ x := available x

-- The input theorem is a hypothesis, never an axiom.
hol_let FLT_FOR_TEST := ASSUME `!n x y z:num.
  3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0)
  ==> ~(x EXP n + y EXP n = z EXP n)`
hol_export FLT_FOR_TEST as fltHyp

def HolShape : Prop := ∀ n x y z : Nat,
  3 ≤ n ∧ x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 → x ^ n + y ^ n ≠ z ^ n

def AtExponent (n : Nat) : Prop :=
  ∀ x y z : Nat, x ≠ 0 → y ≠ 0 → z ≠ 0 → x ^ n + y ^ n ≠ z ^ n

def CurriedShape : Prop := ∀ n ≥ 3, AtExponent n

theorem shape : HolShape ↔ CurriedShape :=
  ⟨fun h n hn x y z hx hy hz => h n x y z ⟨hn, hx, hy, hz⟩,
   fun h n x y z hs => h n hs.1 x y z hs.2.1 hs.2.2.1 hs.2.2.2⟩

example : HolShape → HolShape := fltHyp

-- Reduction on natural exponents. It does not use FLT_FOR_TEST.
hol_prove FLT_MULTIPLE :
  `!d m:num. (!a b c:num. ~(a = 0) /\ ~(b = 0) /\ ~(c = 0)
                    ==> ~(a EXP d + b EXP d = c EXP d))
      ==> !x y z:num. ~(x = 0) /\ ~(y = 0) /\ ~(z = 0)
                    ==> ~(x EXP (m*d) + y EXP (m*d) = z EXP (m*d))` by
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[EXP_MULT] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[EXP_EQ_0]
hol_export FLT_MULTIPLE as multiple

theorem divides {d n : Nat} (hd : d ∣ n) (h : AtExponent d) : AtExponent n := by
  obtain ⟨m, rfl⟩ := hd
  rw [Nat.mul_comm]
  intro x y z hx hy hz
  exact multiple d m (fun a b c hs => h a b c hs.1 hs.2.1 hs.2.2) x y z ⟨hx,hy,hz⟩

-- Three kernel theorems with the expected names, but for the wrong sequent.
theorem unrelated.raw : True := True.intro
theorem unrelated.correspondence : True = True := rfl
theorem unrelated : True := True.intro

-- A correct raw type with an unrelated equation cannot pass validation either.
theorem badBridge.raw : HolShape → HolShape := id
theorem badBridge.correspondence : True = True := rfl
theorem badBridge : HolShape → HolShape := id

open Lean Export.Statement in
run_meta do
  let st ← Frontend.getHol
  let env ← getEnv
  let some th := st.theorems["FLT_FOR_TEST"]? | throwError "missing source sequent"
  let some receipt := validated env th ``fltHyp | throwError "valid export rejected"
  let _ := receipt.correct
  unless hasTheorem env ``badBridge.raw receipt.target do throwError "negative test setup"
  for n in [``unrelated, ``badBridge, ``multiple, `noSuchExport] do
    if (validated env th n).isSome then throwError "invalid export accepted: {n}"

-- Exercise the full loaded theory, including the hypotheses of internal lemmas.
open Lean in
set_option maxHeartbeats 0 in
run_meta do
  let st ← Frontend.getHol
  for (name, th) in st.theorems do
    unless (Embedding.conclusion th).erase = th.concl do throwError "conclusion changed: {name}"
    for h in CTerm.ofHyps th do
      unless (Embedding.encode h).erase = h.tm do throwError "hypothesis changed: {name}"

run_meta do
  Export.checkAxioms [``fltHyp, ``shape, ``multiple, ``divides]

-- Simulate two kinds of hash collision without assuming a particular hash function.
open Lean Export in
run_meta do
  runTrans Theory.initial (fun _ => none) (fun _ => none) `collision do
    let t : HOL.Term := .abs "x" .bool (.var "x" .bool)
    let expected ← trTm [] t
    let key := ((hashFast t (.mk ∅)).1.1, hash ([] : List (String × Ty)))
    unless (← get).terms.contains key do throwError "cache test setup"
    let wrong : Expr := .const ``False []
    for (u, Γ) in [(HOL.Term.var "z" .bool, []), (t, [("x", Ty.bool)])] do
      modify fun s => { s with terms := s.terms.insert key (u, Γ, wrong) }
      unless (← trTm [] t) == expected do throwError "cache collision changed translation"
end HOL.Tests.CertifiedExport
