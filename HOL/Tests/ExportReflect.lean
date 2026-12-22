import HOL.Export.Reflect
import HOL.Tests.ExportRules
/- Tests of the export by reflection. -/
namespace HOL.Tests.Reflect
open HOL.Std HOL.Kernel HOL.Term HOL.Export HOL.Tests.Rules

/-- The theory with the definitions of `bool.ml`. -/
def T₀ : M Theory := mkTheory logicDefs
def ds : Decls := logicDefs.reverse

/-- `⊢ !p. p ==> p` -/
def impRefl : M Thm := do GEN "p" .bool (← DISCH p (← ASSUME (← T₀) p))
def impReflC : Term := all "p" .bool (imp p p)

theorem imp_refl : ∀ p : Prop, p → p := by
  obtain ⟨M, hM, h⟩ := reflect (e := impRefl) (φ := impReflC) (T := ds) (by decide +kernel)
  replace h := h (fun _ => .prop) (Val.any _ _)
  hol_eval [impReflC, p] h using hM
  exact h

/-- `⊢ p /\ q ==> q /\ p`, with free variables -/
def andComm : M Thm := do
  let h ← ASSUME (← T₀) (and p q)
  DISCH (and p q) (← CONJ (← CONJUNCT2 h) (← CONJUNCT1 h))

def andCommC : Term := imp (and p q) (and q p)

theorem and_comm (a b : Prop) : a ∧ b → b ∧ a := by
  obtain ⟨M, hM, h⟩ := reflect (e := andComm) (φ := andCommC) (T := ds) (by decide +kernel)
  -- the valuation gives the free variables their values
  replace h := h (fun _ => .prop) (((Val.any _ _).update "p" .bool a).update "q" .bool b)
  hol_eval [andCommC, p, q] h using hM
  exact h

/-- `⊢ !P x. P x ==> P x`, over a type variable -/
def poly : M Thm := do
  let Px : Term := .comb (.var "P" (.fn A .bool)) (.var "x" A)
  GEN "P" (.fn A .bool) (← GEN "x" A (← DISCH Px (← ASSUME (← T₀) Px)))
def polyC : Term :=
  let Px : Term := .comb (.var "P" (.fn A .bool)) (.var "x" A)
  all "P" (.fn A .bool) <| all "x" A <| imp Px Px

theorem poly_native (α : Type) [i : Nonempty α] : ∀ (P : α → Prop) (x : α), P x → P x := by
  obtain ⟨M, hM, h⟩ := reflect (e := poly) (φ := polyC) (T := ds) (by decide +kernel)
  replace h := h (fun _ => ⟨α, i⟩) (Val.any _ _)
  hol_eval [polyC] h using hM
  exact h

/-- info: 'HOL.Tests.Reflect.and_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms and_comm

end HOL.Tests.Reflect
