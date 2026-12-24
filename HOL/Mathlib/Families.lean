import HOL.Mathlib.Cardinal

namespace HOL.Mathlib
open _root_.Set (ofPred)
variable {α : Type} [Nonempty α]

@[hol_native] theorem native_choice (p : α → Prop) :
    Const.CHOICE p = Classical.epsilon (fun x => x ∈ ofPred p) := rfl
@[hol_native] theorem native_rest (p : α → Prop) :
    Const.REST p = pred (ofPred p \ {Const.CHOICE p}) := rfl

variable (P : ((α → Prop) → Prop) → Prop) (Q : (α → Prop) → Prop)

@[hol_native] theorem native_arbitrary (F : (α → Prop) → Prop) : Const.ARBITRARY F = True := rfl

@[hol_native] theorem native_union_of : Const.UNION_OF P Q = fun p =>
    ∃ F : _root_.Set (_root_.Set α), P (pred (rawFamily F)) ∧ F ⊆ family (ofPred Q) ∧ ⋃₀ F = ofPred p := by
  funext p
  apply propext
  constructor
  · rintro ⟨u, hu, hq, rfl⟩
    exact ⟨family (ofPred u), hu, fun s hs => hq (pred s) hs, congrArg ofPred (native_unions u).symm⟩
  · rintro ⟨F, hF, hq, h⟩
    exact ⟨pred (rawFamily F), hF, fun s hs => hq (show ofPred s ∈ F from hs),
      (native_unions _).trans (congrArg pred h)⟩

@[hol_native] theorem native_intersection_of : Const.INTERSECTION_OF P Q = fun p =>
    ∃ F : _root_.Set (_root_.Set α), P (pred (rawFamily F)) ∧ F ⊆ family (ofPred Q) ∧ ⋂₀ F = ofPred p := by
  funext p
  apply propext
  constructor
  · rintro ⟨u, hu, hq, rfl⟩
    exact ⟨family (ofPred u), hu, fun s hs => hq (pred s) hs, congrArg ofPred (native_inters u).symm⟩
  · rintro ⟨F, hF, hq, h⟩
    exact ⟨pred (rawFamily F), hF, fun s hs => hq (show ofPred s ∈ F from hs),
      (native_inters _).trans (congrArg pred h)⟩

omit [Nonempty α] in
@[hol_native] theorem arbitrary_family (F G : _root_.Set (_root_.Set α)) (p : Prop) :
    (True ∧ F ⊆ G ∧ p) = (F ⊆ G ∧ p) := true_and _

end HOL.Mathlib
