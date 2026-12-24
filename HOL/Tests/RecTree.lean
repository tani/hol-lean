import HOL

namespace RecTreeIntegration
open HOL.Mathlib (RecTree)
open HOL.Mathlib.RecTree
variable {A B : Type} [Nonempty A] [Nonempty B]

open HOL.Native

-- The algebra may inspect the original subtrees as well as recursive results.
local notation "Tree" => WType (fun a : Option (ℕ × A) => a.elim Empty (fun _ => ℕ))
example (b : B) (F : ℕ → A → (ℕ → Tree) → (ℕ → B) → B) :
    ∃! f : Tree → B, f (WType.mk none Empty.elim) = b ∧
      ∀ c i (r : ℕ → Tree), f (WType.mk (some (c, i)) r) = F c i r (fun n => f (r n)) :=
  CONSTR_REC b F
example (P : Tree → Prop) (step : ∀ a r, (∀ j, P (r j)) → P (WType.mk a r)) : ∀ t, P t :=
  CONSTR_IND P step
example (P : RecTree A → Prop) (h : P empty)
    (step : ∀ c i r, (∀ n, P (r n)) → P (node c i r)) : ∀ t, P t :=
  induction_law.mpr CONSTR_IND P ⟨h, step⟩
example (F : ℕ → A → (ℕ → RecTree A) → (ℕ → B) → B) :
    ∃ f : RecTree A → B, ∀ c i r, f (node c i r) = F c i r (fun n => f (r n)) :=
  recursion_law.mpr CONSTR_REC F

-- A nonzero leaf affects the result even two levels down.
example (a : A) : ∃ f : RecTree A → ℕ,
    f (node 1 a (fun _ => node 2 a (fun _ => empty))) = 10 := by
  obtain ⟨f, ⟨h, step⟩, _⟩ := CONSTR_REC (A := A) (7 : ℕ) (fun c _ _ v => c + v 0)
  exact ⟨f, by simp only [node, empty, step, h]⟩
example (G : (Σ a : Option (ℕ × A), arity a → B) → B) :
    ∃! f : RecTree A → B, f empty = G ⟨none, Empty.elim⟩ ∧
      ∀ c i r, f (node c i r) = G ⟨some (c, i), fun n => f (r n)⟩ := by
  exact CONSTR_REC _ (fun c i _ v => G ⟨some (c, i), v⟩)

example : ∀ (b : B) (F : ℕ → A → (ℕ → Tree) → (ℕ → B) → B),
    ∃! f : Tree → B, f (WType.mk none Empty.elim) = b ∧
      ∀ c i (r : ℕ → Tree), f (WType.mk (some (c, i)) r) = F c i r (fun n => f (r n)) := by
  hol_light "MATCH_ACCEPT_TAC CONSTR_REC"
example : ∀ P : Tree → Prop, (∀ a r, (∀ j, P (r j)) → P (WType.mk a r)) → ∀ t, P t := by
  hol_light "MATCH_ACCEPT_TAC CONSTR_IND"
example (c d : ℕ) (i j : A) (r s : ℕ → RecTree A) :
    node c i r = node d j s ↔ c = d ∧ i = j ∧ r = s :=
  (CONSTR_INJ.eq_iff (a := (c, i, r)) (b := (d, j, s))).trans (by simp only [Prod.mk.injEq])
example (c : ℕ) (i : A) (r : ℕ → RecTree A) :
    WType.mk (β := @arity A) (some (c, i)) r ≠ empty := fun e => CONSTR_BOT (A := A) ⟨(c, i, r), e⟩

example : type_of% (CONSTR_INJ (A := A)) := by
  hol_light "MATCH_ACCEPT_TAC CONSTR_INJ"
example : type_of% (CONSTR_BOT (A := A)) := by
  hol_light "MATCH_ACCEPT_TAC CONSTR_BOT"
example : type_of% (@ZRECSPACE_RULES A inferInstance) := by
  hol_light "MATCH_ACCEPT_TAC ZRECSPACE_RULES"
example : type_of% (@ZRECSPACE_INDUCT A inferInstance) := by
  hol_light "MATCH_ACCEPT_TAC ZRECSPACE_INDUCT"
example : type_of% (@ZRECSPACE_CASES A inferInstance) := by
  hol_light "MATCH_ACCEPT_TAC ZRECSPACE_CASES"

open Function (partialInv)

-- Specialize the generic algebra to the original HOL predicates.
example : partialInv encode (HOL.Const.ZBOT : ℕ → A → Prop) = some empty := BOTTOM algebra
example (c : ℕ) (i : A) (r : ℕ → RecTree A) :
    partialInv encode (HOL.Const.ZCONSTR c i (fun n => encode (r n))) = some (node c i r) :=
  CONSTR algebra c i r
example (x : RecTree A) (z : ℕ → A → Prop) :
    partialInv encode z = some x ↔ encode x = z := recspace_tydef_1 algebra x z
example (z : ℕ → A → Prop) : (partialInv encode z).isSome ↔
    ∃ p, algebra p = z ∧ ∀ i, p.2 i ∈ Set.range encode := recspace_tydef_2 algebra z
example (c : ℕ) (i : A) (r : ℕ → ℕ → A → Prop) :
    (partialInv encode (HOL.Const.ZCONSTR c i r)).isSome ↔
      ∀ n, (partialInv encode (r n)).isSome := partial_layer_iff algebra ⟨some (c, i), r⟩
example (x y : RecTree A) : encode x = encode y ↔ x = y :=
  ((DEST_REC_INJ algebra).mpr algebra.injective.injOn).eq_iff
example : Set.BijOn (partialInv encode) (Set.range (encode (A := A))) (Set.range some) :=
  MK_REC_INJ algebra

-- All six original total-function laws remain available on the same domain.
example (c : ℕ) (i : A) (r : ℕ → RecTree A) :
    node c i r = Function.invFun encode (encode (node c i r)) := node_code.mpr CONSTR c i r
example : (empty : RecTree A) = Function.invFun encode (encode empty) := leaf_code.mpr BOTTOM
example : Function.LeftInverse (Function.invFun encode) (encode (A := A)) :=
  left_inverse.mpr recspace_tydef_1
example (r : ℕ → A → Prop) :
    r ∈ Set.range encode ↔ encode (Function.invFun encode r) = r := valid_code.mpr recspace_tydef_2 r
example (x y : ℕ → A → Prop) (hx : x ∈ Set.range encode) (hy : y ∈ Set.range encode) :
    decode x = decode y → x = y :=
  (decode_eqOn.injOn_iff.mpr (decode_injective.mpr MK_REC_INJ)) hx hy

example : type_of% (@BOTTOM A inferInstance) := by hol_light "MATCH_ACCEPT_TAC BOTTOM"
example : type_of% (@CONSTR A inferInstance) := by hol_light "MATCH_ACCEPT_TAC CONSTR"
example : type_of% (@recspace_tydef_1 A inferInstance) := by hol_light "MATCH_ACCEPT_TAC recspace_tydef_1"
example : type_of% (@recspace_tydef_2 A inferInstance) := by hol_light "MATCH_ACCEPT_TAC recspace_tydef_2"
example : type_of% (@DEST_REC_INJ A inferInstance) := by hol_light "MATCH_ACCEPT_TAC DEST_REC_INJ"
example : type_of% (@MK_REC_INJ A inferInstance) := by hol_light "MATCH_ACCEPT_TAC MK_REC_INJ"

-- A layer may collapse `none` and `some empty` without losing information:
-- a successful fold never produces `none` at a child.
private def recover (p : Σ a, @arity A a → Option (RecTree A)) : Option (RecTree A) :=
  some (WType.mk p.1 fun j => (p.2 j).getD empty)

example (a : A) : ¬Function.Injective (recover (A := A)) ∧
    Set.InjOn recover {p | ∀ i, p.2 i ∈ Set.range (WType.elim (Option (RecTree A)) recover)} := by
  constructor
  · intro h
    have e := h (a₁ := ⟨some (0, a), fun _ => none⟩)
      (a₂ := ⟨some (0, a), fun _ => some empty⟩) rfl
    cases congrFun (eq_of_heq (Sigma.mk.inj e).2) (0 : ℕ)
  · apply (DEST_REC_INJ recover).mp
    have h (t : RecTree A) : WType.elim _ recover t = some t := by
      induction t with
      | mk tag r ih =>
        change some (WType.mk tag fun j => (WType.elim _ recover (r j)).getD empty) = _
        simp only [ih, Option.getD_some]
    exact fun x y e => Option.some.inj ((h x).symm.trans (e.trans (h y)))

-- The lifted premises range over actual subtrees, not arbitrary predicates.
example (c : ℕ) (i : A) (t : ℕ → RecTree A) :
    encode (node c i t) ∈ Set.range encode :=
  ZRECSPACE_RULES encode (Or.inr ⟨(c, i, t), rfl⟩)
example (s : Set (ℕ → A → Prop)) (h : encode empty ∈ s)
    (hs : ∀ c i t, (∀ n, encode (t n) ∈ s) → encode (node c i t) ∈ s) :
    Set.range encode ⊆ s := ZRECSPACE_INDUCT encode s ⟨h, hs⟩
example (z : ℕ → A → Prop) (hz : z ∈ Set.range encode) (hn : z ≠ encode empty) :
    ∃ c i t, z = encode (node c i t) := by
  rw [ZRECSPACE_CASES encode, Set.mem_insert_iff] at hz
  obtain ⟨⟨c, i, r⟩, e⟩ := hz.resolve_left hn
  exact ⟨c, i, r, e.symm⟩

example : encode (empty : RecTree A) ∈ Set.range encode ∧
    ∀ c (i : A) t, encode (node c i t) ∈ Set.range encode := by
  hol_light "MATCH_ACCEPT_TAC ZRECSPACE_RULES"
example (z : ℕ → A → Prop) : z ∈ Set.range encode ↔
    z = encode empty ∨ ∃ c i t, z = encode (node c i t) := by
  hol_light "MATCH_ACCEPT_TAC ZRECSPACE_CASES"
example : ∀ s : Set (ℕ → A → Prop),
    (encode empty ∈ s ∧ ∀ c i t, (∀ n, encode (t n) ∈ s) → encode (node c i t) ∈ s) →
    Set.range encode ⊆ s := by
  hol_light "MATCH_ACCEPT_TAC ZRECSPACE_INDUCT"

-- Off the range the test fails, but the actual value is HOL's fixed choice.
-- A predicate without a tag cannot be either kind of layer.
example : partialInv encode (fun (_ : ℕ) (_ : Unit) => False) = none := by
  apply Option.not_isSome_iff_eq_none.mp
  intro h
  obtain ⟨⟨tag, r⟩, e, _⟩ := (recspace_tydef_2 algebra _).mp h
  rcases tag with _ | ⟨c, i⟩
  · exact (congrFun (congrFun e 1) ()).mp (by
      change HOL.Const.ZBOT 1 ()
      simp [HOL.Const.ZBOT, HOL.Const.INJP, HOL.Export.Cond, HOL.Const.INJN,
        HOL.Mathlib.native_numleft, HOL.Mathlib.native_numright, HOL.Export.NUMERAL])
  · exact (congrFun (congrFun e (Nat.bit true (c + 1))) ()).mp (by
      change HOL.Const.ZCONSTR c i r (Nat.bit true (c + 1)) ()
      simp [HOL.Const.ZCONSTR, HOL.Const.INJP, HOL.Export.Cond, HOL.Const.INJN,
        HOL.Mathlib.native_numleft, HOL.Mathlib.native_numright])
example (x : ℕ → A → Prop) (hx : x ∉ Set.range encode) :
    encode (Function.invFun encode x) ≠ x := mt (valid_code.mpr recspace_tydef_2 x).mpr hx
example (x : ℕ → A → Prop) (hx : x ∉ Set.range encode) : partialInv encode x = none := by
  rw [partial_decode, ite_eq_right hx]
example (x : ℕ → A → Prop) (hx : x ∉ Set.range encode) :
    equiv (HOL.Const._mk_rec x) = equiv (Classical.choice HOL.Types.recspace.nonempty) := by
  rw [native_mk, decode, Function.extend_apply' _ _ _ hx]

example : ∀ (c : ℕ) (i : A) (r : ℕ → RecTree A), node c i r ≠ empty := by
  hol_light "MATCH_ACCEPT_TAC CONSTR_BOT"
example (c d : ℕ) (i j : A) (r s : ℕ → RecTree A) :
    node c i r = node d j s ↔ c = d ∧ i = j ∧ r = s := by
  hol_light "MATCH_ACCEPT_TAC CONSTR_INJ"
example : ∀ x y : RecTree A, encode x = encode y ↔ x = y := by
  hol_light "MATCH_ACCEPT_TAC DEST_REC_INJ"
example (x : RecTree A) : decode (encode x) = x := by
  hol_light "MATCH_ACCEPT_TAC recspace_tydef_1"
example (r : ℕ → A → Prop) : r ∈ Set.range encode ↔ encode (decode r) = r := by
  hol_light "MATCH_ACCEPT_TAC recspace_tydef_2"
example : Function.LeftInverse (Function.invFun encode) (encode (A := A)) := by
  hol_light "MATCH_ACCEPT_TAC recspace_tydef_1"
example (r : ℕ → A → Prop) : r ∈ Set.range encode ↔ encode (Function.invFun encode r) = r := by
  hol_light "MATCH_ACCEPT_TAC recspace_tydef_2"
example : Set.InjOn (Function.invFun encode) (Set.range (encode (A := A))) := by
  hol_light "MATCH_ACCEPT_TAC MK_REC_INJ"

end RecTreeIntegration
