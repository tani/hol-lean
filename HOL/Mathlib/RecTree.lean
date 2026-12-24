import HOL.Mathlib.Coding

namespace HOL.Mathlib

/-- Bottom has no children; every constructor has a tag, a payload and
    countably many children, with no uniform bound on their heights. -/
abbrev RecTree.arity {A : Type} (a : Option (ℕ × A)) : Type :=
  a.elim Empty (fun _ => ℕ)

abbrev RecTree (A : Type) := WType (@RecTree.arity A)

namespace RecTree
variable {A B : Type}

def empty : RecTree A := WType.mk none Empty.elim
def node (c : ℕ) (i : A) (r : ℕ → RecTree A) : RecTree A := WType.mk (some (c, i)) r

instance : Inhabited (RecTree A) := ⟨empty⟩

noncomputable section
variable [Nonempty A]

namespace Raw
hol_export ZCONSTR as constr
hol_export ZCONSTR_ZBOT as disjoint
hol_export INJP_INJ as pair
hol_export INJN_INJ as num
hol_export INJA_INJ as payload
hol_export INJF_INJ as children
hol_export ZRECSPACE_RULES as rules
hol_export ZRECSPACE_INDUCT as induction
hol_export recspace_tydef_1 as mk_dest
hol_export recspace_tydef_2 as dest_mk
hol_export BOTTOM as bottom
hol_export CONSTR as node
end Raw

private def step : (Σ a : Option (ℕ × A), arity a → ℕ → A → Prop) → ℕ → A → Prop
  | ⟨none, _⟩ => Const.ZBOT
  | ⟨some (c, i), r⟩ => Const.ZCONSTR c i r

private theorem step_injective : Function.Injective (step (A := A)) := by
  rintro ⟨_ | ⟨c, i⟩, r⟩ ⟨_ | ⟨d, j⟩, s⟩ h
  · exact congrArg (Sigma.mk none) (funext fun x => Empty.elim x)
  · exact (Raw.disjoint d j s h.symm).elim
  · exact (Raw.disjoint c i r h).elim
  · change ℕ → ℕ → A → Prop at r s
    change Const.ZCONSTR c i r = Const.ZCONSTR d j s at h
    rw [Raw.constr, Raw.constr, Raw.pair, Raw.num, Nat.add_right_cancel_iff, Raw.pair,
      Raw.payload, Raw.children] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl

/-- The one-layer algebra for HOL predicate codes. It is injective even on
    families containing predicates which are not themselves tree codes. -/
def algebra : (Σ a : Option (ℕ × A), arity a → ℕ → A → Prop) ↪ (ℕ → A → Prop) :=
  ⟨step, step_injective⟩

/-- Embed trees in the predicate representation of `recspace` by a W-type fold. -/
def encode : RecTree A ↪ (ℕ → A → Prop) :=
  ⟨WType.elim _ algebra, WType.elim_injective _ algebra algebra.injective⟩

theorem encode_empty : encode (empty : RecTree A) = Const.ZBOT := rfl
theorem encode_node (c : ℕ) (i : A) (r : ℕ → RecTree A) :
    encode (node c i r) = Const.ZCONSTR c i (fun n => encode (r n)) := rfl

-- Preserve the tree structure when all children are known to be encoded.
-- Arbitrary raw predicates need not encode trees.
@[hol_native] theorem native_leaf : (Const.ZBOT : ℕ → A → Prop) = encode empty := encode_empty.symm
@[hol_native] theorem native_branch (c : ℕ) (i : A) (r : ℕ → RecTree A) :
    Const.ZCONSTR c i (fun n => encode (r n)) = encode (node c i r) := (encode_node c i r).symm

@[hol_native] theorem native_zrecspace (z : ℕ → A → Prop) :
    Const.ZRECSPACE z = (z ∈ _root_.Set.range encode) := by
  apply propext
  constructor
  · refine Raw.induction (fun p => p ∈ _root_.Set.range encode) ⟨⟨empty, encode_empty⟩, ?_⟩ z
    intro c i r h
    choose t ht using h
    exact ⟨node c i t, (encode_node c i t).trans (congrArg (Const.ZCONSTR c i) (funext ht))⟩
  · rintro ⟨t, rfl⟩
    induction t with
    | mk a r ih =>
      rcases a with _ | ⟨c, i⟩
      · exact Raw.rules.1
      · exact Raw.rules.2 c i (fun n => encode (r n)) ih

-- Lift a family only when *each* of its codes is in the image. A
-- countable family needs no common finite bound on the heights.
private theorem lift_children (r : ℕ → ℕ → A → Prop)
    (h : ∀ n, r n ∈ _root_.Set.range encode) :
    ∃ t : ℕ → RecTree A, (fun n => encode (t n)) = r := by
  choose t ht using h
  exact ⟨t, funext ht⟩

@[hol_native] theorem forall_codes (P : (ℕ → ℕ → A → Prop) → Prop) :
    (∀ r, (∀ n, r n ∈ _root_.Set.range encode) → P r) =
      (∀ t : ℕ → RecTree A, P (fun n => encode (t n))) := by
  apply propext
  constructor
  · exact fun h t => h _ (fun n => ⟨t n, rfl⟩)
  · intro h r hr
    obtain ⟨t, rfl⟩ := lift_children r hr
    exact h t

@[hol_native] theorem exists_codes (P : (ℕ → ℕ → A → Prop) → Prop) :
    (∃ r, P r ∧ ∀ n, r n ∈ _root_.Set.range encode) =
      (∃ t : ℕ → RecTree A, P (fun n => encode (t n))) := by
  apply propext
  constructor
  · rintro ⟨r, hp, hr⟩
    obtain ⟨t, rfl⟩ := lift_children r hr
    exact ⟨t, hp⟩
  · exact fun ⟨t, hp⟩ => ⟨_, hp, fun n => ⟨t n, rfl⟩⟩

-- To pass from induction on arbitrary predicates to closure on the image,
-- intersect the predicate with the range. Otherwise a child satisfying P
-- need not encode a tree, and could not be passed to the node constructor.
@[hol_native] theorem range_induction :
    (∀ P : (ℕ → A → Prop) → Prop,
      (P (encode empty) ∧ ∀ c i r, (∀ n, P (r n)) → P (Const.ZCONSTR c i r)) →
        ∀ z ∈ _root_.Set.range encode, P z) =
    (∀ s : _root_.Set (ℕ → A → Prop),
      (encode empty ∈ s ∧ ∀ c i r, (∀ n, encode (r n) ∈ s) → encode (node c i r) ∈ s) →
        _root_.Set.range encode ⊆ s) := by
  apply propext
  constructor
  · intro h s hs x hx
    refine (h (fun z => z ∈ s ∧ z ∈ _root_.Set.range encode) ⟨⟨hs.1, empty, rfl⟩, ?_⟩ x hx).1
    intro c i r hr
    obtain ⟨t, rfl⟩ := lift_children r (fun n => (hr n).2)
    exact ⟨hs.2 c i t (fun n => (hr n).1), node c i t, rfl⟩
  · intro h P hp x hx
    exact h {z | P z} ⟨hp.1, fun c i r => hp.2 c i (fun n => encode (r n))⟩ hx

-- In the reverse direction match the actual constructor: an arbitrary
-- predicate on codes cannot be inferred from its restriction to trees.
theorem hol_nodes (c : ℕ) (i : A) :
    (∀ t, encode (node c i t) ∈ _root_.Set.range encode) =
      (∀ r, (∀ n, r n ∈ _root_.Set.range encode) →
        Const.ZCONSTR c i r ∈ _root_.Set.range encode) :=
  (forall_codes (fun r => Const.ZCONSTR c i r ∈ _root_.Set.range encode)).symm

theorem hol_node_case (c : ℕ) (i : A) (z : ℕ → A → Prop) :
    (∃ t, z = encode (node c i t)) =
      (∃ r, z = Const.ZCONSTR c i r ∧ ∀ n, r n ∈ _root_.Set.range encode) :=
  (exists_codes (fun r => z = Const.ZCONSTR c i r)).symm

run_meta
  Lean.Meta.addSimpTheorem Export.holLightSimpExt ``range_induction false true .global (eval_prio high)
  for thm in [``encode_empty, ``hol_nodes, ``hol_node_case] do
    Lean.Meta.addSimpTheorem Export.holLightSimpExt thm false false .global (eval_prio high)

/-- The HOL subtype is exactly the image of the W-type fold. -/
def equiv : Types.recspace A ≃ RecTree A :=
  (Equiv.subtypeEquivRight fun z => (native_zrecspace z).to_iff).trans
    (Equiv.ofInjective encode encode.injective).symm

@[hol_native] theorem native_dest (x : Types.recspace A) :
    Const._dest_rec x = encode (equiv x) := by
  rw [← equiv.symm_apply_apply x]
  rw [equiv.apply_symm_apply]
  rfl

-- Off the image the HOL abstraction returns its one fixed arbitrary
-- inhabitant. In particular, a malformed code need not decode to bottom.
def decode : (ℕ → A → Prop) → RecTree A :=
  Function.extend encode id (fun _ => equiv (Classical.choice Types.recspace.nonempty))

theorem decode_encode (t : RecTree A) : decode (encode t) = t :=
  encode.injective.extend_apply id _ t

-- Agreement with the HOL choice is guaranteed only on genuine codes. On
-- arbitrary inputs we can still replace it in the test, not as a value.
@[hol_native] theorem native_retract (t : RecTree A) :
    decode (encode t) = Function.invFun encode (encode t) :=
  (decode_encode t).trans (Function.leftInverse_invFun encode.injective t).symm

theorem decode_eqOn : _root_.Set.EqOn (decode (A := A)) (Function.invFun encode)
    (_root_.Set.range encode) := by
  rintro _ ⟨t, rfl⟩
  exact native_retract t

@[hol_native] theorem native_roundtrip (z : ℕ → A → Prop) :
    (encode (decode z) = z) = (encode (Function.invFun encode z) = z) :=
  invFun_roundtrip (f := encode) (g := decode) decode_encode z

@[hol_native] theorem native_mk_inj :
    (∀ x y : ℕ → A → Prop, decode x = decode y →
      x ∈ _root_.Set.range encode ∧ y ∈ _root_.Set.range encode → x = y) =
      _root_.Set.InjOn (Function.invFun encode) (_root_.Set.range (encode (A := A))) := by
  apply propext
  rw [← decode_eqOn.injOn_iff]
  exact ⟨fun h _ hx _ hy e => h _ _ e ⟨hx, hy⟩, fun h _ _ e ⟨hx, hy⟩ => h hx hy e⟩

@[hol_native] theorem native_mk (z : ℕ → A → Prop) : equiv (Const._mk_rec z) = decode z := by
  by_cases h : Const.ZRECSPACE z
  · rw [← (Raw.dest_mk z).mp h, Raw.mk_dest, native_dest, decode_encode]
  · have hn : z ∉ _root_.Set.range encode := by rwa [← native_zrecspace]
    rw [decode, Function.extend_apply' _ _ _ hn, Const._mk_rec, Export.absSub, dite_eq_right h]
    rfl

@[hol_native] theorem native_empty : equiv (Const.BOTTOM (A := A)) = empty := by
  rw [Raw.bottom, native_mk, ← encode_empty, decode_encode]

@[hol_native] theorem native_node (c : ℕ) (i : A) (r : ℕ → Types.recspace A) :
    equiv (Const.CONSTR c i r) = node c i (fun n => equiv (r n)) := by
  rw [Raw.node, native_mk]
  simp only [native_dest, ← encode_node, decode_encode]

@[hol_native] theorem native_apply_symm (x : RecTree A) : equiv (equiv.symm x) = x :=
  equiv.apply_symm_apply x
@[hol_native] theorem native_eq (x y : Types.recspace A) : (x = y) = (equiv x = equiv y) :=
  propext equiv.injective.eq_iff.symm
@[hol_native] theorem native_children_eq (r s : ℕ → Types.recspace A) :
    (r = s) = ((fun n => equiv (r n)) = fun n => equiv (s n)) :=
  propext (Equiv.piCongrRight fun _ : ℕ => equiv).injective.eq_iff.symm

@[hol_native] theorem native_forall (P : Types.recspace A → Prop) :
    (∀ x, P x) = (∀ x : RecTree A, P (equiv.symm x)) := propext equiv.forall_congr_left
@[hol_native] theorem native_children (P : (ℕ → Types.recspace A) → Prop) :
    (∀ r, P r) = (∀ r : ℕ → RecTree A, P (fun n => equiv.symm (r n))) :=
  propext (Equiv.piCongrRight fun _ : ℕ => equiv).forall_congr_left
@[hol_native] theorem native_predicate (Q : (Types.recspace A → Prop) → Prop) :
    (∀ P, Q P) = (∀ P : RecTree A → Prop, Q (fun t => P (equiv t))) :=
  propext (Equiv.arrowCongr equiv (Equiv.refl Prop)).forall_congr_left
@[hol_native] theorem native_fold (Q : (Types.recspace A → B) → Prop) :
    (∃ f, Q f) = (∃ f : RecTree A → B, Q (fun t => f (equiv t))) :=
  propext (Equiv.arrowCongr equiv (Equiv.refl B)).exists_congr_left
@[hol_native] theorem native_step (Q : (ℕ → A → (ℕ → Types.recspace A) → (ℕ → B) → B) → Prop) :
    (∀ F, Q F) = (∀ F : ℕ → A → (ℕ → RecTree A) → (ℕ → B) → B,
      Q (fun c i r => F c i (fun n => equiv (r n)))) :=
  propext (Equiv.piCongrRight fun _ : ℕ => Equiv.piCongrRight fun _ : A =>
    Equiv.arrowCongr (Equiv.piCongrRight fun _ : ℕ => equiv) (Equiv.refl ((ℕ → B) → B))).forall_congr_left

-- Translate tree expressions back through the same equivalence for hol_light.
@[hol_light_simp] theorem hol_eq (x y : RecTree A) :
    (x = y) = (equiv.symm x = equiv.symm y) := propext equiv.symm.injective.eq_iff.symm
omit [Nonempty A] in
@[hol_light_simp] theorem hol_ne (x y : RecTree A) : (x ≠ y) = (¬ x = y) := rfl
@[hol_light_simp] theorem hol_empty : equiv.symm (empty : RecTree A) = Const.BOTTOM :=
  equiv.symm_apply_eq.mpr native_empty.symm
@[hol_light_simp] theorem hol_node (c : ℕ) (i : A) (r : ℕ → RecTree A) :
    equiv.symm (node c i r) = Const.CONSTR c i (fun n => equiv.symm (r n)) := by
  apply equiv.symm_apply_eq.mpr
  simp only [native_node, native_apply_symm]
@[hol_light_simp] theorem hol_encode (x : RecTree A) :
    encode x = Const._dest_rec (equiv.symm x) := by rw [native_dest, native_apply_symm]
@[hol_light_simp] theorem hol_decode (z : ℕ → A → Prop) :
    equiv.symm (decode z) = Const._mk_rec z := equiv.symm_apply_eq.mpr (native_mk z).symm
-- The reverse simplifier has already translated encoded arguments to `_dest_rec`.
@[hol_light_simp] theorem hol_retract (x : Types.recspace A) :
    Function.invFun encode (Const._dest_rec x) = decode (Const._dest_rec x) := by
  rw [native_dest, native_retract]
@[hol_light_simp] theorem hol_roundtrip (z : ℕ → A → Prop) :
    (Const._dest_rec (equiv.symm (Function.invFun encode z)) = z) =
      (Const._dest_rec (Const._mk_rec z) = z) := by
  rw [native_dest, native_apply_symm, native_dest, native_mk, native_roundtrip]
-- Recognize the representation before range becomes image of univ.
@[hol_light_simp high] theorem hol_zrecspace :
    _root_.Set.range (encode (A := A)) = _root_.Set.ofPred Const.ZRECSPACE :=
  _root_.Set.ext fun z => (native_zrecspace z).symm.to_iff
@[hol_light_simp] theorem hol_zrecspace_mem (z : ℕ → A → Prop) :
    (z ∈ _root_.Set.ofPred Const.ZRECSPACE) = Const.ZRECSPACE z := rfl
-- Match the inverse together with its range before the general rules
-- expand InjOn and Set.range separately.
run_meta
  Lean.Meta.addSimpTheorem Export.holLightSimpExt ``native_mk_inj
    (post := false) (inv := true) .global (eval_prio high)
@[hol_light_simp] theorem hol_symm_apply (x : Types.recspace A) : equiv.symm (equiv x) = x :=
  equiv.symm_apply_apply x
@[hol_light_simp] theorem hol_forall (P : RecTree A → Prop) :
    (∀ x, P x) = (∀ x : Types.recspace A, P (equiv x)) := propext equiv.surjective.forall
@[hol_light_simp] theorem hol_children (P : (ℕ → RecTree A) → Prop) :
    (∀ r, P r) = (∀ r : ℕ → Types.recspace A, P (fun n => equiv (r n))) :=
  propext (Equiv.piCongrRight fun _ : ℕ => equiv).surjective.forall
@[hol_light_simp] theorem hol_children_eq (r s : ℕ → RecTree A) :
    (r = s) = ((fun n => equiv.symm (r n)) = fun n => equiv.symm (s n)) :=
  propext (Equiv.piCongrRight fun _ : ℕ => equiv.symm).injective.eq_iff.symm

end
end RecTree
end HOL.Mathlib
