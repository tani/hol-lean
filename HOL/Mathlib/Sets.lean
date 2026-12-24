import HOL.Library.Counterparts.Sets
import HOL.Mathlib.Imports

namespace HOL.Mathlib
variable {α : Type}

/-- Expose a Mathlib set as the predicate used by the HOL exporter. -/
def pred (s : _root_.Set α) : α → Prop := fun x => x ∈ s

@[hol_light_simp] theorem mem (s : _root_.Set α) (x : α) : (x ∈ s) = pred s x := rfl
@[hol_light_simp] theorem set_eq (s t : _root_.Set α) : (s = t) = (pred s = pred t) :=
  propext ⟨congrArg pred, fun h => _root_.Set.ext fun x => Iff.of_eq (congrFun h x)⟩
@[hol_light_simp] theorem subset (s t : _root_.Set α) : (s ⊆ t) = Set.Subset (pred s) (pred t) := rfl
@[hol_light_simp] theorem union (s t : _root_.Set α) : pred (s ∪ t) = Set.union (pred s) (pred t) := rfl
@[hol_light_simp] theorem inter (s t : _root_.Set α) : pred (s ∩ t) = Set.inter (pred s) (pred t) := rfl
@[hol_light_simp] theorem diff (s t : _root_.Set α) : pred (s \ t) = Set.diff (pred s) (pred t) := rfl
@[hol_light_simp] theorem empty : pred (∅ : _root_.Set α) = Set.empty := rfl
@[hol_light_simp] theorem univ : pred (_root_.Set.univ : _root_.Set α) = Set.univ := rfl
@[hol_light_simp] theorem finite (s : _root_.Set α) : s.Finite = Set.Finite (pred s) := by
  apply propext
  constructor
  · intro h
    exact ⟨h.toFinset.toList, fun x hx => Finset.mem_toList.mpr (h.mem_toFinset.mpr hx)⟩
  · rintro ⟨l, h⟩
    exact l.finite_toSet.subset fun x hx => h x hx

@[hol_light_simp] theorem insert_pred (x : α) (s : _root_.Set α) :
    pred (Insert.insert x s) = Set.insert x (pred s) :=
  funext fun _ => propext Or.comm
@[hol_light_simp] theorem image_pred {β : Type} (f : α → β) (s : _root_.Set α) :
    pred (f '' s) = Set.image f (pred s) := by
  funext y
  exact propext (exists_congr fun _ => and_congr_right fun _ => eq_comm)

-- Public statements use sets. Only the proof replay layer sees predicates.
open _root_.Set (ofPred)
@[hol_native] theorem ofPred_pred (s : _root_.Set α) : ofPred (pred s) = s := rfl
@[hol_native] theorem eqOn_pred {ι : Type} (s t : ι → _root_.Set α) (k : _root_.Set ι) :
    _root_.Set.EqOn (fun i => pred (s i)) (fun i => pred (t i)) k = _root_.Set.EqOn s t k := by
  apply propext
  exact ⟨fun h _ hi => congrArg ofPred (h hi), fun h _ hi => congrArg pred (h hi)⟩
@[hol_native] theorem pred_apply (s : _root_.Set α) (x : α) : pred s x = (x ∈ s) := rfl
@[hol_native] theorem pred_eq (s : _root_.Set α) (p : α → Prop) :
    (pred s = p) = (s = ofPred p) := (set_eq s (ofPred p)).symm
@[hol_native] theorem eq_pred (s : _root_.Set α) (p : α → Prop) :
    (p = pred s) = (ofPred p = s) := (set_eq (ofPred p) s).symm

-- If one branch is already a set, transport the whole conditional. Do not
-- change ordinary proposition-valued functions just because they use `if`.
@[hol_native] theorem pred_ite (c : Prop) [Decidable c] (s : _root_.Set α) (p : α → Prop) :
    (if c then pred s else p) = pred (if c then s else ofPred p) := by split <;> rfl
@[hol_native] theorem ite_pred (c : Prop) [Decidable c] (s : _root_.Set α) (p : α → Prop) :
    (if c then p else pred s) = pred (if c then ofPred p else s) := by split <;> rfl

-- A higher-order predicate argument (e.g. ITSET's choice of a recursion)
-- cannot change domain. Expose Set.Mem at this boundary, not a new coercion.
@[hol_native_final] theorem pred_mem (s : _root_.Set α) : pred s = s.Mem := rfl
@[hol_native] theorem ofPred_mem (s : _root_.Set α) : ofPred s.Mem = s := rfl

variable (p q : α → Prop)
@[hol_native] theorem native_mem (x : α) : Set.mem x p = (x ∈ ofPred p) := rfl
@[hol_native] theorem native_empty : @Set.empty α = pred ∅ := rfl
@[hol_native] theorem native_nonempty (s : _root_.Set α) : (¬s = ∅) = s.Nonempty :=
  propext _root_.Set.ne_empty_iff_nonempty
@[hol_light_simp] theorem nonempty_set (s : _root_.Set α) : s.Nonempty = (¬s = ∅) :=
  (native_nonempty s).symm
@[hol_native] theorem native_univ : @Set.univ α = pred _root_.Set.univ := rfl
@[hol_native] theorem native_union : Set.union p q = pred (ofPred p ∪ ofPred q) := rfl
@[hol_native] theorem native_inter : Set.inter p q = pred (ofPred p ∩ ofPred q) := rfl
@[hol_native] theorem native_diff : Set.diff p q = pred (ofPred p \ ofPred q) := rfl
@[hol_native] theorem native_insert (x : α) : Set.insert x p = pred (Insert.insert x (ofPred p)) :=
  (insert_pred x _).symm
@[hol_native] theorem native_delete (x : α) : Set.delete p x = pred (ofPred p \ {x}) := rfl
@[hol_native] theorem native_image {β : Type} (f : α → β) :
    Set.image f p = pred (f '' ofPred p) := (image_pred f _).symm
@[hol_native] theorem native_prod {β : Type} (t : β → Prop) :
    Set.prod p t = pred ((ofPred p).prod (ofPred t)) := rfl
@[hol_native] theorem native_subset : Set.Subset p q = (ofPred p ⊆ ofPred q) := rfl
@[hol_native] theorem native_psubset : Set.PSubset p q = (ofPred p ⊂ ofPred q) := by
  apply propext
  rw [_root_.Set.ssubset_iff_subset_ne]
  exact and_congr Iff.rfl (not_congr (Iff.of_eq (set_eq (ofPred p) (ofPred q)).symm))
@[hol_native] theorem native_disjoint : Set.Disjoint p q = Disjoint (ofPred p) (ofPred q) := by
  rw [_root_.Set.disjoint_iff_inter_eq_empty, set_eq]
  rfl
@[hol_native] theorem native_finite : Set.Finite p = (ofPred p).Finite := (finite _).symm
@[hol_native] theorem native_infinite : Set.Infinite p = (ofPred p).Infinite :=
  congrArg Not (native_finite p)

@[hol_native] theorem native_singleton : Set.Singleton p = (∃ x, ofPred p = {x}) := by
  apply propext
  exact exists_congr fun x => by
    rw [set_eq, show Set.insert x Set.empty = pred ({x} : _root_.Set α) from
      funext fun y => false_or (y = x)]
    exact Iff.rfl

@[hol_native] theorem native_pairwise (r : α → α → Prop) :
    Set.Pairwise r p = (ofPred p).Pairwise r :=
  propext ⟨fun h _ hx _ hy ne => h _ _ ⟨hx, hy, ne⟩,
    fun h _ _ ⟨hx, hy, ne⟩ => h hx hy ne⟩

@[hol_native] theorem native_inj {β : Type} (f : α → β) (t : β → Prop) :
    Set.InjOn f p t = (_root_.Set.MapsTo f (ofPred p) (ofPred t) ∧ _root_.Set.InjOn f (ofPred p)) :=
  propext ⟨fun h => ⟨fun _ => h.1 _, fun _ hx _ hy e => h.2 _ _ ⟨hx, hy, e⟩⟩,
    fun h => ⟨fun _ hx => h.1 hx, fun _ _ ⟨hx, hy, e⟩ => h.2 hx hy e⟩⟩
@[hol_native] theorem native_surj {β : Type} (f : α → β) (t : β → Prop) :
    Set.SurjOn f p t = (_root_.Set.MapsTo f (ofPred p) (ofPred t) ∧ _root_.Set.SurjOn f (ofPred p) (ofPred t)) := rfl
@[hol_native] theorem native_bij {β : Type} (f : α → β) (t : β → Prop) :
    Set.BijOn f p t = _root_.Set.BijOn f (ofPred p) (ofPred t) := by
  rw [Set.BijOn, native_inj, native_surj, _root_.Set.BijOn]
  exact propext ⟨fun h => ⟨h.1.1, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩⟩

-- A family has two predicate layers. Transport its elements as well as its
-- outer binder, so membership and the argument of ⋃₀ / ⋂₀ share one type.
def family (F : _root_.Set (α → Prop)) : _root_.Set (_root_.Set α) := pred ⁻¹' F
def rawFamily (S : _root_.Set (_root_.Set α)) : _root_.Set (α → Prop) := ofPred ⁻¹' S

@[hol_native] theorem native_unions (F : (α → Prop) → Prop) :
    Set.unions F = pred (⋃₀ family (ofPred F)) := by
  funext x
  exact propext ⟨fun ⟨s, hs, hx⟩ => ⟨ofPred s, hs, hx⟩,
    fun ⟨s, hs, hx⟩ => ⟨pred s, hs, hx⟩⟩
@[hol_native] theorem native_inters (F : (α → Prop) → Prop) :
    Set.inters F = pred (⋂₀ family (ofPred F)) := by
  funext x
  apply propext
  change (∀ u, F u → u x) ↔ ∀ u ∈ family (ofPred F), x ∈ u
  exact ⟨fun h u => h (pred u), fun h u => h (ofPred u)⟩

variable (S T : _root_.Set (_root_.Set α))
@[hol_native] theorem family_raw : family (rawFamily S) = S := rfl
@[hol_native] theorem family_mem : (p ∈ rawFamily S) = (ofPred p ∈ S) := rfl
@[hol_native] theorem family_subset : (rawFamily S ⊆ rawFamily T) = (S ⊆ T) :=
  propext ⟨fun h _ hs => h (show pred _ ∈ rawFamily S from hs), fun h _ hs => h hs⟩
@[hol_native] theorem family_eq : (rawFamily S = rawFamily T) = (S = T) :=
  propext ⟨congrArg family, congrArg rawFamily⟩
@[hol_native] theorem family_finite : (rawFamily S).Finite = S.Finite := by
  apply propext
  constructor
  · intro h
    change (pred ⁻¹' rawFamily S).Finite
    exact h.preimage fun _ _ _ _ e => congrArg ofPred e
  · intro h
    change (ofPred ⁻¹' S).Finite
    exact h.preimage fun _ _ _ _ e => congrArg pred e
@[hol_native] theorem family_empty : family (∅ : _root_.Set (α → Prop)) = ∅ := rfl
@[hol_native] theorem family_union (F G : _root_.Set (α → Prop)) :
    family (F ∪ G) = family F ∪ family G := rfl
@[hol_native] theorem family_insert (F : _root_.Set (α → Prop)) :
    family (Insert.insert p F) = Insert.insert (ofPred p) (family F) := by
  ext s
  change (pred s = p ∨ pred s ∈ F) ↔ (s = ofPred p ∨ pred s ∈ F)
  rw [pred_eq]

@[hol_light_simp] theorem sUnion : pred (⋃₀ S) = Set.unions (pred (rawFamily S)) :=
  (native_unions (pred (rawFamily S))).symm
@[hol_light_simp] theorem sInter : pred (⋂₀ S) = Set.inters (pred (rawFamily S)) :=
  (native_inters (pred (rawFamily S))).symm
@[hol_light_simp] theorem family_apply (s : _root_.Set α) :
    pred S s = Set.mem (pred s) (pred (rawFamily S)) := rfl
@[hol_light_simp] theorem pred_ofPred : pred (ofPred p) = p := rfl
@[hol_light_simp] theorem exists_set (P : _root_.Set α → Prop) :
    (∃ s, P s) = (∃ p, P (ofPred p)) :=
  propext ⟨fun ⟨s, h⟩ => ⟨pred s, h⟩, fun ⟨p, h⟩ => ⟨ofPred p, h⟩⟩
@[hol_light_simp] theorem forall_set (P : _root_.Set α → Prop) :
    (∀ s, P s) = (∀ p, P (ofPred p)) :=
  propext ⟨fun h p => h (ofPred p), fun h s => h (pred s)⟩
@[hol_light_simp] theorem raw_union : rawFamily (S ∪ T) = rawFamily S ∪ rawFamily T := rfl
@[hol_light_simp] theorem raw_empty : rawFamily (∅ : _root_.Set (_root_.Set α)) = ∅ := rfl
@[hol_light_simp] theorem raw_insert (s : _root_.Set α) :
    rawFamily (Insert.insert s S) = Insert.insert (pred s) (rawFamily S) :=
  congrArg rawFamily (family_insert (pred s) (rawFamily S)).symm

theorem forallFamily (P : ((α → Prop) → Prop) → Prop) :
    (∀ F, P F) = (∀ S : _root_.Set (_root_.Set α), P (pred (rawFamily S))) :=
  propext ⟨fun h S => h (pred (rawFamily S)), fun h F => h (family (ofPred F))⟩
theorem existsFamily (P : ((α → Prop) → Prop) → Prop) :
    (∃ F, P F) = (∃ S : _root_.Set (_root_.Set α), P (pred (rawFamily S))) :=
  propext ⟨fun ⟨F, h⟩ => ⟨family (ofPred F), h⟩, fun ⟨S, h⟩ => ⟨pred (rawFamily S), h⟩⟩

-- A HOL predicate may be a set or an ordinary propositional function.
-- Change the binder only when an operation above uses it as a set.
theorem forallSet (P : (α → Prop) → Prop) :
    (∀ p, P p) = (∀ s : _root_.Set α, P (pred s)) :=
  propext ⟨fun h s => h (pred s), fun h p => h (ofPred p)⟩
theorem existsSet (P : (α → Prop) → Prop) :
    (∃ p, P p) = (∃ s : _root_.Set α, P (pred s)) :=
  propext ⟨fun ⟨p, h⟩ => ⟨ofPred p, h⟩, fun ⟨s, h⟩ => ⟨pred s, h⟩⟩

open Lean Meta in
private def setBinder (n : Name) (t body : Expr) (ex : Bool) : SimpM Simp.Step := do
  let .forallE _ a (.sort .zero) _ := t | return .continue
  let marker := Expr.fvar (← mkFreshFVarId)
  let marked := body.instantiate1 marker
  let asSet := fun e : Expr => e.isAppOfArity ``_root_.Set.ofPred 2 && e.appArg! == marker
  unless (marked.find? asSet).isSome do return .continue
  let p := .lam n t body .default
  let mkSet := fun ty => mkApp (.const ``_root_.Set [0]) ty
  let s := Expr.fvar (← mkFreshFVarId)
  let (lemmaName, arg, set, value) := match a with
    | .forallE _ u (.sort .zero) _ =>
      (if ex then ``existsFamily else ``forallFamily, u, mkSet (mkSet u),
        mkApp2 (.const ``rawFamily []) u s)
    | _ => (if ex then ``existsSet else ``forallSet, a, mkSet a, s)
  let pf := mkApp2 (.const lemmaName []) arg p
  -- Substitute under proof and instance arguments too: simp skips them,
  -- leaving decisions about ofPred (pred s) attached to expressions on s.
  let asPred := mkApp2 (.const ``pred []) a value
  let b := marked.replace fun e =>
    if e.isAppOfArity ``family 2 && asSet e.appArg! then some s
    else if asSet e then some value
    else if e == marker then some asPred
    else none
  let b := b.abstract #[s]
  let out := if ex then mkApp2 (.const ``Exists [1]) set (.lam n set b .default)
    else Expr.forallE n set b .default
  return .visit { expr := out, proof? := some pf }

simproc_decl forallSetProc (∀ _, _) := fun e => do
  let .forallE n t b _ := e | return .continue
  setBinder n t b false
simproc_decl existsSetProc (Exists _) := fun e => do
  let .lam n t b _ := e.appArg! | return .continue
  setBinder n t b true
attribute [hol_native_proc] forallSetProc existsSetProc

end HOL.Mathlib
