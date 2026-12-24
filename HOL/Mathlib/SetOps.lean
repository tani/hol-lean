import HOL.Mathlib.Cardinal

namespace HOL.Mathlib
open _root_.Set (ofPred)
open Classical
variable {K α β : Type}

-- Only a family used as sets (ofPred (s i)) should change binder type.
-- In particular a relation applied as r i x stays a binary predicate.
theorem forallIndexed (P : (K → α → Prop) → Prop) :
    (∀ s, P s) = (∀ s : K → _root_.Set α, P (fun i => pred (s i))) :=
  propext ⟨fun h s => h (fun i => pred (s i)), fun h s => h (fun i => ofPred (s i))⟩
theorem existsIndexed (P : (K → α → Prop) → Prop) :
    (∃ s, P s) = (∃ s : K → _root_.Set α, P (fun i => pred (s i))) :=
  propext ⟨fun ⟨s, h⟩ => ⟨fun i => ofPred (s i), h⟩, fun ⟨s, h⟩ => ⟨fun i => pred (s i), h⟩⟩

open Lean Meta in
private def indexedBinder (n : Name) (t body : Expr) (ex : Bool) : SimpM Simp.Step := do
  let .forallE _ k (.forallE _ a (.sort .zero) _) _ := t | return .continue
  if a.hasLooseBVars then return .continue
  let marker := Expr.fvar (← mkFreshFVarId)
  let marked := body.instantiate1 marker
  let asSet := fun e : Expr => e.isAppOfArity ``_root_.Set.ofPred 2 &&
    e.appArg!.isApp && e.appArg!.appFn! == marker
  unless (marked.find? asSet).isSome do return .continue
  let lemmaName := if ex then ``existsIndexed else ``forallIndexed
  let pf := mkApp3 (.const lemmaName []) k a (.lam n t body .default)
  let family ← mkArrow k (mkApp (.const ``_root_.Set [0]) a)
  -- Transport the set beneath decision procedures as well as in the
  -- proposition. Only bare predicate applications need the reverse map.
  let s := Expr.fvar (← mkFreshFVarId)
  let value := Expr.lam `i k (mkApp2 (.const ``pred []) a (mkApp s (.bvar 0))) .default
  let b := marked.replace fun e => if asSet e then some (mkApp s e.appArg!.appArg!) else none
  let b := (b.replaceFVar marker value).abstract #[s]
  let out := if ex then mkApp2 (.const ``Exists [1]) family (.lam n family b .default)
    else Expr.forallE n family b .default
  return .visit { expr := out, proof? := some pf }

simproc_decl forallIndexedProc (∀ _, _) := fun e => do
  let .forallE n t b _ := e | return .continue
  indexedBinder n t b false
simproc_decl existsIndexedProc (Exists _) := fun e => do
  let .lam n t b _ := e.appArg! | return .continue
  indexedBinder n t b true
attribute [hol_native_proc] forallIndexedProc existsIndexedProc

variable [Nonempty K] [Nonempty α] [Nonempty β]
variable (k : K → Prop) (s : K → α → Prop)

@[hol_native] theorem native_disjoint_union :
    Const.disjoint_union k s = pred {z : K × α | z.1 ∈ ofPred k ∧ z.2 ∈ ofPred (s z.1)} := by
  funext z
  exact propext ⟨by rintro ⟨i, x, h, rfl⟩; exact h, fun h => ⟨_, _, h, rfl⟩⟩

@[hol_native] theorem native_extensional :
    Const.EXTENSIONAL k = pred {f : K → α | ∀ i ∉ ofPred k, f i = Const.ARB} := by
  funext f
  exact propext ⟨by rintro ⟨g, h, rfl⟩; exact h, fun h => ⟨_, h, rfl⟩⟩

-- Mathlib's pi places no conditions outside k, whereas HOL fixes all such values.
@[hol_native] theorem native_cartesian_product :
    Const.cartesian_product k s = pred ((ofPred k).pi (fun i => ofPred (s i)) ∩
      {f : K → α | ∀ i ∉ ofPred k, f i = Const.ARB}) := by
  funext f
  unfold Const.cartesian_product
  rw [native_extensional]
  exact propext ⟨by rintro ⟨g, ⟨ha, hb⟩, rfl⟩; exact ⟨hb, ha⟩,
    fun h => ⟨_, ⟨h.2, h.1⟩, rfl⟩⟩

-- Use membership in the very same set as piecewise, even in the implicit
-- decision procedure. This lets setBinder transport the domain as a unit.
@[hol_native] theorem native_restriction (f : K → α) :
    Const.RESTRICTION k f = @_root_.Set.piecewise K (fun _ => α) (ofPred k) f
      (fun _ => Const.ARB) (fun i => propDecidable (i ∈ ofPred k)) := rfl

@[hol_native] theorem native_product_map (f : K → α → β) :
    Const.product_map k f = fun x => @_root_.Set.piecewise K (fun _ => β) (ofPred k)
      (fun i => f i (x i)) (fun _ => Const.ARB) (fun i => propDecidable (i ∈ ofPred k)) := rfl

variable (u : _root_.Set K) (v : K → _root_.Set α)

-- Closed domains do not pass through the binder. Use the membership
-- decision on the resulting set, e.g. Set.decidableUniv, when available.
open Lean Meta in
simproc_decl piecewiseDecision (_root_.Set.piecewise _ _ _) := fun e => do
  let_expr _root_.Set.piecewise _ _ _ _ _ d := e | return .continue
  let .lam _ _ body _ := d | return .continue
  unless body.isAppOf ``Classical.propDecidable do return .continue
  let .forallE _ ty _ _ ← inferType e.appFn! | return .continue
  let some d' ← synthInstance? ty | return .continue
  if d == d' then return .continue
  let h ← mkAppM ``Subsingleton.elim #[d, d']
  return .visit { expr := mkApp e.appFn! d', proof? := some (← mkCongrArg e.appFn! h) }
attribute [hol_native_proc] piecewiseDecision

@[hol_light_simp] theorem restriction (f : K → α) [∀ i, Decidable (i ∈ u)] :
    u.piecewise f (fun _ => Const.ARB) = Const.RESTRICTION (pred u) f := by
  funext i
  change (if i ∈ u then f i else Const.ARB) = Export.Cond (i ∈ u) (f i) Const.ARB
  unfold Export.Cond
  congr

-- Product maps are passed to IMAGE as functions. Match the image rather than
-- registering a lambda-headed rule for every binder in a tactic goal.
@[hol_light_simp] theorem image_product_map (f : K → α → β) (p : (K → α) → Prop) :
    Set.image (fun x => Const.RESTRICTION (pred u) (fun i => f i (x i))) p =
      Set.image (Const.product_map (pred u) f) p := rfl

theorem disjoint_union :
    pred {z : K × α | pred u z.1 ∧ pred (v z.1) z.2} =
      Const.disjoint_union (pred u) (fun i => pred (v i)) :=
  (native_disjoint_union (pred u) (fun i => pred (v i))).symm

theorem extensional :
    pred {f : K → α | ∀ i, ¬pred u i → f i = Const.ARB} =
      Const.EXTENSIONAL (pred u) := (native_extensional _).symm

theorem cartesian_product :
    pred (u.pi v ∩ {f : K → α | ∀ i, ¬pred u i → f i = Const.ARB}) =
      Const.cartesian_product (pred u) (fun i => pred (v i)) := (native_cartesian_product _ _).symm

-- Match before `inter` splits the product or `pred_ofPred` unfolds a set builder.
run_meta
  for n in [``disjoint_union, ``extensional, ``cartesian_product] do
    Lean.Meta.addSimpTheorem Export.holLightSimpExt n
      (post := false) (inv := false) .global (eval_prio default)

/-- HOL's arbitrary enumeration. There is no canonical order, even on finite sets. -/
noncomputable def listOfSet (t : _root_.Set α) : List α := Const.list_of_set (pred t)

@[hol_native] theorem native_list_of_set (p : α → Prop) :
    Const.list_of_set p = listOfSet (ofPred p) := rfl
@[hol_light_simp] theorem list_of_set (t : _root_.Set α) :
    listOfSet t = Const.list_of_set (pred t) := rfl

variable {t : _root_.Set α}

theorem listOfSet_perm (h : t.Finite) : (listOfSet t).Perm h.toFinset.toList := by
  have hc := (card_eq_ncard h).trans (_root_.Set.ncard_eq_toFinset_card t h)
  have hs : (fun x => x ∈ listOfSet t) = pred t ∧ (listOfSet t).length = card t := by
    apply Classical.epsilon_spec (p := fun l : List α => (fun x => x ∈ l) = pred t ∧ l.length = card t)
    refine ⟨h.toFinset.toList, funext fun x => propext ?_, ?_⟩
    · exact Finset.mem_toList.trans h.mem_toFinset
    · exact h.toFinset.length_toList.trans hc.symm
  symm
  apply List.Subperm.perm_of_length_le
  · apply h.toFinset.nodup_toList.subperm
    intro x hx
    exact (congrFun hs.1 x).mpr (h.mem_toFinset.mp (Finset.mem_toList.mp hx))
  · rw [hs.2, hc, Finset.length_toList]

theorem listOfSet_toFinset [DecidableEq α] (h : t.Finite) :
    (listOfSet t).toFinset = h.toFinset := by
  ext x
  rw [List.mem_toFinset, (listOfSet_perm h).mem_iff, Finset.mem_toList]

@[hol_native] theorem native_listOfSet_set (t : _root_.Set α) :
    ofPred (fun x => x ∈ listOfSet t) = ((listOfSet t).toFinset : _root_.Set α) := by
  ext x
  exact List.mem_toFinset.symm

end HOL.Mathlib
