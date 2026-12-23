import HOL.Export.Total
import HOL.ExportSchedule

namespace HOL.Export.Statement
open Lean

/-- An interpretation of the target fragment. Values are partial functions,
    so the *same* expression at the same type in the same environment cannot
    be read as two different values. No lookup in the HOL dictionary occurs
    in these functions. The laws below concern the logical syntax only. -/
structure Interpretation (M : Interp) where
  carrier : Scope → TyVal → Pair → Option HolType
  value : Scope → (δ : TyVal) → Val M.ty δ → (a : Ty) → Expr → Option (a.den M.ty δ).carrier
  holds : Scope → (δ : TyVal) → Val M.ty δ → Expr → Prop
  closed : Scope → TyVal → Expr → Prop
  var {Γ δ ρ x a k} : Γ[k]? = some (Slot.term x a) →
    (∀ j < k, Γ[j]? ≠ some (Slot.term x a)) → value Γ δ ρ a (.bvar k) = some (ρ x a)
  app {Γ δ ρ a b f x F X} :
    value Γ δ ρ (.fn a b) f = some F → value Γ δ ρ a x = some X →
    value Γ δ ρ b (.app f x) = some (F X)
  lam {Γ δ ρ a b x A i e n F} :
    carrier Γ δ (A,i) = some (Ty.den M.ty δ a) →
    (∀ y, value (.term x a :: Γ) δ (ρ.update x a y) b e = some (F y)) →
    value Γ δ ρ (.fn a b) (.lam n A e .default) = some F
  atom {Γ δ ρ e P} : value Γ δ ρ .bool e = some P → (holds Γ δ ρ e ↔ P)
  imp {Γ δ ρ e b P} : value Γ δ ρ .bool e = some P →
    (holds Γ δ ρ (.forallE `h e b .default) ↔ (P → holds (.hyp :: Γ) δ ρ b))
  all {Γ δ ρ x a A i b} : carrier Γ δ (A,i) = some (Ty.den M.ty δ a) →
    (∀ y, holds (.term x a :: Γ) δ (ρ.update x a y) b) →
    holds Γ δ ρ (.forallE (.mkSimple x) A b .default)
  body {Γ δ e} : (∀ ρ, holds Γ δ ρ e) → closed Γ δ e
  param {Γ δ x b} :
    (∀ A : HolType, closed (.inst x :: .type x :: Γ) (fun y => if y = x then A else δ y) b) →
    closed Γ δ (.forallE (.mkSimple x) (.sort 1)
      (.forallE instName (.app (.const ``Nonempty [1]) (.bvar 0)) b .instImplicit) .implicit)

/-- Only the type and constant templates, including builtins, need to agree
    with the model. There is no assumption about proof replay, the compiled
    statement, or the contents of the output environment. -/
structure Faithful (v : Vocabulary) {M : Interp} (D : Interpretation M) extends Covers v where
  types_ok : ∀ Γ a p, ty v Γ a = some p → ∀ δ, D.carrier Γ δ p = some (a.den M.ty δ)
  constants_ok : ∀ Γ c a e, constant v Γ c a = some e →
    ∀ δ ρ, D.value Γ δ ρ a e = some (M.const c a δ)

variable {v : Vocabulary} {M : Interp} {D : Interpretation M} {Γ : Scope}
  {δ : TyVal} {ρ : Val M.ty δ} {e : Expr}

theorem Reads.value_eq {a : Ty} {z} (r : Reads v M δ Γ ρ a e z) (f : Faithful v D) :
    D.value Γ δ ρ a e = some z := by
  induction r with
  | var h k => exact D.var h k
  | con h => exact f.constants_ok _ _ _ _ h _ _
  | app _ _ ih jh => exact D.app ih jh
  | lam h _ ih => exact D.lam (f.types_ok _ _ _ h _) ih

theorem Chain.holds_iff {P} (r : Chain v M δ ρ Γ e P) (f : Faithful v D) :
    D.holds Γ δ ρ e ↔ P := by
  induction r with
  | last h => exact D.atom (h.value_eq f)
  | step h _ ih => exact (D.imp (h.value_eq f)).trans (imp_congr_right fun _ => ih)

theorem Satisfies.holds (r : Satisfies v M δ Γ ρ e) (f : Faithful v D) :
    D.holds Γ δ ρ e := by
  induction r with
  | atom h p => exact (D.atom (h.value_eq f)).mpr p
  | imp h _ ih => exact (D.imp (h.value_eq f)).mpr ih
  | all h _ ih => exact D.all (f.types_ok _ _ _ h _) ih

theorem Universally.closed (r : Universally v M Γ δ e) (f : Faithful v D) :
    D.closed Γ δ e := by
  induction r with
  | body h => exact D.body fun ρ => (h ρ).holds f
  | param _ ih => exact D.param ih

open Schedule

/-- Statements of earlier theorems are interpreted in the theory of the
    export, via the kernel's usual weakening operation. -/
def JobMeaning (store : Store) (v : Vocabulary) (j : Job) : Prop :=
  ∃ (u : Thm) (ext : u.thy.decls <:+ v.theory.decls) (raw : Expr),
    store j.1 = some u ∧ compile v.maps (u.liftTo v.theory ext) = some raw ∧
    Represents v.maps (u.liftTo v.theory ext) raw ∧
    ∀ M, Model v.theory.decls M → ∀ D : Interpretation M,
      Faithful v D → ∀ δ, D.closed [] δ raw

/-- Specification of the declarations constructed from one particular
    statement, independent of the chosen proof terms. -/
def Declarations (maps : Maps) (th : Thm) (name : Name) (e : Expr) : Prop :=
  ∃ cert : Represents maps th e,
    checked maps th = some ⟨e,cert⟩ ∧
    ∀ proof target eqProof,
      let raw : Raw th := ⟨maps, name ++ `raw, e, cert⟩
      Protocol maps th (name ++ `raw) name (raw.declaration proof)
        (publish raw name target eqProof).1 (publish raw name target eqProof).2

private theorem declarations_of_compile {maps : Maps} {th : Thm} {name : Name}
    (h : compile maps th = some e) : Declarations maps th name e := by
  refine ⟨compile_correct h,?_,fun p t q =>
    publish_correct (th := th) ⟨maps, name ++ `raw, e, compile_correct h⟩ name p t q⟩
  unfold checked
  split <;> simp_all <;> grind

/-- Every candidate sent to the kernel must concern this very raw statement.
    Its truth in a faithful interpretation does not depend on the candidate. -/
theorem prepare_total {store : Store} {key : String} {th : Thm}
    (entry : store key = some th) (std : th.thy.decls.standard = true)
    (dag : Dependencies store [key]) (skip : String → Bool)
    (env : Environment) (name : Name)
    (coverage : Covers ⟨th.thy,mapExt.getState env⟩) :
    ∃ jobs raw,
      plan (fromStore store skip) (storedNames (linearize (th.store key).prf)) = some (.ok jobs) ∧
      Ordered (fromStore store skip) jobs.reverse ∧ (jobs.map Prod.fst).Nodup ∧
      (key, if skip key then #[] else linearize th.prf) ∈ jobs ∧
      (∀ j ∈ jobs, JobSpec store skip j) ∧ (∀ j ∈ jobs, j.1 ∈ dag.vertices) ∧
      ((∀ n ∈ dag.vertices, ∀ u, store n = some u → u.thy.decls <:+ th.thy.decls) →
        ∀ j ∈ jobs, JobMeaning store ⟨th.thy,mapExt.getState env⟩ j) ∧
      compile (mapExt.getState env) (th.store key) = some raw ∧
      Declarations (mapExt.getState env) (th.store key) name raw ∧
      Represents (mapExt.getState env) th raw ∧
      (∃ M, Model th.thy.decls M) ∧
      (∀ M, Model th.thy.decls M → ∀ D : Interpretation M,
        Faithful ⟨th.thy,mapExt.getState env⟩ D → ∀ δ, D.closed [] δ raw) ∧
      ((validated env (th.store key) name).isSome = true ↔ Agreement env name raw) := by
  obtain ⟨jobs,ok,ord,nd,roots,spec,domain⟩ := fromStore_total dag skip
  obtain ⟨raw,hc,hr,hs⟩ := compile_total_correct th coverage
  refine ⟨jobs, raw, ?_, ord, nd, ?_, spec, domain, ?_, hc, declarations_of_compile hc, hr,
    standard_has_model th.thy.wf std,
    fun M hM _ f δ => (hs M hM δ).closed f, validated_iff hc⟩
  · change plan _ (storedNames (linearize (.stored key))) = _
    rwa [stored_dependency]
  · obtain ⟨⟨n,c⟩,mem,eq⟩ := List.mem_map.mp (roots key (.head _))
    change n = key at eq
    subst n
    obtain ⟨u,hu,he⟩ := spec _ mem
    have := Option.some.inj (entry.symm.trans hu)
    subst u
    cases e : skip key <;> simp [e] at he ⊢
    · rwa [← he.1]
    · rwa [← he]
  · intro compatible j hj
    obtain ⟨u,hu,_⟩ := spec j hj
    have ext := compatible j.1 (domain j hj) u hu
    obtain ⟨e,hc',hr',hs'⟩ := compile_total_correct (u.liftTo th.thy ext) coverage
    exact ⟨u,ext,e,hu,hc',hr',fun M hM _ f δ => (hs' M hM δ).closed f⟩

/-- The public theorem is tied by the kernel equation to the same closed
    expression, under the dictionary in the receipt's snapshot. -/
theorem receipt_faithful {th : Thm} {key : String} {name : Name}
    (r : Receipt (th.store key) name) {M : Interp} (hM : Model th.thy.decls M)
    {D : Interpretation M} (f : Faithful ⟨th.thy,r.maps⟩ D) :
    HasTheorem r.env name r.target ∧ ∃ raw, Represents r.maps th raw ∧
      HasTheorem r.env (name ++ `raw) raw ∧
      HasTheorem r.env (name ++ `correspondence) (mkApp3 (.const ``Eq [1]) (.sort 0) raw r.target) ∧
      ∀ δ, D.closed [] δ raw := by
  obtain ⟨pub,raw,rep,rw,eq,hs⟩ := hol_export_correct r
  exact ⟨pub,raw,rep,rw,eq,fun δ => (hs M hM δ).closed f⟩

variable {w : Vocabulary}

mutual
private theorem same_ty (h : v.maps.types = w.maps.types) (Γ : Scope) :
    ∀ a, ty v Γ a = ty w Γ a
  | .bool => rfl
  | .var _ => rfl
  | .fn a b => by simp only [ty, same_ty h Γ a, same_ty h Γ b]
  | .app c ts => by simp only [ty, h, same_tys h Γ ts]
private theorem same_tys (h : v.maps.types = w.maps.types) (Γ : Scope) :
    ∀ ts, tys v Γ ts = tys w Γ ts
  | [] => rfl
  | t :: ts => by simp only [tys, same_ty h Γ t, same_tys h Γ ts]
end

/-- Caching a theorem or registering an axiom does not affect compilation. -/
structure SameSymbols (a b : Maps) : Prop where
  types : a.types = b.types
  consts : a.consts = b.consts

variable {a b : Maps}

theorem SameSymbols.covers {T : Theory} (s : SameSymbols a b)
    (h : Covers ⟨T,a⟩) : Covers ⟨T,b⟩ := by
  constructor
  · intro c k mem
    change ∃ m, b.types[c]? = some m
    rw [← s.types]
    exact h.types c k mem
  · intro c σ ne mem
    change ∃ m, b.consts[c]? = some m
    rw [← s.consts]
    exact h.consts c σ ne mem

theorem SameSymbols.compile_eq (s : SameSymbols a b) (th : Thm) : compile a th = compile b th := by
  let v := Vocabulary.mk th.thy a
  let u := Vocabulary.mk th.thy b
  have ht : v.maps.types = u.maps.types := s.types
  have hc : v.maps.consts = u.maps.consts := s.consts
  have con (Γ c σ) : constant v Γ c σ = constant u Γ c σ := by
    unfold constant
    simp only [same_ty ht Γ, same_tys ht Γ, hc]
    rfl
  have em {σ} (p : HOL.Embedding.Code th.thy.decls σ) (Γ) : emit v p Γ = emit u p Γ := by
    induction p generalizing Γ with
    | var => rfl
    | con => exact con _ _ _
    | app _ _ ih jh => simp only [emit, ih, jh]
    | lam _ _ _ _ ih => simp only [emit, same_ty ht Γ, ih]
  have pre (hs Γ) : premises v (HOL.Embedding.conclusion th) hs Γ = premises u (HOL.Embedding.conclusion th) hs Γ := by
    induction hs generalizing Γ with
    | nil => exact em _ _
    | cons _ _ ih => simp only [premises, em, ih]
  have bt (xs Γ) :
      bindTerms v (premises v (HOL.Embedding.conclusion th) (assumptions th)) xs Γ =
      bindTerms u (premises u (HOL.Embedding.conclusion th) (assumptions th)) xs Γ := by
    induction xs generalizing Γ with
    | nil => exact pre _ _
    | cons x xs ih => cases x; simp only [bindTerms, same_ty ht Γ, ih]
  unfold compile
  dsimp only
  rw [bt]

/-- Replacing a definition certificate does not change a single denotation.
    In particular a missing certificate cannot be detected from semantic
    faithfulness, even if the theory and all templates are fixed. -/
theorem Faithful.withProof {M : Interp} {D : Interpretation M} (f : Faithful v D)
    {c : String} {m : HOL.Export.ConstMap} (hm : v.maps.consts[c]? = some m)
    (proof : Option Expr) :
    Faithful ⟨v.theory,v.maps.add (.const c {m with proof? := proof})⟩ D := by
  let w : Vocabulary := ⟨v.theory,v.maps.add (.const c {m with proof? := proof})⟩
  have ht : w.maps.types = v.maps.types := rfl
  have consts (d : String) :
      w.maps.consts[d]? = if c = d then some {m with proof? := proof} else v.maps.consts[d]? := by
    simp [w,Maps.add,_root_.Std.HashMap.getElem?_insert]
  refine ⟨⟨f.types,?_⟩,?_,?_⟩
  · intro d σ ne hd
    change ∃ m, w.maps.consts[d]? = some m
    rw [consts]
    split
    · exact ⟨_,rfl⟩
    · exact f.consts d σ ne hd
  · intro Γ a p hp
    exact f.types_ok Γ a p ((same_ty ht Γ a).symm.trans hp)
  · intro Γ d a e he
    have eq : constant w Γ d a = constant v Γ d a := by
      unfold constant
      simp only [same_ty ht Γ, same_tys ht Γ, consts]
      by_cases hd : c = d
      · subst d
        simp only [↓reduceIte,hm]
        rfl
      · simp only [hd,↓reduceIte]
        rfl
    exact f.constants_ok Γ d a e (eq.symm.trans he)

private theorem definition_leaf {c k : String} :
    ¬ Graph.Subproof (.definition c) (.stored k) := by
  have leaf {p : Prf} (h : Graph.Subproof (.definition c) p) : p = .definition c := by
    induction h with
    | here => rfl
    | child _ mem ih => simp [ih,children] at mem
  intro h
  cases leaf h

/-- Even a single definition in an otherwise complete dictionary can have
    its replay certificate missing. All semantic and graph hypotheses persist,
    and the executable scheduler and statement compiler both succeed. -/
theorem Faithful.missing_certificate {th : Thm} {maps : Maps} {c : String}
    {m : HOL.Export.ConstMap} (hm : maps.consts[c]? = some m)
    (hd : th.prf = .definition c) (f : Faithful ⟨th.thy,maps⟩ D)
    (key : String) :
    let store : Store := fun n => if n = key then some th else none
    Nonempty (Dependencies store [key]) ∧
    plan (fromStore store (fun _ => false)) [key] = some (.ok [(key,linearize th.prf)]) ∧
    ∃ maps' raw, Faithful ⟨th.thy,maps'⟩ D ∧
      maps'.consts[c]? = some {m with proof? := none} ∧
      compile maps' th = some raw ∧ Represents maps' th raw := by
  intro store
  have only (n k : String) (h : Depends store n k) : False := by
    induction h with
    | direct h sub =>
      simp only [store] at h
      split at h
      · cases h
        rw [hd] at sub
        exact definition_leaf sub
      · contradiction
    | trans _ _ ih _ => exact ih
  have g : Dependencies store [key] := {
    vertices := [key]
    roots_mem := fun _ h => h
    closed := by
      intro n hn
      obtain rfl := List.mem_singleton.mp hn
      exact ⟨th,by simp [store],fun k h => False.elim (only n k (.direct (by simp [store]) h))⟩
    acyclic := fun n _ => only n n }
  have fresh : storedNames (linearize th.prf) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k hk
    exact only key k (.direct (by simp [store]) ((Graph.storedNames_exact _ _).mp hk))
  have f' := f.withProof hm none
  obtain ⟨raw,hc,hr,_⟩ := compile_total_correct th f'.toCovers
  refine ⟨⟨g⟩,?_,_,raw,f',?_,hc,hr⟩
  · have load : fromStore store (fun _ => false) key = some (linearize th.prf) := by
      simp [fromStore,store]
    unfold plan
    rw [walk.eq_def]
    simp only [load,fresh,List.map_cons,List.map_nil,List.nil_append]
    simp [State.start]
    rw [walk.eq_def]
    simp only
    rw [walk.eq_def]
    exact ⟨_,rfl,rfl⟩
  · simp [Maps.add]

end HOL.Export.Statement
