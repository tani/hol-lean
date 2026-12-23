import HOL.Export.Correctness
import HOL.Export.Export

/- Totality of the actual statement compiler. The sole hypothesis concerns
   dictionary membership. In particular it mentions neither the output, a
   successful computation, a choice of instantiation nor a scope invariant. -/
namespace HOL.Export.Statement
open HOL.Embedding HOL.Kernel

structure Covers (v : Vocabulary) : Prop where
  types : ∀ c k, (c, k) ∈ v.theory.decls.tyConsts → ∃ m, v.maps.types[c]? = some m
  consts : ∀ c σ, c ≠ "=" → (c, σ) ∈ v.theory.decls.tmConsts → ∃ m, v.maps.consts[c]? = some m

private def AgreesOn (i σ : TySubst) : Prop :=
  ∀ x u, tyFind i x = some u → u = Ty.lookup σ x

mutual
private theorem match_complete (σ : TySubst) : ∀ (a : Ty) (i : TySubst), AgreesOn i σ →
    ∃ j, tyMatch a (a.subst σ) i = some j ∧ AgreesOn j σ
  | .bool, i, h => ⟨i, rfl, h⟩
  | .var x, i, h => by
    simp only [tyMatch, Ty.subst]
    cases e : tyFind i x with
    | none =>
      refine ⟨(_, x) :: i, rfl, ?_⟩
      intro y u hy
      simp only [tyFind] at hy
      split at hy
      · subst y; exact (Option.some.inj hy).symm
      · exact h _ _ hy
    | some t =>
      have ht := h x t e
      exact ⟨i, by simp [ht], h⟩
  | .fn a b, i, h => by
    obtain ⟨j,hj,h'⟩ := match_complete σ a i h
    obtain ⟨k,hk,h''⟩ := match_complete σ b j h'
    exact ⟨k, by simp [Ty.subst, tyMatch, hj, hk], h''⟩
  | .app c ts, i, h => by
    simpa [Ty.subst, tyMatch] using match_list_complete σ ts i h
private theorem match_list_complete (σ : TySubst) : ∀ (ts : List Ty) (i : TySubst), AgreesOn i σ →
    ∃ j, tyMatchList ts (Ty.substList σ ts) i = some j ∧ AgreesOn j σ
  | [], i, h => ⟨i, rfl, h⟩
  | a :: ts, i, h => by
    obtain ⟨j,hj,h'⟩ := match_complete σ a i h
    obtain ⟨k,hk,h''⟩ := match_list_complete σ ts j h'
    exact ⟨k, by simp [Ty.substList, tyMatchList, hj, hk], h''⟩
end

theorem matchConst_complete {T : Theory} {c : String} {a : Ty}
    (mem : (c, a) ∈ T.decls.tmConsts) (σ : TySubst) :
    ∃ i, (T.matchConst c (a.subst σ)).toOption = some i := by
  obtain ⟨j,hj,_⟩ := match_complete σ a [] (by intro x u; simp [tyFind])
  unfold Theory.matchConst
  have hm := (T.consts_spec _ _).mpr mem
  split
  · grind
  · rename_i b hb
    have : b = a := by grind
    subst b
    split
    · exact ⟨_, rfl⟩
    · split
      · grind
      · exact ⟨_, rfl⟩

private def Bound (Γ : Scope) (xs : List String) : Prop :=
  ∀ x ∈ xs, Slot.type x ∈ Γ ∧ Slot.inst x ∈ Γ

private theorem Bound.cons {Γ : Scope} {xs : List String} (h : Bound Γ xs) (s : Slot) :
    Bound (s :: Γ) xs := fun x hx => ⟨.tail _ (h x hx).1, .tail _ (h x hx).2⟩

private theorem bound_append {Γ : Scope} {xs ys : List String} :
    Bound Γ (xs ++ ys) ↔ Bound Γ xs ∧ Bound Γ ys := by
  simp only [Bound, List.forall_mem_append]

private theorem lookup_complete {s : Slot} {Γ : Scope} (h : s ∈ Γ) : ∃ n, lookup s Γ = some n := by
  induction Γ with
  | nil => contradiction
  | cons t Γ ih =>
    by_cases e : s = t
    · exact ⟨0, by simp [lookup, e]⟩
    obtain ⟨i,hi⟩ := ih (by simpa [e] using h)
    exact ⟨i+1, by simp [lookup, e, hi]⟩

variable {v : Vocabulary} {Γ : Scope}

mutual
private theorem ty_total (hv : Covers v) : ∀ a : Ty, v.theory.decls.wfTy a →
    Bound Γ a.vars → ∃ p, ty v Γ a = some p
  | .bool, _, _ => ⟨_, rfl⟩
  | .var x, _, b => by
    obtain ⟨h, h'⟩ := b x (by simp [Ty.vars])
    obtain ⟨i,hi⟩ := lookup_complete h
    obtain ⟨j,hj⟩ := lookup_complete h'
    simp [ty, hi, hj]
  | .fn a b, hw, hb => by
    obtain ⟨wa, wb⟩ := Decls.wfTy_fn.mp hw
    obtain ⟨ba, bb⟩ := bound_append.mp hb
    obtain ⟨⟨A,i⟩,ha⟩ := ty_total hv a wa ba
    obtain ⟨⟨B,j⟩,hb'⟩ := ty_total hv b wb bb
    simp [ty, ha, hb']
  | .app c ts, hw, hb => by
    simp only [Decls.wfTy, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨m,hm⟩ := hv.types c _ hw.1
    obtain ⟨ps,hp⟩ := tys_total hv ts hw.2 hb
    simp [ty, hm, hp]
private theorem tys_total (hv : Covers v) : ∀ ts : List Ty, v.theory.decls.wfTyList ts →
    Bound Γ (Ty.varsList ts) → ∃ ps, tys v Γ ts = some ps
  | [], _, _ => ⟨_, rfl⟩
  | t :: ts, hw, hb => by
    obtain ⟨wt,ws⟩ := Bool.and_eq_true_iff.mp hw
    obtain ⟨bt,bs⟩ := bound_append.mp hb
    obtain ⟨p,hp⟩ := ty_total hv t wt bt
    obtain ⟨ps,hs⟩ := tys_total hv ts ws bs
    simp [tys, hp, hs]
end

private def Usable (T : Decls) (Γ : Scope) (a : Ty) :=
  T.wfTy a ∧ Bound Γ a.vars

mutual
private theorem arg_ok (T : Decls) (Γ : Scope) (i : TySubst) (x : String) :
    ∀ a : Ty, Usable T Γ (a.subst i) → x ∈ a.vars → Usable T Γ (Ty.lookup i x)
  | .bool, _, hx => by simp [Ty.vars] at hx
  | .var y, h, hx => by simp [Ty.vars] at hx; subst y; exact h
  | .fn a b, ⟨h,g⟩, hx => by
    obtain ⟨l,r⟩ := Decls.wfTy_fn.mp h
    obtain ⟨p,q⟩ := bound_append.mp g
    rcases List.mem_append.mp hx with ha | hb
    · exact arg_ok T Γ i x a ⟨l,p⟩ ha
    · exact arg_ok T Γ i x b ⟨r,q⟩ hb
  | .app c ts, ⟨h,g⟩, hx => by
    simp only [Ty.subst, Decls.wfTy, Bool.and_eq_true] at h
    exact args_ok T Γ i x ts h.2 g hx
private theorem args_ok (T : Decls) (Γ : Scope) (i : TySubst) (x : String) :
    ∀ ts, T.wfTyList (Ty.substList i ts) → Bound Γ (Ty.varsList (Ty.substList i ts)) →
      x ∈ Ty.varsList ts → Usable T Γ (Ty.lookup i x)
  | [], _, _, hx => by simp [Ty.varsList] at hx
  | a :: ts, h, g, hx => by
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨p,q⟩ := bound_append.mp g
    rcases List.mem_append.mp hx with ha | hb
    · exact arg_ok T Γ i x a ⟨l,p⟩ ha
    · exact args_ok T Γ i x ts r q hb
end

private theorem all_args_ok {T : Decls} {ts : List Ty}
    (h : ∀ t ∈ ts, Usable T Γ t) : T.wfTyList ts ∧ Bound Γ (Ty.varsList ts) := by
  induction ts with
  | nil => simp [Decls.wfTyList, Ty.varsList, Bound]
  | cons a ts ih =>
    obtain ⟨ha,ba⟩ := h a (.head _)
    obtain ⟨ht,bt⟩ := ih (fun y hy => h y (.tail _ hy))
    exact ⟨Bool.and_eq_true_iff.mpr ⟨ha,ht⟩, bound_append.mpr ⟨ba,bt⟩⟩

private theorem constant_total (hv : Covers v) {c : String} {a : Ty}
    (ok : Usable v.theory.decls Γ a)
    (inst : ∃ σ i, (c,σ) ∈ v.theory.decls.tmConsts ∧ σ.subst i = a) :
    ∃ e, constant v Γ c a = some e := by
  obtain ⟨σ,i,mem,rfl⟩ := inst
  by_cases he : c = "="
  · subst c
    have eq := v.theory.wf.tmConst_unique mem (Decls.eq_mem_tmConsts _)
    subst σ
    have h := arg_ok _ Γ i "A" _ ok (by simp [Ty.vars])
    obtain ⟨⟨A,ne⟩,ha⟩ := ty_total hv _ h.1 h.2
    simp [constant, Ty.subst, ha, guard, pure]
  obtain ⟨m,hm⟩ := hv.consts c σ he mem
  obtain ⟨j,hj⟩ := matchConst_complete (T := v.theory) mem i
  have hj' : σ.subst j.val = σ.subst i := by
    obtain ⟨τ,hτ,e⟩ := j.property
    have eτ := v.theory.wf.tmConst_unique mem hτ
    subst τ; exact e
  have hu : ∀ t ∈ (sortedVars σ).map (Ty.lookup j.val), Usable v.theory.decls Γ t := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    apply arg_ok _ Γ j.val x σ (hj'.symm ▸ ok)
    exact mem_sortedVars.mp (by rwa [foldrVars_eq])
  obtain ⟨hw,hb⟩ := all_args_ok hu
  obtain ⟨ps,hps⟩ := tys_total hv _ hw hb
  simp [constant, he, hm, (v.theory.consts_spec _ _).mpr mem, hj, hps]

private def InScope (Γ : Scope) (t : Term) : Prop :=
  Bound Γ t.tyvars ∧ ∀ x a, (x,a) ∈ t.frees → Slot.term x a ∈ Γ

private theorem InScope.weaken {t : Term} (h : InScope Γ t) (s : Slot) : InScope (s :: Γ) t :=
  ⟨h.1.cons s, fun x a hx => .tail _ (h.2 x a hx)⟩

private theorem emit_total (hv : Covers v) {a : Ty} (p : Code v.theory.decls a)
    (h : InScope Γ p.erase) : ∃ e, emit v p Γ = some e := by
  induction p generalizing Γ with
  | var x a _ =>
    obtain ⟨k,hk⟩ := lookup_complete (h.2 x a (by simp [Code.erase,Term.frees]))
    simp [emit,hk]
  | con c a ok hi => exact constant_total hv ⟨ok,h.1⟩ hi
  | app f t ihf iht =>
    obtain ⟨l,r⟩ := bound_append.mp h.1
    obtain ⟨F,hF⟩ := ihf ⟨l,fun x a hx => h.2 x a (List.mem_append_left _ hx)⟩
    obtain ⟨X,hX⟩ := iht ⟨r,fun x a hx => h.2 x a (List.mem_append_right _ hx)⟩
    simp [emit,hF,hX]
  | lam x a ok t ih =>
    obtain ⟨l,r⟩ := bound_append.mp h.1
    obtain ⟨⟨A,i⟩,ha⟩ := ty_total hv a ok l
    have hb : InScope (.term x a :: Γ) t.erase := by
      refine ⟨r.cons _, ?_⟩
      intro y b hy
      by_cases eq : (y,b) = (x,a)
      · cases eq; exact .head _
      exact .tail _ (h.2 y b (List.mem_filter.mpr ⟨hy,decide_eq_true eq⟩))
    obtain ⟨B,hB⟩ := ih hb
    simp [emit,ha,hB]

private theorem premises_total (hv : Covers v) (p : Code v.theory.decls .bool)
    (hs : List (Code v.theory.decls .bool)) (hp : InScope Γ p.erase)
    (hh : ∀ h ∈ hs, InScope Γ h.erase) : ∃ e, premises v p hs Γ = some e := by
  induction hs generalizing Γ with
  | nil => exact emit_total hv p hp
  | cons h hs ih =>
    obtain ⟨H,hH⟩ := emit_total hv h (hh h (.head _))
    obtain ⟨B,hB⟩ := ih (hp.weaken .hyp) (fun t ht => (hh t (.tail _ ht)).weaken _)
    simp [premises,hH,hB]

private theorem free_type {T : Decls} {t : Term} (w : T.WT t) (b : Bound Γ t.tyvars)
    {x : String} {a : Ty} (h : (x,a) ∈ t.frees) : Usable T Γ a := by
  induction t with
  | var y d =>
    simp [Term.frees] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨w.wfTy,b⟩
  | const => simp [Term.frees] at h
  | comb f t ihf iht =>
    obtain ⟨l,r⟩ := bound_append.mp b
    exact (List.mem_append.mp h).elim (ihf w.of_comb.1 l) (iht w.of_comb.2.1 r)
  | abs y d t ih => exact ih w.of_abs.2 (bound_append.mp b).2 (List.mem_filter.mp h).1

private theorem slots_mem {x : String} {xs : List String} (h : x ∈ xs) :
    Slot.type x ∈ slots xs ∧ Slot.inst x ∈ slots xs := by
  have gen (Γ : Scope) (ys : List String)
      (hx : x ∈ ys ∨ Slot.type x ∈ Γ ∧ Slot.inst x ∈ Γ) :
      let Δ := ys.foldl (fun s y => Slot.inst y :: Slot.type y :: s) Γ
      Slot.type x ∈ Δ ∧ Slot.inst x ∈ Δ := by
    induction ys generalizing Γ with
    | nil => simpa using hx
    | cons y ys ih =>
      apply ih
      simp only [List.mem_cons] at hx ⊢
      grind
  exact gen [] xs (.inl h)

private theorem bind_total (hv : Covers v) (xs : List (String × Ty))
    (body : Scope → Option Lean.Expr)
    (hw : ∀ xa ∈ xs, Usable v.theory.decls Γ xa.2)
    (hb : ∀ Δ : Scope, (∀ s ∈ Γ, s ∈ Δ) →
      (∀ x a, (x,a) ∈ xs → Slot.term x a ∈ Δ) → ∃ e, body Δ = some e) :
    ∃ e, bindTerms v body xs Γ = some e := by
  induction xs generalizing Γ with
  | nil => exact hb Γ (fun _ h => h) (by simp)
  | cons xa xs ih =>
    obtain ⟨x,a⟩ := xa
    obtain ⟨wa,ba⟩ := hw (x,a) (.head _)
    obtain ⟨⟨A,i⟩,ha⟩ := ty_total hv a wa ba
    have hw' : ∀ ya ∈ xs, Usable v.theory.decls (.term x a :: Γ) ya.2 :=
      fun ya hy => ⟨(hw ya (.tail _ hy)).1, (hw ya (.tail _ hy)).2.cons _⟩
    obtain ⟨B,hB⟩ := ih hw' (by
      intro Δ inc all
      apply hb Δ (fun s hs => inc s (.tail _ hs))
      intro y b hy
      rcases List.mem_cons.mp hy with e | h
      · cases e; exact inc _ (.head _)
      exact all y b h)
    simp [bindTerms,ha,hB]

/-- Every type-correct HOL theorem over a covered vocabulary has a compiled
    sequent. The proof works for open terms, open types and hypotheses. -/
theorem compile_total {maps : Maps} (th : Thm) (hv : Covers ⟨th.thy,maps⟩) :
    ∃ e, compile maps th = some e := by
  let Γ := slots (typeNames th)
  have types : ∀ t ∈ th.concl :: th.hyps, Bound Γ t.tyvars := by
    intro t ht x hx
    apply slots_mem
    have hx' : x ∈ (th.concl :: th.hyps).flatMap Term.tyvars := List.mem_flatMap.mpr ⟨t,ht,hx⟩
    unfold typeNames
    generalize (th.concl :: th.hyps).flatMap Term.tyvars = l at *
    induction l with
    | nil => contradiction
    | cons y ys ih => exact mem_insertName.mpr ((List.mem_cons.mp hx').imp_right ih)
  have terms (xa : String × Ty) : xa ∈ freeNames th ↔
      ∃ t ∈ th.concl :: th.hyps, xa ∈ t.frees := by
    simp only [freeNames, List.mem_mergeSort, List.mem_eraseDups, List.mem_flatMap]
  have hw : ∀ xa ∈ freeNames th, Usable th.thy.decls Γ xa.2 := by
    rintro ⟨x,a⟩ hx
    obtain ⟨t,ht,h⟩ := (terms _).mp hx
    have wt : th.thy.decls.WT t := by
      rcases List.mem_cons.mp ht with rfl | h'
      · exact th.concl_wt.1
      · exact (th.hyps_wt _ h').1
    exact free_type wt (types t ht) h
  have hem : (conclusion th).erase = th.concl := erase_encode (CTerm.ofConcl th)
  obtain ⟨B,hB⟩ := bind_total hv (freeNames th)
    (premises ⟨th.thy,maps⟩ (conclusion th) (assumptions th)) hw (by
      intro Δ inc all
      have sc : ∀ t ∈ th.concl :: th.hyps, InScope Δ t := by
        intro t ht
        refine ⟨fun x hx => ⟨inc _ (types t ht x hx).1,inc _ (types t ht x hx).2⟩, ?_⟩
        exact fun x a h => all x a ((terms _).mpr ⟨t,ht,h⟩)
      apply premises_total hv
      · rw [hem]; exact sc _ (.head _)
      · intro h hh
        apply sc
        apply List.mem_cons_of_mem
        rw [← erase_assumptions th]
        exact List.mem_map_of_mem hh)
  exact ⟨bindTypes (typeNames th) B, by simp [compile, Γ] at hB ⊢; simp [hB]⟩

theorem compile_total_correct {maps : Maps} (th : Thm) (hv : Covers ⟨th.thy,maps⟩) :
    ∃ e, compile maps th = some e ∧ Represents maps th e ∧
      ∀ M, Model th.thy.decls M → ∀ δ, Universally ⟨th.thy,maps⟩ M [] δ e := by
  obtain ⟨e,he⟩ := compile_total th hv
  exact ⟨e,he,compile_correct he,fun _ hm => (compile_correct he).satisfies hm⟩

end HOL.Export.Statement

namespace HOL.Export.Statement
open Lean

/-- The proof candidate is not used to decide whether the input can be
    represented. This covers exactly the Raw and publish calls in the exporter. -/
theorem generate_total {maps : Maps} (th : Thm) (hv : Covers ⟨th.thy,maps⟩)
    (name : Name) (proof target eqProof : Expr) :
    ∃ (s : {s : Expr // Represents maps th s}), checked maps th = some s ∧
      let raw : Raw th := ⟨maps, name ++ `raw, s.val, s.property⟩
      Protocol maps th (name ++ `raw) name (raw.declaration proof)
        (publish raw name target eqProof).1 (publish raw name target eqProof).2 := by
  obtain ⟨e, he⟩ := compile_total th hv
  unfold checked
  split
  · rename_i t ht
    let r : Raw th := ⟨maps,name ++ `raw,t,compile_correct ht⟩
    exact ⟨_, rfl, publish_correct r name proof target eqProof⟩
  · simp_all

theorem standard_total {maps : Maps} (th : Thm) (hv : Covers ⟨th.thy,maps⟩)
    (std : th.thy.decls.standard = true) :
    ∃ e M, compile maps th = some e ∧ Represents maps th e ∧
      Model th.thy.decls M ∧ ∀ δ, Universally ⟨th.thy,maps⟩ M [] δ e := by
  obtain ⟨M,hM⟩ := standard_has_model th.thy.wf std
  obtain ⟨e,he,hr,hu⟩ := compile_total_correct th hv
  exact ⟨e,M,he,hr,hM,hu M hM⟩

/-- The direct dependencies of an actual stored reference, after graph
    construction. No totality of an external lookup function is presumed. -/
theorem stored_dependency (key : String) :
    storedNames (linearize (.stored key)) = [key] := by
  unfold linearize
  rw [(annotateFast _).property]
  simp [annotate, HPrf.leaf, linearize.go, indexOf?, HPrf.hash, HPrf.prf,
    HPrf.premises, storedNames]

/-- Even a theorem over the initial theory can lack replay data. -/
theorem missing_dependency (key : String) :
    ∃ th : Thm, th.thy = Theory.initial ∧ th.hyps = [] ∧
      key ∈ storedNames (linearize th.prf) ∧
      (fun _ : String => (none : Option Thm)) key = none := by
  let r := Thm.refl Theory.initial (.var "x" .bool) .bool ⟨.var _ rfl,rfl⟩
  refine ⟨r.store key, rfl, rfl, ?_, rfl⟩
  change key ∈ storedNames (linearize (.stored key))
  rw [stored_dependency]; exact .head _

namespace Counterexample

/-- A user axiom accepted in an arbitrary, nonstandard HOL theory. -/
def proposition : HOL.Term := .var "p" .bool
def theory : Theory := Theory.initial.extend (.newAxiom proposition)
  (show Decls.WT [] proposition ∧ proposition.typeOf = .bool from ⟨.var _ rfl,rfl⟩)

def universal : Thm where
  thy := theory
  hyps := []
  concl := proposition
  prf := .ax proposition
  valid := .ax (by simp [theory, Theory.extend, Theory.initial, Decls.axioms, Decl.axioms])

theorem input_accepted : HOL.Kernel.newAxiom Theory.initial proposition = .ok (theory, universal) := by
  rfl

theorem covered (maps : Maps) : Covers ⟨universal.thy, maps⟩ := by
  constructor
  · simp [universal, theory, Theory.extend, Theory.initial, Decls.tyConsts, Decl.tyConsts]
  · intro c σ hc h
    simp [universal, theory, Theory.extend, Theory.initial, Decls.tmConsts, Decl.tmConsts, hc] at h

theorem actual_statement (maps : Maps) : compile maps universal =
    some (.forallE `p (.sort 0) (.bvar 0) .default) := by
  have hc : Embedding.conclusion universal = .var "p" .bool rfl := rfl
  have hf : freeNames universal = [("p", .bool)] := by
    simp [freeNames, universal, proposition, Term.frees, List.eraseDups_cons]
  rw [compile, hf, hc]
  have ht : typeNames universal = [] := rfl
  have hh : assumptions universal = [] := rfl
  rw [ht, hh]
  simp [bindTerms, premises, emit, lookup, ty, bindTypes, pure]

theorem no_proof : ¬ (∀ p : Prop, p) := fun h => h False

theorem no_model : ¬ ∃ M, Model universal.thy.decls M := by
  rintro ⟨M,hM⟩
  let δ : TyVal := fun _ => HolType.prop
  let ρ : Val M.ty δ := fun _ a => match a with
    | .bool => False
    | .var _ => False
    | .fn a b => (Ty.fn a b |>.den M.ty δ).default
    | .app c ts => (Ty.app c ts |>.den M.ty δ).default
  have h := universal.sound' hM δ ρ (by simp [universal])
  exact h

end Counterexample
end HOL.Export.Statement

namespace HOL.Export.Statement
open Lean

/-- The actual three kernel declarations agree at a fixed raw statement.
    This predicate mentions no executable HOL translation or validation. -/
def Agreement (env : Environment) (n : Name) (raw : Expr) : Prop :=
  ∃ info : TheoremVal, env.toKernelEnv.find? n = some (.thmInfo info) ∧
    HasTheorem env (n ++ `raw) raw ∧
    HasTheorem env (n ++ `correspondence)
      (mkApp3 (.const ``Eq [1]) (.sort 0) raw info.type) ∧ HasTheorem env n info.type

theorem validated_iff {env : Environment} {th : Thm} {n : Name} {raw : Expr}
    (hc : compile (mapExt.getState env) th = some raw) :
    (validated env th n).isSome = true ↔ Agreement env n raw := by
  have eq : (validated env th n).isSome = (validate env (mapExt.getState env) th n).isSome := by
    unfold validated
    split <;> simp_all
  rw [eq]
  unfold validate Agreement
  cases hn : env.toKernelEnv.find? n with
  | none => simp [hc]
  | some ci =>
    cases ci <;> simp [hc,guard, pure, failure, ← hasTheorem_iff]
    split <;> simp_all
    split <;> simp_all
    split <;> simp_all

/-- No successful run is assumed. A covered vocabulary determines the raw
    statement and the checker accepts exactly when all three declarations
    match in the supplied environment. -/
theorem verification_total (env : Environment) (th : Thm) (n : Name)
    (hv : Covers ⟨th.thy, mapExt.getState env⟩) :
    ∃ raw, compile (mapExt.getState env) th = some raw ∧
      Represents (mapExt.getState env) th raw ∧
      (∀ M, Model th.thy.decls M → ∀ δ,
        Universally ⟨th.thy, mapExt.getState env⟩ M [] δ raw) ∧
      ((validated env th n).isSome = true ↔ Agreement env n raw) := by
  obtain ⟨raw, hc, hr, hs⟩ := compile_total_correct th hv
  exact ⟨raw, hc, hr, hs, validated_iff hc⟩

/-- Any truth predicate on Lean expressions interpreting the closed sentence
    ∀ p : Prop, p correctly refutes unconditional success with sound proofs.
    This needs no consistency axiom or formal model of the full Lean kernel. -/
theorem no_unconditional_export (maps : Maps) (truth : Expr → Prop)
    (reads : truth (.forallE `p (.sort 0) (.bvar 0) .default) ↔ ∀ p : Prop, p) :
    ¬ ∀ th : Thm, Covers ⟨th.thy, maps⟩ →
      ∃ raw, compile maps th = some raw ∧ truth raw := by
  intro total
  obtain ⟨raw,hc,ht⟩ := total Counterexample.universal (Counterexample.covered maps)
  rw [Counterexample.actual_statement] at hc
  cases hc
  exact Counterexample.no_proof (reads.mp ht)

end HOL.Export.Statement
