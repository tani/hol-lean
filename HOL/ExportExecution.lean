import HOL.ExportFaithful

/- Operational lemmas for the actual MetaM programs. We apply the reader
   layers to their real references. Each bind threads the ST world, including
   across calls to the kernel. No equations for foreign primitives are added. -/
namespace HOL.Export.Execution
open Lean Statement

abbrev World := ST.Internal.Void IO.RealWorld

structure Frame where
  metaCtx : Meta.Context
  metaRef : ST.Ref IO.RealWorld Meta.State
  core : Core.Context
  coreRef : ST.Ref IO.RealWorld Core.State

variable {α β : Type} {k : Frame} {w u z : World}

def run (k : Frame) (x : MetaM α) (w : World) : EST.Out Exception IO.RealWorld α :=
  x k.metaCtx k.metaRef k.core k.coreRef w

def Runs (k : Frame) (w : World) (x : MetaM α) (a : α) (u : World) : Prop :=
  run k x w = .ok a u

theorem Runs.bind {x : MetaM α} {a : α} {f : α → MetaM β} {b : β}
    (h : Runs k w x a u) (hf : Runs k u (f a) b z) :
    Runs k w (x >>= f) b z := by
  unfold Runs
  change EST.bind (run k x) (fun v => run k (f v)) w = .ok b z
  unfold EST.bind
  rw [show run k x w = .ok a u from h]
  exact hf

theorem Runs.pure (a : α) : Runs k w (pure a) a w := rfl

theorem Runs.catch {x : MetaM α} {a : α} (h : Runs k w x a u)
    (handler : Exception → MetaM α) : Runs k w (tryCatch x handler) a u := by
  unfold Runs
  conv => lhs; whnf
  unfold Runs run at h
  rw [h]

theorem runs_getEnv (k : Frame) (w : World) :
    ∃ env u, Runs k w getEnv env u := by
  let s : ST IO.RealWorld Core.State := k.coreRef.get
  exact ⟨(s w).1.env,(s w).2,rfl⟩

def options (f : Options → Options) : MetaM Core.Context :=
  withOptions f (readThe Core.Context)

theorem options_bind (k : Frame) (f : Options → Options) (x : MetaM α) (w : World) :
    run k (withOptions f x) w =
      match run k (options f) w with
      | .ok c s => run {k with core := c} x s
      | .error e s => .error e s := by
  conv => lhs; whnf
  conv in run k (options f) w => whnf
  generalize (if k.core.isRecordingDeps = true then _ else f) = opt
  cases h : (Kernel.isDiagnosticsEnabled (ST.Prim.Ref.get k.coreRef w).val.env !=
             (OptionFlags.ofOptions (opt k.core.options)).diag) <;> rfl

/-- The reader context and world after Lean has updated the option flags.
    This accounts for the diagnostics branch of Core.withOptionsUnrestricted. -/
def enter (k : Frame) (f : Options → Options) (w : World) : Frame × World :=
  match run k (options f) w with
  | .ok c s => ({k with core := c},s)
  | .error _ _ => (k,w)

theorem options_total (k : Frame) (f : Options → Options) (w : World) :
    ∃ c u, Runs k w (options f) c u := by
  unfold Runs
  conv in run k (options f) w => whnf
  generalize (if k.core.isRecordingDeps = true then _ else f) = opt
  cases h : (Kernel.isDiagnosticsEnabled (ST.Prim.Ref.get k.coreRef w).val.env !=
             (OptionFlags.ofOptions (opt k.core.options)).diag) <;> exact ⟨_,_,rfl⟩

theorem runs_options (f : Options → Options) {x : MetaM α} {a : α}
    (h : Runs (enter k f w).1 (enter k f w).2 x a z) :
    Runs k w (withOptions f x) a z := by
  obtain ⟨c,s,hs⟩ := options_total k f w
  unfold Runs at *
  rw [options_bind,hs]
  unfold enter at h
  rw [hs] at h
  exact h

def current (k : Frame) (w : World) := ST.Prim.Ref.get k.coreRef w

def checkedFrame (k : Frame) (w : World) :=
  enter k (fun o => Lean.debug.skipKernelTC.set o false) (current k w).state

theorem runs_restore {x : MetaM α} {a : α}
    (h : Runs (checkedFrame k w).1 (checkedFrame k w).2 x a z) :
    Runs k w (restoringEnv x) a z := by
  unfold restoringEnv
  have he : Runs k w getEnv (current k w).val.env (current k w).state := rfl
  apply Runs.bind he
  apply Runs.catch
  exact runs_options _ h

structure LocalFrame where
  parent : Frame
  context : HOL.Export.Context
  ref : ST.Ref IO.RealWorld HOL.Export.State

def RunsT (r : LocalFrame) (w : World) (x : TransM α) (a : α) (z : World) : Prop :=
  Runs r.parent w (x r.context r.ref) a z

variable {r : LocalFrame}

theorem RunsT.bind {x : TransM α} {a : α} {f : α → TransM β} {b : β}
    (h : RunsT r w x a u) (hf : RunsT r u (f a) b z) :
    RunsT r w (x >>= f) b z :=
  Runs.bind (f := fun a => f a r.context r.ref) h hf

theorem RunsT.pure (a : α) : RunsT r w (pure a) a w := rfl

def unlimited (c : Core.Context) : Core.Context := {c with maxHeartbeats := 0}

def init (k : Frame) (w : World) (T : Theory) (store witness : String → Option Thm)
    (name : Name) : LocalFrame × World :=
  let pair := enter k (fun o => maxHeartbeats.set o 0) w
  let k' := pair.1
  let u := pair.2
  let s := ST.Prim.mkRef (σ := IO.RealWorld) ({auxPrefix := name} : HOL.Export.State) u
  (⟨{k' with core := unlimited k'.core},mkContext' T store witness,s.val⟩,s.state)

def leave (r : LocalFrame) (z : World) := (ST.Prim.Ref.get r.ref z).state

theorem runs_trans {T : Theory} {store witness : String → Option Thm} {name : Name}
    {x : TransM α} {a : α}
    (h : RunsT (init k w T store witness name).1 (init k w T store witness name).2 x a z) :
    Runs k w (runTrans T store witness name x) a (leave (init k w T store witness name).1 z) := by
  unfold runTrans
  apply runs_options
  let fr := (init k w T store witness name).1
  let st := (init k w T store witness name).2
  let state := ST.Prim.Ref.get fr.ref z
  change Runs fr.parent _ ((x.run fr.context).run' ({auxPrefix := name} : HOL.Export.State)) a _
  unfold StateRefT'.run'
  refine Runs.bind (a := (a,state.val)) (u := state.state) ?_ (by rfl)
  unfold StateRefT'.run
  refine Runs.bind (a := fr.ref) (u := st) (by rfl) ?_
  refine Runs.bind h ?_
  refine Runs.bind (a := state.val) (u := state.state) (by rfl) (by rfl)

/-- Observation at a program point, before the next effect. -/
def env (k : Frame) (w : World) := (current k w).val.env

/-- A local postcondition for adding one theorem. It fixes both the body and
    the type of the new declaration, and retains older kernel entries. -/
structure Insert (before after : Environment) (d : Declaration) : Prop where
  put : ∀ t, d = .thmDecl t → after.toKernelEnv.find? t.name = some (.thmInfo t)
  keep : ∀ n i, before.toKernelEnv.find? n = some i → after.toKernelEnv.find? n = some i
  maps : mapExt.getState after = mapExt.getState before

/-- Interface to the opaque kernel operations on an existing, monomorphic
    theorem. No HOL-specific assumptions about conversion occur here. -/
def Readback (E : Environment) : Prop :=
  ∀ n t, E.toKernelEnv.find? n = some (.thmInfo t) → t.levelParams = [] →
    Lean.Kernel.check E {} (.const n []) = .ok t.type ∧
    Lean.Kernel.isDefEq E {} t.type t.type = .ok true

private theorem readback {E : Environment} {n : Name} {t : TheoremVal}
    (law : Readback E) (h : E.toKernelEnv.find? n = some (.thmInfo t))
    (l : t.levelParams = []) : hasTheorem E n t.type = true :=
  (hasTheorem_iff ..).mpr ⟨t,h,l,t.type,law n t h l⟩

/-- A successfully inserted raw theorem together with its source equation.
    This says nothing about the bridge or the public declaration. -/
structure RawReady {th : Thm} (raw : Raw th) (n : Name) (E : Environment) : Prop where
  name : raw.name = n ++ `raw
  compiled : compile (mapExt.getState E) th = some raw.type
  saved : ∃ t : TheoremVal, E.toKernelEnv.find? raw.name = some (.thmInfo t) ∧
    t.levelParams = [] ∧ t.type = raw.type

theorem raw_insert {th : Thm} {raw : Raw th} {n : Name} {E F : Environment} {proof : Expr}
    (hn : raw.name = n ++ `raw) (hc : compile (mapExt.getState E) th = some raw.type)
    (step : Insert E F (raw.declaration proof)) : RawReady raw n F := by
  refine ⟨hn,by rwa [step.maps],?_⟩
  exact ⟨_,step.put _ rfl,rfl,rfl⟩

/-- Acceptance is derived from the three local effects, not required as
    part of the input. No assumption about the internals of simp is needed. -/
theorem registration {th : Thm} {raw : Raw th} {n : Name} {E F G : Environment}
    {target eqp : Expr} (ready : RawReady raw n E)
    (bridge : Insert E F (publish raw n target eqp).1)
    (publicDecl : Insert F G (publish raw n target eqp).2) (law : Readback G) :
    ∃ r, validated G th n = some r ∧ r.env = G ∧ r.target = target := by
  obtain ⟨t,ht,hl,he⟩ := ready.saved
  have rt := readback law (publicDecl.keep _ _ (bridge.keep _ _ ht)) hl
  rw [ready.name,he] at rt
  have bt := readback law (publicDecl.keep _ _ (bridge.put _ rfl)) rfl
  have pt := readback law (publicDecl.put _ rfl) rfl
  have hc : compile (mapExt.getState G) th = some raw.type := by
    rw [publicDecl.maps,bridge.maps,ready.compiled]
  have ok : validate G (mapExt.getState G) th n = some target := by
    have hp := publicDecl.put _ rfl
    simp [validate,hc,hp,rt,bt,pt,guard]
  unfold validated
  split
  · rename_i s h
    rw [ok] at h
    exact ⟨_,rfl,rfl,(Option.some.inj h).symm⟩
  · rename_i h; rw [ok] at h; contradiction

/-- A single interaction with Lean's declaration API. -/
structure Added (k : Frame) (w : World) (d : Declaration) (u : World) : Prop where
  call : Runs k w (liftM (addDecl d)) () u
  change : Insert (env k w) (env k u) d

/-- Operational postcondition for the real exportNative program, starting
    from individual calls to the presentation engine and declaration API. -/
theorem runs_native {th : Thm} {raw : Raw th} {n : Name} {s eqp : Expr} {v : World}
    (hp : Runs k w (publicStatement raw.type) (s,eqp) u)
    (ready : RawReady raw n (env k u))
    (hb : Added k u (publish raw n (fixBinders s) eqp).1 v)
    (hn : Added k v (publish raw n (fixBinders s) eqp).2 z)
    (law : Readback (env k z)) :
    ∃ receipt, Runs k w (exportNative raw n) receipt (current k z).state ∧
      receipt.env = env k z ∧ receipt.target = fixBinders s := by
  obtain ⟨receipt,h,he,ht⟩ := registration ready hb.change hn.change law
  refine ⟨receipt,?_,he,ht⟩
  unfold exportNative
  apply Runs.bind hp
  apply Runs.bind hb.call
  apply Runs.bind hn.call
  have get : Runs k z getEnv (env k z) (current k z).state := rfl
  apply Runs.bind get
  simp only [h]
  exact Runs.pure _

private theorem array_guard {m : Type → Type} [Monad m]
    (yield : ∀ f : ForInStep PUnit → m PUnit, (pure (ForInStep.yield PUnit.unit) >>= f) = f (.yield PUnit.unit))
    (xs : Array α) (f : α → PUnit → m (ForInStep PUnit))
    (pass : ∀ a ∈ xs, f a PUnit.unit = pure (.yield PUnit.unit)) :
    forIn xs PUnit.unit f = pure PUnit.unit := by
  suffices ∀ i (hi : i ≤ xs.size),
      Array.forIn'.loop xs (fun a _ => f a) i hi PUnit.unit = pure PUnit.unit from this _ (Nat.le_refl _)
  intro i
  induction i with
  | zero => intro hi; rw [Array.forIn'.loop.eq_1]
  | succ i ih =>
    intro hi
    rw [Array.forIn'.loop.eq_2]
    dsimp only
    rw [pass _ (Array.getElem_mem (by omega))]
    rw [yield]
    exact ih (by omega)

/-- Left-to-right evaluation of an effectful traversal, with no short cut
    and with an explicit intermediate world at each element. -/
inductive Scan (r : LocalFrame) (step : β → α → TransM β) :
    List α → β → World → β → World → Prop where
  | nil {b w} : Scan r step [] b w b w
  | cons {a as' b b' b'' w u z} : RunsT r w (step b a) b' u →
      Scan r step as' b' u b'' z → Scan r step (a::as') b w b'' z

theorem Scan.runs {step : β → α → TransM β} {xs : List α} {b b' : β}
    (h : Scan r step xs b w b' z) :
    RunsT r w (forIn xs b fun a v => do pure (.yield (← step v a))) b' z := by
  induction h with
  | nil => exact RunsT.pure _
  | cons hx _ ih =>
    rw [List.forIn_cons]
    exact RunsT.bind (RunsT.bind hx (RunsT.pure _)) ih

/-- Simulate allocation in source order. In particular a type parameter
    cannot disappear merely because a type template ignores its argument. -/
inductive TypeParams (r : LocalFrame) :
    List String → World → List (Expr × Expr) → World → Prop where
  | nil {w : World} : TypeParams r [] w [] w
  | cons {a as' t i ps} {w u z : World} : RunsT r w (tyVar a) (t,i) u → TypeParams r as' u ps z →
    TypeParams r (a::as') w ((t,i)::ps) z

inductive TermParams (r : LocalFrame) :
    List (String × Ty) → World → List Expr → World → Prop where
  | nil {w : World} : TermParams r [] w [] w
  | cons {v : String × Ty} {vs e es} {w u z : World} : RunsT r w (trTm [] (.var v.1 v.2)) e u → TermParams r vs u es z →
    TermParams r (v::vs) w (e::es) z

theorem TypeParams.runs {as' ps} (h : TypeParams r as' w ps z) (xs : Array Expr) :
    RunsT r w (forIn as' xs fun a acc => do
      let (t,i) ← tyVar a
      pure (.yield ((acc.push t).push i))) (ps.foldl (fun acc p => (acc.push p.1).push p.2) xs) z := by
  induction h generalizing xs with
  | nil => rfl
  | cons step _ ih =>
    rw [List.forIn_cons,List.foldl_cons]
    refine RunsT.bind (a := .yield _) ?_ (ih _)
    apply RunsT.bind step
    rfl

theorem TermParams.runs {vs es} (h : TermParams r vs w es z) (xs : Array Expr) :
    RunsT r w (forIn vs xs fun v acc => do pure (.yield (acc.push (← trTm [] (.var v.1 v.2)))))
      (es.foldl Array.push xs) z := by
  induction h generalizing xs with
  | nil => rfl
  | cons step _ ih =>
    rw [List.forIn_cons,List.foldl_cons]
    refine RunsT.bind (a := .yield _) ?_ (ih _)
    apply RunsT.bind step
    rfl

def binders (ps : List Pair) (es : List Expr) (hyps : List Expr) :=
  es.foldl Array.push (args ps) ++ hyps.toArray

theorem runs_binders {th : Thm} {ps es}
    (ht : TypeParams r (typeNames th) w ps u) (he : TermParams r (freeNames th) u es z)
    (hyps : List Expr) :
    RunsT r w (sourceBinders th hyps) (binders ps es hyps) z := by
  unfold sourceBinders
  apply RunsT.bind (ht.runs #[])
  apply RunsT.bind (he.runs (args ps))
  rfl

theorem binder_count {th : Thm} {ps es}
    (ht : TypeParams r (typeNames th) w ps u) (he : TermParams r (freeNames th) u es z)
    (hyps : List Expr) :
    (binders ps es hyps).size =
      2 * (typeNames th).length + (freeNames th).length + hyps.length := by
  have sizeT {ts w ps u} (h : TypeParams r ts w ps u) (xs : Array Expr) :
      (ps.foldl (fun acc p => (acc.push p.1).push p.2) xs).size = xs.size + 2 * ts.length := by
    induction h generalizing xs with
    | nil => simp
    | cons _ _ ih => simp only [List.foldl_cons,ih,Array.size_push,List.length_cons]; omega
  have sizeE {vs w es u} (h : TermParams r vs w es u) (xs : Array Expr) :
      (es.foldl Array.push xs).size = xs.size + vs.length := by
    induction h generalizing xs with
    | nil => simp
    | cons _ _ ih => simp only [List.foldl_cons,ih,Array.size_push,List.length_cons]; omega
  simp only [binders,Array.size_append,sizeE he,args,sizeT ht,List.length_nil,Nat.zero_add,List.size_toArray]

def vocabulary (r : LocalFrame) (w : World) := mapExt.getState (env r.parent w)

/-- Local obligations for the native proof builder. In particular the proof
    may use only hypotheses from the sequent. The comparison with the
    independently compiled statement is an explicit obligation, as is kernel
    admission of the closed proof. No receipt or validation is assumed. -/
structure RawSteps (r : LocalFrame) (th : Thm) (name : Name) where
  res : Res
  concl : Expr
  hyps : List Expr
  used : Vars
  params : List Pair
  terms : List Expr
  statement : Expr
  closed : Expr
  proof : Expr
  w1 : World
  w2 : World
  w3 : World
  w4 : World
  w5 : World
  w7 : World
  w8 : World
  w9 : World
  w10 : World
  last : World
  conclusion : RunsT r w1 (trTm [] th.concl) concl w2
  same : (concl == res.concl) = true
  assumptions : RunsT r w2 (th.hyps.mapM (fun t => trTm [] t >>= hypVar)) hyps w3
  free : RunsT r w3 (collect {} res.proof) used w4
  discharged : ∀ h ∈ used.hyps, hyps.contains (.fvar h) = true
  typeParams : TypeParams r (typeNames th) w4 params w5
  termParams : TermParams r (freeNames th) w5 terms w7
  abstracted : RunsT r w7 (abstractVars true (binders params terms hyps) concl) statement w8
  agrees : ∀ e, compile (vocabulary r w8) th = some e → (statement == e) = true
  close : RunsT r (current r.parent w8).state (closeProof (binders params terms hyps) res.proof) closed w9
  lambda : RunsT r w9 (abstractVars false (binders params terms hyps) closed) proof w10
  stable : vocabulary r w10 = vocabulary r w8
  insertRaw : ∀ e (cert : Represents (vocabulary r w8) th e),
    compile (vocabulary r w8) th = some e →
    Added r.parent w10 ((Raw.mk (th := th) (vocabulary r w8) (name ++ `raw) e cert).declaration
      (ShareCommon.shareCommon' proof)) last

theorem runs_raw {th : Thm} {name : Name} (s : RawSteps r th name)
    (covered : Covers ⟨th.thy,vocabulary r s.w8⟩)
    (replay : RunsT r w (trPrf th.prf) s.res s.w1) :
    ∃ raw xs, RunsT r w (exportRaw th (name ++ `raw)) (raw,xs) s.last ∧
      RawReady raw name (env r.parent s.last) ∧ vocabulary r s.last = vocabulary r s.w8 := by
  obtain ⟨e,hc⟩ := compile_total th covered
  let raw : Raw th := ⟨vocabulary r s.w8,name ++ `raw,e,compile_correct hc⟩
  have hcheck : checked (vocabulary r s.w8) th = some ⟨e,raw.cert⟩ := by
    unfold checked
    split <;> simp_all <;> grind
  have inserted := s.insertRaw e raw.cert hc
  have read : RunsT r s.w8 (liftM getMaps) (vocabulary r s.w8) (current r.parent s.w8).state := rfl
  refine ⟨raw,binders s.params s.terms s.hyps,?_,raw_insert rfl ?_ inserted.change,inserted.change.maps.trans s.stable⟩
  · unfold exportRaw
    apply RunsT.bind replay
    apply RunsT.bind s.conclusion
    simp only [s.same,↓reduceIte]
    apply RunsT.bind s.assumptions
    apply RunsT.bind s.free
    rw [array_guard (by intros; rfl) _ _ (by intro a ha; simp only [s.discharged a ha,↓reduceIte])]
    apply RunsT.bind (RunsT.pure _)
    apply RunsT.bind (runs_binders s.typeParams s.termParams s.hyps)
    apply RunsT.bind s.abstracted
    apply RunsT.bind read
    simp only [hcheck,s.agrees e hc,↓reduceIte]
    apply RunsT.bind s.close
    apply RunsT.bind s.lambda
    apply RunsT.bind (show RunsT r s.w10 (liftM (addDecl
      (raw.declaration (ShareCommon.shareCommon' s.proof)))) () s.last from inserted.call)
    exact RunsT.pure _
  · change compile (vocabulary r s.w10) th = some e
    rwa [s.stable]

theorem runs_finally {x : MetaM α} {a : α} {y : MetaM Unit}
    (h : Runs k w x a u) (g : Runs k u y () z) : Runs k w (tryFinally x y) a z := by
  unfold Runs run at *
  conv => lhs; whnf
  conv in tryFinally' x _ _ _ _ _ _ => whnf
  rw [h]
  dsimp only
  rw [g]
  rfl

/-- The temporary declaration for the singleton audit. -/
def auditDecl (tmp n : Name) (ty : Expr) : Declaration :=
  .thmDecl {
    name := tmp, levelParams := [], type := .const ``True [],
    value := .app (.lam `h ty (.const ``True.intro []) .default) (.const n [])}

/-- Facts about the primitive operations used to inspect one published
    theorem. The check of every dependency is derived from membership in
    the allowlist. The scratch declaration need only survive until cleanup. -/
structure AuditSteps (k : Frame) (w : World) (n : Name) (z : World) where
  tmp : Name
  info : ConstantInfo
  axs : Array Name
  opened : World
  named : World
  inserted : World
  collected : World
  saved : env k (current k (current k w).state).state = env k w
  unlock : Runs k (current k (current k (current k w).state).state).state
    (setEnv (env k (current k w).state).unlockAsync) () opened
  fresh : Runs k opened (liftM (freshName (`HOL.Export ++ `_allTheorems))) tmp named
  lookup : (env k named).find? n = some info
  insert : Runs k (current k named).state (liftM (addDecl (auditDecl tmp n info.type))) () inserted
  collect : Runs k inserted (collectAxioms tmp) axs collected
  allowed : ∀ a ∈ axs, [``propext, ``Classical.choice, ``Quot.sound].contains a = true
  restore : Runs k collected (setEnv (env k w)) () z
  restored : env k z = env k w

private theorem observe (k : Frame) (w : World) :
    Runs k w getEnv (env k w) (current k w).state := rfl

theorem runs_audit {n : Name} (a : AuditSteps k w n z) :
    Runs k (current k w).state (checkAxioms [n]) () z ∧ env k z = env k w := by
  refine ⟨?_,a.restored⟩
  have chunks : checkAxioms.chunks [n] = [[n]] := by
    simp [checkAxioms.chunks,List.range_succ]
  have lookup : Runs k a.named (getConstInfo n) a.info (current k a.named).state := by
    unfold getConstInfo
    apply Runs.bind (observe k _)
    simp only [a.lookup]
    exact Runs.pure _
  unfold checkAxioms
  rw [chunks,List.forIn_cons]
  refine Runs.bind (a := PUnit.unit) (u := z) ?_ (by rfl)
  refine Runs.bind (a := ForInStep.yield PUnit.unit) (u := z) ?_ (by rfl)
  refine Runs.bind (a := ()) (u := z) ?_ (by rfl)
  unfold withoutModifyingEnv withEnv
  apply Runs.bind (observe k _)
  apply Runs.bind (observe k _)
  refine runs_finally (u := a.collected) ?_ (by rw [a.saved]; exact a.restore)
  apply Runs.bind a.unlock
  apply Runs.bind a.fresh
  rw [List.foldlM_cons]
  let value := Expr.app (.lam `h a.info.type (.const ``True.intro []) .default) (.const n [])
  refine Runs.bind (a := value) (u := (current k a.named).state) ?_ ?_
  · refine Runs.bind (u := (current k a.named).state) (a := value) ?_ ?_
    · apply Runs.bind lookup
      exact Runs.pure _
    · rfl
  apply Runs.bind a.insert
  apply Runs.bind a.collect
  rw [array_guard (by intros; rfl) _ _ (by intro x hx; simp only [a.allowed x hx,↓reduceIte])]
  rfl

/-- The simplifier is external to HOL. Its result can carry a conversion
    proof, or just signal definitional equality. -/
def Presentation (k : Frame) (w : World) (s target eqp : Expr) (z : World) : Prop :=
  ∃ t h i thms j finalThms start, Runs k w (clean s) (t,h) i ∧
    Runs k i (liftM nativeExt.getTheorems) thms j ∧
    Runs k j (liftM nativeFinalExt.getTheorems) finalThms start ∧
    if thms.lemmaNames.isEmpty && finalThms.lemmaNames.isEmpty then target = t ∧ eqp = h ∧ z = start
    else ∃ congr ctx procs first stats l m u mid, ∃ r : Meta.Simp.Result, ∃ v,
      Runs k start (liftM Meta.getSimpCongrTheorems) congr l ∧
      Runs k l (Meta.Simp.mkContext {failIfUnchanged := false} #[thms] congr) ctx m ∧
      Runs k m (liftM nativeProcs.getSimprocs) procs u ∧
      Runs k u (Meta.Simp.main t ctx (methods := Meta.Simp.mkDefaultMethodsCore #[procs]))
        (first,stats) mid ∧
      (if !finalThms.lemmaNames.isEmpty && (first.expr.find? fun e =>
          match e.getAppFn.constName? with
          | some n => finalThms.post.root.contains (.const n e.getAppNumArgs)
          | none => false).isSome then
        ∃ ctx' a second stats' b,
          Runs k mid (Meta.Simp.mkContext {failIfUnchanged := false} #[thms, finalThms] congr) ctx' a ∧
          Runs k a (Meta.Simp.main first.expr ctx' (methods := Meta.Simp.mkDefaultMethodsCore #[procs]))
            (second,stats') b ∧ Runs k b (first.mkEqTrans second) r v
       else r = first ∧ v = mid) ∧ target = r.expr ∧
      match r.proof? with
      | none => eqp = h ∧ z = v
      | some p => Runs k v (Meta.mkEqTrans h p) eqp z

theorem runs_presentation {s target eqp : Expr} (h : Presentation k w s target eqp z) :
    Runs k w (publicStatement s) (target,eqp) z := by
  obtain ⟨t,p,i,thms,j,finalThms,start,cleaned,read,readFinal,next⟩ := h
  unfold publicStatement
  apply Runs.bind cleaned
  apply Runs.bind read
  apply Runs.bind readFinal
  dsimp only
  split at next
  · rw [ite_eq_left (by assumption)]
    obtain ⟨rfl,rfl,rfl⟩ := next
    exact Runs.pure _
  rw [ite_eq_right (by assumption)]
  obtain ⟨congr,ctx,procs,first,stats,l,m,u,mid,r,v,cg,context,ps,run,finish,rfl,proof⟩ := next
  apply Runs.bind cg
  apply Runs.bind context
  apply Runs.bind ps
  apply Runs.bind run
  dsimp only
  split at finish
  all_goals
    first
    | rw [ite_eq_left (by assumption)]
      obtain ⟨ctx',a,second,stats',b,context',run',compose⟩ := finish
      apply Runs.bind context'
      apply Runs.bind run'
      apply Runs.bind compose
    | rw [ite_eq_right (by assumption)]
      obtain ⟨rfl,rfl⟩ := finish
      apply Runs.bind (Runs.pure _)
    try dsimp only
    cases hp : r.proof? with
    | some q =>
      rw [hp] at proof
      apply Runs.bind proof
      exact Runs.pure _
    | none =>
      rw [hp] at proof
      obtain ⟨rfl,rfl⟩ := proof
      rfl

/-- Effects between the raw insertion and the final audit. Presentation is
    allowed to change the proposition. It must preserve the current environment
    and supply a bridge that Lean accepts. -/
structure NativeSteps {th : Thm} (k : Frame) (w : World) (raw : Raw th) (n : Name) where
  target : Expr
  eqp : Expr
  shownAt : World
  bridgedAt : World
  publishedAt : World
  last : World
  present : Presentation k w raw.type target eqp shownAt
  stable : env k shownAt = env k w
  bridge : Added k shownAt (publish raw n (fixBinders target) eqp).1 bridgedAt
  publicDecl : Added k bridgedAt (publish raw n (fixBinders target) eqp).2 publishedAt
  readback : Readback (env k publishedAt)
  audit : AuditSteps k publishedAt n last

def start (k : Frame) (w : World) (th : Thm) (store witness : String → Option Thm) (n : Name) :=
  init (checkedFrame k w).1 (checkedFrame k w).2 th.thy store witness n

private theorem sameEnv (k : Frame) (w z : World) :
    env (checkedFrame k w).1 z = env k z := by
  unfold checkedFrame enter
  cases run k (options (fun o => Lean.debug.skipKernelTC.set o false)) (current k w).state <;> rfl

/-- Operational composition for the program called by hol_export.
    RawSteps and NativeSteps are obligations on the primitive actions,
    including kernel admission and the axiom audit. -/
theorem runs_certified {th : Thm} {store witness : String → Option Thm} {n : Name}
    (s : RawSteps (start k w th store witness n).1 th n)
    (covered : Covers ⟨th.thy,vocabulary (start k w th store witness n).1 s.w8⟩)
    (replay : RunsT (start k w th store witness n).1 (start k w th store witness n).2
      (trPrf th.prf) s.res s.w1)
    (preserve : env (checkedFrame k w).1 (leave (start k w th store witness n).1 s.last) =
      env (start k w th store witness n).1.parent s.last)
    (nativeSteps : ∀ raw : Raw th,
      RawReady raw n (env (start k w th store witness n).1.parent s.last) →
      NativeSteps (checkedFrame k w).1 (leave (start k w th store witness n).1 s.last) raw n) :
    ∃ (receipt : Receipt th n) (z : World),
      Runs k w (exportCertified th store n witness) receipt z ∧
      receipt.env = env k z ∧ Exported (env k z) receipt.maps th n receipt.target ∧
      mapExt.getState (env k z) = vocabulary (start k w th store witness n).1 s.w8 := by
  obtain ⟨raw,xs,hr,ready,unchanged⟩ := runs_raw s covered replay
  let ns := nativeSteps raw ready
  have ok : RawReady raw n (env (checkedFrame k w).1 ns.shownAt) := by
    rw [ns.stable,preserve]
    exact ready
  obtain ⟨receipt,hp,he,_⟩ := runs_native (runs_presentation ns.present) ok ns.bridge ns.publicDecl ns.readback
  obtain ⟨check,restored⟩ := runs_audit ns.audit
  have saved := he.trans (restored.symm.trans (sameEnv k w ns.last))
  refine ⟨receipt,ns.last,?_,saved,?_,?_⟩
  case refine_2 => rw [← saved]; exact receipt.correct
  case refine_3 =>
    rw [← sameEnv k w ns.last,restored,ns.publicDecl.change.maps,ns.bridge.change.maps,
      ns.stable,preserve]
    exact unchanged
  unfold exportCertified
  apply runs_restore
  apply Runs.bind (runs_trans (T := th.thy) (store := store) (witness := witness)
    (name := n) (k := (checkedFrame k w).1) (w := (checkedFrame k w).2) hr)
  apply Runs.bind hp
  apply Runs.bind check
  exact Runs.pure _

end HOL.Export.Execution
