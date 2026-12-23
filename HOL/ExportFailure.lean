import HOL.ExportProviders

/- A missing certificate has an observable effect on the actual translator.
   Prove failure even if the attempt to print the diagnostic also fails. -/
namespace HOL.Export.Execution
open Lean Statement Schedule
variable {α β : Type} {k : Frame} {r : LocalFrame} {w u : World}

def Fails (k : Frame) (w : World) (x : MetaM α) : Prop :=
  ∃ e z, run k x w = .error e z

def FailsT (r : LocalFrame) (w : World) (x : TransM α) : Prop :=
  Fails r.parent w (x r.context r.ref)

private theorem failure_bind {x : MetaM α} {f : α → MetaM β}
    (h : ∀ a v, Runs k w x a v → Fails k v (f a)) : Fails k w (x >>= f) := by
  unfold Fails
  change ∃ e z, EST.bind (run k x) (fun a => run k (f a)) w = .error e z
  unfold EST.bind
  cases hx : run k x w with
  | error => exact ⟨_,_,rfl⟩
  | ok a v => exact h a v hx

private theorem first {x : MetaM α} {f : α → MetaM β}
    (h : Fails k w x) : Fails k w (x >>= f) := by
  apply failure_bind
  rintro a v ha
  obtain ⟨_,_,eq⟩ := h
  unfold Runs at ha
  rw [eq] at ha
  contradiction

private theorem after {x : MetaM α} {f : α → MetaM β} {a : α}
    (h : Runs k w x a u) (g : Fails k u (f a)) : Fails k w (x >>= f) := by
  apply failure_bind
  intro b v hb
  unfold Runs at h hb
  cases h.symm.trans hb
  exact g

private theorem failureT_bind {x : TransM α} {f : α → TransM β}
    (h : ∀ a v, RunsT r w x a v → FailsT r v (f a)) : FailsT r w (x >>= f) :=
  failure_bind (f := fun a => f a r.context r.ref) h

private theorem firstT {x : TransM α} {f : α → TransM β}
    (h : FailsT r w x) : FailsT r w (x >>= f) :=
  first (f := fun a => f a r.context r.ref) h

private theorem afterT {x : TransM α} {f : α → TransM β} {a : α}
    (h : RunsT r w x a u) (g : FailsT r u (f a)) : FailsT r w (x >>= f) :=
  after (f := fun a => f a r.context r.ref) h g

private theorem diagnostic (msg : MessageData) :
    FailsT r w (Lean.throwError (α := α) msg) := by
  unfold Lean.throwError
  apply failureT_bind
  intro a v _
  apply failureT_bind
  rintro ⟨_,_⟩ s _
  exact ⟨_,_,rfl⟩

variable {c : String} {m : HOL.Export.ConstMap} {σ : Ty} {rhs : Term} {d : String}

theorem missing_definition {s : Replay.Signature}
    (decl : r.context.consts[c]? = some (.constDef d rhs,σ))
    (hm : (vocabulary r w).consts[c]? = some m) (ha : m.auto = false) (hp : m.proof? = none) :
    FailsT r w (Replay.trNode (Replay.resolve s) (.definition c) []) := by
  obtain ⟨v,get⟩ := manual (s := s) decl hm ha
  rw [Replay.trNode,Replay.trDefinition]
  apply afterT get
  apply afterT (show RunsT r v read r.context v from rfl)
  simp only [decl,hp]
  apply failureT_bind
  intro _ _ _
  exact diagnostic _

private theorem failed_singleton {s : Replay.Resolver} {p : Prf}
    (leaf : linearize p = #[⟨p,[],0⟩])
    (ready : Replay.preparePremises (linearize p) (Array.mkEmpty 1) ⟨p,[],0⟩ =
      pure (Array.mkEmpty 1))
    (bad : FailsT r (reset r w) (Replay.trNode s p [])) :
    FailsT r w (Replay.trNodes s (linearize p)) := by
  rw [leaf] at ready
  rw [leaf]
  unfold Replay.trNodes
  apply afterT (show RunsT r w Replay.resetTerms () (reset r w) from rfl)
  dsimp only
  rw [_root_.Std.Legacy.Range.forIn_eq_forIn_range']
  have size : (#[⟨p,[],0⟩] : Array Node).size = 1 := rfl
  simp only [size,_root_.Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,
    Nat.div_one,List.range'_succ,List.range'_zero,List.forIn_cons]
  apply firstT
  apply firstT
  apply firstT
  unfold Replay.trAt
  dsimp only
  apply afterT (show RunsT r (reset r w)
    (Replay.preparePremises #[⟨p,[],0⟩] (Array.mkEmpty 1) ⟨p,[],0⟩)
    (Array.mkEmpty 1) (reset r w) from by rw [ready]; rfl)
  apply firstT
  exact bad

theorem missing_nodes {s : Replay.Signature}
    (decl : r.context.consts[c]? = some (.constDef d rhs,σ))
    (hm : (vocabulary r (reset r w)).consts[c]? = some m) (ha : m.auto = false)
    (hp : m.proof? = none) :
    FailsT r w (Replay.trNodes (Replay.resolve s) (linearize (.definition c))) := by
  have leaf : linearize (.definition c) = #[⟨.definition c,[],0⟩] := by
    unfold linearize
    rw [(annotateFast _).property]
    simp [annotate,HPrf.leaf,linearize.go,indexOf?,HPrf.hash,HPrf.prf,HPrf.premises]
  exact failed_singleton leaf (by rfl) (missing_definition decl hm ha hp)

variable {th : Thm} {key : String}

private theorem local_read (r : LocalFrame) (w : World) :
    RunsT r w get (state r w).val (state r w).state := rfl

/-- What preparation can change before the first node. For a manual
    registration we only need stability of one entry across the translation
    of the statement, the choice of a private name and two state writes. -/
def StableEntry (r : LocalFrame) (w : World) (key : String) (th : Thm)
    (c : String) (m : HOL.Export.ConstMap) : Prop :=
  ∀ l xs s v name t,
    RunsT r (state r (state r w).state).state (Replay.storedStatement (resolved r) th) (l,xs,s) v →
    RunsT r v (storedName key) name t →
    (vocabulary r (reset r (update r t fun a => {a with auxPrefix := name, auxIdx := 0}))).consts[c]? =
      some m

private theorem failed_fresh
    (bad : ∀ l xs s v name t,
      RunsT r (state r (state r w).state).state (Replay.storedStatement (resolved r) th) (l,xs,s) v →
      RunsT r v (storedName key) name t →
      FailsT r (update r t fun a => {a with auxPrefix := name, auxIdx := 0})
        (Replay.trNodes (resolved r) (linearize th.prf))) :
    FailsT r w (Replay.replayFresh (resolved r) key th (linearize th.prf)) := by
  unfold Replay.replayFresh
  apply afterT (local_read r w)
  apply afterT (local_read r _)
  apply failureT_bind
  rintro ⟨l,xs,s⟩ v stmt
  apply failureT_bind
  intro name t hn
  refine afterT (a := ()) (u := update r t fun a => {a with auxPrefix := name, auxIdx := 0})
    (by rfl) ?_
  apply firstT
  exact bad l xs s v name t stmt hn

def planner (r : LocalFrame) (w : World) := (current r.parent (state r w).state).state
def jobStart (r : LocalFrame) (w : World) := (state r (planner r w)).state

/-- An uncached first visit. The occurrences of state reads are distinguished
    because the primitives implementing references are opaque to Lean. -/
structure Uncached (r : LocalFrame) (w : World) (key : String) : Prop where
  absent : ¬ Done r w key
  planning : ¬ Done r (planner r w) key
  scheduled : ¬ Done r (jobStart r w) key
  noShortcut : (snapshot r w).thms[key]? = none
  noCache : (snapshot r w).exported[key]? = none
  sameMaps : snapshot r (jobStart r w) = snapshot r w

structure Cold (r : LocalFrame) (w : World) (key : String) (th : Thm)
    (c : String) : Prop extends Uncached r w key where
  stable : ∀ m, (snapshot r w).consts[c]? = some m →
    StableEntry r (planner r (jobStart r w)) key th c m

private theorem no_hint (cold : Uncached r w key) :
    RunsT r (state r (jobStart r w)).state (Replay.knownProof (resolved r) key th)
      none (planner r (jobStart r w)) := by
  have same : vocabulary r (state r (jobStart r w)).state = snapshot r w := cold.sameMaps
  unfold Replay.knownProof
  apply RunsT.bind (maps_read r _)
  simp only [same,cold.noShortcut,cold.noCache]
  rfl

private theorem plan_leaf (entry : r.context.stored key = some th)
    (fresh : storedNames (linearize th.prf) = []) (cold : Uncached r w key) :
    plan (fromStore r.context.stored fun n =>
      (state r (planner r w)).val.storedDone.contains n ||
      (snapshot r w).thms.contains n || (snapshot r w).exported.contains n)
      [key] = some (.ok [(key,linearize th.prf)]) := by
  have none := cold.planning
  unfold Done at none
  have no : (snapshot r w).thms.contains key = false := by
    simp [_root_.Std.HashMap.contains_eq_isSome_getElem?,cold.noShortcut]
  have nc : (snapshot r w).exported.contains key = false := by
    simp [_root_.Std.HashMap.contains_eq_isSome_getElem?,cold.noCache]
  unfold plan
  rw [walk.eq_def]
  simp [fromStore,entry,none,no,nc,fresh,State.start]
  rw [walk.eq_def]
  simp only
  rw [walk.eq_def]
  exact ⟨_,rfl,rfl⟩

private theorem failed_stored (entry : r.context.stored key = some th)
    (fresh : storedNames (linearize th.prf) = []) (cold : Uncached r w key)
    (bad : FailsT r (planner r (jobStart r w))
      (Replay.replayFresh (resolved r) key th (linearize th.prf))) :
    FailsT r w (trPrf (.stored key)) := by
  have absent := cold.absent
  have scheduled := cold.scheduled
  unfold Done at absent scheduled
  have nc : (snapshot r w).exported.contains key = false := by
    simp [_root_.Std.HashMap.contains_eq_isSome_getElem?,cold.noCache]
  unfold trPrf
  refine afterT (a := resolved r) (u := w) (by rfl) ?_
  unfold Replay.trPrf
  dsimp only
  rw [stored_dependency,List.forIn_cons]
  apply firstT
  apply firstT
  apply firstT
  unfold Replay.trStored
  apply afterT (local_read r _)
  rw [ite_eq_right absent]
  apply afterT (show RunsT r (state r w).state read r.context (state r w).state from rfl)
  apply afterT (maps_read r _)
  rw [Replay.trStoredLoop.eq_def]
  apply afterT (local_read r (planner r w))
  have plan := plan_leaf entry fresh cold
  unfold snapshot at plan
  simp only [plan]
  apply firstT
  rw [Replay.replayJobs,entry]
  apply firstT
  unfold Replay.replayJob
  apply afterT (local_read r (jobStart r w))
  rw [ite_eq_right scheduled]
  apply afterT (no_hint cold)
  unfold snapshot at nc
  simp only [nc,Bool.false_eq_true,↓reduceIte]
  apply firstT
  exact bad

theorem missing_stored (entry : r.context.stored key = some th)
    (hd : th.prf = .definition c) (decl : r.context.consts[c]? = some (.constDef d rhs,σ))
    (cold : Cold r w key th c) (hm : (snapshot r w).consts[c]? = some m)
    (ha : m.auto = false) (hp : m.proof? = none) :
    FailsT r w (trPrf (.stored key)) := by
  have fresh : storedNames (linearize th.prf) = [] := by
    rw [hd]
    unfold linearize
    rw [(annotateFast _).property]
    simp [annotate,HPrf.leaf,linearize.go,indexOf?,HPrf.hash,HPrf.prf,HPrf.premises,storedNames]
  apply failed_stored entry fresh cold.toUncached
  apply failed_fresh
  intro l xs s v name t stmt hn
  rw [hd]
  exact missing_nodes decl (cold.stable m hm l xs s v name t stmt hn) ha hp

private theorem fails_options (f : Options → Options) {x : MetaM α}
    (h : Fails (enter k f w).1 (enter k f w).2 x) : Fails k w (withOptions f x) := by
  obtain ⟨ctx,s,hs⟩ := options_total k f w
  unfold Runs at hs
  unfold Fails at *
  unfold enter at h
  rw [hs] at h
  obtain ⟨e,z,err⟩ := h
  refine ⟨e,z,?_⟩
  rw [options_bind,hs]
  exact err

private theorem fails_trans {T : Theory} {store witness : String → Option Thm} {name : Name}
    {x : TransM α}
    (h : FailsT (init k w T store witness name).1 (init k w T store witness name).2 x) :
    Fails k w (runTrans T store witness name x) := by
  unfold runTrans
  apply fails_options
  let a := (init k w T store witness name).1
  let b := (init k w T store witness name).2
  change Fails a.parent _ ((x.run a.context).run' ({auxPrefix := name} : HOL.Export.State))
  unfold StateRefT'.run'
  apply first
  unfold StateRefT'.run
  refine after (a := a.ref) (u := b) (by rfl) ?_
  apply first
  exact h

private theorem fails_catch {x : MetaM α} {handler : Exception → MetaM α}
    (h : Fails k w x) (g : ∀ e v, Fails k v (handler e)) : Fails k w (tryCatch x handler) := by
  obtain ⟨e,v,eq⟩ := h
  by_cases emergency : (e.isInterrupt || e.isRuntime) = true
  · refine ⟨e,v,?_⟩
    conv => lhs; whnf
    unfold run at eq
    rw [eq]
    simp only [emergency,↓reduceIte]
    rfl
  · obtain ⟨e',v',he⟩ := g e v
    refine ⟨e',v',?_⟩
    conv => lhs; whnf
    unfold run at eq
    rw [eq]
    simp only [emergency]
    exact he

private theorem fails_restore {x : MetaM α}
    (h : Fails (checkedFrame k w).1 (checkedFrame k w).2 x) :
    Fails k w (restoringEnv x) := by
  unfold restoringEnv
  apply after (show Runs k w getEnv (env k w) (current k w).state from rfl)
  apply fails_catch (fails_options _ h)
  intro e v
  apply failure_bind
  intro _ _ _
  exact ⟨_,_,rfl⟩

variable {store witness : String → Option Thm} {n : Name}

theorem fails_replay
    (h : FailsT (start k w th store witness n).1 (start k w th store witness n).2 (trPrf th.prf)) :
    Fails k w (exportCertified th store n witness) := by
  unfold exportCertified
  apply fails_restore
  apply first
  apply fails_trans
  unfold exportRaw
  apply firstT
  exact h

/-- Even when planning and statement generation succeed, a manual mapping
    without an equation proof prevents the *actual* MetaM operation from
    succeeding on a cold definition. No inference, kernel failure or upper
    bound on declaration or proof depth is postulated. -/
theorem missing_export (entry : store key = some th) (hd : th.prf = .definition c)
    (ha : m.auto = false) (hp : m.proof? = none)
    (decl : (start k w (th.store key) store witness n).1.context.consts[c]? =
      some (.constDef d rhs,σ))
    (cold : Cold (start k w (th.store key) store witness n).1
      (start k w (th.store key) store witness n).2 key th c)
    (hm : (snapshot (start k w (th.store key) store witness n).1
      (start k w (th.store key) store witness n).2).consts[c]? = some m) :
    Fails k w (exportCertified (th.store key) store n witness) := by
  apply fails_replay
  exact missing_stored entry hd decl cold hm ha hp

theorem Fails.not_runs {x : MetaM α} {a : α} (h : Fails k w x) : ¬ Runs k w x a u := by
  intro ok
  obtain ⟨_,_,err⟩ := h
  unfold Runs at ok
  rw [err] at ok
  contradiction

/-- Removing only the proof preserves semantics and the input DAG. Every
    cold execution with that dictionary rejects the definition. This does
    not assume that all dictionaries can be realised by an ST heap. -/
theorem faithful_obstruction {M : Interp} {D : Interpretation M} {maps : Maps}
    (std : th.thy.decls.standard = true) (hd : th.prf = .definition c)
    (hm : maps.consts[c]? = some m) (ha : m.auto = false)
    (f : Faithful ⟨th.thy,maps⟩ D) (key : String) :
    let store : Store := fun s => if s = key then some th else none
    (∃ M, Model th.thy.decls M) ∧ Nonempty (Dependencies store [key]) ∧
    plan (fromStore store (fun _ => false)) [key] = some (.ok [(key,linearize th.prf)]) ∧
    ∃ maps' raw, Faithful ⟨th.thy,maps'⟩ D ∧ compile maps' th = some raw ∧ Represents maps' th raw ∧
      ∀ k w witness n,
        let (a,b) := start k w (th.store key) store witness n
        snapshot a b = maps' → Cold a b key th c →
        ∀ d rhs σ, a.context.consts[c]? = some (.constDef d rhs,σ) →
        Fails k w (exportCertified (th.store key) store n witness) := by
  intro store
  obtain ⟨dag,plan,maps',raw,faithful,missing,compile,rep⟩ := f.missing_certificate hm hd key
  refine ⟨standard_has_model th.thy.wf std,dag,plan,maps',raw,faithful,compile,rep,?_⟩
  intro k w witness n eq cold d rhs σ decl
  exact missing_export (m := {m with proof? := none}) (by simp [store]) hd ha rfl decl cold
    ((congrArg (fun v : Maps => v.consts[c]?) eq).trans missing)

/-- State-threaded observations on an array scan. No termination or
    success for worlds outside the actual scan is required. -/
inductive Miss (test : Expr → World → World → Prop) : List Expr → World → World → Prop where
  | nil {w : World} : Miss test [] w w
  | cons {p ps} {w v u : World} : test p w v → Miss test ps v u → Miss test (p :: ps) w u

private theorem Miss.runs {test : Expr → World → World → Prop} {xs : List Expr}
    {f : Expr → Option Expr → TransM (ForInStep (Option Expr))}
    (h : Miss test xs w u)
    (skip : ∀ p i j, test p i j → RunsT r i (f p none) (.yield none) j) :
    RunsT r w (forIn xs (none : Option Expr) f) none u := by
  induction h with
  | nil => rfl
  | cons hit _ ih =>
    rw [List.forIn_cons]
    apply RunsT.bind (skip _ _ _ hit)
    exact ih

/-- Neither exact lookup nor conversion after cleaning the goal finds a
    registered proof. This allows a nonempty standard axiom registry. -/
def NoMatch (r : LocalFrame) (w : World) (s : Expr) (axs : Array Expr) : Prop :=
  ∃ u, Miss (fun p i j => ∃ ty, RunsT r i (liftM (Meta.inferType p)) ty j ∧
      (ty == s) = false) axs.toList w u ∧
    ∀ t eq v, RunsT r u (liftM (clean s)) (t,eq) v →
    ∃ z, Miss (fun p i j => ∃ ty l, RunsT r i (liftM (Meta.inferType p)) ty l ∧
      RunsT r l (liftM (Meta.isDefEq ty t)) false j) axs.toList v z

def NoProvider (r : LocalFrame) (w : World) (φ : Term) : Prop :=
  ∀ a i vs j xs l s t,
    RunsT r w (Replay.trTm (resolved r) [] φ) a i →
    RunsT r i (collect {} a) vs j →
    RunsT r j vs.sorted xs l →
    RunsT r l (abstractVars true xs a) s t →
    NoMatch r (current r.parent t).state s (vocabulary r t).axs

theorem unmatched_axiom {φ : Term} (miss : NoProvider r w φ) :
    FailsT r w (Replay.trNode (resolved r) (.ax φ) []) := by
  rw [Replay.trNode,Replay.trAxiom]
  apply failureT_bind
  intro a i tm
  apply failureT_bind
  intro vs j free
  apply failureT_bind
  intro xs l order
  apply failureT_bind
  intro s t abs
  apply afterT (maps_read r t)
  dsimp only
  obtain ⟨u,exactMiss,afterClean⟩ := miss a i vs j xs l s t tm free order abs
  refine afterT (a := none) (u := u) ?_ ?_
  · rw [← Array.forIn_toList]
    apply exactMiss.runs
    rintro p i j ⟨ty,hi,ne⟩
    apply RunsT.bind hi
    simp only [ne,Bool.false_eq_true,↓reduceIte]
    rfl
  simp only [Option.isNone_none,↓reduceIte]
  apply failureT_bind
  rintro ⟨t',e⟩ v hc
  obtain ⟨z,convMiss⟩ := afterClean t' e v hc
  refine afterT (a := none) (u := z) ?_ ?_
  · rw [← Array.forIn_toList]
    apply convMiss.runs
    rintro p i j ⟨ty,l,hi,ne⟩
    apply RunsT.bind hi
    apply RunsT.bind ne
    rfl
  exact diagnostic _

theorem empty_axioms {φ : Term} (stable : ∀ a i vs j xs l s t,
    RunsT r w (Replay.trTm (resolved r) [] φ) a i →
    RunsT r i (collect {} a) vs j →
    RunsT r j vs.sorted xs l →
    RunsT r l (abstractVars true xs a) s t →
    (vocabulary r t).axs = #[]) :
    FailsT r w (Replay.trNode (resolved r) (.ax φ) []) := by
  apply unmatched_axiom
  intro a i vs j xs l s t tm free order abs
  rw [stable a i vs j xs l s t tm free order abs]
  exact ⟨_,.nil,fun _ _ _ _ => ⟨_,.nil⟩⟩

/-- A cold run, with no matching provider at the axiom lookup site. -/
structure AxFrame (r : LocalFrame) (w : World) (key : String) (th : Thm)
    (φ : Term) : Prop extends Uncached r w key where
  miss :
    let b := planner r (jobStart r w)
    ∀ l xs s v name t,
      RunsT r (state r (state r b).state).state (Replay.storedStatement (resolved r) th) (l,xs,s) v →
      RunsT r v (storedName key) name t →
      NoProvider r (reset r (update r t fun a => {a with auxPrefix := name, auxIdx := 0})) φ

theorem missing_axiom {φ : Term} (entry : store key = some th) (hd : th.prf = .ax φ)
    (frame : AxFrame (start k w (th.store key) store witness n).1
      (start k w (th.store key) store witness n).2 key th φ) :
    Fails k w (exportCertified (th.store key) store n witness) := by
  have one : linearize (.ax φ) = #[⟨.ax φ,[],0⟩] := by
    unfold linearize
    rw [(annotateFast _).property]
    simp [annotate,HPrf.leaf,linearize.go,indexOf?,HPrf.hash,HPrf.prf,HPrf.premises]
  have fresh : storedNames (linearize th.prf) = [] := by rw [hd,one]; rfl
  apply fails_replay
  apply failed_stored entry fresh frame.toUncached
  apply failed_fresh
  intro l xs s v name t stmt hn
  rw [hd]
  exact failed_singleton one (by rfl) (unmatched_axiom (frame.miss l xs s v name t stmt hn))

private theorem ax_leaf {p : Prf} {φ : Term} (h : Graph.Subproof (.ax φ) p) :
    p = .ax φ := by
  induction h with
  | here => rfl
  | child _ mem ih => simp [ih,children] at mem

/-- A single declared axiom has a consistent history and no missing defining
    equation in that history. The model and interpretation are parameters,
    as in Eligible. A cold miss at both lookup passes rules out *every*
    successful result for this input, even though compilation succeeds. -/
theorem eligible_axiom {M : Interp} {D : Interpretation M} {φ : Term}
    (std : th.thy.decls.standard = true) (model : Model th.thy.decls M)
    (faithful : Faithful ⟨th.thy,mapExt.getState (env k w)⟩ D)
    (decl : Decl.newAxiom φ ∈ th.thy.decls)
    (hd : th.prf = .ax φ) (empty : th.hyps = []) (concl : th.concl = φ)
    (key : String) :
    let store : Store := fun s => if s = key then some th else none
    ∃ (dag : Dependencies store [key]) (raw : Expr),
      Eligible (env k w) th.thy store key dag D ∧
      compile (mapExt.getState (env k w)) th = some raw ∧ (∀ δ, D.closed [] δ raw) ∧
      ∀ witness n,
        let (a,b) := start k w (th.store key) store witness n
        AxFrame a b key th φ → ∀ receipt z,
          ¬ Runs k w (exportCertified (th.store key) store n witness) receipt z := by
  intro store
  have entry : store key = some th := by simp [store]
  have only (n j : String) (h : Depends store n j) : False := by
    induction h with
    | direct h sub =>
      simp only [store] at h
      split at h
      · cases h
        rw [hd] at sub
        cases ax_leaf sub
      · contradiction
    | trans _ _ ih _ => exact ih
  let dag : Dependencies store [key] := {
    vertices := [key]
    roots_mem := fun _ h => h
    closed := by
      intro n hn
      obtain rfl := List.mem_singleton.mp hn
      exact ⟨th,entry,fun j h => False.elim (only n j (.direct entry h))⟩
    acyclic := fun n _ => only n n }
  obtain ⟨raw,hc,_,hs⟩ := compile_total_correct th faithful.toCovers
  refine ⟨dag,raw,⟨std,model,faithful,?_,?_⟩,hc,fun δ => (hs M model δ).closed faithful,?_⟩
  · intro j hj t ht
    obtain rfl := List.mem_singleton.mp hj
    cases Option.some.inj (entry.symm.trans ht)
    rw [hd,empty,concl]
    exact .ax decl
  · intro j hj t ht p sub c ψ e
    obtain rfl := List.mem_singleton.mp hj
    cases Option.some.inj (entry.symm.trans ht)
    rw [hd] at sub
    cases ax_leaf sub
    cases e
  · intro witness n frame receipt z
    exact (missing_axiom (k := k) (w := w) (witness := witness) (n := n) entry hd frame).not_runs

/-- The command checks the public name. A conflict at either *other*
    required name can still make publication impossible. This argument uses
    only the receipt and preservation of the one pre-existing declaration.
    In particular it is independent of proof search and of the ST model. -/
theorem occupied_name {E : Environment} {name : Name} {info : ConstantInfo}
    (part : name = n ∨ name = n ++ `raw ∨ name = n ++ `correspondence)
    (occupied : E.toKernelEnv.find? name = some info)
    (other : ∀ t, info ≠ .thmInfo t) :
    ¬ ∃ receipt : Receipt th n, receipt.env.toKernelEnv.find? name = E.toKernelEnv.find? name := by
  rintro ⟨receipt,keep⟩
  have no {s : Expr} : ¬ HasTheorem receipt.env name s := by
    rintro ⟨t,read,_⟩
    exact other t (Option.some.inj (occupied.symm.trans (keep.symm.trans read)))
  obtain ⟨_,_,raw,bridge,publicDecl⟩ := receipt.correct
  rcases part with rfl|rfl|rfl
  · exact no publicDecl
  · exact no raw
  · exact no bridge

end HOL.Export.Execution
