import HOL.ExportGraph
import HOL.Export.Schedule

namespace HOL.Export.Schedule
open _root_.Std (HashSet)

/-- A topological numbering witnesses acyclicity. Neither the list nor the
    numbering is passed to the executable scheduler. -/
structure FiniteDAG (load : Load) (roots : List String) where
  vertices : List String
  rank : String → Nat
  roots_mem : ∀ n ∈ roots, n ∈ vertices
  closed : ∀ n ∈ vertices, ∃ code, load n = some code ∧
    ∀ m ∈ storedNames code, m ∈ vertices ∧ rank m < rank n

/-- The most recent job is at the head. All its dependencies must have
    already been emitted, with no duplicate names. -/
inductive Ordered (load : Load) : List Job → Prop where
  | nil : Ordered load []
  | add {n c rest} : Ordered load rest → load n = some c →
      n ∉ rest.map Prod.fst → (∀ m ∈ storedNames c, m ∈ rest.map Prod.fst) →
      Ordered load ((n,c)::rest)

private structure Good {load : Load} {roots : List String} (g : FiniteDAG load roots) (s : State) : Prop where
  ordered : Ordered load s.rev
  emitted : ∀ n, n ∈ s.finished ↔ n ∈ s.rev.map Prod.fst
  pending : ∀ n ∈ s.active, n ∉ s.finished
  domain : ∀ n ∈ s.finished, n ∈ g.vertices

private structure Progress (s t : State) : Prop where
  active : ∀ n, n ∈ t.active ↔ n ∈ s.active
  keep : ∀ n ∈ s.finished, n ∈ t.finished

variable {load : Load} {roots : List String} (g : FiniteDAG load roots)

private def Handles (n : String) : Prop :=
  ∀ s, Good g s → (∀ k ∈ s.active, g.rank n < g.rank k) →
    ∀ rest, ∃ t, walk load (.enter n :: rest) s = walk load rest t ∧
      Good g t ∧ Progress s t ∧ n ∈ t.finished

private theorem many (ns : List String) (f : ∀ n ∈ ns, Handles g n)
    (s : State) (hs : Good g s)
    (lt : ∀ n ∈ ns, ∀ k ∈ s.active, g.rank n < g.rank k)
    (rest : List Task) :
    ∃ t, walk load (ns.map Task.enter ++ rest) s = walk load rest t ∧
      Good g t ∧ Progress s t ∧ ∀ n ∈ ns, n ∈ t.finished := by
  induction ns generalizing s with
  | nil => exact ⟨s,rfl,hs,⟨fun _ => Iff.rfl,fun _ h => h⟩,by simp⟩
  | cons n ns ih =>
    obtain ⟨u,eq,hu,su,hn⟩ := f n (.head _) s hs (lt n (.head _)) (ns.map Task.enter ++ rest)
    obtain ⟨t,eq',ht,ut,hn'⟩ := ih (fun m h => f m (.tail _ h)) u hu
      (fun m h k hk => lt m (.tail _ h) k ((su.active k).mp hk))
    refine ⟨t,eq.trans eq',ht,⟨fun k => (ut.active k).trans (su.active k),
      fun k h => ut.keep k (su.keep k h)⟩, ?_⟩
    exact List.forall_mem_cons.mpr ⟨ut.keep n hn,hn'⟩

private theorem one (n : String) (hn : n ∈ g.vertices) : Handles g n := by
  intro s hs lt rest
  by_cases done : n ∈ s.finished
  · refine ⟨s,?_,hs,⟨fun _ => Iff.rfl,fun _ h => h⟩,done⟩
    rw [walk.eq_def]
    simp [HashSet.contains_iff_mem, done]
  have fresh : n ∉ s.active := fun h => Nat.lt_irrefl _ (lt n h)
  obtain ⟨c,hc,dep⟩ := g.closed n hn
  have start : Good g (s.start n) := by
    refine ⟨hs.ordered,hs.emitted,?_,hs.domain⟩
    intro k hk
    simp [State.start] at hk
    rcases hk with rfl | hk
    · exact done
    · exact hs.pending k hk
  obtain ⟨u,eq,hu,su,used⟩ := many g (storedNames c)
    (fun m h => one m (dep m h).1) _ start (by
      intro m h k hk
      simp [State.start] at hk
      rcases hk with rfl | hk
      · exact (dep m h).2
      · exact Nat.lt_trans (dep m h).2 (lt k hk)) (.close n c :: rest)
  have act (k) : k ∈ u.active ↔ n = k ∨ k ∈ s.active := by
    rw [su.active]; simp [State.start]
  have nd := hu.pending n ((act n).mpr (.inl rfl))
  refine ⟨u.finish n c,?_,⟨?_,?_,?_,?_⟩,⟨?_,?_⟩,by simp [State.finish]⟩
  · rw [walk.eq_def]
    simp only [HashSet.contains_iff_mem, done, fresh, ↓reduceIte, hc]
    exact eq.trans (walk.eq_def _ _ _)
  · exact .add hu.ordered hc (mt (hu.emitted n).mpr nd)
      (fun m h => (hu.emitted m).mp (used m h))
  · intro k
    simp [State.finish,hu.emitted]
    exact or_congr eq_comm Iff.rfl
  · intro k hk
    simp [State.finish] at hk ⊢
    exact ⟨hk.1,hu.pending k hk.2⟩
  · intro k hk
    simp [State.finish] at hk
    rcases hk with rfl | hk
    · exact hn
    · exact hu.domain k hk
  · intro k
    simp [State.finish,act]
    grind
  · intro k h
    exact HashSet.mem_insert.mpr (.inr (su.keep k h))
termination_by g.rank n
decreasing_by exact (dep m h).2

/-- Total correctness of the actual worklist computation on a finite DAG.
    The equality excludes divergence, cycles and missing references. -/
theorem plan_total (g : FiniteDAG load roots) :
    ∃ jobs, plan load roots = some (.ok jobs) ∧ Ordered load jobs.reverse ∧
      (∀ n ∈ roots, n ∈ jobs.map Prod.fst) ∧ (∀ j ∈ jobs, j.1 ∈ g.vertices) := by
  obtain ⟨u,eq,hu,_,done⟩ := many g roots (fun n h => one g n (g.roots_mem n h))
    {} ⟨.nil,by simp,by simp,by simp⟩ (by simp) []
  simp only [List.append_nil] at eq
  rw [show walk load [] u = some (.ok u) from walk.eq_def ..] at eq
  refine ⟨u.rev.reverse,by simp [plan,eq,Except.map],by simpa using hu.ordered,?_,?_⟩
  · intro n hn
    simpa using (hu.emitted n).mp (done n hn)
  · intro j hj
    exact hu.domain _ ((hu.emitted _).mpr (List.mem_map_of_mem (List.mem_reverse.mp hj)))

abbrev Store := String → Option Thm

/-- A nonempty path of references in the source, before linearization. -/
inductive Depends (store : Store) : String → String → Prop where
  | direct {n m th} : store n = some th → Graph.Subproof th.prf (.stored m) →
      Depends store n m
  | trans {n m k} : Depends store n m → Depends store m k → Depends store n k

/-- Only a finite closed domain and absence of cycles are required. No
    numbering, upper bound on proof size or bound on traversal time is given. -/
structure Dependencies (store : Store) (roots : List String) where
  vertices : List String
  roots_mem : ∀ n ∈ roots, n ∈ vertices
  closed : ∀ n ∈ vertices, ∃ th, store n = some th ∧
    ∀ m, Graph.Subproof th.prf (.stored m) → m ∈ vertices
  acyclic : ∀ n ∈ vertices, ¬ Depends store n n

private theorem filter_mono (p q : String → Bool) (h : ∀ n, p n → q n) (l : List String) :
    (l.filter p).Sublist (l.filter q) := by
  induction l with
  | nil => simp
  | cons n ns ih =>
    by_cases hp : p n
    · simpa [hp,h n hp] using List.Sublist.cons_cons n ih
    · by_cases hq : q n
      · simpa [hp,hq] using List.Sublist.cons n ih
      · simpa [hp,hq] using ih

/-- Count strict descendants only in the proof. The implementation never
    computes the transitive closure or queries the whole store. -/
noncomputable def Dependencies.prune {store : Store} {roots : List String}
    (g : Dependencies store roots) (skip : String → Bool) : FiniteDAG (fromStore store skip) roots := by
  classical
  let below := fun n k => decide (Depends store n k)
  let desc := fun n => g.vertices.filter (below n)
  refine ⟨g.vertices,fun n => (desc n).length,g.roots_mem,?_⟩
  intro n hn
  obtain ⟨th,e,h⟩ := g.closed n hn
  cases es : skip n
  · refine ⟨linearize th.prf, by simp [fromStore,e,es], ?_⟩
    intro m hm
    have sub := (Graph.storedNames_exact _ _).mp hm
    have mem := h m sub
    have edge : Depends store n m := .direct e sub
    refine ⟨mem, Nat.lt_of_not_ge fun ge => ?_⟩
    have le : (desc m).Sublist (desc n) := filter_mono _ _ (by
      intro k hk
      exact decide_eq_true (.trans edge (of_decide_eq_true hk))) _
    have hit : m ∈ desc n := List.mem_filter.mpr ⟨mem,decide_eq_true edge⟩
    rw [← le.eq_of_length_le ge] at hit
    exact g.acyclic m mem (of_decide_eq_true (List.mem_filter.mp hit).2)
  · exact ⟨#[], by simp [fromStore,e,es], by simp [storedNames]⟩

/-- A shortcut can omit proof nodes but cannot invent a stored theorem. -/
def JobSpec (store : Store) (skip : String → Bool) (job : Job) : Prop :=
  ∃ th, store job.1 = some th ∧
    if skip job.1 then job.2 = #[] else
      job.2 = linearize th.prf ∧ Graph.Ordered job.2 ∧ job.2.back?.map Node.prf = some th.prf

private theorem job_spec {store : Store} {skip : String → Bool} {jobs : List Job}
    (ord : Ordered (fromStore store skip) jobs) : ∀ j ∈ jobs, JobSpec store skip j := by
  induction ord with
  | nil => simp
  | @add n c rest _ found _ _ ih =>
    refine List.forall_mem_cons.mpr ⟨?_,ih⟩
    cases e : store n with
    | none => simp [fromStore,e] at found
    | some th =>
      refine ⟨th,e,?_⟩
      cases es : skip n <;> simp [fromStore,e,es] at found <;> subst c
      · simpa [es] using Graph.linearize_correct th.prf
      · simp

theorem Ordered.nodup {load : Load} {jobs : List Job} (h : Ordered load jobs) :
    (jobs.map Prod.fst).Nodup := by
  induction h with
  | nil => simp
  | add _ _ fresh _ ih => exact List.nodup_cons.mpr ⟨fresh,ih⟩

/-- Every non-skipped job is a correct array for the actual stored proof,
    and every reference in that array targets an earlier job. The result
    holds independently of the current state of the cache. -/
theorem fromStore_total {store : Store} {roots : List String} (g : Dependencies store roots)
    (skip : String → Bool) :
    ∃ jobs, plan (fromStore store skip) roots = some (.ok jobs) ∧
      Ordered (fromStore store skip) jobs.reverse ∧ (jobs.map Prod.fst).Nodup ∧
      (∀ n ∈ roots, n ∈ jobs.map Prod.fst) ∧
      (∀ j ∈ jobs, JobSpec store skip j) ∧ (∀ j ∈ jobs, j.1 ∈ g.vertices) := by
  obtain ⟨jobs,eq,ord,mem,domain⟩ := plan_total (Dependencies.prune g skip)
  exact ⟨jobs,eq,ord,(List.reverse_perm jobs).map Prod.fst |>.nodup ord.nodup,mem,
    (fun j h => job_spec ord j (List.mem_reverse.mpr h)),domain⟩

/-- A restart in trStored is possible only at a cache hit whose declaration
    failed the type check. It removes exactly that key before the next pass. -/
inductive Retries : _root_.Std.HashMap String Lean.Name → Nat → Prop where
  | stop {cache} : Retries cache 0
  | stale {cache : _root_.Std.HashMap String Lean.Name} {n : String} {k : Nat} :
      cache.contains n → Retries (cache.erase n) k → Retries cache (k+1)

/-- The number of restarts cannot exceed the initial cache size. -/
theorem retries_lt {cache k} (h : Retries cache k) : k < cache.size + 1 := by
  induction h with
  | stop => omega
  | @stale cache n k hit _ ih =>
    have mem := _root_.Std.HashMap.contains_iff_mem.mp hit
    have hn := _root_.Std.HashMap.isEmpty_eq_false_iff_exists_mem.mpr (Exists.intro n mem)
    simp [_root_.Std.HashMap.isEmpty_eq_size_eq_zero] at hn
    rw [_root_.Std.HashMap.size_erase, ite_eq_left mem] at ih
    omega

end HOL.Export.Schedule
