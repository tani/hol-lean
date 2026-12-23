import HOL.ExportRules
import HOL.ExportHistory

namespace HOL.Export.Execution
open Lean

/-- A rule sees exactly the results for its immediate premises, including
    repeated premises. The result associated to a premise is world-relative:
    e.g. it may refer to a freshly declared auxiliary theorem. -/
def Inputs (P : World → Prf → Res → Prop) (w : World) (p : Prf) (args : List Res) : Prop :=
  ∃ f : Prf → Res, args = (children p).map f ∧ ∀ q ∈ children p, P w q (f q)

/-- Local simulation obligations. The node premise mentions only immediate
    children, never the output array or the result of replaying a proof. -/
structure Rules (r : LocalFrame) (rsl : Replay.Resolver) (root : Prf)
    (I : World → Prop) (P : World → Prf → Res → Prop) : Prop where
  reset : ∀ w, I w → ∃ u, RunsT r w Replay.resetTerms () u ∧ I u
  cut : ∀ w p x, I w → Graph.Subproof root p → P w p x →
    ∃ y u, RunsT r w (HOL.Export.cut x) y u ∧ I u ∧ P u p y ∧
      ∀ q a, P w q a → P u q a
  node : ∀ w p args, I w → Graph.Subproof root p → Inputs P w p args →
    ∃ y u, Step r rsl w p args y u ∧ I u ∧ P u p (Replay.stats args y) ∧
      ∀ q a, P w q a → P u q a

variable {r : LocalFrame} {rsl : Replay.Resolver} {root : Prf}
  {I : World → Prop} {P : World → Prf → Res → Prop}
  {w u : World} {rs : Array Res} {i : Nat}

private structure Rows (root : Prf) (I : World → Prop) (P : World → Prf → Res → Prop)
    (i : Nat) (w : World) (rs : Array Res) : Prop where
  inv : I w
  length : rs.size = i
  valid : ∀ j < i, P w (linearize root)[j]!.prf rs[j]!

private theorem lookup {α : Type} [Inhabited α] {xs : Array α} {i : Nat} (h : i < xs.size) :
    xs[i]? = some xs[i]! := by rw [getElem!_pos xs i h,Array.getElem?_eq_getElem h]

private theorem sub {i : Nat} (h : i < (linearize root).size) :
    Graph.Subproof root (linearize root)[i]!.prf :=
  (Graph.linearize_exact _ _).mp ⟨i,by rw [lookup h]; rfl⟩

private theorem Rows.replace (rows : Rows root I P i w rs) {j} (hj : j < i)
    (inv : I u) {y} (hy : P u (linearize root)[j]!.prf y)
    (keep : ∀ q a, P w q a → P u q a) :
    Rows root I P i u (rs.set! j y) := by
  refine ⟨inv,by simp [rows.length],?_⟩
  intro k hk
  have h := lookup (xs := rs.set! j y) (i := k) (by simp [rows.length,hk])
  rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds] at h
  rw [Array.set!_eq_setIfInBounds]
  by_cases eq : j = k
  · subst k
    rw [ite_eq_left rfl,ite_eq_left (by rw [rows.length]; exact hj)] at h
    rwa [← Option.some.inj h]
  · rw [ite_eq_right eq,lookup (by rw [rows.length]; exact hk)] at h
    rw [← Option.some.inj h]
    exact keep _ _ (rows.valid k hk)

private theorem Rows.push (rows : Rows root I P i w rs)
    (inv : I u) {y} (hy : P u (linearize root)[i]!.prf y)
    (keep : ∀ q a, P w q a → P u q a) :
    Rows root I P (i+1) u (rs.push y) := by
  refine ⟨inv,by simp [rows.length],?_⟩
  intro k hk
  have h := lookup (xs := rs.push y) (i := k) (by simp [rows.length,hk])
  rw [Array.getElem?_push,rows.length] at h
  by_cases eq : k = i
  · subst k
    rw [ite_eq_left rfl] at h
    rwa [← Option.some.inj h]
  · have hki : k < i := by omega
    rw [ite_eq_right eq,lookup (by rw [rows.length]; exact hki)] at h
    rw [← Option.some.inj h]
    exact keep _ _ (rows.valid k hki)

private theorem cuts (rules : Rules r rsl root I P) (rows : Rows root I P i w rs)
    (hi : i < (linearize root).size) (js : List Nat) (less : ∀ j ∈ js, j < i) :
    ∃ more u, RunsT r w (js.foldlM (Replay.cutPremise (linearize root)) rs) more u ∧
      Rows root I P i u more := by
  induction js generalizing w rs with
  | nil => exact ⟨rs,w,RunsT.pure _,rows⟩
  | cons j js ih =>
    have hj := less j (.head _)
    have once : ∃ next v, RunsT r w (Replay.cutPremise (linearize root) rs j) next v ∧
        Rows root I P i v next := by
      unfold Replay.cutPremise
      generalize (if (linearize root)[j]!.uses > 1 then cutShared else cutCopied) = lim
      dsimp only
      split
      · obtain ⟨y,v,run,inv,hy,keep⟩ := rules.cut _ _ _ rows.inv (sub (Nat.lt_trans hj hi)) (rows.valid j hj)
        refine ⟨rs.set! j y,v,?_,rows.replace hj inv hy keep⟩
        apply RunsT.bind run
        exact RunsT.pure _
      · exact ⟨rs,w,RunsT.pure _,rows⟩
    obtain ⟨next,v,run,ok⟩ := once
    obtain ⟨more,u,rest,hm⟩ := ih ok (fun k hk => less k (.tail _ hk))
    refine ⟨more,u,?_,hm⟩
    rw [List.foldlM_cons]
    exact RunsT.bind run rest

private theorem row (rules : Rules r rsl root I P) (rows : Rows root I P i w rs)
    (hi : i < (linearize root).size) :
    ∃ more u, RunsT r w (Replay.trAt rsl (linearize root) rs i) more u ∧
      Rows root I P (i+1) u more := by
  let ns := linearize root
  let n := ns[i]!
  obtain ⟨f,pre,edges⟩ := Graph.linearize_ordered root i n (lookup hi)
  have earlier : ∀ j ∈ n.premises, j < i := by
    rw [pre]
    intro j hj
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hj
    exact (edges q hq).1
  have ready : ∃ a v, RunsT r w (Replay.preparePremises ns rs n) a v ∧
      Rows root I P i v a := by
    unfold Replay.preparePremises
    split <;> first | exact cuts rules rows hi _ earlier | exact ⟨rs,w,RunsT.pure _,rows⟩
  obtain ⟨a,v,prep,ok⟩ := ready
  let args := n.premises.map (a[·]!)
  have inputs : Inputs P v n.prf args := by
    refine ⟨fun q => a[f q]!,by simp [args,pre,Function.comp_def],?_⟩
    intro q hq
    obtain ⟨lt,eq⟩ := edges q hq
    rw [lookup (Nat.lt_trans lt hi)] at eq
    have valid := ok.valid (f q) lt
    rw [show (linearize root)[f q]!.prf = q from Option.some.inj eq] at valid
    exact valid
  obtain ⟨x,t,spec,inv,proof,keep⟩ := rules.node v n.prf args ok.inv (sub hi) inputs
  have run := spec.runs
  let y := Replay.stats args x
  let cond := decide (i + 1 < ns.size) && (decide (y.size > cutMax) || decide (y.depth > cutDepth))
  by_cases hc : cond = true
  · obtain ⟨b,z,cut',inv',proof',keep'⟩ := rules.cut _ _ _ inv (sub hi) proof
    refine ⟨a.push b,z,?_,ok.push inv' proof' fun q d h => keep' q d (keep q d h)⟩
    unfold Replay.trAt
    apply RunsT.bind prep
    apply RunsT.bind run
    change RunsT r t (if cond then _ else _) _ _
    rw [ite_eq_left hc]
    apply RunsT.bind cut'
    exact RunsT.pure _
  · refine ⟨a.push y,t,?_,ok.push inv proof keep⟩
    unfold Replay.trAt
    apply RunsT.bind prep
    apply RunsT.bind run
    change RunsT r t (if cond then _ else _) _ _
    rw [ite_eq_right hc]
    exact RunsT.pure _

private theorem rows_scan (rules : Rules r rsl root I P) (rows : Rows root I P i w rs)
    (count : Nat) (size : i + count = (linearize root).size) :
    ∃ a v, Scan r (Replay.trAt rsl (linearize root)) (List.range' i count) rs w a v ∧
      Rows root I P (linearize root).size v a := by
  induction count generalizing i w rs with
  | zero =>
    rw [Nat.add_zero] at size
    subst i
    exact ⟨rs,w,.nil,rows⟩
  | succ count ih =>
    obtain ⟨a,t,h,ha⟩ := row rules rows (by omega)
    obtain ⟨b,v,g,hb⟩ := ih ha (by omega)
    rw [List.range'_succ]
    exact ⟨b,v,.cons h g,hb⟩

/-- An execution of the actual array interpreter, including the two kinds
    of cuts. All reads refer to earlier slots of the required proof. -/
theorem runs_nodes (rules : Rules r rsl root I P) (start : I w) :
    ∃ x u, RunsT r w (Replay.trNodes rsl (linearize root)) x u ∧ I u ∧ P u root x := by
  let ns := linearize root
  obtain ⟨v,reset,hv⟩ := rules.reset _ start
  have initial : Rows root I P 0 v (Array.mkEmpty ns.size) := ⟨hv,rfl,by simp⟩
  obtain ⟨a,u,scan,rows⟩ := rows_scan rules initial ns.size (Nat.zero_add _)
  have last := (Graph.linearize_correct root).2
  rw [Array.back?_eq_getElem?] at last
  have lt : ns.size - 1 < ns.size := by
    apply Nat.lt_of_not_ge
    intro h
    rw [Array.getElem?_eq_none h] at last
    contradiction
  rw [lookup lt] at last
  have hlast : ns[ns.size - 1]!.prf = root := Option.some.inj last
  have back : a.back? = some a[ns.size-1]! := by
    rw [Array.back?_eq_getElem?,rows.length,lookup (by rwa [rows.length])]
  have valid := rows.valid _ lt
  change P u ns[ns.size - 1]!.prf a[ns.size - 1]! at valid
  rw [hlast] at valid
  refine ⟨_,u,?_,rows.inv,valid⟩
  unfold Replay.trNodes
  apply RunsT.bind reset
  dsimp only
  rw [_root_.Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [_root_.Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel,Nat.div_one]
  apply RunsT.bind scan.runs
  simp only [back]
  exact RunsT.pure _

open Schedule

def state (r : LocalFrame) (w : World) := ST.Prim.Ref.get r.ref w

def Done (r : LocalFrame) (w : World) (n : String) : Prop :=
  (state r w).val.storedDone.contains n = true

private theorem get_state (r : LocalFrame) (w : World) :
    RunsT r w get (state r w).val (state r w).state := rfl

structure Extends (r : LocalFrame) (I : World → Prop) (w u : World) : Prop where
  inv : I u
  keep : ∀ n, Done r w n → Done r u n

theorem Extends.trans {v : World} (a : Extends r I w u) (b : Extends r I u v) :
    Extends r I w v := ⟨b.inv,fun n h => b.keep n (a.keep n h)⟩

def update (r : LocalFrame) (w : World) (f : HOL.Export.State → HOL.Export.State) :=
  (ST.Prim.Ref.modify r.ref f w).state

private theorem runs_update (r : LocalFrame) (w : World) (f : HOL.Export.State → HOL.Export.State) :
    RunsT r w (modify f) () (update r w f) := rfl

/-- The effect of recording a result. The only hypothesis about the heap is
    the read after this particular write, and the application invariant. -/
def Recordable (r : LocalFrame) (rsl : Replay.Resolver) (I : World → Prop)
    (w : World) (n : String) (th : Thm) (p : Expr) : Prop :=
  ∃ c xs s u, RunsT r w (Replay.storedStatement rsl th) (c,xs,s) u ∧
    let f := fun a : HOL.Export.State =>
      {a with storedDone := a.storedDone.insert n {concl := c, proof := p.beta xs}}
    let z := update r u f
    (state r z).val = f (state r u).val ∧ Extends r I w z

theorem runs_finish {n : String} {th : Thm} {p : Expr} (h : Recordable r rsl I w n th p) :
    ∃ z, RunsT r w (Replay.finishStored rsl n th p) () z ∧ Extends r I w z ∧ Done r z n := by
  obtain ⟨c,xs,s,u,stmt,eq,ext⟩ := h
  refine ⟨_,?_,ext,?_⟩
  · unfold Replay.finishStored
    apply RunsT.bind stmt
    rfl
  · unfold Done
    rw [eq]
    simp

def restore (r : LocalFrame) (w u : World) : World :=
  update r u fun a => {a with
    auxPrefix := (state r w).val.auxPrefix
    auxIdx := (state r (state r w).state).val.auxIdx}

/-- Local obligations before and after the traversal of an uncached
    theorem. The induction invariant and interpretation of intermediate
    results can depend on the current theorem and its private names. -/
def FreshSteps (r : LocalFrame) (rsl : Replay.Resolver) (I : World → Prop)
    (w : World) (n : String) (th : Thm) : Prop :=
  ∃ c xs s v name t J Q,
    RunsT r (state r (state r w).state).state (Replay.storedStatement rsl th) (c,xs,s) v ∧
    RunsT r v (storedName n) name t ∧
    Rules r rsl th.prf J Q ∧
    J (update r t fun a => {a with auxPrefix := name, auxIdx := 0}) ∧
    ∀ y u, J u → Q u th.prf y →
      ∃ b p i j k l,
        RunsT r (restore r w u) (closeProof xs y.proof) b i ∧
        RunsT r i (abstractVars false xs b) p j ∧
        RunsT r j (addThm name s p) () k ∧
        (if (state r k).val.localPrefix?.isNone then
           RunsT r (state r k).state (liftM (addEntry (.exported n name))) () l
         else l = (state r k).state) ∧
        Extends r I w l ∧ Recordable r rsl I l n th (.const name [])

theorem runs_fresh {n : String} {th : Thm} (h : FreshSteps r rsl I w n th) :
    ∃ z, RunsT r w (Replay.replayFresh rsl n th (linearize th.prf)) () z ∧
      Extends r I w z ∧ Done r z n := by
  obtain ⟨c,xs,s,v,name,t,J,Q,stmt,nm,rules,inv,rest⟩ := h
  obtain ⟨y,u,run,inv',valid⟩ := runs_nodes rules inv
  obtain ⟨b,p,i,j,k,l,close,abs,add,cache,ext,record⟩ := rest y u inv' valid
  obtain ⟨z,finish,ext',done⟩ := runs_finish record
  refine ⟨z,?_,ext.trans ext',done⟩
  unfold Replay.replayFresh
  apply RunsT.bind (get_state r w)
  apply RunsT.bind (get_state r _)
  apply RunsT.bind stmt
  apply RunsT.bind nm
  apply RunsT.bind (runs_update r t fun a => {a with auxPrefix := name, auxIdx := 0})
  apply RunsT.bind run
  refine RunsT.bind (u := restore r w u) (a := ()) ?_ ?_
  · rfl
  apply RunsT.bind close
  apply RunsT.bind abs
  apply RunsT.bind add
  apply RunsT.bind (get_state r k)
  dsimp only
  split at cache
  · rw [ite_eq_left (by assumption)]
    apply RunsT.bind cache
    exact finish
  · rw [ite_eq_right (by assumption)]
    subst l
    exact finish

private theorem get_maps (r : LocalFrame) (w : World) :
    RunsT r w (liftM getMaps) (vocabulary r w) (current r.parent w).state := rfl

/-- Conditions on the two external sources of proofs. For a cached name
    there is no requirement that it exist or have the right statement. -/
structure KnownSteps (r : LocalFrame) (rsl : Replay.Resolver) (I : World → Prop)
    (maps : Maps) (w : World) (n : String) (th : Thm) : Prop where
  read : Extends r I w (current r.parent w).state
  stable : (vocabulary r w).thms[n]? = maps.thms[n]?
  registered : ∀ p, maps.thms[n]? = some p →
    ∃ c xs s t q u,
      RunsT r (current r.parent w).state (Replay.storedStatement rsl th) (c,xs,s) t ∧
      RunsT r t (liftM (certify s!"the theorem '{n}'" s p)) q u ∧
      Extends r I w u ∧ Recordable r rsl I u n th q
  cached : ∀ d, maps.thms[n]? = none → (vocabulary r w).exported[n]? = some d →
    let t := (current r.parent w).state
    let u := (current r.parent t).state
    Extends r I w u ∧
    ∀ info, (env r.parent t).find? d = some info →
      ∃ c xs s z, RunsT r u (Replay.storedStatement rsl th) (c,xs,s) z ∧
        Extends r I w z ∧ ((info.type == s) = true → Recordable r rsl I z n th (.const d []))

theorem runs_known {n : String} {th : Thm} {maps : Maps}
    (h : KnownSteps r rsl I maps w n th) :
    ∃ o u, RunsT r w (Replay.knownProof rsl n th) o u ∧ Extends r I w u ∧
      (o = none → maps.thms.contains n = false) ∧
      ∀ p, o = some p → Recordable r rsl I u n th p := by
  unfold Replay.knownProof
  cases ht : maps.thms[n]? with
  | some p =>
    obtain ⟨c,xs,s,t,q,u,stmt,cert,ext,rec⟩ := h.registered p ht
    refine ⟨some q,u,?_,ext,by simp,by intro _ e; cases e; exact rec⟩
    apply RunsT.bind (get_maps r w)
    simp only [h.stable,ht]
    apply RunsT.bind stmt
    apply RunsT.bind cert
    exact RunsT.pure _
  | none =>
    have miss : maps.thms.contains n = false := by
      simp [_root_.Std.HashMap.contains_eq_isSome_getElem?,ht]
    let t := (current r.parent w).state
    have get : RunsT r t getEnv (env r.parent t) (current r.parent t).state := rfl
    cases hd : (vocabulary r w).exported[n]? with
    | none =>
      refine ⟨none,_,?_,h.read,fun _ => miss,by simp⟩
      apply RunsT.bind (get_maps r w)
      simp only [h.stable,ht,hd]
      exact RunsT.pure _
    | some d =>
      obtain ⟨ext,found⟩ := h.cached d ht hd
      cases he : (env r.parent t).find? d with
      | none =>
        refine ⟨none,_,?_,ext,fun _ => miss,by simp⟩
        apply RunsT.bind (get_maps r w)
        simp only [h.stable,ht,hd]
        apply RunsT.bind get
        simp only [he]
        exact RunsT.pure _
      | some info =>
        obtain ⟨c,xs,s,z,stmt,post,hit⟩ := found info he
        refine ⟨if info.type == s then some (.const d []) else none,z,?_,post,fun _ => miss,?_⟩
        · apply RunsT.bind (get_maps r w)
          simp only [h.stable,ht,hd]
          apply RunsT.bind get
          simp only [he]
          apply RunsT.bind stmt
          exact RunsT.pure _
        · split
          · intro _ e; cases e
            exact hit ‹_›
          · simp

/-- Single-theorem contracts. The invariant may describe only reachable
    worlds. An old cache entry need not be correct: knownProof may miss.
    A registered counterpart, in contrast, must supply a usable proof. -/
structure StoreRules (r : LocalFrame) (rsl : Replay.Resolver) (I : World → Prop)
    (vertices : List String) (maps : Maps) : Prop where
  read : ∀ w, I w → Extends r I w (state r w).state
  known : ∀ w n th, I w → n ∈ vertices → r.context.stored n = some th →
    KnownSteps r rsl I maps w n th
  fresh : ∀ w n th, I w → n ∈ vertices → r.context.stored n = some th →
    (∀ m, Graph.Subproof th.prf (.stored m) → Done r w m) →
    FreshSteps r rsl I w n th

variable {vertices : List String} {maps : Maps} {cache : Replay.Cache}

private theorem run_job (laws : StoreRules r rsl I vertices maps)
    {n : String} {th : Thm} {code : Array Node} (h : I w) (hn : n ∈ vertices)
    (entry : r.context.stored n = some th)
    (full : ¬ Done r w n → maps.thms.contains n = false →
      cache.contains n = false → code = linearize th.prf)
    (deps : ∀ m ∈ storedNames code, Done r w m) :
    ∃ stale z, RunsT r w (Replay.replayJob rsl cache n th code) stale z ∧
      Extends r I w z ∧ (if stale then n ∈ cache else Done r z n) := by
  have read := laws.read _ h
  unfold Replay.replayJob
  by_cases done : Done r w n
  · refine ⟨false,_,?_,read,read.keep n done⟩
    apply RunsT.bind (get_state r w)
    unfold Done at done
    rw [ite_eq_left done]
    exact RunsT.pure _
  obtain ⟨o,u,run,ex,miss,hit⟩ := runs_known (laws.known _ _ _ read.inv hn entry)
  cases o with
  | some p =>
    obtain ⟨z,finish,ex',ok⟩ := runs_finish (hit p rfl)
    refine ⟨false,z,?_,read.trans (ex.trans ex'),ok⟩
    apply RunsT.bind (get_state r w)
    unfold Done at done
    rw [ite_eq_right done]
    apply RunsT.bind run
    apply RunsT.bind finish
    exact RunsT.pure _
  | none =>
    cases hc : cache.contains n with
    | true =>
      refine ⟨true,u,?_,read.trans ex,_root_.Std.HashMap.contains_iff_mem.mp hc⟩
      apply RunsT.bind (get_state r w)
      unfold Done at done
      rw [ite_eq_right done]
      apply RunsT.bind run
      simp only [↓reduceIte]
      exact RunsT.pure _
    | false =>
      have eq := full done (miss rfl) hc
      subst code
      obtain ⟨z,fresh,ex',ok⟩ := runs_fresh <| laws.fresh u n th ex.inv hn entry fun m hm =>
        (read.trans ex).keep m (deps m ((Graph.storedNames_exact _ _).mpr hm))
      refine ⟨false,z,?_,read.trans (ex.trans ex'),ok⟩
      apply RunsT.bind (get_state r w)
      unfold Done at done
      rw [ite_eq_right done]
      apply RunsT.bind run
      simp only [Bool.false_eq_true,↓reduceIte]
      apply RunsT.bind fresh
      exact RunsT.pure _

private def skip (r : LocalFrame) (w : World) (maps : Maps) (cache : Replay.Cache) (n : String) :=
  (state r w).val.storedDone.contains n || maps.thms.contains n || cache.contains n

private def Pass (r : LocalFrame) (rsl : Replay.Resolver) (cache : Replay.Cache)
    (w : World) (jobs : List Job) (post : Option String → World → Prop) : Prop :=
  ∃ stale z, RunsT r w (Replay.replayJobs rsl r.context.stored cache jobs) stale z ∧ post stale z

/-- Replay a prefix and then its continuation. A cache invalidation can
    interrupt the prefix only at a key that is still in the cache. -/
private theorem run_prefix (laws : StoreRules r rsl I vertices maps)
    (read : Extends r I w u) {rev : List Job}
    (ord : Ordered (fromStore r.context.stored (skip r w maps cache)) rev)
    (domain : ∀ j ∈ rev, j.1 ∈ vertices)
    (post : Option String → World → Prop)
    (retry : ∀ n ∈ cache, ∀ v, Extends r I w v → post (some n) v)
    (tail : List Job)
    (next : ∀ v, Extends r I w v → (∀ m ∈ rev.map Prod.fst, Done r v m) →
      Pass r rsl cache v tail post) :
    Pass r rsl cache u (rev.reverse ++ tail) post := by
  induction ord generalizing tail with
  | nil => exact next u read (by simp)
  | @add n code rest _ load _ deps ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    apply ih (fun j h => domain j (.tail _ h))
    intro v ext done
    cases entry : r.context.stored n with
    | none => simp [fromStore,entry] at load
    | some th =>
      have full : ¬ Done r v n → maps.thms.contains n = false →
          cache.contains n = false → code = linearize th.prf := by
        intro fresh unmapped uncached
        have absent := mt (ext.keep n) fresh
        unfold Done at absent
        simpa [fromStore,entry,skip,absent,unmapped,uncached,eq_comm] using load
      obtain ⟨stale,z,run,progress,h⟩ := run_job laws ext.inv
        (domain _ (.head _)) entry full (fun m hm => done _ (deps m hm))
      cases stale with
      | true =>
        refine ⟨some n,z,?_,retry n h z (ext.trans progress)⟩
        rw [Replay.replayJobs,entry]
        apply RunsT.bind run
        exact RunsT.pure _
      | false =>
        obtain ⟨o,t,rest',goal⟩ := next z (ext.trans progress)
          (List.forall_mem_cons.mpr ⟨h,fun m hm => progress.keep _ (done m hm)⟩)
        refine ⟨o,t,?_,goal⟩
        rw [Replay.replayJobs,entry]
        apply RunsT.bind run
        exact rest'

theorem runs_stored_loop {w : World} {key : String} (dag : Dependencies r.context.stored [key])
    (laws : StoreRules r rsl I dag.vertices maps) (h : I w) (cache : Replay.Cache) :
    ∃ z, RunsT r w (Replay.trStoredLoop rsl key r.context.stored maps cache) () z ∧
      Extends r I w z ∧ Done r z key := by
  have read := laws.read _ h
  obtain ⟨jobs,plan,ord,_,roots,_,domain⟩ := fromStore_total dag (skip r w maps cache)
  let post := fun (stale : Option String) v => Extends r I w v ∧
    match stale with
    | none => Done r v key
    | some n => n ∈ cache
  have pass : Pass r rsl cache (state r w).state jobs post := by
    have hp := run_prefix laws read ord (fun j hj => domain j (List.mem_reverse.mp hj))
      post (fun _ hm _ ext => ⟨ext,hm⟩) [] (by
        intro v ext done
        have mem := roots key (.head _)
        refine ⟨none,v,?_,ext,done key (by simpa using mem)⟩
        rw [Replay.replayJobs]; exact RunsT.pure _)
    simpa using hp
  obtain ⟨o,t,run,ext,branch⟩ := pass
  rw [Replay.trStoredLoop.eq_def]
  cases o with
  | none =>
    refine ⟨t,?_,ext,branch⟩
    apply RunsT.bind (get_state r w)
    unfold skip at plan
    simp only [plan]
    apply RunsT.bind run
    exact RunsT.pure _
  | some n =>
    have hit : n ∈ cache := branch
    obtain ⟨z,rest,ext',done⟩ := runs_stored_loop dag laws ext.inv (cache.erase n)
    refine ⟨z,?_,ext.trans ext',done⟩
    apply RunsT.bind (get_state r w)
    unfold skip at plan
    simp only [plan]
    apply RunsT.bind run
    simp only [hit,↓reduceDIte]
    exact rest
termination_by cache.size
decreasing_by exact Replay.cache_decreases hit

def snapshot (r : LocalFrame) (w : World) := vocabulary r (state r w).state

theorem runs_stored {key : String} (dag : Dependencies r.context.stored [key])
    (laws : StoreRules r rsl I dag.vertices (snapshot r w))
    (introMaps : I w → Extends r I (state r w).state (current r.parent (state r w).state).state)
    (h : I w) :
    ∃ z, RunsT r w (Replay.trStored rsl key) () z ∧ Extends r I w z ∧ Done r z key := by
  have first := laws.read _ h
  unfold Replay.trStored
  by_cases done : Done r w key
  · refine ⟨_,?_,first,first.keep _ done⟩
    apply RunsT.bind (get_state r w)
    unfold Done at done
    rw [ite_eq_left done]
    exact RunsT.pure _
  · have pre := first.trans (introMaps h)
    obtain ⟨z,run,post,hit⟩ := runs_stored_loop dag laws pre.inv (snapshot r w).exported
    refine ⟨z,?_,pre.trans post,hit⟩
    apply RunsT.bind (get_state r w)
    unfold Done at done
    rw [ite_eq_right done]
    apply RunsT.bind (show RunsT r (state r w).state read r.context (state r w).state from rfl)
    apply RunsT.bind (get_maps r _)
    exact run

def resolved (r : LocalFrame) := Replay.resolve r.context.signature

private theorem single {α : Type} {x : α} {f : α → TransM Unit}
    (h : RunsT r w (f x) () u) :
    RunsT r w (forIn [x] PUnit.unit fun n _ => do f n; pure (.yield PUnit.unit)) PUnit.unit u := by
  rw [List.forIn_cons]
  refine RunsT.bind (a := ForInStep.yield PUnit.unit) (u := u) ?_ ?_
  · apply RunsT.bind h; exact RunsT.pure _
  · exact RunsT.pure _

def reset (r : LocalFrame) (w : World) :=
  update r w fun s => {s with tmHashes := .mk ∅, terms := {}}

theorem runs_leaf {key : String} {x : Res}
    (hit : (state r (reset r w)).val.storedDone[key]? = some x) :
    RunsT r w (Replay.trNodes rsl (linearize (.stored key))) (Replay.stats [] x)
      (state r (reset r w)).state := by
  have leaf : linearize (.stored key) = #[⟨.stored key,[],0⟩] := by
    unfold linearize
    rw [(annotateFast _).property]
    simp [annotate, HPrf.leaf, linearize.go, indexOf?, HPrf.hash, HPrf.prf,
      HPrf.premises]
  have get : RunsT r (reset r w) (Replay.trNode rsl (.stored key) []) x
      (state r (reset r w)).state := by
    rw [Replay.trNode]
    apply RunsT.bind (get_state r _)
    simp only [hit]
    exact RunsT.pure _
  rw [leaf]
  unfold Replay.trNodes
  apply RunsT.bind (show RunsT r w Replay.resetTerms () (reset r w) from rfl)
  dsimp only
  rw [_root_.Std.Legacy.Range.forIn_eq_forIn_range']
  let nodes : Array Node := #[⟨.stored key,[],0⟩]
  have step : RunsT r (reset r w) (Replay.trAt rsl nodes (Array.mkEmpty 1) 0)
      #[Replay.stats [] x] (state r (reset r w)).state := by
    unfold Replay.trAt
    dsimp only
    refine RunsT.bind (a := Array.mkEmpty 1) (u := reset r w) ?_ ?_
    · rfl
    · apply RunsT.bind get
      rfl
  have scan : Scan r (Replay.trAt rsl nodes) [0] (Array.mkEmpty 1) (reset r w)
      #[Replay.stats [] x] (state r (reset r w)).state := .cons step .nil
  have size : (#[⟨.stored key,[],0⟩] : Array Node).size = 1 := rfl
  simp only [size,_root_.Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,
    Nat.div_one,List.range'_succ,List.range'_zero]
  apply RunsT.bind scan.runs
  rfl

theorem runs_named {key : String} (dag : Dependencies r.context.stored [key])
    (laws : StoreRules r (resolved r) I dag.vertices (snapshot r w))
    (introMaps : I w → Extends r I (state r w).state (current r.parent (state r w).state).state)
    (h : I w) (retain : ∀ z, I z → Done r z key → Done r (reset r z) key) :
    ∃ z x, RunsT r w (trPrf (.stored key)) (Replay.stats [] x) (state r (reset r z)).state ∧
      I z ∧ (state r (reset r z)).val.storedDone[key]? = some x := by
  obtain ⟨z,run,post,hit⟩ := runs_stored dag laws introMaps h
  have mem := retain z post.inv hit
  rw [Done,_root_.Std.HashMap.contains_eq_isSome_getElem?,Option.isSome_iff_exists] at mem
  obtain ⟨x,hx⟩ := mem
  refine ⟨z,x,?_,post.inv,hx⟩
  unfold trPrf
  refine RunsT.bind (a := resolved r) (u := w) ?_ ?_
  · rfl
  unfold Replay.trPrf
  dsimp only
  rw [Statement.stored_dependency]
  apply RunsT.bind (single (f := Replay.trStored (resolved r)) run)
  exact runs_leaf hx

open Statement

/-- Obligations for the proof returned by the stored lookup. These begin
    *after* replay. Neither the result of replay nor a receipt is assumed. -/
structure Publication (k : Frame) (w : World) (th : Thm) (store witness : String → Option Thm)
    (n : Name) (y : Res) (u : World) where
  steps : RawSteps (start k w th store witness n).1 th n
  result : steps.res = y
  world : steps.w1 = u
  preserve : env (checkedFrame k w).1 (leave (start k w th store witness n).1 steps.last) =
    env (start k w th store witness n).1.parent steps.last
  nativeSteps : ∀ raw : Raw th,
    RawReady raw n (env (start k w th store witness n).1.parent steps.last) →
    NativeSteps (checkedFrame k w).1 (leave (start k w th store witness n).1 steps.last) raw n

/-- Local requirements at the replay and publication sites. The predicate
    C is checked at the last vocabulary read before adding the raw theorem.
    In particular it need not mention the final environment. -/
def LocalSteps (k : Frame) (w : World) (th : Thm) (store witness : Store)
    (n : Name) (key : String) (dag : Dependencies store [key]) (I : World → Prop)
    (C : Maps → Prop) : Prop :=
  let (a,b) := start k w (th.store key) store witness n
  StoreRules a (resolved a) I dag.vertices (snapshot a b) ∧
  Extends a I (state a b).state (current a.parent (state a b).state).state ∧
  I b ∧ (∀ z, I z → Done a z key → Done a (reset a z) key) ∧
  ∀ z x, I z → (state a (reset a z)).val.storedDone[key]? = some x →
    ∀ src, store key = some src → ∃ p : Publication k w (src.store key) store witness n
      (Replay.stats [] x) (state a (reset a z)).state, C (vocabulary a p.steps.w8)

private theorem run_with {k : Frame} {th : Thm} {store witness : Store}
    {key : String} {n : Name} {C : Maps → Prop} {dag : Dependencies store [key]}
    (entry : store key = some th) (localSteps : LocalSteps k w th store witness n key dag I C)
    (coverage : ∀ m, C m → Covers ⟨th.thy,m⟩) :
    ∃ (receipt : Receipt (th.store key) n) (z : World),
      Runs k w (exportCertified (th.store key) store n witness) receipt z ∧
      receipt.env = env k z ∧ C (mapExt.getState (env k z)) := by
  let a := (start k w (th.store key) store witness n).1
  let b := (start k w (th.store key) store witness n).2
  obtain ⟨laws,maps,h,keep,pub⟩ := localSteps
  obtain ⟨v,x,run,inv,hit⟩ := runs_named (r := a) (w := b) (key := key) dag laws
    (fun _ => maps) h keep
  obtain ⟨p,hp⟩ := pub v x inv hit th entry
  have replay : RunsT a b (trPrf (th.store key).prf) p.steps.res p.steps.w1 := by
    rw [p.result,p.world]
    exact run
  obtain ⟨receipt,z,ok,saved,_,stable⟩ := runs_certified (k := k) (w := w) (store := store)
    (witness := witness) p.steps (coverage _ hp) replay p.preserve p.nativeSteps
  exact ⟨receipt,z,ok,saved,by rwa [stable]⟩

/-- The actual call made by the frontend, conditional on local replay,
    heap, proof construction and kernel laws. The graph hypothesis concerns
    the original store. The meaning concerns the final environment, including
    the effect of auditing the public theorem. -/
theorem runs_hol_export {k : Frame} {th : Thm} {store witness : String → Option Thm}
    {key : String} {n : Name} (entry : store key = some th)
    (std : th.thy.decls.standard = true) (dag : Dependencies store [key])
    (localSteps : LocalSteps k w th store witness n key dag I (fun m => Covers ⟨th.thy,m⟩)) :
    ∃ (receipt : Receipt (th.store key) n) (z : World),
      Runs k w (exportCertified (th.store key) store n witness) receipt z ∧
      receipt.env = env k z ∧ HasTheorem (env k z) n receipt.target ∧
      ∃ raw, Represents (mapExt.getState (env k z)) th raw ∧
        HasTheorem (env k z) (n ++ `raw) raw ∧
        HasTheorem (env k z) (n ++ `correspondence)
          (mkApp3 (.const ``Eq [1]) (.sort 0) raw receipt.target) ∧
        (∃ M, Model th.thy.decls M) ∧
        ∀ M, Model th.thy.decls M → ∀ D : Interpretation M,
          Faithful ⟨th.thy,mapExt.getState (env k z)⟩ D → ∀ δ, D.closed [] δ raw := by
  obtain ⟨receipt,z,ok,saved,_⟩ := run_with entry localSteps (fun _ h => h)
  obtain ⟨decl,raw,rep,reg,eq,hs⟩ := hol_export_correct receipt
  refine ⟨receipt,z,ok,saved,?_⟩
  rw [← saved]
  exact ⟨decl,raw,rep,reg,eq,standard_has_model th.thy.wf std,fun M hM _ f δ => (hs M hM δ).closed f⟩

/-- The *input* table determines the raw statement in the final kernel
    environment. Replay may populate caches. The remaining local laws
    include the preservation of the type and constant registrations until
    the raw statement is closed, but no final coverage or faithfulness. -/
theorem runs_eligible {k : Frame} {th : Thm} {store witness : Store}
    {key : String} {n : Name} {dag : Dependencies store [key]}
    {M : Interp} {D : Interpretation M} (entry : store key = some th)
    (h : Eligible (env k w) th.thy store key dag D)
    (steps : LocalSteps k w th store witness n key dag I (SameSymbols (mapExt.getState (env k w)))) :
    ∃ (receipt : Receipt (th.store key) n) (z : World) (raw : Expr),
      Runs k w (exportCertified (th.store key) store n witness) receipt z ∧
      receipt.env = env k z ∧
      compile (mapExt.getState (env k w)) th = some raw ∧
      compile (mapExt.getState (env k z)) th = some raw ∧
      HasTheorem (env k z) (n ++ `raw) raw ∧
      HasTheorem (env k z) (n ++ `correspondence)
        (mkApp3 (.const ``Eq [1]) (.sort 0) raw receipt.target) ∧
      HasTheorem (env k z) n receipt.target ∧ ∀ δ, D.closed [] δ raw := by
  obtain ⟨receipt,z,ok,saved,stable⟩ := run_with entry steps (fun _ s => s.covers h.faithful.toCovers)
  obtain ⟨raw,hc⟩ := compile_total th h.faithful.toCovers
  have hc' := (stable.compile_eq th).symm.trans hc
  have accepted : validate (env k z) (mapExt.getState (env k z)) th n = some receipt.target := by
    rw [← saved]
    exact receipt.accepted
  have checked : (validated (env k z) th n).isSome = true := by
    unfold validated
    split <;> simp_all
  obtain ⟨info,lookup,reg,eq,pub⟩ := (validated_iff hc').mp checked
  have target : info.type = receipt.target := by
    simp [validate,hc',lookup,(hasTheorem_iff ..).mpr reg,(hasTheorem_iff ..).mpr eq,
      (hasTheorem_iff ..).mpr pub,guard] at accepted
    exact accepted
  rw [target] at eq pub
  refine ⟨receipt,z,raw,ok,saved,hc,hc',reg,eq,pub,?_⟩
  let src : Thm := ⟨th.thy,th.hyps,th.concl,th.prf,h.derive (dag.roots_mem _ (.head _)) entry⟩
  have rep : Represents (mapExt.getState (env k w)) src raw := compile_correct hc
  exact fun δ => (rep.satisfies h.model δ).closed h.faithful

end HOL.Export.Execution
