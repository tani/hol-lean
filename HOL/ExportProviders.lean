import HOL.ExportReplay

/- Operational lemmas for manually registered defining equations. -/
namespace HOL.Export.Execution
open Lean Statement
variable {r : LocalFrame} {w : World} {c : String} {m : HOL.Export.ConstMap} {σ : Ty}

theorem maps_read (r : LocalFrame) (w : World) :
    RunsT r w (liftM getMaps) (vocabulary r w) (current r.parent w).state := rfl

theorem manual {s : Replay.Signature} {d : Decl}
    (decl : r.context.consts[c]? = some (d,σ))
    (hm : (vocabulary r w).consts[c]? = some m) (ha : m.auto = false) :
    ∃ v, RunsT r w ((Replay.resolve s).constMap c) (m,σ) v := by
  rw [Replay.resolve.eq_def]
  dsimp only
  split
  · unfold Replay.constMap
    refine ⟨(state r (current r.parent w).state).state,?_⟩
    apply RunsT.bind (show RunsT r w read r.context w from rfl)
    simp only [decl]
    apply RunsT.bind (maps_read r w)
    simp only [hm,ha]
    rfl
  · refine ⟨(current r.parent w).state,?_⟩
    apply RunsT.bind (show RunsT r w read r.context w from rfl)
    simp only [decl]
    apply RunsT.bind (maps_read r w)
    simp only [hm]
    rfl

/-- Compatibility between kernel and Meta operations on a particular
    registered proof. A syntactic hit needs no conversion check or hint.
    This concerns actual proof terms, not the special unelaborated rfl marker. -/
structure ProofOps (r : LocalFrame) (w : World) (proof actual s : Expr) : Prop where
  term : proof.isConstOf ``rfl = false
  infer : ∃ v, RunsT r w (liftM (Meta.inferType proof)) actual v
  convert : ∀ v, RunsT r w (liftM (Meta.inferType proof)) actual v → (actual == s) = false →
    ∃ u q z, RunsT r v (liftM (withoutModifyingState (Meta.isDefEq actual s))) true u ∧
      RunsT r u (liftM (Meta.mkExpectedTypeHint proof s)) q z

theorem ProofOps.certify {proof actual s : Expr} (ops : ProofOps r w proof actual s) (what : String) :
    ∃ q z, RunsT r w (liftM (HOL.Export.certify what s proof)) q z := by
  obtain ⟨v,hi⟩ := ops.infer
  unfold HOL.Export.certify
  simp only [ops.term,Bool.false_eq_true,↓reduceIte]
  cases h : actual == s with
  | true =>
    refine ⟨proof,v,?_⟩
    apply Runs.bind (x := Meta.inferType proof) hi
    simp only [h, ↓reduceIte]
    rfl
  | false =>
    obtain ⟨u,q,z,conv,hint⟩ := ops.convert v hi h
    refine ⟨q,z,?_⟩
    apply Runs.bind (x := Meta.inferType proof) hi
    simp only [h,Bool.false_eq_true,↓reduceIte]
    apply Runs.bind (x := withoutModifyingState (Meta.isDefEq actual s)) conv
    exact hint

/-- The syntax and binder operations demanded at one use of a definition.
    On a cache miss the closed statement must agree with independent
    compilation and the primitive operations must respect the kernel checks. -/
def GivenOps (r : LocalFrame) (w : World) (E : Environment) (th : Thm)
    (what : String) (tvs : List String) (proof : Expr) : Prop :=
  ∃ a i ps j vs l,
    RunsT r w (Replay.trTm (resolved r) [] th.concl) a i ∧
    TypeParams r tvs i ps j ∧ RunsT r j (collect {} a) vs l ∧
    ((state r l).val.certified[what]? = none →
      ∀ s actual, compile (mapExt.getState E) th = some s →
      Lean.Kernel.check E {} proof = .ok actual →
      Lean.Kernel.isDefEq E {} actual s = .ok true →
      ∃ b, RunsT r (state r l).state (abstractVars true (args ps ++ vs.terms.map Expr.fvar) a) s b ∧
        ProofOps r b proof actual s)

theorem runs_given {E : Environment} {th : Thm} {what : String} {tvs : List String}
    {proof actual s : Expr} (ops : GivenOps r w E th what tvs proof)
    (hc : compile (mapExt.getState E) th = some s)
    (hk : Lean.Kernel.check E {} proof = .ok actual)
    (he : Lean.Kernel.isDefEq E {} actual s = .ok true) :
    ∃ y z, RunsT r w (Replay.trGiven (resolved r) what th.concl tvs proof) y z := by
  obtain ⟨a,i,ps,j,vs,l,tm,params,free,cold⟩ := ops
  let xs := args ps ++ vs.terms.map Expr.fvar
  have get : RunsT r l get (state r l).val (state r l).state := rfl
  unfold Replay.trGiven
  cases cache : (state r l).val.certified[what]? with
  | some p =>
    refine ⟨⟨a,p.beta xs,1,1⟩,(state r l).state,?_⟩
    apply RunsT.bind tm
    apply RunsT.bind (params.runs #[])
    apply RunsT.bind free
    apply RunsT.bind get
    simp only [cache]
    rfl
  | none =>
    obtain ⟨b,abs,check⟩ := cold cache s actual hc hk he
    obtain ⟨q,z,cert⟩ := check.certify what
    refine ⟨⟨a,q.beta xs,1,1⟩,update r z (fun t => {t with certified := t.certified.insert what q}),?_⟩
    apply RunsT.bind tm
    apply RunsT.bind (params.runs #[])
    apply RunsT.bind free
    apply RunsT.bind get
    simp only [cache]
    apply RunsT.bind abs
    apply RunsT.bind cert
    rfl

open _root_.Std (HashMap)
private abbrev Tables := HashMap String (Decl × Ty) × HashMap String Decl × Replay.Signature

/-- The three accumulators of mkContext', with an arbitrary initial state. -/
private def tables (ds : Decls) (acc : Tables) : Tables :=
  forIn (m := Id) ds acc fun d acc => do
    let mut cs := acc.1
    let mut ts := acc.2.1
    let mut sig := acc.2.2
    for (c, σ) in d.tmConsts do
      cs := cs.insert c (d, σ)
      sig := sig.insert (false,c)
    for (c, _) in d.tyConsts do
      ts := ts.insert c d
      sig := sig.insert (true,c)
    return .yield (cs,ts,sig)

private theorem tables_cons (d : Decl) (ds : Decls) (acc : Tables) :
    tables (d :: ds) acc = tables ds (tables [d] acc) := by
  simp [tables, pure, bind]

private theorem tables_const {ds : Decls} (wf : ds.Wf) (acc : Tables) :
    (∀ d ∈ ds, ∀ c σ, (c,σ) ∈ d.tmConsts → (tables ds acc).1[c]? = some (d,σ)) ∧
    (∀ c, c ∉ ds.tmConsts.map Prod.fst → (tables ds acc).1[c]? = acc.1[c]?) := by
  induction wf generalizing acc with
  | nil => exact ⟨(fun _ h => by cases h), fun _ _ => rfl⟩
  | @cons d ds _ ok ih =>
    rw [tables_cons]
    obtain ⟨later,keep⟩ := ih (tables [d] acc)
    obtain ⟨disjoint,nd⟩ := Theory.okDecl_consts ok
    constructor
    · intro u mem c σ hc
      rcases List.mem_cons.mp mem with rfl|old
      · rw [keep c (disjoint _ hc)]
        cases u <;> simp [Decl.tmConsts] at hc nd
        all_goals first | obtain ⟨rfl,rfl⟩ := hc | rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        all_goals simp [tables,Decl.tmConsts,Decl.tyConsts,pure,bind,_root_.Std.HashMap.getElem?_insert] <;> grind
      · exact later _ old c σ hc
    · intro c fresh
      simp only [Decls.tmConsts,List.flatMap_cons,List.map_append,List.mem_append,not_or] at fresh
      rw [keep c (by simpa [Decls.tmConsts] using And.intro fresh.1.2 fresh.2)]
      have miss := fresh.1.1
      cases d <;> simp [Decl.tmConsts] at miss
      all_goals simp [tables,Decl.tmConsts,Decl.tyConsts,pure,bind,_root_.Std.HashMap.getElem?_insert] <;> grind

private theorem tables_type {ds : Decls} (wf : ds.Wf) (acc : Tables) :
    (∀ d ∈ ds, ∀ c k, (c,k) ∈ d.tyConsts → (tables ds acc).2.1[c]? = some d) ∧
    (∀ c, c ∉ ds.tyConsts.map Prod.fst → (tables ds acc).2.1[c]? = acc.2.1[c]?) := by
  induction wf generalizing acc with
  | nil => exact ⟨(fun _ h => by cases h), fun _ _ => rfl⟩
  | @cons d ds _ ok ih =>
    rw [tables_cons]
    obtain ⟨later,keep⟩ := ih (tables [d] acc)
    obtain ⟨disjoint,_⟩ := Theory.okDecl_types ok
    constructor
    · intro u mem c k hc
      rcases List.mem_cons.mp mem with rfl|old
      · rw [keep c (disjoint _ hc)]
        cases u <;> simp [Decl.tyConsts] at hc
        all_goals obtain ⟨rfl,rfl⟩ := hc
        all_goals simp [tables,Decl.tmConsts,Decl.tyConsts,pure,bind]
      · exact later _ old c k hc
    · intro c fresh
      simp only [Decls.tyConsts,List.flatMap_cons,List.map_append,List.mem_append,not_or] at fresh
      rw [keep c fresh.2]
      have miss := fresh.1
      cases d <;> simp [Decl.tyConsts] at miss
      all_goals simp [tables,Decl.tmConsts,Decl.tyConsts,pure,bind,_root_.Std.HashMap.getElem?_insert] <;> grind

variable {T : Theory} {store witness : Schedule.Store} {d : Decl}

theorem context_const (mem : d ∈ T.decls) (hc : (c,σ) ∈ d.tmConsts) :
    (mkContext' T store witness).consts[c]? = some (d,σ) :=
  (tables_const T.wf (∅,∅,∅)).1 d mem c σ hc

theorem context_type {k : Nat} (mem : d ∈ T.decls) (hc : (c,k) ∈ d.tyConsts) :
    (mkContext' T store witness).types[c]? = some d :=
  (tables_type T.wf (∅,∅,∅)).1 d mem c k hc

/-- The dictionary at a use of a manual definition. The lookup, certificate
    and cache hit or miss are proved below. Only the low-level operations
    on individual terms, variables and kernel types are supplied here. -/
structure EquationOps (r : LocalFrame) (w : World) (E : Environment)
    (th : Thm) (c : String) (what : String) (tvs : List String) : Prop where
  stable : (vocabulary r w).consts[c]? = (mapExt.getState E).consts[c]?
  manual : ∀ m, (mapExt.getState E).consts[c]? = some m → m.auto = false
  given : ∀ m σ v p, (mapExt.getState E).consts[c]? = some m → m.proof? = some p →
    RunsT r w ((resolved r).constMap c) (m,σ) v → GivenOps r v E th what tvs p

variable {E : Environment} {φ : Term} {prf : Prf} {what : String} {tvs : List String}

private theorem equation_proof {e : Equation T prf c φ}
    (cert : CertifiedEquation E e) (decl : r.context.consts[c]? = some (d,σ))
    (ops : EquationOps r w E e.theoremOf c what tvs) :
    ∃ m proof u y z,
      RunsT r w ((resolved r).constMap c) (m,σ) u ∧ m.proof? = some proof ∧
      RunsT r u (Replay.trGiven (resolved r) what φ tvs proof) y z := by
  obtain ⟨m,p,s,actual,hm,hp,hc,hk,he⟩ := cert
  obtain ⟨u,read⟩ := manual (s := r.context.signature) decl (ops.stable.trans hm) (ops.manual _ hm)
  obtain ⟨y,z,ok⟩ := runs_given (ops.given m σ u p hm hp read) hc hk he
  exact ⟨m,p,u,y,z,read,hp,ok⟩

/-- Replay of a manual constant definition from the independently checked
    certificate. The signature and its traversal bound need no assumptions. -/
theorem definition_step {rhs : Term} (mem : Decl.constDef c rhs ∈ T.decls)
    (ctx : r.context = mkContext' T store witness)
    (cert : CertifiedEquation E (.constant mem))
    (ops : EquationOps r w E (Equation.constant mem).theoremOf c
      s!"the definition of '{c}'" (sortedVars rhs.typeOf)) :
    ∃ y z, Step r (resolved r) w (.definition c) [] y z := by
  have decl : r.context.consts[c]? = some (.constDef c rhs,rhs.typeOf) := by
    rw [ctx]; exact context_const mem (.head _)
  obtain ⟨m,p,u,y,z,lookup,hp,ok⟩ := equation_proof cert decl ops
  refine ⟨y,z,.definition ?_⟩
  unfold Replay.trDefinition
  apply RunsT.bind lookup
  apply RunsT.bind (show RunsT r u read r.context u from rfl)
  simp only [decl,hp]
  exact ok

theorem absRep_step {n a b vs P x} (mem : Decl.typeDef n a b vs P x ∈ T.decls)
    (ctx : r.context = mkContext' T store witness)
    (cert : CertifiedEquation E (.absRep mem))
    (ops : EquationOps r w E (Equation.absRep mem).theoremOf a
      s!"the constant '{a}' of a type definition" vs) :
    ∃ y z, Step r (resolved r) w (.typeDefAbsRep n) [] y z := by
  have ty : r.context.types[n]? = some (.typeDef n a b vs P x) := by
    rw [ctx]; exact context_type (k := vs.length) mem (.head _)
  have decl : r.context.consts[a]? =
      some (.typeDef n a b vs P x,.fn (Decl.repTy P) (Decl.newTy n vs)) := by
    rw [ctx]; exact context_const mem (.head _)
  obtain ⟨m,p,u,y,z,lookup,hp,ok⟩ := equation_proof cert decl ops
  refine ⟨y,z,.typeDefAbsRep ?_⟩
  unfold Replay.trTypeDef
  apply RunsT.bind (show RunsT r w read r.context w from rfl)
  simp only [ty,Bool.false_eq_true,↓reduceIte,Decl.typeDefAxioms,List.getElem?_cons_zero]
  apply RunsT.bind lookup
  simp only [hp]
  exact ok

theorem repAbs_step {n a b vs P x} (mem : Decl.typeDef n a b vs P x ∈ T.decls)
    (ctx : r.context = mkContext' T store witness)
    (cert : CertifiedEquation E (.repAbs mem))
    (ops : EquationOps r w E (Equation.repAbs mem).theoremOf b
      s!"the constant '{b}' of a type definition" vs) :
    ∃ y z, Step r (resolved r) w (.typeDefRepAbs n) [] y z := by
  have ty : r.context.types[n]? = some (.typeDef n a b vs P x) := by
    rw [ctx]; exact context_type (k := vs.length) mem (.head _)
  have decl : r.context.consts[b]? =
      some (.typeDef n a b vs P x,.fn (Decl.newTy n vs) (Decl.repTy P)) := by
    rw [ctx]; exact context_const mem (.tail _ (.head _))
  obtain ⟨m,p,u,y,z,lookup,hp,ok⟩ := equation_proof cert decl ops
  refine ⟨y,z,.typeDefRepAbs ?_⟩
  unfold Replay.trTypeDef
  apply RunsT.bind (show RunsT r w read r.context w from rfl)
  simp only [ty,↓reduceIte,Decl.typeDefAxioms,List.getElem?_cons_succ,List.getElem?_cons_zero]
  apply RunsT.bind lookup
  simp only [hp]
  exact ok

/-- A manual definition site identifies the request and the local primitive
    operations. It supplies neither the registered proof nor its validation. -/
inductive ManualSite (r : LocalFrame) (w : World) (E : Environment) (T : Theory) : Prf → Prop where
  | constant {c rhs} (mem : Decl.constDef c rhs ∈ T.decls) :
      EquationOps r w E (Equation.constant mem).theoremOf c
        s!"the definition of '{c}'" (sortedVars rhs.typeOf) → ManualSite r w E T (.definition c)
  | absRep {n a b vs P x} (mem : Decl.typeDef n a b vs P x ∈ T.decls) :
      EquationOps r w E (Equation.absRep mem).theoremOf a
        s!"the constant '{a}' of a type definition" vs → ManualSite r w E T (.typeDefAbsRep n)
  | repAbs {n a b vs P x} (mem : Decl.typeDef n a b vs P x ∈ T.decls) :
      EquationOps r w E (Equation.repAbs mem).theoremOf b
        s!"the constant '{b}' of a type definition" vs → ManualSite r w E T (.typeDefRepAbs n)

theorem eligible_definition {key j : String} {dag : Schedule.Dependencies store [key]}
    {M : Interp} {D : Interpretation M} {th : Thm}
    (h : Eligible E T store key dag D) (member : j ∈ dag.vertices) (read : store j = some th)
    (sub : Graph.Subproof th.prf prf) (ctx : r.context = mkContext' T store witness)
    (site : ManualSite r w E T prf) :
    ∃ y z, Step r (resolved r) w prf [] y z ∧ RunsT r w (Replay.trNode (resolved r) prf []) y z := by
  have cert := h.certificates j member th read prf sub
  suffices ∃ y z, Step r (resolved r) w prf [] y z by
    obtain ⟨y,z,step⟩ := this
    exact ⟨y,z,step,step.runs⟩
  cases site with
  | constant mem ops => exact definition_step mem ctx (cert _ _ (.constant mem)) ops
  | absRep mem ops => exact absRep_step mem ctx (cert _ _ (.absRep mem)) ops
  | repAbs mem ops => exact repAbs_step mem ctx (cert _ _ (.repAbs mem)) ops

end HOL.Export.Execution
