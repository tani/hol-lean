import HOL.ExportCheckHistory
import HOL.ExportDictionary
import HOL.ExportInterpretation
import HOL.Library.Export
import HOL.Frontend.Commands

/- Proof-producing checks for the actual library state. The metacommands
   compute a topological ranking and validate every reachable source proof;
   their certificate types are not trusted by the kernel. -/
namespace HOL.Export
open Lean Elab Command Statement Schedule

private theorem depends_rank {store : Store} {vertices : List String}
    {rank : String → Nat}
    (closed : ∀ n ∈ vertices, ∃ th, store n = some th ∧
      ∀ m, Graph.Subproof th.prf (.stored m) → m ∈ vertices ∧ rank m < rank n)
    {a b : String} (d : Depends store a b) (ha : a ∈ vertices) :
    b ∈ vertices ∧ rank b < rank a := by
  induction d with
  | direct hv sub =>
    obtain ⟨u, hu, hc⟩ := closed _ ha
    have e : u = _ := Option.some.inj (hu.symm.trans hv)
    subst e
    exact hc _ sub
  | trans _ _ ih jh =>
    obtain ⟨hm, lt⟩ := ih ha
    exact ⟨(jh hm).1, Nat.lt_trans (jh hm).2 lt⟩

/-- Validate a finite, closed, ranked dependency graph. The ranking is data
    computed by the caller; this function proves from its inequalities that the
    store is acyclic. -/
def checkDag (store : Store) (vertices roots : List String) (rank : String → Nat)
    (index : String → Option Nat) :
    Except String (PLift (Dependencies store roots)) :=
  if h : ((vertices.all (fun n => match store n with
        | some th => (storedNames (linearize th.prf)).all fun m =>
            match index m with
            | some i => (match vertices[i]? with
                | some k => k == m && decide (rank m < rank n)
                | none => false)
            | none => false
        | none => false) = true) ∧
      (roots.all (fun n => match index n with
        | some i => match vertices[i]? with
            | some k => k == n
            | none => false
        | none => false) = true)) then
    .ok ⟨{
      vertices := vertices
      roots_mem := fun n hn => by
        have hit := List.all_eq_true.mp h.2 n hn
        match hindex : index n with
        | none => simp [hindex] at hit
        | some i =>
          match hvert : vertices[i]? with
          | none => simp [hindex, hvert] at hit
          | some k =>
            simp [hindex, hvert] at hit
            exact List.mem_iff_getElem?.mpr ⟨i, by simpa [hit] using hvert⟩
      closed := fun n hn => by
        have hn' := List.all_eq_true.mp h.1 n hn
        split at hn' <;> rename_i th hs
        · exact ⟨th, hs, fun m hm => by
            have hm' := List.all_eq_true.mp hn' m ((Graph.storedNames_exact _ _).mpr hm)
            match hindex : index m with
            | none => simp [hindex] at hm'
            | some i =>
              match hvert : vertices[i]? with
              | none => simp [hindex, hvert] at hm'
              | some k =>
                simp [hindex, hvert, beq_iff_eq] at hm'
                exact List.mem_iff_getElem?.mpr ⟨i, by simpa [hm'.1] using hvert⟩⟩
        · contradiction
      acyclic := fun n hn d =>
        Nat.lt_irrefl (rank n) (depends_rank (fun n hn => by
          have hn' := List.all_eq_true.mp h.1 n hn
          split at hn' <;> rename_i th hs
          · exact ⟨th, hs, fun m hm => by
              have hm' := List.all_eq_true.mp hn' m ((Graph.storedNames_exact _ _).mpr hm)
              match hindex : index m with
              | none => simp [hindex] at hm'
              | some i =>
                match hvert : vertices[i]? with
                | none => simp [hindex, hvert] at hm'
                | some k =>
                  simp [hindex, hvert, beq_iff_eq] at hm'
                  exact ⟨List.mem_iff_getElem?.mpr ⟨i, by simpa [hm'.1] using hvert⟩, hm'.2⟩⟩
          · contradiction) d hn).2
    }⟩
  else .error "invalid dependency graph"

/-- Combine the independently checkable certificates into the semantic
    eligibility record. The interpretation remains an explicit premise when
    no coherence proof is supplied. -/
theorem eligible_of_checked {E : Environment} {T : Theory} {store : Store}
    {key : String} {dag : Dependencies store [key]} {M : Interp}
    {D : Interpretation M}
    (std : T.decls.standard = true) (model : Model T.decls M)
    (faithful : Faithful ⟨T, mapExt.getState E⟩ D)
    (hist : ∀ n ∈ dag.vertices, ∀ th, store n = some th →
      History T store th.prf th.hyps th.concl)
    (cert : ∀ n ∈ dag.vertices, ∀ th, store n = some th →
      ∀ p, Graph.Subproof th.prf p → ∀ c φ (e : Equation T p c φ),
        CertifiedEquation E e) : Eligible E T store key dag D :=
  ⟨std, model, faithful, hist, cert⟩

/-- A coherent target reading constructs the faithful interpretation used by
    `Eligible`; no target interpretation is assumed in advance. -/
theorem eligible_from_coherence {E : Environment} {T : Theory} {store : Store}
    {key : String} {dag : Dependencies store [key]} {M : Interp}
    (std : T.decls.standard = true) (model : Model T.decls M)
    (coh : ReadingCoherence ⟨T, mapExt.getState E⟩ M)
    (covers : Covers ⟨T, mapExt.getState E⟩)
    (hist : ∀ n ∈ dag.vertices, ∀ th, store n = some th →
      History T store th.prf th.hyps th.concl)
    (cert : ∀ n ∈ dag.vertices, ∀ th, store n = some th →
      ∀ p, Graph.Subproof th.prf p → ∀ c φ (e : Equation T p c φ),
        CertifiedEquation E e) :
    Eligible E T store key dag (ReadingCoherence.interpretation coh) :=
  eligible_of_checked std model (ReadingCoherence.faithful coh covers) hist cert

-- The imported library's dictionary, proofs and dependency ordering are all
-- validated when this module is compiled.
run_cmd do
  let st ← HOL.Frontend.getHol
  let env ← getEnv
  let T := st.theory
  match ← liftTermElabM <| checkDictionary env T with
  | .error e => throwError "dictionary check failed: {e}"
  | .ok _ => pure ()
  let store := st.stored?
  let mut allKeys : List String := []
  for (n, _) in st.theorems do
    allKeys := n :: allKeys
  for (n, t) in st.thm_tables do
    for i in [0:t.full.size] do
      allKeys := s!"{n}#{i}" :: allKeys
  let keys := allKeys.eraseDups
  let roots := st.theorems.keys.filter HOL.Library.isPublic
  let mut deps : Std.HashMap String (List String) := {}
  for k in keys do
    match store k with
    | some th => deps := deps.insert k (storedNames (linearize th.prf))
    | none => pure ()
  -- Each layer contains nodes whose source dependencies already have ranks.
  let mut ranking : Std.HashMap String Nat := {}
  let mut pending := keys
  let mut layer := 0
  while !pending.isEmpty do
    let ready := pending.filter fun n =>
      match deps[n]? with
      | none => false
      | some ds => ds.all fun m => m != n && (ranking[m]?).isSome
    if ready.isEmpty then
      throwError "source proof dependency graph is cyclic or incomplete ({pending.length} nodes)"
    layer := layer + 1
    for n in ready do
      ranking := ranking.insert n layer
    pending := pending.filter fun n => !ready.contains n
  let rank := fun n => (ranking[n]?).getD 0
  let mut positions : Std.HashMap String Nat := {}
  for i in [0:keys.length] do
    match keys[i]? with
    | some k => positions := positions.insert k i
    | none => pure ()
  let index := fun n => positions[n]?
  match checkDag store keys roots rank index with
  | .error e => throwError "dependency certificate failed: {e}"
  | .ok cert =>
    let _ := cert.down
    pure ()
  for n in keys do
    let some th := store n | throwError "missing stored theorem {n}"
    match checkStored T store th with
    | .error e => throwError "history check failed for {n}: {e}"
    | .ok _ => pure ()
  Lean.logInfo m!"validated {roots.length} public proofs and {keys.length} stored theorems"

end HOL.Export
