import HOL.ExportCheckHistory
import HOL.ExportDictionary
import HOL.ExportInterpretation

/- What can be computed about a library for `Eligible`: the dictionary, the
   dependency order and the histories. `checkLibrary` returns them with their
   proofs; `Certificate.eligible` adds the semantic premises. -/
namespace HOL.Export
open Lean Statement Schedule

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

private def indexed (vs : Array String) (index : String → Option Nat) (n : String) : Bool :=
  match index n with
  | some i => vs[i]? == some n
  | none => false

private theorem indexed_mem {vs : Array String} {index : String → Option Nat} {n : String}
    (h : indexed vs index n = true) : n ∈ vs.toList := by
  unfold indexed at h
  split at h
  · exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? (beq_iff_eq.mp h))
  · contradiction

/-- Validate a finite, closed, ranked dependency graph. `index` gives the positions in `vs`. The
    ranking is data computed by the caller; that the store is acyclic is proved from its inequalities. -/
def checkDag (store : Store) (vs : Array String) (roots : List String) (rank : String → Nat)
    (index : String → Option Nat) : Except String (Dependencies store roots) :=
  let entry n := match store n with
    | some th => (storedNames (linearize th.prf)).all fun m => indexed vs index m && decide (rank m < rank n)
    | none => false
  if h : vs.toList.all entry = true ∧ roots.all (indexed vs index) = true then
    have closed : ∀ n ∈ vs.toList, ∃ th, store n = some th ∧
        ∀ m, Graph.Subproof th.prf (.stored m) → m ∈ vs.toList ∧ rank m < rank n := fun n hn => by
      have hit := List.all_eq_true.mp h.1 n hn
      simp only [entry] at hit
      split at hit
      · rename_i th hs
        refine ⟨th, hs, fun m hm => ?_⟩
        have ok := List.all_eq_true.mp hit m ((Graph.storedNames_exact _ _).mpr hm)
        rw [Bool.and_eq_true] at ok
        exact ⟨indexed_mem ok.1, of_decide_eq_true ok.2⟩
      · contradiction
    .ok {
      vertices := vs.toList
      roots_mem := fun n hn => indexed_mem (List.all_eq_true.mp h.2 n hn)
      closed := fun n hn =>
        let ⟨th, hs, hc⟩ := closed n hn
        ⟨th, hs, fun m hm => (hc m hm).1⟩
      acyclic := fun n hn d => Nat.lt_irrefl _ (depends_rank closed d hn).2 }
  else .error "invalid dependency graph"

/-- Everything in `Eligible` except for the model and the meaning of the dictionary. -/
structure Certificate (E : Environment) (T : Theory) (store : Store) (roots : List String) where
  standard : T.decls.standard = true
  dictionary : Dictionary E T
  dag : Dependencies store roots
  histories : ∀ n ∈ dag.vertices, ∀ th, store n = some th →
    History T store th.prf th.hyps th.concl

def Schedule.Dependencies.select {store : Store} {roots : List String} {key : String}
    (g : Dependencies store roots) (h : key ∈ roots) : Dependencies store [key] :=
  { g with roots_mem := fun _ hn => List.mem_singleton.mp hn ▸ g.roots_mem key h }

theorem Certificate.eligible {E : Environment} {T : Theory} {store : Store} {roots : List String}
    {key : String} {M : Interp} {D : Interpretation M} (c : Certificate E T store roots)
    (h : key ∈ roots) (model : Model T.decls M) (faithful : Faithful ⟨T, mapExt.getState E⟩ D) :
    Eligible E T store key (c.dag.select h) D :=
  ⟨c.standard, model, faithful, c.histories, fun _ _ _ _ _ _ _ _ e => c.dictionary.certified e⟩

/-- With a coherent dictionary no interpretation of the target is assumed. -/
theorem Certificate.eligible_of_coherence {E : Environment} {T : Theory} {store : Store}
    {roots : List String} {key : String} {M : Interp} (c : Certificate E T store roots)
    (h : key ∈ roots) (model : Model T.decls M) (coh : ReadingCoherence ⟨T, mapExt.getState E⟩ M) :
    Eligible E T store key (c.dag.select h) coh.interpretation :=
  c.eligible h model (coh.faithful c.dictionary.covered)

private def checkEntry (T : Theory) (store : Store) (n : String) :
    Except String (PLift (∀ th, store n = some th → History T store th.prf th.hyps th.concl)) :=
  match h : store n with
  | none => .ok ⟨fun _ e => by simp at e⟩
  | some th => match checkStored T store th with
    | .error e => .error s!"{n}: {e}"
    | .ok c => .ok ⟨fun _ e => Option.some.inj e ▸ c.down⟩

/-- Check the dictionary and the proofs of `vertices`, which must contain `roots` and all that they use.
    `rank` and `index` are hints and need not be trusted. -/
def checkLibrary (E : Environment) (T : Theory) (store : Store) (vertices : Array String)
    (roots : List String) (rank : String → Nat) (index : String → Option Nat) :
    MetaM (Except String (Certificate E T store roots)) := do
  if std : T.decls.standard = true then
    match ← checkDictionary E T with
    | .error e => return .error e
    | .ok dictionary =>
      match checkDag store vertices roots rank index with
      | .error e => return .error e
      | .ok dag =>
        match Id.run (checkEach dag.vertices
            (P := fun n _ => ∀ th, store n = some th → History T store th.prf th.hyps th.concl)
            (fun n _ => pure (checkEntry T store n))) with
        | .error es => return .error ("history failures:\n" ++ String.intercalate "\n" es)
        | .ok hist => return .ok ⟨std, dictionary.down, dag, hist.down⟩
  else return .error "the theory is not standard"

end HOL.Export
