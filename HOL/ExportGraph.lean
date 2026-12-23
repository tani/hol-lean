import HOL.Export.Prf

/- Verification of the executable graph scheduler. Hashes, uniqueness of
   machine addresses and the shape of the input DAG are not hypotheses. -/
namespace HOL.Export.Graph
open _root_.Std (HashMap)

private def put (idx : Index) (h : HPrf) (j : Nat) : Index :=
  idx.insert h.hash ((h.prf,j) :: idx.getD h.hash [])

private theorem put_lookup (idx : Index) (h q : HPrf) (j : Nat) :
    indexOf? (put idx h j) q =
      if h.hash = q.hash ∧ q.prf = h.prf then some j else indexOf? idx q := by
  unfold put indexOf?
  simp only [HashMap.getD_insert, beq_iff_eq]
  by_cases he : h.hash = q.hash
  · cases hd : withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) q.prf h.prf (fun _ => inferInstance) with
    | isTrue e => simp [he, hd, e]
    | isFalse e => simp [he, hd, e]
  · simp [he]

private def Known (idx : Index) (h : HPrf) := (indexOf? idx h).isSome = true
private def Extends (idx more : Index) : Prop := ∀ h, Known idx h → Known more h

private theorem put_extends (idx : Index) (h : HPrf) (j : Nat) : Extends idx (put idx h j) := by
  intro q hq
  unfold Known
  rw [put_lookup]
  split
  · rfl
  · exact hq

private theorem put_known (idx : Index) (h : HPrf) (j : Nat) : Known (put idx h j) h := by
  simp [Known, put_lookup]

private theorem annotation (p : Prf) :
    (annotate p).prf = p ∧ (annotate p).premises = (children p).map annotate := by
  cases p <;> simp [children, annotate, HPrf.leaf, HPrf.un, HPrf.bin, HPrf.prf, HPrf.premises]

/-- Ready is a precondition on the continuation. In particular the premises
    must be indexed before the close step can execute. -/
private def Ready : List (Visit HPrf) → Index → Prop
  | [], _ => True
  | .enter p :: s, idx => (∃ a, p = annotate a) ∧
      ∀ more, Extends idx more → Known more p → Ready s more
  | .close p :: s, idx => (∃ a, p = annotate a) ∧
      (∀ q ∈ p.premises, Known idx q) ∧
      ∀ more, Extends idx more → Known more p → Ready s more

private theorem schedule {idx : Index} {s : List (Visit HPrf)} (ps : List Prf)
    (h : ∀ more, Extends idx more → (∀ p ∈ ps, Known more (annotate p)) → Ready s more) :
    Ready ((ps.map annotate).map Visit.enter ++ s) idx := by
  induction ps generalizing idx with
  | nil => exact h idx (fun _ hx => hx) (by simp)
  | cons p ps ih =>
    refine ⟨⟨p,rfl⟩, ?_⟩
    intro j hij hj
    apply ih
    intro k hjk hk
    apply h k (fun x hx => hjk x (hij x hx))
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h'
    · exact hjk (annotate x) hj
    exact hk x h'

private theorem expand {idx : Index} {s : List (Visit HPrf)} {p : HPrf}
    (h : Ready (.enter p :: s) idx) :
    Ready (p.premises.map Visit.enter ++ .close p :: s) idx := by
  obtain ⟨⟨a,rfl⟩,k⟩ := h
  rw [(annotation a).2]
  apply schedule
  intro j hij hj
  refine ⟨⟨a,rfl⟩, ?_,fun l hjl => k l (fun x hx => hjl x (hij x hx))⟩
  rw [(annotation a).2]
  intro q hq
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
  exact hj _ hx

/-- Every premise index is strictly earlier and points to the actual
    corresponding subproof, preserving order and multiplicity. -/
def Ordered (out : Array Node) : Prop :=
  ∀ i n, out[i]? = some n → ∃ f : Prf → Nat,
    n.premises = (children n.prf).map f ∧
    ∀ p ∈ children n.prf, f p < i ∧ out[f p]?.map Node.prf = some p

private def Sound (idx : Index) (out : Array Node) : Prop :=
  ∀ p j, indexOf? idx p = some j → out[j]?.map Node.prf = some p.prf

private def bump (out : Array Node) (js : List Nat) : Array Node :=
  js.foldl (fun a i => a.modify i fun n => {n with uses := n.uses + 1}) out

private theorem bump_get (a : Array Node) (js : List Nat) (i : Nat) :
    (bump a js)[i]?.map (fun n => (n.prf,n.premises)) =
    a[i]?.map (fun n => (n.prf,n.premises)) := by
  unfold bump
  induction js generalizing a with
  | nil => rfl
  | cons j js ih =>
    rw [List.foldl_cons, ih, Array.getElem?_modify]
    split <;> simp [Option.map_map, Function.comp_def]

private theorem bump_prf (a : Array Node) (js : List Nat) (i : Nat) :
    (bump a js)[i]?.map Node.prf = a[i]?.map Node.prf := by
  simpa [Option.map_map, Function.comp_def] using
    congrArg (Option.map Prod.fst) (bump_get a js i)

private theorem push_keeps {a : Array Node} {i : Nat} {p : Prf}
    (e : a[i]?.map Node.prf = some p) (n : Node) :
    i < a.size ∧ (a.push n)[i]?.map Node.prf = some p := by
  have lt : i < a.size := by
    apply Nat.lt_of_not_ge
    intro h
    simp [Array.getElem?_eq_none h] at e
  exact ⟨lt, by rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt lt)]; exact e⟩

private theorem bump_ordered {a : Array Node} (o : Ordered a) (js : List Nat) :
    Ordered (bump a js) := by
  intro i n hn
  have he := bump_get a js i
  rw [hn] at he
  cases e : a[i]? with
  | none => simp [e] at he
  | some m =>
    simp [e] at he
    obtain ⟨f,hf,h⟩ := o i m e
    rw [he.1,he.2]
    exact ⟨f,hf,fun p hp => ⟨(h p hp).1,by rw [bump_prf]; exact (h p hp).2⟩⟩

private theorem extend_sound {idx : Index} {a : Array Node} (sound : Sound idx a)
    (h : HPrf) (js : List Nat) :
    Sound (put idx h a.size) (a.push ⟨h.prf,js,0⟩) := by
  intro q i hi
  rw [put_lookup] at hi
  split at hi
  · rename_i eq
    cases hi
    simp [eq.2]
  · exact (push_keeps (sound q i hi) _).2

private def refs (idx : Index) (p : HPrf) :=
  p.premises.map fun q => (indexOf? idx q).getD 0

private theorem extend_ordered {idx : Index} {a : Array Node} (sound : Sound idx a)
    (o : Ordered a) (p : Prf)
    (k : ∀ q ∈ (annotate p).premises, Known idx q) :
    Ordered (a.push ⟨(annotate p).prf,refs idx (annotate p),0⟩) := by
  intro i n hn
  rw [Array.getElem?_push] at hn
  split at hn
  · rename_i eq
    subst i
    cases hn
    simp only [refs, (annotation p).1, (annotation p).2, List.map_map]
    refine ⟨_,rfl,?_⟩
    intro q hq
    have hk := k (annotate q) (by rw [(annotation p).2]; exact List.mem_map_of_mem hq)
    obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp hk
    have hs := sound _ _ hj
    rw [(annotation q).1] at hs
    simp only [Function.comp_apply,hj,Option.getD_some]
    exact push_keeps hs _
  · obtain ⟨f,e,h⟩ := o i n hn
    exact ⟨f,e,fun q hq => ⟨(h q hq).1,(push_keeps (h q hq).2 _).2⟩⟩

private theorem ordered_go (s : List (Visit HPrf)) (idx : Index) (a : Array Node) :
    Ready s idx → Sound idx a → Ordered a → Ordered (linearize.go s idx a) := by
  induction s, idx, a using linearize.go.induct with
  | case1 => simp [linearize.go]
  | case2 idx a h s known ih =>
    intro ready sound o
    rw [linearize.go, ite_eq_left known]
    exact ih (ready.2 idx (fun _ e => e) known) sound o
  | case3 idx a h s absent ih =>
    intro ready sound o
    rw [linearize.go, ite_eq_right absent]
    exact ih (expand ready) sound o
  | case4 idx a h s prems a2 idx2 ih =>
    intro ready sound o
    obtain ⟨⟨p,rfl⟩,k,r⟩ := ready
    let js := refs idx (annotate p)
    have b : Sound idx (bump a js) := by
      intro q j hj
      rw [bump_prf]
      exact sound q j hj
    rw [linearize.go]
    exact ih (r _ (put_extends idx (annotate p) a2.size) (put_known idx (annotate p) a2.size))
      (extend_sound b (annotate p) js)
      (extend_ordered b (bump_ordered o js) p k)

theorem linearize_ordered (p : Prf) : Ordered (linearize p) := by
  unfold linearize
  rw [(annotateFast _).property]
  apply ordered_go
  · exact ⟨⟨p,rfl⟩,fun _ _ _ => True.intro⟩
  · intro q j h
    simp [indexOf?] at h
  · intro i n h; simp at h

private theorem last_go (s : List (Visit HPrf)) (idx : Index) (a : Array Node) (root : HPrf) :
    ∀ r, s = r ++ [.close root] →
      (linearize.go s idx a).back?.map Node.prf = some root.prf := by
  induction s, idx, a using linearize.go.induct with
  | case1 => simp
  | case2 idx a h s known ih =>
    rintro (_ | ⟨x,r⟩) e
    · simp at e
    rw [linearize.go, ite_eq_left known]
    exact ih r (List.cons.inj e).2
  | case3 idx a h s absent ih =>
    rintro (_ | ⟨x,r⟩) e
    · simp at e
    rw [linearize.go, ite_eq_right absent]
    apply ih (h.premises.map Visit.enter ++ .close h :: r)
    rw [(List.cons.inj e).2, List.append_assoc, List.cons_append]
    rfl
  | case4 idx a h s prems a2 idx2 ih =>
    rintro (_ | ⟨x,r⟩) e
    · simp only [List.nil_append,List.cons.injEq,Visit.close.injEq] at e
      obtain ⟨rfl,rfl⟩ := e
      simp [linearize.go]
    rw [linearize.go]
    exact ih r (List.cons.inj e).2

/-- The array actually used by trNodes is nonempty, ends at the requested
    proof and represents every edge in premise order. -/
theorem linearize_correct (p : Prf) :
    Ordered (linearize p) ∧ (linearize p).back?.map Node.prf = some p := by
  refine ⟨linearize_ordered p,?_⟩
  unfold linearize
  rw [(annotateFast _).property, linearize.go]
  have h : ¬(indexOf? ∅ (annotate p)).isSome = true := by simp [indexOf?]
  rw [ite_eq_right h]
  exact (last_go _ _ _ (annotate p) _ rfl).trans (congrArg some (annotation p).1)

/-- Reflexive transitive closure of the immediate premise relation.
    This specification does not mention the heap, hashes or arrays. -/
inductive Subproof (root : Prf) : Prf → Prop where
  | here : Subproof root root
  | child {p q} : Subproof root p → q ∈ children p → Subproof root q

private def visitProof : Visit HPrf → HPrf
  | .enter p | .close p => p

private def Below (root : Prf) (s : List (Visit HPrf)) : Prop :=
  ∀ t ∈ s, ∃ p, visitProof t = annotate p ∧ Subproof root p

private def ContainsOnly (root : Prf) (a : Array Node) : Prop :=
  ∀ (i : Nat) p, a[i]?.map Node.prf = some p → Subproof root p

private theorem below_go (root : Prf) (s : List (Visit HPrf)) (idx : Index) (a : Array Node) :
    Below root s → ContainsOnly root a → ContainsOnly root (linearize.go s idx a) := by
  induction s, idx, a using linearize.go.induct with
  | case1 => simp [linearize.go]
  | case2 idx a h s known ih =>
    intro b sub
    rw [linearize.go, ite_eq_left known]
    exact ih (fun t ht => b t (.tail _ ht)) sub
  | case3 idx a h s absent ih =>
    intro b sub
    obtain ⟨p,eq,hp⟩ := b _ (.head _)
    change h = annotate p at eq
    subst h
    rw [linearize.go, ite_eq_right absent]
    refine ih ?_ sub
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · rw [(annotation p).2, List.map_map] at ht
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
      exact ⟨q,rfl,.child hp hq⟩
    · rcases List.mem_cons.mp ht with rfl | h
      · exact ⟨p,rfl,hp⟩
      · exact b t (.tail _ h)
  | case4 idx a h s js a2 idx2 ih =>
    intro b sub
    obtain ⟨p,eq,hp⟩ := b _ (.head _)
    change h = annotate p at eq
    rw [linearize.go]
    apply ih (fun t ht => b t (.tail _ ht))
    intro i q hq
    rw [Array.getElem?_push] at hq
    split at hq
    · have e : h.prf = q := Option.some.inj hq
      rwa [← e,eq,(annotation p).1]
    · exact sub i q ((bump_prf a js i).symm.trans hq)

theorem linearize_exact (root p : Prf) :
    (∃ i : Nat, (linearize root)[i]?.map Node.prf = some p) ↔ Subproof root p := by
  constructor
  · rintro ⟨i,hi⟩
    unfold linearize at hi
    rw [(annotateFast _).property] at hi
    refine below_go root _ _ _ ?_ ?_ i p hi
    · intro t ht
      obtain rfl := List.mem_singleton.mp ht
      exact ⟨root,rfl,.here⟩
    · intro j q; simp
  · intro h
    obtain ⟨ord,last⟩ := linearize_correct root
    induction h with
    | here => rw [Array.back?_eq_getElem?] at last; exact ⟨_,last⟩
    | @child a b _ hb ih =>
      obtain ⟨i,hi⟩ := ih
      obtain ⟨n,hn,rfl⟩ := Option.map_eq_some_iff.mp hi
      obtain ⟨f,_,hf⟩ := ord i n hn
      exact ⟨_,(hf b hb).2⟩

private theorem stored_iff (a : Array Node) (key : String) :
    key ∈ storedNames a ↔ ∃ i : Nat, a[i]?.map Node.prf = some (.stored key) := by
  unfold storedNames
  rw [← Array.foldr_toList]
  simp only [Option.map_eq_some_iff, ← Array.getElem?_toList]
  generalize a.toList = l
  have aux : (∃ i : Nat, ∃ n, l[i]? = some n ∧ n.prf = .stored key) ↔
      ∃ n ∈ l, n.prf = .stored key := by
    simp only [List.mem_iff_getElem?]
    grind
  rw [aux]
  clear aux
  induction l with
  | nil => simp
  | cons n ns ih =>
    have split : (∃ z ∈ n :: ns, z.prf = .stored key) ↔ n.prf = .stored key ∨ ∃ z ∈ ns, z.prf = .stored key := by
      simp only [List.mem_cons]; grind
    rw [List.foldr_cons,split]
    cases h : n.prf <;> simp [ih,eq_comm (a := key)]

/-- The executable loader sees precisely the references in the input proof. -/
theorem storedNames_exact (p : Prf) (key : String) :
    key ∈ storedNames (linearize p) ↔ Subproof p (.stored key) :=
  (stored_iff _ _).trans (linearize_exact p _)

end HOL.Export.Graph
