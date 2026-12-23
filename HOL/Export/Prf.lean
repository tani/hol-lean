import HOL.Kernel.Thm
/-
Proof objects as graphs.  The kernel builds proof objects with a lot of sharing,
which has to be found again before a proof can be translated.  This file turns a
`Prf` into an array of nodes, premises first, in which shared parts occur once.

Sharing is discovered by address, but purely: `annotate` is the function adding a
hash to every node, and the table of `annotateFast` maps addresses to *correct*
results of `annotate`, so that what it returns cannot depend on the addresses.
All traversals use explicit stacks, since proofs can be very deep.
-/
namespace HOL
open _root_.Std (HashMap)

/-! ### Hashing -/

namespace Ty
mutual
def hashTy : Ty → UInt64
  | .var v => mixHash 11 (hash v)
  | .bool => 13
  | .fn a b => mixHash 17 (mixHash (hashTy a) (hashTy b))
  | .app c l => mixHash (mixHash 19 (hash c)) (hashTys l)
def hashTys : List Ty → UInt64
  | [] => 23
  | t :: l => mixHash (hashTy t) (hashTys l)
end
instance : Hashable Ty := ⟨hashTy⟩
end Ty

namespace Term
def hashTm : Term → UInt64
  | .var x ty => mixHash 29 (mixHash (hash x) (hash ty))
  | .const c ty => mixHash 31 (mixHash (hash c) (hash ty))
  | .comb s t => mixHash 37 (mixHash (hashTm s) (hashTm t))
  | .abs x ty t => mixHash (mixHash 41 (hash x)) (mixHash (hash ty) (hashTm t))
instance : Hashable Term := ⟨hashTm⟩
end Term

namespace Export

/-! ### Hashes of terms

Terms made by proofs share so much that their size as trees can be millions of times their size in
memory.  So hashes are kept in a table by address, in the same way as for proofs below. -/

/-- The hash of `t`, known to be the right one. -/
abbrev TmHash (t : Term) := { h : UInt64 // h = t.hashTm }

instance (t : Term) : Subsingleton (TmHash t) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩

/-- Known hashes by address.  The entries keep the terms alive, so that an address is never reused. -/
abbrev TmTable := HashMap USize ((t : Term) × TmHash t)

namespace TmTable

/-- Look up `t`, whose address should be `u`. -/
def find (tb : TmTable) (u : USize) (t : Term) : Option (TmHash t) :=
  match tb[u]? with
  | none => none
  | some ⟨s, h⟩ =>
    -- decided by comparing addresses
    match withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) s t (fun _ => inferInstance) with
    | isTrue e => some (e ▸ h)
    | isFalse _ => none

end TmTable

instance : Inhabited (Squash TmTable) := ⟨.mk ∅⟩

instance (t : Term) : Subsingleton (TmHash t × Squash TmTable) :=
  ⟨fun ⟨_, _⟩ ⟨_, _⟩ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

/-- Use and extend the table for `t`, whose hash is computed by `k` if it is not known. -/
@[inline] def withTmTable (t : Term) (tb : Squash TmTable)
    (k : Squash TmTable → TmHash t × Squash TmTable) : TmHash t × Squash TmTable :=
  tb.lift fun tb => withPtrAddr t (fun u => match tb.find u t with
    | some h => (h, .mk tb)
    | none =>
      let (h, tb) := k (.mk tb)
      (h, tb.lift fun tb => .mk (tb.insert u ⟨t, h⟩))) fun _ _ => Subsingleton.elim _ _

/-- `hashTm`, in time linear in the size of the term as a graph. -/
def hashFast (t : Term) (tb : Squash TmTable) : TmHash t × Squash TmTable :=
  match t with
  | .comb s u => withTmTable (.comb s u) tb fun tb =>
    let (h, tb) := hashFast s tb
    let (h', tb) := hashFast u tb
    (⟨mixHash 37 (mixHash h.1 h'.1), by rw [h.2, h'.2, Term.hashTm]⟩, tb)
  | .abs x ty u => withTmTable (.abs x ty u) tb fun tb =>
    let (h, tb) := hashFast u tb
    (⟨mixHash (mixHash 41 (hash x)) (mixHash (hash ty) h.1), by rw [h.2, Term.hashTm]⟩, tb)
  | .var x ty => (⟨(Term.var x ty).hashTm, rfl⟩, tb)
  | .const c ty => (⟨(Term.const c ty).hashTm, rfl⟩, tb)

/-- The hash of an instantiation. -/
def hashInst : List (Term × String × Ty) → UInt64
  | [] => 7
  | (t, x, ty) :: θ => mixHash (mixHash t.hashTm (hash (x, ty))) (hashInst θ)

def hashInstFast : (θ : List (Term × String × Ty)) → Squash TmTable →
    { h : UInt64 // h = hashInst θ } × Squash TmTable
  | [], tb => (⟨7, rfl⟩, tb)
  | (t, x, ty) :: θ, tb =>
    let (h, tb) := hashFast t tb
    let (h', tb) := hashInstFast θ tb
    (⟨mixHash (mixHash h.1 (hash (x, ty))) h'.1, by rw [h.2, h'.2, hashInst]⟩, tb)

/-! ### Proofs with hashes -/

/-- A proof in which every node carries a hash of the whole proof below it. -/
inductive HPrf where
  | mk (hash : UInt64) (prf : Prf) (premises : List HPrf)

namespace HPrf
def hash : HPrf → UInt64 | mk h _ _ => h
def prf : HPrf → Prf | mk _ p _ => p
def premises : HPrf → List HPrf | mk _ _ l => l

def leaf (tag : UInt64) (p : Prf) (h : UInt64) : HPrf := mk (mixHash tag h) p []
def un (tag : UInt64) (p : Prf) (h : UInt64) (a : HPrf) : HPrf :=
  mk (mixHash tag (mixHash h a.hash)) p [a]
def bin (tag : UInt64) (p : Prf) (a b : HPrf) : HPrf :=
  mk (mixHash tag (mixHash a.hash b.hash)) p [a, b]
end HPrf

/-- Specification of `annotateFast`. -/
def annotate (p : Prf) : HPrf :=
  match p with
  | .refl t => .leaf 101 p (hash t)
  | .trans a b => .bin 102 p (annotate a) (annotate b)
  | .mkComb a b => .bin 103 p (annotate a) (annotate b)
  | .abs x ty a => .un 104 p (mixHash (hash x) (hash ty)) (annotate a)
  | .beta t => .leaf 105 p (hash t)
  | .assume t => .leaf 106 p (hash t)
  | .eqMp a b => .bin 107 p (annotate a) (annotate b)
  | .deductAntisym a b => .bin 108 p (annotate a) (annotate b)
  | .instType i a => .un 109 p (hash i) (annotate a)
  | .inst θ a => .un 110 p (hashInst θ) (annotate a)
  | .ax φ => .leaf 111 p (hash φ)
  | .definition n => .leaf 112 p (hash n)
  | .typeDefAbsRep n => .leaf 113 p (hash n)
  | .typeDefRepAbs n => .leaf 114 p (hash n)
  | .stored n => .leaf 115 p (hash n)

/-- An annotated proof, known to be the right one. -/
abbrev Ann (p : Prf) := { h : HPrf // h = annotate p }

instance (p : Prf) : Subsingleton (Ann p) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩

/-- Known annotations by address.  The entries keep the proofs alive, so that an
address is never reused. -/
abbrev Table := HashMap USize ((p : Prf) × Ann p)

namespace Table

/-- Look up `p`, whose address should be `u`. -/
def find (t : Table) (u : USize) (p : Prf) : Option (Ann p) :=
  match t[u]? with
  | none => none
  | some ⟨q, h⟩ =>
    -- decided by comparing addresses
    match withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) q p (fun _ => inferInstance) with
    | isTrue e => some (e ▸ h)
    | isFalse _ => none

/-- Use an entry in a computation whose outcome does not depend on it. -/
@[inline] def withFind {β : Type} [Subsingleton β] (t : Table) (p : Prf)
    (k : Option (Ann p) → β) : β :=
  withPtrAddr p (fun u => k (t.find u p)) fun _ _ => Subsingleton.elim _ _

def add (t : Table) (p : Prf) (h : Ann p) : Squash Table :=
  withPtrAddr p (fun u => Squash.mk (t.insert u ⟨p, h⟩)) fun _ _ => Subsingleton.elim _ _

end Table

abbrev Tables := Squash (Table × Squash TmTable)

/-- The second visit is scheduled after both premises. A cold cache affects
    cost only: even in the logical model of withPtrAddr, a miss is correct. -/
@[inline] def need (t : Table) (a : Prf) (k : Ann a → Tables) : Tables :=
  t.withFind a fun
    | some h => k h
    | none => k ⟨annotate a, rfl⟩

def finishAnn (p : Prf) (t : Table) (tms : Squash TmTable) : Tables :=
  let done (h : Ann p) (ts : Squash TmTable) : Tables := (t.add p h).lift fun t => .mk (t, ts)
  t.withFind p fun
  | some _ => .mk (t, tms)
  | none => match e : p with
    | .trans a b => need t a fun ha => need t b fun hb =>
        done ⟨.bin 102 p ha.1 hb.1, by subst e; simp only [annotate, ha.2, hb.2]⟩ tms
    | .mkComb a b => need t a fun ha => need t b fun hb =>
        done ⟨.bin 103 p ha.1 hb.1, by subst e; simp only [annotate, ha.2, hb.2]⟩ tms
    | .eqMp a b => need t a fun ha => need t b fun hb =>
        done ⟨.bin 107 p ha.1 hb.1, by subst e; simp only [annotate, ha.2, hb.2]⟩ tms
    | .deductAntisym a b => need t a fun ha => need t b fun hb =>
        done ⟨.bin 108 p ha.1 hb.1, by subst e; simp only [annotate, ha.2, hb.2]⟩ tms
    | .abs x ty a => need t a fun ha =>
        done ⟨.un 104 p (mixHash (hash x) (hash ty)) ha.1, by subst e; simp only [annotate, ha.2]⟩ tms
    | .instType i a => need t a fun ha =>
        done ⟨.un 109 p (hash i) ha.1, by subst e; simp only [annotate, ha.2]⟩ tms
    | .inst θ a => need t a fun ha =>
        let (h, tms) := hashInstFast θ tms
        done ⟨.un 110 p h.1 ha.1, by subst e; simp only [annotate, ha.2, h.2]⟩ tms
    | .refl u =>
        let (h, tms) := hashFast u tms
        done ⟨.leaf 101 p h.1, by subst e; simp only [annotate, h.2]; rfl⟩ tms
    | .beta u =>
        let (h, tms) := hashFast u tms
        done ⟨.leaf 105 p h.1, by subst e; simp only [annotate, h.2]; rfl⟩ tms
    | .assume u =>
        let (h, tms) := hashFast u tms
        done ⟨.leaf 106 p h.1, by subst e; simp only [annotate, h.2]; rfl⟩ tms
    | .ax φ
    | .definition n
    | .typeDefAbsRep n
    | .typeDefRepAbs n
    | .stored n => done ⟨annotate p, rfl⟩ tms -- a leaf

/-- Enter a subtree or close a node after visiting its children. -/
inductive Visit (α : Type) where
  | enter (x : α)
  | close (x : α)

def children : Prf → List Prf
  | .trans a b | .mkComb a b | .eqMp a b | .deductAntisym a b => [a, b]
  | .abs _ _ a | .instType _ a | .inst _ a => [a]
  | _ => []

/-- A close step costs one unit. Entering a node pays for entering
    each of its children and for its own close step. Erased at runtime. -/
def work {α : Type} [SizeOf α] : List (Visit α) → Nat
  | [] => 0
  | .enter p :: s => 2 * sizeOf p + work s
  | .close _ :: s => 1 + work s

theorem expand_cost (p : Prf) (s : List (Visit Prf)) :
    work ((children p).map Visit.enter ++ .close p :: s) < work (.enter p :: s) := by
  cases p <;> simp [children, work] <;> omega

def annLoop (stack : List (Visit Prf)) (ts : Tables) : Tables :=
  match stack with
  | [] => ts
  | .close p :: s => ts.lift fun (t, tm) => annLoop s (finishAnn p t tm)
  | .enter p :: s => ts.lift fun (t, _) => t.withFind p fun
    | some _ => annLoop s ts
    | none => annLoop ((children p).map Visit.enter ++ .close p :: s) ts
termination_by work stack
decreasing_by
  · simp [work]
  · cases p <;> simp [work] <;> omega
  · exact expand_cost _ _

/-- `annotate`, in time linear in the size of the proof as a graph. -/
def annotateFast (p : Prf) : Ann p :=
  (annLoop [.enter p] (.mk (∅, .mk ∅))).lift fun (t, _) => t.withFind p fun
    | some h => h
    | none => ⟨annotate p, rfl⟩

/-! ### Proofs as arrays of nodes -/

/-- A step of a proof; only the topmost constructor of `prf` is of interest. -/
structure Node where
  prf : Prf
  /-- positions of the premises, all smaller than that of the node -/
  premises : List Nat
  /-- number of uses as a premise -/
  uses : Nat := 0
  deriving Inhabited

theorem expand_nodes_cost (p : HPrf) (s : List (Visit HPrf)) :
    work (p.premises.map Visit.enter ++ .close p :: s) < work (.enter p :: s) := by
  have aux (l : List HPrf) (r : List (Visit HPrf)) :
      work (l.map Visit.enter ++ r) ≤ 2 * sizeOf l + work r := by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.cons_append, work, List.cons.sizeOf_spec]; omega
  cases p with
  | mk h q l =>
    have H := aux l (.close (.mk h q l) :: s)
    simp only [HPrf.premises, work, HPrf.mk.sizeOf_spec] at *
    omega

/-- A hash collision never identifies distinct proof objects. -/
abbrev Index := HashMap UInt64 (List (Prf × Nat))

def indexOf? (idx : Index) (p : HPrf) : Option Nat :=
  (idx.getD p.hash []).findSome? fun (q, i) =>
    match withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) p.prf q (fun _ => inferInstance) with
    | isTrue _ => some i
    | isFalse _ => none

/-- Postorder traversal. Only already closed nodes have an index. -/
def linearize (p : Prf) : Array Node :=
  go [.enter (annotateFast p).1] ∅ #[]
where
  go (stack : List (Visit HPrf)) (idx : Index) (out : Array Node) : Array Node :=
    match stack with
    | [] => out
    | .enter h :: rest =>
      if (indexOf? idx h).isSome then go rest idx out
      else go (h.premises.map Visit.enter ++ .close h :: rest) idx out
    | .close h :: rest =>
      let prems := h.premises.map fun q => (indexOf? idx q).getD 0
      let out := prems.foldl (fun out i => out.modify i fun n => { n with uses := n.uses + 1 }) out
      let idx := idx.insert h.hash ((h.prf, out.size) :: idx.getD h.hash [])
      go rest idx (out.push { prf := h.prf, premises := prems })
  termination_by work stack
  decreasing_by
    · cases h <;> simp [work] <;> omega
    · exact expand_nodes_cost _ _
    · simp [work]

/-- The names of the stored theorems used in a proof. -/
def storedNames (nodes : Array Node) : List String :=
  nodes.foldr (fun n l => match n.prf with | .stored s => s :: l | _ => l) []

end Export
end HOL
