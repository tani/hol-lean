import HOL.ExportFaithful

/- Local source judgments remember exactly which proof object produces
   each sequent. In particular a stored leaf is checked against its key.
   The validity field of the stored theorem is not an input to the proof
   of History.derives or the induction over the dependency order. -/
namespace HOL.Export
open HOL.Kernel HOL.Term Schedule

/-- Defining equations identify which counterpart must provide the proof.
    The two type definition rules use different constants. -/
inductive Equation (T : Theory) : Prf → String → Term → Prop where
  | constant {c rhs} : Decl.constDef c rhs ∈ T.decls →
      Equation T (.definition c) c (mkEq (.const c rhs.typeOf) rhs)
  | absRep {n a b vs P x} : Decl.typeDef n a b vs P x ∈ T.decls →
      Equation T (.typeDefAbsRep n) a ((Decl.typeDefAxioms n a b vs P)[0]'Nat.zero_lt_two)
  | repAbs {n a b vs P x} : Decl.typeDef n a b vs P x ∈ T.decls →
      Equation T (.typeDefRepAbs n) b ((Decl.typeDefAxioms n a b vs P)[1]'Nat.one_lt_two)

variable {T : Theory} {store : Store} {p q : Prf} {Γ : List Term} {φ : Term} {c : String}

theorem Equation.derives (e : Equation T p c φ) : T.decls.Derives [] φ := by
  apply Decls.Derives.ax
  cases e with
  | constant h => exact List.mem_flatMap.mpr ⟨_,h,.head _⟩
  | absRep h => exact List.mem_flatMap.mpr ⟨_,h,.head _⟩
  | repAbs h => exact List.mem_flatMap.mpr ⟨_,h,.tail _ (.head _)⟩

def Equation.theoremOf (e : Equation T p c φ) : Thm := ⟨T,[],φ,p,e.derives⟩

/-- Judgment for the ten primitive rules, the three forms of defining
    equation, new axioms and references. Side conditions and the ordering
    of hypotheses follow the LCF kernel, including equality modulo alpha. -/
inductive History (T : Theory) (store : Store) : Prf → List Term → Term → Prop where
  | refl {t} : T.decls.WT t → History T store (.refl t) [] (mkEq t t)
  | trans {p q Γ Δ a b s t t' u} :
      History T store p Γ (.comb (.comb (.const "=" a) s) t) →
      History T store q Δ (.comb (.comb (.const "=" b) t') u) → Alpha t t' →
      History T store (.trans p q) (termUnion Γ Δ) (.comb (.comb (.const "=" a) s) u)
  | mkComb {p q Γ Δ a b c d f g x y} :
      History T store p Γ (.comb (.comb (.const "=" (.fn (.fn a b) c)) f) g) →
      History T store q Δ (.comb (.comb (.const "=" (.fn a d)) x) y) →
      History T store (.mkComb p q) (termUnion Γ Δ)
        (.comb (.comb (eqConst b) (.comb f x)) (.comb g y))
  | abs {x ty p Γ a b l r} : T.decls.wfTy ty →
      History T store p Γ (.comb (.comb (.const "=" (.fn a b)) l) r) →
      Γ.any (vfreeIn (x,ty)) = false →
      History T store (.abs x ty p) Γ
        (.comb (.comb (eqConst (.fn ty a)) (.abs x ty l)) (.abs x ty r))
  | beta {x ty t} : T.decls.wfTy ty → T.decls.WT t →
      History T store (.beta (.comb (.abs x ty t) (.var x ty))) []
        (mkEq (.comb (.abs x ty t) (.var x ty)) t)
  | assume {t} : T.decls.WT t → t.typeOf = .bool → History T store (.assume t) [t] t
  | eqMp {p q Γ Δ a l r t} :
      History T store p Γ (.comb (.comb (.const "=" a) l) r) →
      History T store q Δ t → Alpha l t → History T store (.eqMp p q) (termUnion Γ Δ) r
  | deduct {p q Γ Δ l r} : History T store p Γ l → History T store q Δ r →
      History T store (.deductAntisym p q) (termUnion (termRemove r Γ) (termRemove l Δ))
        (.comb (.comb (eqConst .bool) l) r)
  | instType {i p Γ Δ l r} : T.decls.OkTySubst i → History T store p Γ l →
      (termImage (HOL.Kernel.inst i) Γ).get? Γ = some Δ →
      (HOL.Kernel.inst i l).get? l = some r → History T store (.instType i p) Δ r
  | inst {θ p Γ Δ l} : T.decls.OkSubst θ → History T store p Γ l →
      (termImage (substU θ) Γ).get? Γ = some Δ →
      History T store (.inst θ p) Δ ((vsubst? θ l).getD l)
  | ax {t} : Decl.newAxiom t ∈ T.decls → History T store (.ax t) [] t
  | equation {p c t} : Equation T p c t → History T store p [] t
  | stored {n th} : store n = some th → History T store (.stored n) th.hyps th.concl

private theorem Equation.leaf (e : Equation T p c φ) : children p = [] := by cases e <;> rfl

theorem History.child (h : History T store p Γ φ) (mem : q ∈ children p) :
    ∃ Δ ψ, History T store q Δ ψ := by
  cases h with
  | equation e => simp [e.leaf] at mem
  | _ =>
    simp [children] at mem <;>
    first
    | subst q; exact ⟨_,_,by assumption⟩
    | rcases mem with rfl | rfl <;> exact ⟨_,_,by assumption⟩

theorem History.subproof (h : History T store p Γ φ) (sub : Graph.Subproof p q) :
    ∃ Δ ψ, History T store q Δ ψ := by
  induction sub with
  | here => exact ⟨_,_,h⟩
  | child _ mem ih => obtain ⟨_,_,parent⟩ := ih; exact parent.child mem

theorem Graph.Subproof.trans {a b d} (ab : Graph.Subproof a b) (bd : Graph.Subproof b d) :
      Graph.Subproof a d := by
    induction bd with
    | here => exact ab
    | child _ m ih => exact ih.child m

/-- The only induction hypotheses supplied by the store pertain to
    actual reference leaves of the current proof. -/
theorem History.derives (h : History T store p Γ φ)
    (done : ∀ n th, Graph.Subproof p (.stored n) → store n = some th →
      T.decls.Derives th.hyps th.concl) : T.decls.Derives Γ φ := by
  induction h with
  | refl wt => exact .refl wt
  | assume wt eq => exact .assume wt eq
  | beta ty wt => exact .beta ty wt
  | equation e => exact e.derives
  | ax mem => exact .ax (List.mem_flatMap.mpr ⟨_,mem,.head _⟩)
  | stored found => exact done _ _ .here found
  | trans _ _ eq ih jh =>
    exact trans_valid T.wf (ih fun n t s => done n t (Graph.Subproof.trans (.child .here (.head _)) s))
      (jh fun n t s => done n t (Graph.Subproof.trans (.child .here (.tail _ (.head _))) s)) eq
  | mkComb _ _ ih jh =>
    exact mkComb_valid T.wf (ih fun n t s => done n t (Graph.Subproof.trans (.child .here (.head _)) s))
      (jh fun n t s => done n t (Graph.Subproof.trans (.child .here (.tail _ (.head _))) s))
  | abs ty _ free ih =>
    exact abs_valid T.wf ty (ih fun n t s => done n t (Graph.Subproof.trans (.child .here (.head _)) s)) free
  | eqMp _ _ eq ih jh =>
    exact eqMp_valid T.wf (ih fun n t s => done n t (Graph.Subproof.trans (.child .here (.head _)) s))
      (jh fun n t s => done n t (Graph.Subproof.trans (.child .here (.tail _ (.head _))) s)) eq
  | deduct _ _ ih jh =>
    exact deduct_valid T.wf (ih fun n t s => done n t (Graph.Subproof.trans (.child .here (.head _)) s))
      (jh fun n t s => done n t (Graph.Subproof.trans (.child .here (.tail _ (.head _))) s))
  | instType ty _ g l ih =>
    exact instType_valid T.wf ty (ih fun n t s => done n t (Graph.Subproof.trans (.child .here (.head _)) s)) g l
  | inst ty _ g ih =>
    exact inst_valid T.wf ty (ih fun n t s => done n t (Graph.Subproof.trans (.child .here (.head _)) s)) g

open Lean Statement

/-- The dictionary contains a proof term for the defining equation, with
    its type checked in the input kernel environment. Mere presence of a
    nonempty proof field would admit arbitrary expressions. -/
def CertifiedEquation (E : Environment) (e : Equation T p c φ) : Prop :=
  let maps := mapExt.getState E
  ∃ m proof s actual s' eqProof eqType adapted actual',
    maps.consts[c]? = some m ∧ m.proof? = some proof ∧
    compile maps e.theoremOf = some s ∧
    Lean.Kernel.check E {} proof = .ok actual ∧
    Lean.Kernel.check E {} eqProof = .ok eqType ∧
    Lean.Kernel.isDefEq E {} eqType
      (mkApp3 (.const ``Eq [1]) (.sort 0) s s') = .ok true ∧
    Lean.Kernel.isDefEq E {} actual s' = .ok true ∧
    adapted = mkApp4 (.const ``Eq.mpr [0]) s s' eqProof proof ∧
    Lean.Kernel.check E {} adapted = .ok actual' ∧
    Lean.Kernel.isDefEq E {} actual' s = .ok true

/-- The semantic dictionary and source histories are independent of
    translation. In particular neither Runs nor a successful kernel call
    on a generated declaration occurs here. -/
structure Eligible (E : Environment) (T : Theory) (store : Store) (key : String)
    (dag : Dependencies store [key]) {M : Interp} : Prop where
  standard : T.decls.standard = true
  model : Model T.decls M
  covers : Covers ⟨T,mapExt.getState E⟩
  histories : ∀ n ∈ dag.vertices, ∀ th, store n = some th →
    History T store th.prf th.hyps th.concl
  certificates : ∀ n ∈ dag.vertices, ∀ th, store n = some th →
    ∀ p, Graph.Subproof th.prf p → ∀ c φ (e : Equation T p c φ), CertifiedEquation E e

variable {E : Environment} {M : Interp}
  {key : String} {dag : Dependencies store [key]} {th : Thm} {n : String}

/-- Reconstruct the derivation at every vertex by descending the original
    dependency relation. No cached proof or embedded Thm.valid is used. -/
theorem Eligible.derive (h : Eligible E T store key dag (M := M))
    (mem : n ∈ dag.vertices) (entry : store n = some th) :
    T.decls.Derives th.hyps th.concl := by
  let g := dag.prune (fun _ => false)
  have smaller : ∀ n ∈ dag.vertices, ∀ t, store n = some t →
      ∀ m, Graph.Subproof t.prf (.stored m) → m ∈ dag.vertices ∧ g.rank m < g.rank n := by
    intro a ha t read b ref
    obtain ⟨code,found,bounds⟩ := g.closed a ha
    have eq : code = linearize t.prf := by simpa [fromStore,read,eq_comm] using found
    subst code
    exact bounds _ ((Graph.storedNames_exact _ _).mpr ref)
  suffices ∀ k, ∀ a ∈ dag.vertices, g.rank a < k → ∀ t, store a = some t →
      T.decls.Derives t.hyps t.concl from this _ n mem (Nat.lt_succ_self _) _ entry
  intro k
  induction k with
  | zero => intro a _ ha; omega
  | succ k ih =>
    intro a ha lt t read
    apply (h.histories a ha t read).derives
    intro b u ref hb
    obtain ⟨member,less⟩ := smaller a ha t read b ref
    exact ih b member (by omega) u hb

/-- Any subproof, including one shared at several indices, denotes a
    derivable sequent. Its compiled statement is true for every valuation. -/
theorem Eligible.node (h : Eligible E T store key dag (M := M))
    (mem : n ∈ dag.vertices) (entry : store n = some th)
    (sub : Graph.Subproof th.prf p) :
    ∃ (t : Thm) (raw : Expr), t.thy = T ∧ t.prf = p ∧ History T store p t.hyps t.concl ∧
      compile (mapExt.getState E) t = some raw ∧ Represents (mapExt.getState E) t raw ∧
      (∀ δ, Universally ⟨T, mapExt.getState E⟩ M [] δ raw) ∧
      ∀ c φ (e : Equation T p c φ), CertifiedEquation E e := by
  obtain ⟨hs,b,hist⟩ := (h.histories n mem th entry).subproof sub
  have valid : T.decls.Derives hs b := by
    apply hist.derives
    intro k t ref lookup
    obtain ⟨u,found,closed⟩ := dag.closed n mem
    cases Option.some.inj (found.symm.trans entry)
    exact h.derive (closed _ (sub.trans ref)) lookup
  let t : Thm := ⟨T,hs,b,p,valid⟩
  obtain ⟨raw,hc,rep,sem⟩ := compile_total_correct t h.covers
  exact ⟨t,raw,rfl,rfl,hist,hc,rep,fun δ => sem M h.model δ,
    h.certificates _ mem _ entry _ sub⟩

theorem Eligible.scheduled (h : Eligible E T store key dag (M := M)) (skip : String → Bool) :
    ∃ jobs, plan (fromStore store skip) [key] = some (.ok jobs) ∧
      Ordered (fromStore store skip) jobs.reverse ∧ (jobs.map Prod.fst).Nodup ∧
      key ∈ jobs.map Prod.fst ∧ ∀ j ∈ jobs, ∀ (i : Nat) (row : Node), j.2[i]? = some row →
      ∃ (t : Thm) (raw : Expr), t.thy = T ∧ t.prf = row.prf ∧ History T store row.prf t.hyps t.concl ∧
        compile (mapExt.getState E) t = some raw ∧ Represents (mapExt.getState E) t raw ∧
        (∀ δ, Universally ⟨T, mapExt.getState E⟩ M [] δ raw) ∧
        ∀ c φ (e : Equation T row.prf c φ), CertifiedEquation E e := by
  obtain ⟨jobs,ok,ord,nd,root,spec,domain⟩ := fromStore_total dag skip
  refine ⟨jobs,ok,ord,nd,root key (.head _),?_⟩
  intro j hj i row read
  obtain ⟨t,entry,code⟩ := spec j hj
  split at code
  · simp [code] at read
  rw [code.1] at read
  exact h.node (domain j hj) entry ((Graph.linearize_exact _ _).mp ⟨i,by rw [read]; rfl⟩)

end HOL.Export
