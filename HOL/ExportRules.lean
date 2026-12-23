import HOL.ExportExecution

namespace HOL.Export.Execution
open Lean

abbrev Seed := _root_.Std.HashMap FVarId Expr

/-- The substitution list is scanned in reverse. Each type entry binds
    both a variable and the corresponding nonemptiness witness. -/
inductive TypeSeed (r : LocalFrame) (f : Replay.Resolver) :
    TySubst → Seed → World → Seed → World → Prop where
  | nil {s w} : TypeSeed r f [] s w s w
  | cons {a x is' s w v u t i b j l z} :
    RunsT r w (tyVar x) (t,i) v → RunsT r v (Replay.trTy f a) (b,j) u →
    TypeSeed r f is' ((s.insert t.fvarId! b).insert i.fvarId! j) u l z →
    TypeSeed r f ((a,x)::is') s w l z

inductive TermSeed (r : LocalFrame) (f : Replay.Resolver) :
    TmSubst → Seed → World → Seed → World → Prop where
  | nil {s w} : TermSeed r f [] s w s w
  | cons {t x a is' s w v u y b i e d l z} :
    RunsT r w (Replay.trTy f a) (b,i) v → RunsT r v (termVar x a b i) e u →
    RunsT r u (Replay.trTm f [] t) d y →
    TermSeed r f is' (s.insert e.fvarId! d) y l z →
    TermSeed r f ((t,x,a)::is') s w l z

/-- Substitution shares its local variable cache between the conclusion
    and the proof. -/
def Substitution (r : LocalFrame) (types : TySubst) (s : Seed) (p : Res) (w : World) (q : Res) (z : World) : Prop :=
  ∃ c b l m u, RunsT r w (substExpr s p.concl types ∅) (c,l) u ∧
    RunsT r u (substExpr s p.proof types l) (b,m) z ∧ q = {p with concl := c, proof := b}

def lam (x : String) (a v e : Expr) : Expr := .lam (.mkSimple x) a (e.abstract #[v]) .default

/-- Local rule specifications. The premises for equality rules are
    equations with the required shapes. The leaves are handled by the
    registered proof providers. No premise calls the node interpreter.
    Step describes construction of expressions. Typing and conversion of
    the premises (e.g. the middle terms in transitivity) belong to the
    invariant on results and to kernel admission. -/
inductive Step (r : LocalFrame) (f : Replay.Resolver) (w : World) :
    Prf → List Res → Res → World → Prop where
  | refl {t a i e u z} : RunsT r w (Replay.trTy f t.typeOf) (a,i) u →
      RunsT r u (Replay.trTm f [] t) e z →
      Step r f w (.refl t) [] ⟨mkEq' a e e,mkApp2 (.const ``Eq.refl [1]) a e,1,1⟩ z
  | trans {p q l h a x y b t z} : l.concl = mkEq' a x y → h.concl = mkEq' b t z →
      Step r f w (.trans p q) [l,h]
        ⟨mkEq' a x z,mkApp6 (.const ``Eq.trans [1]) a x y z l.proof h.proof,1,1⟩ w
  | mkComb {p q l h n a b bi g k d x y} :
      l.concl = mkEq' (.forallE n a b bi) g k → h.concl = mkEq' d x y →
      Step r f w (.mkComb p q) [l,h] ⟨mkEq' b (.app g x) (.app k y),
        mkAppN (.const ``congr [1,1]) #[a,b,g,k,x,y,l.proof,h.proof],1,1⟩ w
  | abs {p l x ty a i v u z b g k} :
      RunsT r w (Replay.trTy f ty) (a,i) u → RunsT r u (termVar x ty a i) v z →
      l.concl = mkEq' b g k →
      Step r f w (.abs x ty p) [l] ⟨mkEq' (.forallE `a a b .default) (lam x a v g) (lam x a v k),
        mkApp5 (.const ``Export.abs []) a b (lam x a v g) (lam x a v k) (lam x a v l.proof),1,1⟩ z
  | beta {x ty b t a i u v z e y} :
      RunsT r w (Replay.trTy f b.typeOf) (a,i) u →
      RunsT r u (Replay.trTm f [] (.comb (.abs x ty b) t)) e v →
      RunsT r v (Replay.trTm f [] b) y z →
      Step r f w (.beta (.comb (.abs x ty b) t)) []
        ⟨mkEq' a e y,mkApp2 (.const ``Eq.refl [1]) a y,1,1⟩ z
  | assume {t c v u z} : RunsT r w (Replay.trTm f [] t) c u → RunsT r u (hypVar c) v z →
      Step r f w (.assume t) [] ⟨c,v,1,1⟩ z
  | eqMp {p q l h a b} : l.concl = mkEq' (.sort 0) a b →
      Step r f w (.eqMp p q) [l,h]
        ⟨b,mkApp4 (.const ``Eq.mp [0]) a b l.proof h.proof,1,1⟩ w
  | deductAntisym {p q l h v t u z} :
      RunsT r w (hypVar l.concl) v u → RunsT r u (hypVar h.concl) t z →
      Step r f w (.deductAntisym p q) [l,h] ⟨mkEq' (.sort 0) l.concl h.concl,
        mkApp4 (.const ``deduct []) l.concl h.concl
          (lam "h" l.concl v h.proof) (lam "h" h.concl t l.proof),1,1⟩ z
  | instType {i p l s u y z} : TypeSeed r f i.reverse ∅ w s u → Substitution r i s l u y z →
      Step r f w (.instType i p) [l] y z
  | inst {θ p l s u y z} : TermSeed r f θ.reverse ∅ w s u → Substitution r [] s l u y z →
      Step r f w (.inst θ p) [l] y z
  | ax {t y z} : RunsT r w (Replay.trAxiom f t) y z → Step r f w (.ax t) [] y z
  | definition {c y z} : RunsT r w (Replay.trDefinition f c) y z → Step r f w (.definition c) [] y z
  | typeDefAbsRep {c y z} : RunsT r w (Replay.trTypeDef f c false) y z →
      Step r f w (.typeDefAbsRep c) [] y z
  | typeDefRepAbs {c y z} : RunsT r w (Replay.trTypeDef f c true) y z →
      Step r f w (.typeDefRepAbs c) [] y z
  | stored {n y} : (ST.Prim.Ref.get r.ref w).val.storedDone[n]? = some y →
      Step r f w (.stored n) [] y (ST.Prim.Ref.get r.ref w).state

variable {r : LocalFrame} {f : Replay.Resolver} {w z : World} {s l : Seed}

private theorem type_seed {i : TySubst} (h : TypeSeed r f i s w l z) :
    RunsT r w (forIn i s fun (τ,x) seed => do
      let (t,a) ← tyVar x
      let (t',a') ← Replay.trTy f τ
      pure (.yield ((seed.insert t.fvarId! t').insert a.fvarId! a'))) l z := by
  induction h with
  | nil => rfl
  | cons tv ty _ ih =>
    rw [List.forIn_cons]
    refine RunsT.bind (u := _) (a := .yield _) ?_ ih
    apply RunsT.bind tv
    apply RunsT.bind ty
    rfl

private theorem term_seed {i : TmSubst} (h : TermSeed r f i s w l z) :
    RunsT r w (forIn i s fun (t,x,τ) seed => do
      let (a,b) ← Replay.trTy f τ
      let v ← termVar x τ a b
      let e ← Replay.trTm f [] t
      pure (.yield (seed.insert v.fvarId! e))) l z := by
  induction h with
  | nil => rfl
  | cons ty tv tm _ ih =>
    rw [List.forIn_cons]
    refine RunsT.bind (u := _) (a := .yield _) ?_ ih
    apply RunsT.bind ty
    apply RunsT.bind tv
    apply RunsT.bind tm
    rfl

private theorem subst_run {p q : Res} {types : TySubst} (h : Substitution r types s p w q z) :
    RunsT r w (Replay.trNode.subst types s p) q z := by
  obtain ⟨c,b,l,m,u,first,second,rfl⟩ := h
  unfold Replay.trNode.subst
  refine RunsT.bind (a := (c,b)) (u := z) ?_ (by rfl)
  unfold StateT.run'
  change RunsT r w ((fun p : (Expr × Expr) × Seed => p.1) <$>
    ((substExpr s p.concl types ∅) >>= fun pair =>
      (substExpr s p.proof types pair.2) >>= fun pair' => pure ((pair.1,pair'.1),pair'.2))) (c,b) z
  change RunsT r w ((_ : TransM ((Expr × Expr) × Seed)) >>= fun e => pure e.1) (c,b) z
  refine RunsT.bind (a := ((c,b),m)) (u := z) ?_ (by rfl)
  apply RunsT.bind first
  apply RunsT.bind second
  rfl

theorem Step.runs {p : Prf} {args : List Res} {y : Res}
    (spec : Step r f w p args y z) : RunsT r w (Replay.trNode f p args) y z := by
  cases spec with
  | refl ty tm =>
    rw [Replay.trNode]
    apply RunsT.bind ty
    apply RunsT.bind tm
    rfl
  | trans h g => rw [Replay.trNode,h,g]; rfl
  | mkComb h g => rw [Replay.trNode,h,g]; rfl
  | abs ty v h =>
    rw [Replay.trNode]
    apply RunsT.bind ty
    apply RunsT.bind v
    rw [h]
    rfl
  | beta ty tm body =>
    rw [Replay.trNode]
    apply RunsT.bind ty
    apply RunsT.bind tm
    apply RunsT.bind body
    rfl
  | assume tm hyp =>
    rw [Replay.trNode]
    apply RunsT.bind tm
    apply RunsT.bind hyp
    rfl
  | eqMp h => rw [Replay.trNode,h]; rfl
  | @deductAntisym _ _ l h v t u _ a b =>
    rw [Replay.trNode]
    dsimp only
    refine RunsT.bind (a := lam "h" l.concl v h.proof) (u := u) ?_ ?_
    · apply RunsT.bind a; rfl
    refine RunsT.bind (a := lam "h" h.concl t l.proof) (u := z) ?_ ?_
    · apply RunsT.bind b; rfl
    rfl
  | instType h sub =>
    rw [Replay.trNode]
    apply RunsT.bind (type_seed h)
    exact subst_run sub
  | inst h sub =>
    rw [Replay.trNode]
    apply RunsT.bind (term_seed h)
    exact subst_run sub
  | ax h | definition h | typeDefAbsRep h | typeDefRepAbs h => rw [Replay.trNode]; exact h
  | stored h =>
    rw [Replay.trNode]
    refine RunsT.bind (a := (ST.Prim.Ref.get r.ref w).val)
      (u := (ST.Prim.Ref.get r.ref w).state) (by rfl) ?_
    simp only [h]
    rfl

end HOL.Export.Execution
