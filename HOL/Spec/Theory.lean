import HOL.Spec.Syntax
/-
Theories (as histories of declarations, newest first), well-formedness and the
derivability relation of HOL Light.
-/
namespace HOL
open Term (Alpha freeIn mkEq vsubst)

inductive Decl where
  /-- `new_type` -/
  | newType (name : String) (arity : Nat)
  /-- `new_constant` -/
  | newConst (name : String) (ty : Ty)
  /-- `new_axiom` -/
  | newAxiom (φ : Term)
  /-- `new_basic_definition`: the constant `name`, of type `rhs.typeOf`, equals `rhs` -/
  | constDef (name : String) (rhs : Term)
  /-- `new_basic_type_definition`, from the theorem `⊢ P x`; `vars` are the type
  variables of `P`, without repetitions (upstream sorts them) -/
  | typeDef (name abs rep : String) (vars : List String) (P x : Term)
  deriving Repr, Inhabited, DecidableEq

/-- A theory presentation, newest declaration first. -/
abbrev Decls := List Decl

namespace Decl

def tyConsts : Decl → List (String × Nat)
  | newType n k => [(n, k)]
  | typeDef n _ _ vs _ _ => [(n, vs.length)]
  | _ => []

/-- Type of the elements of the type being carved out. -/
def repTy (P : Term) : Ty := match P.typeOf with
  | .fn a _ => a
  | _ => .bool

def newTy (n : String) (vs : List String) : Ty := .app n (vs.map .var)

def tmConsts : Decl → List (String × Ty)
  | newConst c ty => [(c, ty)]
  | constDef c r => [(c, r.typeOf)]
  | typeDef n abs rep vs P _ =>
    [(abs, .fn (repTy P) (newTy n vs)), (rep, .fn (newTy n vs) (repTy P))]
  | _ => []

/-- The two theorems returned by `new_basic_type_definition`:
`abs (rep a) = a` and `P r = (rep (abs r) = r)`. -/
def typeDefAxioms (n abs rep : String) (vs : List String) (P : Term) : List Term :=
  let aty := newTy n vs
  let rty := repTy P
  let absC := Term.const abs (.fn rty aty)
  let repC := Term.const rep (.fn aty rty)
  let a := Term.var "a" aty
  let r := Term.var "r" rty
  [ mkEq (.comb absC (.comb repC a)) a,
    mkEq (.comb P r) (mkEq (.comb repC (.comb absC r)) r) ]

/-- Formulas that become derivable. -/
def axioms : Decl → List Term
  | newAxiom φ => [φ]
  | constDef c r => [mkEq (.const c r.typeOf) r]
  | typeDef n abs rep vs P _ => typeDefAxioms n abs rep vs P
  | _ => []

end Decl

namespace Decls

def tyConsts (T : Decls) : List (String × Nat) := T.flatMap Decl.tyConsts
/-- Constants with their generic types.  Equality is built in. -/
def tmConsts (T : Decls) : List (String × Ty) :=
  T.flatMap Decl.tmConsts ++ [("=", .fn (.var "A") (.fn (.var "A") .bool))]
def axioms (T : Decls) : List Term := T.flatMap Decl.axioms

mutual
/-- Well-formed types over a theory. -/
def wfTy (T : Decls) : Ty → Bool
  | .var _ => true
  | .bool => true
  | .fn a b => wfTy T a && wfTy T b
  | .app c args => decide ((c, args.length) ∈ T.tyConsts) && wfTyList T args
def wfTyList (T : Decls) : List Ty → Bool
  | [] => true
  | t :: ts => wfTy T t && wfTyList T ts
end

/-- Well-typed terms over a theory. -/
inductive WT (T : Decls) : Term → Prop
  | var x {ty} : T.wfTy ty → WT T (.var x ty)
  | const {c σ} (i : TySubst) : (c, σ) ∈ T.tmConsts → T.wfTy (σ.subst i) →
      WT T (.const c (σ.subst i))
  | comb {s t a b} : WT T s → WT T t → s.typeOf = .fn a b → t.typeOf = a → WT T (.comb s t)
  | abs x {ty t} : T.wfTy ty → WT T t → WT T (.abs x ty t)

/-- Substitutions acceptable to `INST`: variables are replaced by well-typed
terms of the same type. -/
def OkSubst (T : Decls) (θ : TmSubst) : Prop := ∀ p ∈ θ, WT T p.1 ∧ p.1.typeOf = p.2.2

def OkTySubst (T : Decls) (i : TySubst) : Prop := ∀ p ∈ i, T.wfTy p.1

/-- Derivability.  One rule per primitive rule of `fusion.ml`, plus `ax` for
axioms and definitional theorems, plus the structural rule `weaken`, which
abstracts from the way the kernel represents hypotheses as ordered lists modulo
α-equivalence (`term_union`, `term_remove`, `term_image`).

`ax` does not by itself say that a theory is acceptable: see `Wf`. -/
inductive Derives (T : Decls) : List Term → Term → Prop
  | refl {t} : WT T t → Derives T [] (mkEq t t)
  | trans {Γ Δ s t t' u} : Derives T Γ (mkEq s t) → Derives T Δ (mkEq t' u) →
      Alpha t t' → Derives T (Γ ++ Δ) (mkEq s u)
  | mkComb {Γ Δ f g x y a b} : Derives T Γ (mkEq f g) → Derives T Δ (mkEq x y) →
      f.typeOf = .fn a b → x.typeOf = a → Derives T (Γ ++ Δ) (mkEq (.comb f x) (.comb g y))
  | abs {Γ s t} (x : String) (ty : Ty) : T.wfTy ty → Derives T Γ (mkEq s t) →
      (∀ h ∈ Γ, freeIn (x, ty) h = false) → Derives T Γ (mkEq (.abs x ty s) (.abs x ty t))
  | beta {x ty t} : T.wfTy ty → WT T t →
      Derives T [] (mkEq (.comb (.abs x ty t) (.var x ty)) t)
  | assume {φ} : WT T φ → φ.typeOf = .bool → Derives T [φ] φ
  | eqMp {Γ Δ φ φ' ψ} : Derives T Γ (mkEq φ ψ) → Derives T Δ φ' → Alpha φ φ' →
      Derives T (Γ ++ Δ) ψ
  | deductAntisym {Γ Δ φ ψ} : Derives T (ψ :: Γ) φ → Derives T (φ :: Δ) ψ →
      Derives T (Γ ++ Δ) (mkEq φ ψ)
  | inst {Γ φ} (θ : TmSubst) : OkSubst T θ → Derives T Γ φ →
      Derives T (Γ.map (vsubst θ)) (vsubst θ φ)
  | instType {Γ Γ' φ φ'} (i : TySubst) : OkTySubst T i → Derives T Γ φ →
      Term.instList i Γ = some Γ' → Term.inst i φ = .ok φ' →
      Derives T Γ' φ'
  | ax {φ} : φ ∈ T.axioms → Derives T [] φ
  | weaken {Γ Δ φ} : Derives T Γ φ → (∀ h ∈ Γ, ∃ h' ∈ Δ, Alpha h h') →
      (∀ h ∈ Δ, WT T h ∧ h.typeOf = .bool) → Derives T Δ φ

/-- Side conditions under which the kernel accepts a declaration. -/
def OkDecl (T : Decls) : Decl → Prop
  | .newType n _ => n ≠ "bool" ∧ n ≠ "fun" ∧ n ∉ T.tyConsts.map Prod.fst
  | .newConst c ty => T.wfTy ty ∧ c ∉ T.tmConsts.map Prod.fst
  | .newAxiom φ => WT T φ ∧ φ.typeOf = .bool
  | .constDef c r => WT T r ∧ c ∉ T.tmConsts.map Prod.fst ∧
      (∀ v, freeIn v r = false) ∧ (∀ a ∈ r.tyvars, a ∈ r.typeOf.vars)
  | .typeDef n abs rep vs P x =>
      n ≠ "bool" ∧ n ≠ "fun" ∧ n ∉ T.tyConsts.map Prod.fst ∧
      abs ∉ T.tmConsts.map Prod.fst ∧ rep ∉ T.tmConsts.map Prod.fst ∧ abs ≠ rep ∧
      (∀ v, freeIn v P = false) ∧ vs.Nodup ∧ (∀ a, a ∈ vs ↔ a ∈ P.tyvars) ∧
      Derives T [] (.comb P x)

/-- Well-formed theories.  All theories that the kernel can reach are well formed (it
cannot build others: see `Theory.wf`).  The converse does not hold literally: for example,
the kernel lists the type variables of a type definition in sorted order, while `OkDecl`
accepts any order. -/
inductive Wf : Decls → Prop
  | nil : Wf []
  | cons {d T} : Wf T → OkDecl T d → Wf (d :: T)

end Decls
end HOL
