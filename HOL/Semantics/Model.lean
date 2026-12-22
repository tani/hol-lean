import HOL.Spec.Theory
/-
Set-theoretic (rather: `Type`-theoretic) semantics of HOL Light in Lean.

HOL types denote nonempty Lean types, `bool` denotes `Prop` and `A->B` denotes
the Lean function type.  Terms are evaluated *at an expected type*; the value is
an arbitrary junk element when the term does not have that type.  This keeps the
evaluator free of casts.
-/
namespace HOL

/-- HOL types are nonempty Lean types. -/
structure HolType : Type 1 where
  carrier : Type
  nonempty : Nonempty carrier

namespace HolType
noncomputable def default (A : HolType) : A.carrier := Classical.choice A.nonempty
@[reducible] def prop : HolType := ⟨Prop, ⟨True⟩⟩
@[reducible] def arrow (A B : HolType) : HolType := ⟨A.carrier → B.carrier, ⟨fun _ => B.default⟩⟩
end HolType

/-- Valuation of type variables. -/
abbrev TyVal := String → HolType
/-- Interpretation of type constructors. -/
abbrev TyInterp := String → List HolType → HolType

mutual
@[reducible] def Ty.den (I : TyInterp) (δ : TyVal) : Ty → HolType
  | .var v => δ v
  | .bool => .prop
  | .fn a b => .arrow (Ty.den I δ a) (Ty.den I δ b)
  | .app c args => I c (Ty.denList I δ args)
def Ty.denList (I : TyInterp) (δ : TyVal) : List Ty → List HolType
  | [] => []
  | t :: ts => Ty.den I δ t :: Ty.denList I δ ts
end

/-- Interpretation of types and constants. -/
structure Interp where
  ty : TyInterp
  const : String → (τ : Ty) → (δ : TyVal) → (τ.den ty δ).carrier

/-- Valuation of term variables. -/
abbrev Val (I : TyInterp) (δ : TyVal) := String → (τ : Ty) → (τ.den I δ).carrier

noncomputable section
open Classical

def Val.update {I : TyInterp} {δ : TyVal} (ρ : Val I δ) (x : String) (τ : Ty)
    (v : (τ.den I δ).carrier) : Val I δ :=
  fun y τ' => if h : τ = τ' ∧ x = y then h.1 ▸ v else ρ y τ'

/-- Value of a term at an expected type. -/
def Term.eval (M : Interp) (δ : TyVal) : Term → Val M.ty δ → (τ : Ty) → (τ.den M.ty δ).carrier
  | .var x ty, ρ, τ => if ty = τ then ρ x τ else (τ.den M.ty δ).default
  | .const c ty, _, τ => if ty = τ then M.const c τ δ else (τ.den M.ty δ).default
  | .comb s t, ρ, τ => (Term.eval M δ s ρ (.fn t.typeOf τ)) (Term.eval M δ t ρ t.typeOf)
  | .abs x ty t, ρ, τ => match τ with
    | .fn a b => if ty = a then fun v => Term.eval M δ t (ρ.update x a v) b
                 else ((Ty.fn a b).den M.ty δ).default
    | τ => (τ.den M.ty δ).default

/-- Truth of a formula. -/
def Term.Holds (M : Interp) (δ : TyVal) (ρ : Val M.ty δ) (φ : Term) : Prop :=
  φ.eval M δ ρ .bool

/-- Validity of a sequent in an interpretation: this is `⟦Γ⟧ ⊢ ⟦φ⟧`. -/
def Valid (M : Interp) (Γ : List Term) (φ : Term) : Prop :=
  ∀ (δ : TyVal) (ρ : Val M.ty δ), (∀ h ∈ Γ, h.Holds M δ ρ) → φ.Holds M δ ρ

/-- `M` interprets `=` as equality, and a constant of generic type `σ` behaves
uniformly: its value at an instance of `σ` is determined by its value at `σ`. -/
structure Model (T : Decls) (M : Interp) : Prop where
  eq : ∀ (a : Ty) (δ : TyVal), M.const "=" (.fn a (.fn a .bool)) δ = fun x y => x = y
  uniform : ∀ c σ, (c, σ) ∈ T.tmConsts → ∀ (i : TySubst) (δ δ' : TyVal),
    (∀ a ∈ σ.vars, (Ty.lookup i a).den M.ty δ = δ' a) →
    HEq (M.const c (σ.subst i) δ) (M.const c σ δ')
  axioms : ∀ φ ∈ T.axioms, Valid M [] φ

end
end HOL
