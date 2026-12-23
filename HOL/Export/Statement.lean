import HOL.Certified
import HOL.Export.Translate

/- A second, total statement compiler. Its input is the certified HOL sequent.
   It shares the registered vocabulary with replay, but no proof graph, hashes,
   free-variable identities, substitution engine or abstraction code. -/
namespace HOL.Export.Statement
open Lean
open HOL.Embedding

inductive Slot where
  | type (x : String)
  | inst (x : String)
  | term (x : String) (a : Ty)
  | hyp
  deriving DecidableEq

abbrev Scope := List Slot

/-- The nearest enclosing binder with this name *and HOL type*. -/
def lookup (s : Slot) : Scope → Option Nat
  | [] => none
  | t :: rest => if s = t then some 0 else (lookup s rest).map Nat.succ

theorem lookup_spec {s : Slot} {Γ : Scope} {n : Nat} (h : lookup s Γ = some n) :
    Γ[n]? = some s ∧ ∀ k < n, Γ[k]? ≠ some s := by
  induction Γ generalizing n with
  | nil => simp [lookup] at h
  | cons t Γ ih =>
    simp only [lookup] at h
    split at h
    · subst t; cases h; simp
    · rename_i ne
      cases e : lookup s Γ with
      | none => simp [e] at h
      | some m =>
        rw [e] at h
        cases h
        obtain ⟨hm, first⟩ := ih e
        refine ⟨hm, ?_⟩
        intro k hk
        cases k with
        | zero => exact fun eq => ne (Option.some.inj eq).symm
        | succ k => exact first k (Nat.lt_of_succ_lt_succ hk)

/-- Closed templates, indexed by the actual theory of the theorem. -/
structure Vocabulary where
  theory : Theory
  maps : Maps

abbrev Pair := Expr × Expr

def args (ps : List Pair) : Array Expr :=
  ps.foldl (fun a p => (a.push p.1).push p.2) #[]

mutual
def ty (v : Vocabulary) (Γ : Scope) : Ty → Option Pair
  | .bool => some (.sort 0, .const ``ne_prop [])
  | .var x => do
    return (.bvar (← lookup (.type x) Γ), .bvar (← lookup (.inst x) Γ))
  | .fn a b => do
    let (a', _) ← ty v Γ a
    let (b', i) ← ty v Γ b
    return (.forallE `a a' (b'.liftLooseBVars 0 1) .default, mkApp3 (.const ``ne_fun []) a' b' i)
  | .app c ts => do
    let m ← v.maps.types[c]?
    let xs := args (← tys v Γ ts)
    return (applyTemplate m.type xs, applyTemplate m.inst xs)
def tys (v : Vocabulary) (Γ : Scope) : List Ty → Option (List Pair)
  | [] => some []
  | t :: ts => do return (← ty v Γ t) :: (← tys v Γ ts)
end

/-- Matching uses the kernel's proof-producing matcher, not replay's matchTy. -/
def constant (v : Vocabulary) (Γ : Scope) (c : String) (a : Ty) : Option Expr := do
  if c = "=" then
    let .fn b (.fn d .bool) := a | none
    guard (b = d)
    return .app (.const ``Eq [1]) (← ty v Γ b).1
  let m ← v.maps.consts[c]?
  let σ ← v.theory.consts[c]?
  let i ← (v.theory.matchConst c a).toOption
  let ps ← tys v Γ ((sortedVars σ).map (Ty.lookup i.val))
  return applyTemplate m.value (args ps)

/-- Lower the typed syntax directly to Lean de Bruijn indices. -/
def emit (v : Vocabulary) {T : Decls} : {a : Ty} → Code T a → Scope → Option Expr
  | _, .var x a _, Γ => do return .bvar (← lookup (.term x a) Γ)
  | _, .con c a _ _, Γ => constant v Γ c a
  | _, .app f x, Γ => do return .app (← emit v f Γ) (← emit v x Γ)
  | _, .lam x a _ b, Γ => do
    return .lam (.mkSimple (binderName x b.erase)) (← ty v Γ a).1
      (← emit v b (.term x a :: Γ)) .default

/-- A compositional reading of Lean expressions relative to the supplied
    vocabulary. Only the leaves depend on counterpart registrations. -/
inductive Reads (v : Vocabulary) (M : Interp) (δ : TyVal) :
    Scope → Val M.ty δ → (a : Ty) → Expr → (a.den M.ty δ).carrier → Prop where
  | var {Γ ρ x a k} :
      Γ[k]? = some (Slot.term x a) → (∀ j < k, Γ[j]? ≠ some (Slot.term x a)) →
      Reads v M δ Γ ρ a (.bvar k) (ρ x a)
  | con {Γ ρ c a e} :
      constant v Γ c a = some e → Reads v M δ Γ ρ a e (M.const c a δ)
  | app {Γ ρ a b f x F X} :
      Reads v M δ Γ ρ (.fn a b) f F → Reads v M δ Γ ρ a x X →
      Reads v M δ Γ ρ b (.app f x) (F X)
  | lam {Γ ρ a b x A i e n F} :
      ty v Γ a = some (A,i) →
      (∀ y, Reads v M δ (.term x a :: Γ) (ρ.update x a y) b e (F y)) →
      Reads v M δ Γ ρ (.fn a b) (.lam n A e .default) F

theorem emit_correct {v : Vocabulary} {T : Decls} {a : Ty} (p : Code T a)
    {Γ : Scope} {e : Expr} (h : emit v p Γ = some e)
    (M : Interp) (δ : TyVal) (ρ : Val M.ty δ) :
    Reads v M δ Γ ρ a e (p.denote M δ ρ) := by
  induction p generalizing Γ e ρ with
  | var x a ok =>
    simp only [emit, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨k, hk, he⟩ := h
    cases he
    exact .var (lookup_spec hk).1 (lookup_spec hk).2
  | con c a _ _ => exact .con h
  | app f x ihf ihx =>
    simp only [emit, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨g, hg, z, hz, he⟩ := h
    cases he
    exact .app (ihf hg ρ) (ihx hz ρ)
  | lam x a ok b ih =>
    simp only [emit, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨A,i⟩, ht, body, hb, he⟩ := h
    cases he
    exact .lam ht (fun y => ih hb (ρ.update x a y))

/-- Lists are in telescope order, whereas scopes have the innermost slot first. -/
def typeNames (th : Thm) : List String :=
  ((th.concl :: th.hyps).flatMap Term.tyvars).foldr HOL.Kernel.insertName []

def freeNames (th : Thm) : List (String × Ty) :=
  ((th.concl :: th.hyps).flatMap Term.frees).eraseDups.mergeSort (fun a b => a.1 ≤ b.1)

def slots (xs : List String) : Scope :=
  xs.foldl (fun Γ x => .inst x :: .type x :: Γ) []

def bindTypes (xs : List String) (e : Expr) : Expr :=
  xs.foldr (fun x b => .forallE (.mkSimple x) (.sort 1)
    (.forallE instName (.app (.const ``Nonempty [1]) (.bvar 0)) b .instImplicit) .implicit) e

def premises (v : Vocabulary) {T : Decls} (p : Code T .bool) :
    List (Code T .bool) → Scope → Option Expr
  | [], Γ => emit v p Γ
  | h :: hs, Γ => do
    return .forallE `h (← emit v h Γ) (← premises v p hs (.hyp :: Γ)) .default

def bindTerms (v : Vocabulary) (body : Scope → Option Expr) :
    List (String × Ty) → Scope → Option Expr
  | [], Γ => body Γ
  | (x,a) :: xs, Γ => do
    return .forallE (.mkSimple x) (← ty v Γ a).1
      (← bindTerms v body xs (.term x a :: Γ)) .default

def assumptions (th : Thm) : List (Code th.thy.decls .bool) :=
  th.hyps.attach.map fun ⟨t,h⟩ => (Code.compile t (th.hyps_wt t h).1).reindex (th.hyps_wt t h).2

theorem erase_assumptions (th : Thm) :
    (assumptions th).map Code.erase = th.hyps := by
  simp [assumptions, List.map_map, Function.comp_def, Code.erase_reindex, Code.erase_compile]

def compile (maps : Maps) (th : Thm) : Option Expr := do
  let v := Vocabulary.mk th.thy maps
  let xs := typeNames th
  let body := premises v (conclusion th) (assumptions th)
  return bindTypes xs (← bindTerms v body (freeNames th) (slots xs))

/-- An implication telescope reads each hypothesis *before* adding its slot. -/
inductive Chain (v : Vocabulary) (M : Interp) (δ : TyVal) (ρ : Val M.ty δ) :
    Scope → Expr → Prop → Prop where
  | last {Γ e P} : Reads v M δ Γ ρ .bool e P → Chain v M δ ρ Γ e P
  | step {Γ h e P Q} : Reads v M δ Γ ρ .bool h P → Chain v M δ ρ (.hyp :: Γ) e Q →
      Chain v M δ ρ Γ (.forallE `h h e .default) (P → Q)

def meaning (M : Interp) (δ : TyVal) (ρ : Val M.ty δ) (hs : List HOL.Term) (p : HOL.Term) :=
  (∀ t ∈ hs, t.Holds M δ ρ) → p.Holds M δ ρ

theorem premises_correct {v : Vocabulary} {T : Decls} (p : Code T .bool)
    (hs : List (Code T .bool)) {Γ e} (h : premises v p hs Γ = some e)
    (M : Interp) (δ : TyVal) (ρ : Val M.ty δ) :
    Chain v M δ ρ Γ e (meaning M δ ρ (hs.map Code.erase) p.erase) := by
  induction hs generalizing Γ e with
  | nil =>
    have r := emit_correct p h M δ ρ
    rw [Code.agrees] at r
    simp only [List.map_nil, meaning, List.not_mem_nil, false_implies, implies_true, true_implies]
    exact .last r
  | cons g gs ih =>
    simp only [premises, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, he⟩ := h
    cases he
    have r := emit_correct g ha M δ ρ
    rw [Code.agrees] at r
    have eq : meaning M δ ρ ((g :: gs).map Code.erase) p.erase =
        (g.erase.Holds M δ ρ → meaning M δ ρ (gs.map Code.erase) p.erase) := by
      simp only [List.map_cons, meaning, List.forall_mem_cons, and_imp]
    rw [eq]
    exact .step r (ih hb)

/-- All type and term binders must occur in order. At the end of this telescope
    every assignment must give the stated interpretation, even in a non-model. -/
inductive Telescope (v : Vocabulary) (hs : List HOL.Term) (p : HOL.Term) :
    List (String × Ty) → Scope → Expr → Prop where
  | body {Γ e} : (∀ (M : Interp) (δ : TyVal) (ρ : Val M.ty δ),
      Chain v M δ ρ Γ e (meaning M δ ρ hs p)) → Telescope v hs p [] Γ e
  | bind {x a xs Γ A i e} : ty v Γ a = some (A,i) →
      Telescope v hs p xs (.term x a :: Γ) e →
      Telescope v hs p ((x,a)::xs) Γ (.forallE (.mkSimple x) A e .default)

theorem bind_correct {v : Vocabulary} {T : Decls} (p : Code T .bool)
    (hs : List (Code T .bool)) (xs : List (String × Ty)) {Γ e}
    (h : bindTerms v (premises v p hs) xs Γ = some e) :
    Telescope v (hs.map Code.erase) p.erase xs Γ e := by
  induction xs generalizing Γ e with
  | nil => exact .body (premises_correct p hs h)
  | cons x xs ih =>
    obtain ⟨x,a⟩ := x
    simp only [bindTerms, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨A,i⟩, ht, b, hb, he⟩ := h
    cases he
    exact .bind ht (ih hb)

/-- Specification of a raw Lean theorem statement, relative to the registrations. -/
def Represents (maps : Maps) (th : Thm) (s : Expr) : Prop :=
  ∃ e, s = bindTypes (typeNames th) e ∧
    Telescope ⟨th.thy, maps⟩ th.hyps th.concl (freeNames th) (slots (typeNames th)) e

theorem compile_correct {maps : Maps} {th : Thm} {s : Expr}
    (h : compile maps th = some s) : Represents maps th s := by
  simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨e, he, hEq⟩ := h
  cases hEq
  refine ⟨e, rfl, ?_⟩
  have b := bind_correct (conclusion th) (assumptions th) (freeNames th) he
  have hc : (conclusion th).erase = th.concl := erase_encode (CTerm.ofConcl th)
  rw [hc, erase_assumptions] at b
  exact b

/-- A successful compilation carries its own evidence. -/
def checked (maps : Maps) (th : Thm) : Option {s : Expr // Represents maps th s} :=
  match h : compile maps th with
  | some s => some ⟨s, compile_correct h⟩
  | none => none

end HOL.Export.Statement

namespace HOL.Export.Statement
open Lean

/-- Replay supplies an arbitrary proof candidate. It cannot choose the proposition. -/
structure Raw (th : Thm) where
  maps : Maps
  name : Name
  type : Expr
  cert : Represents maps th type

def Raw.declaration {th : Thm} (r : Raw th) (proof : Expr) : Declaration :=
  .thmDecl { name := r.name, levelParams := [], type := r.type, value := proof }

/-- The public interface consists of a proof of equality of propositions and
    transport of the raw theorem along that exact equality. Neither the proof
    graph nor the presentation simplifier is trusted to preserve the statement. -/
def publish {th : Thm} (r : Raw th) (name : Name) (target eqProof : Expr) :
    Declaration × Declaration :=
  let eqName := name ++ `correspondence
  let eq := mkApp3 (.const ``Eq [1]) (.sort 0) r.type target
  let proof := mkApp4 (.const ``Eq.mp [0]) r.type target (.const eqName []) (.const r.name [])
  (.thmDecl {name := eqName, levelParams := [], type := eq, value := eqProof},
   .thmDecl {name, levelParams := [], type := target, value := proof})

/-- Relate the actual three declarations, including their proof references.
    The kernel must accept both the arbitrary replay proof and the equality. -/
def Protocol (maps : Maps) (th : Thm) (rawName name : Name)
    (raw bridge native : Declaration) : Prop :=
  ∃ s t p q, Represents maps th s ∧
    raw = .thmDecl {name := rawName, levelParams := [], type := s, value := p} ∧
    bridge = .thmDecl {
      name := name ++ `correspondence, levelParams := [],
      type := .app (.app (.app (.const ``Eq [1]) (.sort 0)) s) t, value := q} ∧
    native = .thmDecl {
      name, levelParams := [], type := t,
      value := .app (.app (.app (.app (.const ``Eq.mp [0]) s) t)
        (.const (name ++ `correspondence) [])) (.const rawName [])}

theorem publish_correct {th : Thm} (r : Raw th) (name : Name) (proof target eqProof : Expr) :
    Protocol r.maps th r.name name (r.declaration proof)
      (publish r name target eqProof).1 (publish r name target eqProof).2 :=
  ⟨r.type, target, proof, eqProof, r.cert, rfl, rfl, rfl⟩

end HOL.Export.Statement
