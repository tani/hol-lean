import HOL.Syntax.Quote
/-
The interface of the module `Hol` of `fusion.ml` in `HolM`: the ten primitive rules,
with the arguments of upstream, and declarations, which extend the current theory.
Also the parse status that `bool.ml` sets up first (HOL Light, John Harrison).

The rules check terms and types in the current theory, and theorems with one
premise are moved to it.

Arguments.  Here, and in all rules and tactics of the files that follow, arguments
that are theorems, terms or types are *computations*, `HolM Thm`, `HolM Term` or
`HolM Ty`, so that nested calls and quotations are written as upstream:
`EQ_MP (SYM th) TRUTH` or ``ASSUME hol!`p /\ q` ``.  Values are coerced to
computations.  Each function runs its arguments exactly once.  As a consequence, a
result that is used more than once is to be bound with `let th ← ...`; after
`let th := ...` it is computed anew at every use.  Conversions (`HOL/Proof/Equal.lean`),
and syntax operations such as `dest_eq` and `mk_comb`, take values.
-/
namespace HOL

/-! ### Values as computations -/

instance : Coe Thm (HolM Thm) := ⟨pure⟩
instance : Coe Term (HolM Term) := ⟨pure⟩
instance : Coe Ty (HolM Ty) := ⟨pure⟩
instance : Coe (Thm × Thm) (HolM Thm × HolM Thm) := ⟨fun p => (pure p.1, pure p.2)⟩
instance : Coe (Term × Term) (HolM Term × HolM Term) := ⟨fun p => (pure p.1, pure p.2)⟩
instance : Coe (Term × Thm) (HolM Term × HolM Thm) := ⟨fun p => (pure p.1, pure p.2)⟩
instance : Coe (List Thm) (List (HolM Thm)) := ⟨List.map pure⟩
instance : Coe (List Term) (List (HolM Term)) := ⟨List.map pure⟩
instance : Coe TmInst (List (HolM Term × HolM Term)) := ⟨List.map fun p => (pure p.1, pure p.2)⟩
instance : Coe TyInst (List (HolM Ty × HolM Ty)) := ⟨List.map fun p => (pure p.1, pure p.2)⟩

/-- Run a list of computations, from left to right. -/
def runAll {α : Type} (l : List (HolM α)) : HolM (List α) := l.mapM id
/-- Run the computations of an instantiation. -/
def runPairs {α β : Type} (l : List (HolM α × HolM β)) : HolM (List (α × β)) :=
  l.mapM fun (a, b) => return (← a, ← b)

/-- The kernel's form of a variable. -/
def toVar : Term → Option (String × Ty)
  | .var x ty => some (x, ty)
  | _ => none

/-! ### Rules -/

/-- `⊢ t = t` -/
def REFL (tm : HolM Term) : HolM Thm := do
  let tm ← tm
  Kernel.REFL (← get).theory tm
/-- `⊢ s = t` and `⊢ t = u` give `⊢ s = u` -/
def TRANS (th1 th2 : HolM Thm) : HolM Thm := do Kernel.TRANS (← th1) (← th2)
/-- `⊢ f = g` and `⊢ x = y` give `⊢ f x = g y` -/
def MK_COMB : HolM Thm × HolM Thm → HolM Thm
  | (th1, th2) => do Kernel.MK_COMB (← th1) (← th2)
/-- `⊢ s = t` gives `⊢ (\x. s) = (\x. t)` -/
def ABS (v : HolM Term) (th : HolM Thm) : HolM Thm := do
  let some v := toVar (← v) | failwith "ABS"
  let th ← th
  Kernel.ABS_IN (← get).theory v th
/-- `⊢ (\x. t) x = t` -/
def BETA (tm : HolM Term) : HolM Thm := do
  let tm ← tm
  Kernel.BETA (← get).theory tm
/-- `p ⊢ p` -/
def ASSUME (tm : HolM Term) : HolM Thm := do
  let tm ← tm
  Kernel.ASSUME (← get).theory tm
/-- `⊢ p = q` and `⊢ p` give `⊢ q` -/
def EQ_MP (th1 th2 : HolM Thm) : HolM Thm := do Kernel.EQ_MP (← th1) (← th2)
/-- `Γ ⊢ p` and `Δ ⊢ q` give `(Γ - {q}) ∪ (Δ - {p}) ⊢ p = q` -/
def DEDUCT_ANTISYM_RULE (th1 th2 : HolM Thm) : HolM Thm := do
  Kernel.DEDUCT_ANTISYM_RULE (← th1) (← th2)
/-- Instantiate type variables, by pairs `(new, old)`. -/
def INST_TYPE (theta : List (HolM Ty × HolM Ty)) (th : HolM Thm) : HolM Thm := do
  let theta : TyInst ← runPairs theta
  let th ← th
  Kernel.INST_TYPE_IN (← get).theory theta.toSubst th
/-- Instantiate free variables, by pairs `(new, old)`. -/
def INST (theta : List (HolM Term × HolM Term)) (th : HolM Thm) : HolM Thm := do
  let theta ← theta.mapM fun (t, x) => do
    match toVar (← x) with
    | some x => return (← t, x)
    | none => failwith "vsubst: Bad substitution list"
  let th ← th
  Kernel.INST_IN (← get).theory theta th

/-- `equals_thm` -/
def equals_thm (th th' : Thm) : Bool := th.equals th'

/-! ### Declarations -/

def axioms : HolM (List Thm) := return (← get).the_axioms
def definitions : HolM (List Thm) := return (← get).the_definitions

def new_type : String × Nat → HolM Unit
  | (name, arity) => do
    let T ← Kernel.newType (← get).theory name arity
    modify fun st => { st with theory := T }

def new_constant : String × HolM Ty → HolM Unit
  | (name, ty) => do
    let ty ← ty
    let T ← Kernel.newConstant (← get).theory name ty
    modify fun st => { st with theory := T }

/-- Only for `ETA_AX`, `SELECT_AX` and `INFINITY_AX`; see `Decls.standard`. -/
def new_axiom (tm : HolM Term) : HolM Thm := do
  let tm ← tm
  let (T, th) ← Kernel.newAxiom (← get).theory tm
  modify fun st => { st with theory := T, the_axioms := th :: st.the_axioms }
  return th

/-- Define a constant by an equation `c = t`, with a variable `c`. -/
def new_basic_definition (tm : HolM Term) : HolM Thm := do
  let tm ← tm
  let (T, th) ← Kernel.newBasicDefinition (← get).theory tm
  modify fun st => { st with theory := T, the_definitions := th :: st.the_definitions }
  return th

/-- `new_basic_type_definition tyname (absname,repname) th`, for `th : ⊢ P x`; returns
`⊢ abs (rep a) = a` and `⊢ P r = (rep (abs r) = r)`. -/
def new_basic_type_definition (tyname : String) (absrep : String × String) (th : HolM Thm) :
    HolM (Thm × Thm) := do
  let th ← th
  let (T, th1, th2) ← Kernel.newBasicTypeDefinition (← get).theory tyname absrep th
  modify fun st => { st with
    theory := T
    -- the export to Lean needs this theorem and finds it by this name
    theorems := st.theorems.insert ("new_basic_type_definition:" ++ tyname) th }
  return (th1, th2)

/-! ### Parse status (beginning of `bool.ml`) -/

def bool_syntax : HolM Unit := do
  parse_as_prefix "~"
  ["\\", "!", "?", "?!"].forM parse_as_binder
  parse_as_infix ("==>", (4, "right"))
  parse_as_infix ("\\/", (6, "right"))
  parse_as_infix ("/\\", (8, "right"))
  parse_as_infix ("<=>", (2, "right"))
  override_interface ("<=>", ← hol!`(=):bool->bool->bool`)
  parse_as_infix ("=", (12, "right"))

end HOL
