import HOL.Syntax.Quote
/-
The interface of the module `Hol` of `fusion.ml` in `HolM`: the ten primitive rules,
with the arguments of upstream, and declarations, which extend the current theory.
Also the parse status that `bool.ml` sets up first (HOL Light, John Harrison).

The rules check terms and types in the current theory, and theorems with one
premise are moved to it.
-/
namespace HOL

/-- The kernel's form of a variable. -/
def toVar : Term → Option (String × Ty)
  | .var x ty => some (x, ty)
  | _ => none

/-! ### Rules -/

/-- `⊢ t = t` -/
def REFL (tm : Term) : HolM Thm := do Kernel.REFL (← get).theory tm
/-- `⊢ s = t` and `⊢ t = u` give `⊢ s = u` -/
def TRANS (th1 th2 : Thm) : HolM Thm := Kernel.TRANS th1 th2
/-- `⊢ f = g` and `⊢ x = y` give `⊢ f x = g y` -/
def MK_COMB : Thm × Thm → HolM Thm
  | (th1, th2) => Kernel.MK_COMB th1 th2
/-- `⊢ s = t` gives `⊢ (\x. s) = (\x. t)` -/
def ABS (v : Term) (th : Thm) : HolM Thm := do
  let some v := toVar v | failwith "ABS"
  Kernel.ABS_IN (← get).theory v th
/-- `⊢ (\x. t) x = t` -/
def BETA (tm : Term) : HolM Thm := do Kernel.BETA (← get).theory tm
/-- `p ⊢ p` -/
def ASSUME (tm : Term) : HolM Thm := do Kernel.ASSUME (← get).theory tm
/-- `⊢ p = q` and `⊢ p` give `⊢ q` -/
def EQ_MP (th1 th2 : Thm) : HolM Thm := Kernel.EQ_MP th1 th2
/-- `Γ ⊢ p` and `Δ ⊢ q` give `(Γ - {q}) ∪ (Δ - {p}) ⊢ p = q` -/
def DEDUCT_ANTISYM_RULE (th1 th2 : Thm) : HolM Thm := Kernel.DEDUCT_ANTISYM_RULE th1 th2
/-- Instantiate type variables, by pairs `(new, old)`. -/
def INST_TYPE (theta : TyInst) (th : Thm) : HolM Thm := do
  Kernel.INST_TYPE_IN (← get).theory theta.toSubst th
/-- Instantiate free variables, by pairs `(new, old)`. -/
def INST (theta : TmInst) (th : Thm) : HolM Thm := do
  let theta ← theta.mapM fun
    | (t, .var x ty) => return (t, (x, ty))
    | _ => failwith "vsubst: Bad substitution list"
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

def new_constant : String × Ty → HolM Unit
  | (name, ty) => do
    let T ← Kernel.newConstant (← get).theory name ty
    modify fun st => { st with theory := T }

/-- Only for `ETA_AX`, `SELECT_AX` and `INFINITY_AX`; see `Decls.standard`. -/
def new_axiom (tm : Term) : HolM Thm := do
  let (T, th) ← Kernel.newAxiom (← get).theory tm
  modify fun st => { st with theory := T, the_axioms := th :: st.the_axioms }
  return th

/-- Define a constant by an equation `c = t`, with a variable `c`. -/
def new_basic_definition (tm : Term) : HolM Thm := do
  let (T, th) ← Kernel.newBasicDefinition (← get).theory tm
  modify fun st => { st with theory := T, the_definitions := th :: st.the_definitions }
  return th

/-- `new_basic_type_definition tyname (absname,repname) th`, for `th : ⊢ P x`; returns
`⊢ abs (rep a) = a` and `⊢ P r = (rep (abs r) = r)`. -/
def new_basic_type_definition (tyname : String) (absrep : String × String) (th : Thm) :
    HolM (Thm × Thm) := do
  let (T, th1, th2) ← Kernel.newBasicTypeDefinition (← get).theory tyname absrep th
  modify fun st => { st with theory := T }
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
