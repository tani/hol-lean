import HOL.Kernel.Thm
/-
The hypotheses of the consistency and soundness theorems can be satisfied: the full
standard theory, with all definitions of `HOL.Spec.Standard`, the three axioms of HOL
Light and a type definition, is accepted by the kernel and is standard.  The kernel is
run by Lean's own kernel here (`decide +kernel`), so nothing is trusted beyond that.
-/
namespace HOL.Tests.Nonvacuous
open HOL.Std Decls Term Kernel

/-- The declarations, newest first, in the order of `bool.ml`, `class.ml`, `nums.ml`. -/
def full : Decls :=
  [.newAxiom infinityAx, defOnto, defOneOne, declInd, .newAxiom selectAx, declSelect,
    .newAxiom etaAx, defNot, defF, defOr, defEx, defAll, defImp, defAnd, defT]

/-- Pass a declaration, other than a type definition, to the kernel. -/
def declare (T : Theory) : Decl → Except String Theory
  | .newType n k => newType T n k
  | .newConst c ty => newConstant T c ty
  | .newAxiom φ => return (← newAxiom T φ).1
  | .constDef c r => return (← newBasicDefinition T (mkEq (.var c r.typeOf) r)).1
  | .typeDef .. => throw "not used"

/-- The standard theory, built by the kernel. -/
def theory : Except String Theory := full.reverse.foldlM declare .initial

/-- The declarations of the theory. -/
def declsOf (e : Except String Theory) : Option Decls := e.toOption.map (·.decls)

-- compiled and in the kernel
#guard declsOf theory = some full
theorem theory_decls : declsOf theory = some full := by decide +kernel

/-- What the kernel builds is well formed. -/
theorem wf_of_decls {e : Except String Theory} {T : Decls} (h : declsOf e = some T) : Wf T := by
  cases e with
  | error => cases h
  | ok T' => cases h; exact T'.wf

theorem full_wf : Wf full := wf_of_decls theory_decls
theorem full_standard : full.standard = true := by decide +kernel

theorem full_consistent : ¬ Derives full [] tF :=
  consistency_F full_wf full_standard (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ### A type definition on top

`INFINITY_AX` has the form `P x` with the closed predicate `P = (?)` on `(ind->ind)->bool`,
so it can serve as the theorem of a type definition. -/

/-- The theorem `INFINITY_AX`, and the standard theory. -/
def infinity : Except String (Theory × Thm) := do
  newAxiom (← full.tail.reverse.foldlM declare .initial) infinityAx

/-- The standard theory with one type definition. -/
def withType : Except String Theory := do
  let (T, th) ← infinity
  return (← newBasicTypeDefinition T "t" ("mk_t", "dest_t") th).1

def body : Term := match infinityAx with
  | .comb _ b => b
  | t => t
def full' : Decls :=
  .typeDef "t" "mk_t" "dest_t" [] (.const "?" (.fn (.fn (.fn ind ind) .bool) .bool)) body :: full

theorem withType_decls : declsOf withType = some full' := by decide +kernel
theorem full'_wf : Wf full' := wf_of_decls withType_decls
theorem full'_standard : full'.standard = true := by decide +kernel

theorem full'_model : ∃ M, Model full' M := standard_has_model full'_wf full'_standard
theorem full'_consistent : ¬ Derives full' [] tF :=
  consistency_F full'_wf full'_standard (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- info: 'HOL.Tests.Nonvacuous.full'_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms full'_consistent

/-! ### Limits of the notions -/

/-- An inconsistent axiom is well formed, but not standard. -/
def bad : Decls := [.newAxiom (.var "p" .bool)]
example : Wf bad ∧ bad.standard = false ∧ Derives bad [] (.var "p" .bool) :=
  ⟨.cons .nil ⟨.var _ rfl, rfl⟩, by decide +kernel, .ax (by decide +kernel)⟩

-- an axiom of HOL Light is not standard before the definitions it needs
example : Decls.standard [.newAxiom etaAx] = false := by decide +kernel

-- undefined constants and types are standard
example : Decls.standard [.newConst "c" .bool, .newType "u" 3] = true := by decide +kernel

end HOL.Tests.Nonvacuous
