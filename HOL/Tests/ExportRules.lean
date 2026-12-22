import HOL.Kernel.Thm
/-
A few derived rules in the manner of `equal.ml` and `bool.ml`, defined directly on
the kernel, to make the proofs with which the export is tested.
HOL Light is by John Harrison and others; see its LICENSE.
-/
namespace HOL.Tests.Rules
open HOL.Std Term Kernel

abbrev M := Except String

/-- The definitions of `bool.ml`, `class.ml` and `nums.ml` up to the axiom of infinity. -/
def decls : List Decl :=
  [defT, defAnd, defImp, defAll, defEx, defOr, defF, defNot, .newAxiom etaAx, declSelect,
    .newAxiom selectAx, declInd, defOneOne, defOnto, .newAxiom infinityAx]

def declare (T : Theory) : Decl → M Theory
  | .newType n k => newType T n k
  | .newConst c ty => newConstant T c ty
  | .newAxiom φ => return (← newAxiom T φ).1
  | .constDef c r => return (← newBasicDefinition T (mkEq (.var c r.typeOf) r)).1
  | .typeDef .. => throw "not used"

/-- A theory given by the declarations, oldest first. -/
def mkTheory (l : List Decl) : M Theory := l.foldlM declare .initial

/-- The definition of `c` as a theorem of `T`. -/
def defn (T : Theory) (c : String) : M Thm := do
  let rec go : (l : List Decl) → (∀ φ ∈ Decls.axioms l, φ ∈ T.decls.axioms) → M Thm
    | [], _ => throw s!"no definition of {c}"
    | .constDef c' r :: l, h =>
      if c' = c then return {
        thy := T, hyps := [], concl := mkEq (.const c' r.typeOf) r, prf := .definition c'
        valid := .ax (h _ (by simp [Decls.axioms, Decl.axioms])) }
      else go l fun φ hφ => h φ (by simp only [Decls.axioms, List.flatMap_cons, List.mem_append]; exact .inr hφ)
    | _ :: l, h =>
      go l fun φ hφ => h φ (by simp only [Decls.axioms, List.flatMap_cons, List.mem_append]; exact .inr hφ)
  go T.decls fun _ h => h

/-- An axiom as a theorem of `T`. -/
def axm (T : Theory) (φ : Term) : M Thm :=
  if h : φ ∈ T.decls.axioms then
    return { thy := T, hyps := [], concl := φ, prf := .ax φ, valid := .ax h }
  else throw "axm"

def rator : Term → M Term | .comb f _ => pure f | _ => throw "rator"
def rand : Term → M Term | .comb _ x => pure x | _ => throw "rand"
def lhand (t : Term) : M Term := do rand (← rator t)

def AP_TERM (f : Term) (th : Thm) : M Thm := do MK_COMB (← REFL th.thy f) th
def AP_THM (th : Thm) (x : Term) : M Thm := do MK_COMB th (← REFL th.thy x)
def SYM (th : Thm) : M Thm := do
  let l ← lhand th.concl
  let r ← REFL th.thy l
  EQ_MP (← MK_COMB (← AP_TERM (eqConst l.typeOf) th) r) r
def BETA_CONV (T : Theory) (tm : Term) : M Thm :=
  match tm with
  | .comb (.abs x ty b) t => do
    let th ← BETA T (.comb (.abs x ty b) (.var x ty))
    if t = .var x ty then return th else INST [(t, x, ty)] th
  | _ => throw "BETA_CONV"

/-- `REDEPTH_CONV BETA_CONV`, with a bound on the depth instead of `partial`, so that
Lean's kernel can run it. -/
def betaConv (T : Theory) (tm : Term) (fuel : Nat := 64) : M Thm :=
  match fuel with
  | 0 => throw "betaConv"
  | n + 1 => do
    let th ← match tm with
      | .comb s t => MK_COMB (← betaConv T s n) (← betaConv T t n)
      | .abs x ty t => ABS (x, ty) (← betaConv T t n)
      | _ => REFL T tm
    match (← rand th.concl) with
    | .comb (.abs x ty b) t =>
      let th₁ ← BETA_CONV T (.comb (.abs x ty b) t)
      TRANS th (← TRANS th₁ (← betaConv T (← rand th₁.concl) n))
    | _ => return th

def BETA_RULE (th : Thm) : M Thm := do EQ_MP (← betaConv th.thy th.concl) th

def p : Term := .var "p" .bool
def q : Term := .var "q" .bool
def r : Term := .var "r" .bool

def TRUTH (T : Theory) : M Thm := do
  EQ_MP (← SYM (← defn T "T")) (← REFL T (lam "p" .bool (.var "p" .bool)))
def EQT_ELIM (th : Thm) : M Thm := do EQ_MP (← SYM th) (← TRUTH th.thy)
def EQT_INTRO (th : Thm) : M Thm := do
  -- `t = (t = T)`
  let T := th.thy
  let th₁ ← DEDUCT_ANTISYM_RULE (← ASSUME T p) (← TRUTH T)
  let pth ← DEDUCT_ANTISYM_RULE (← EQT_ELIM (← ASSUME T th₁.concl)) th₁
  EQ_MP (← INST [(th.concl, "p", .bool)] pth) th

/-- The definition of a binary connective applied to `a` and `b`. -/
def unfold2 (T : Theory) (c : String) (a b : Term) : M Thm := do
  BETA_RULE (← AP_THM (← AP_THM (← defn T c) a) b)

def PROVE_HYP (a b : Thm) : M Thm := do EQ_MP (← DEDUCT_ANTISYM_RULE a b) a

def CONJ (th₁ th₂ : Thm) : M Thm := do
  let some ⟨T, _⟩ := Theory.join th₁.thy th₂.thy | throw "CONJ"
  let f := .var "f" bin
  let th ← MK_COMB (← AP_TERM f (← EQT_INTRO (← ASSUME T p))) (← EQT_INTRO (← ASSUME T q))
  let pth ← EQ_MP (← SYM (← unfold2 T "/\\" p q)) (← ABS ("f", bin) th)
  let th ← INST [(th₁.concl, "p", .bool), (th₂.concl, "q", .bool)] pth
  PROVE_HYP th₂ (← PROVE_HYP th₁ th)

def conjunct (first : Bool) (th : Thm) : M Thm := do
  let T := th.thy
  let th₁ ← EQ_MP (← unfold2 T "/\\" p q) (← ASSUME T (and p q))
  let sel := lam "p" .bool <| lam "q" .bool <| if first then p else q
  let pth ← EQT_ELIM (← BETA_RULE (← AP_THM th₁ sel))
  PROVE_HYP th (← INST [(← lhand th.concl, "p", .bool), (← rand th.concl, "q", .bool)] pth)
def CONJUNCT1 := conjunct true
def CONJUNCT2 := conjunct false

def MP (ith th : Thm) : M Thm := do
  let T := ith.thy
  let th₂ ← EQ_MP (← unfold2 T "==>" p q) (← ASSUME T (imp p q))
  let pth ← CONJUNCT2 (← EQ_MP (← SYM th₂) (← ASSUME T p))
  let pth ← INST [(← lhand ith.concl, "p", .bool), (← rand ith.concl, "q", .bool)] pth
  PROVE_HYP th (← PROVE_HYP ith pth)

def DISCH (a : Term) (th : Thm) : M Thm := do
  let T := th.thy
  let th₁ ← CONJ (← ASSUME T a) th
  let th₂ ← CONJUNCT1 (← ASSUME T th₁.concl)
  let pth ← SYM (← unfold2 T "==>" p q)
  EQ_MP (← INST [(a, "p", .bool), (th.concl, "q", .bool)] pth) (← DEDUCT_ANTISYM_RULE th₁ th₂)

def SPEC (t : Term) (th : Thm) : M Thm := do
  let P ← rand th.concl
  let th₁ ← AP_THM (← INST_TYPE [(t.typeOf, "A")] (← defn th.thy "!")) P
  let th₁ ← EQ_MP (← TRANS th₁ (← BETA_CONV th.thy (← rand th₁.concl))) th
  EQT_ELIM (← BETA_RULE (← AP_THM th₁ t))

def GEN (x : String) (ty : Ty) (th : Thm) : M Thm := do
  let th₁ ← ABS (x, ty) (← EQT_INTRO th)
  let P ← lhand th₁.concl
  let th₂ ← AP_THM (← INST_TYPE [(ty, "A")] (← defn th.thy "!")) P
  EQ_MP (← SYM (← TRANS th₂ (← BETA_CONV th.thy (← rand th₂.concl)))) th₁

/-- From `⊢ P t` infer `⊢ ?x. P x`, for `P = \x. b`. -/
def EXISTS (P t : Term) (th : Thm) : M Thm := do
  let T := th.thy
  let ty := t.typeOf
  let hall := all "x" ty (imp (.comb P (.var "x" ty)) q)
  let th₁ ← MP (← SPEC t (← ASSUME T hall)) (← EQ_MP (← SYM (← betaConv T (.comb P t))) th)
    <|> do MP (← SPEC t (← ASSUME T (← rand (← betaConv T hall).concl))) th
  let some h := th₁.hyps.find? fun h => !th.hyps.contains h | throw "EXISTS"
  let th₂ ← GEN "q" .bool (← DISCH h th₁)
  let d ← AP_THM (← INST_TYPE [(ty, "A")] (← defn T "?")) P
  EQ_MP (← SYM (← BETA_RULE d)) th₂ <|> do
    EQ_MP (← SYM (← TRANS d (← betaConv T (← rand d.concl)))) (← BETA_RULE th₂)

/-- From `⊢ a` infer `⊢ a \/ b`. -/
def DISJ1 (th : Thm) (b : Term) : M Thm := do
  let T := th.thy
  let a := th.concl
  let h ← MP (← ASSUME T (imp a r)) th
  let h ← GEN "r" .bool (← DISCH (imp a r) (← DISCH (imp b r) h))
  EQ_MP (← SYM (← unfold2 T "\\/" a b)) h

end HOL.Tests.Rules
