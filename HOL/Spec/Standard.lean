import HOL.Spec.Theory
/-
The standard HOL Light theory: which axioms are acceptable, and in the presence
of which definitions they have their intended meaning.  The terms below are
those of `bool.ml`, `class.ml` and `nums.ml`, name for name.
-/
namespace HOL
namespace Std
open Term (mkEq)

abbrev A : Ty := .var "A"
abbrev B : Ty := .var "B"
abbrev bin : Ty := .fn .bool (.fn .bool .bool)
abbrev ind : Ty := .app "ind" []

abbrev v (x : String) (τ : Ty) : Term := .var x τ
abbrev lam (x : String) (τ : Ty) (t : Term) : Term := .abs x τ t
abbrev app2 (f a b : Term) : Term := .comb (.comb f a) b

abbrev tT : Term := .const "T" .bool
abbrev tF : Term := .const "F" .bool
abbrev and (p q : Term) : Term := app2 (.const "/\\" bin) p q
abbrev imp (p q : Term) : Term := app2 (.const "==>" bin) p q
abbrev or (p q : Term) : Term := app2 (.const "\\/" bin) p q
abbrev not (p : Term) : Term := .comb (.const "~" (.fn .bool .bool)) p
abbrev quant (q : String) (x : String) (τ : Ty) (t : Term) : Term :=
  .comb (.const q (.fn (.fn τ .bool) .bool)) (.abs x τ t)
abbrev all := quant "!"
abbrev ex := quant "?"
abbrev selTy : Ty := .fn (.fn A .bool) A

/-- `T = ((\p:bool. p) = (\p:bool. p))` -/
def defT : Decl := .constDef "T" (mkEq (lam "p" .bool (v "p" .bool)) (lam "p" .bool (v "p" .bool)))
/-- `(/\) = \p q. (\f:bool->bool->bool. f p q) = (\f. f T T)` -/
def defAnd : Decl := .constDef "/\\" <| lam "p" .bool <| lam "q" .bool <|
  mkEq (lam "f" bin (app2 (v "f" bin) (v "p" .bool) (v "q" .bool)))
       (lam "f" bin (app2 (v "f" bin) tT tT))
/-- `(==>) = \p q. p /\ q <=> p` -/
def defImp : Decl := .constDef "==>" <| lam "p" .bool <| lam "q" .bool <|
  mkEq (and (v "p" .bool) (v "q" .bool)) (v "p" .bool)
/-- `(!) = \P:A->bool. P = \x. T` -/
def defAll : Decl := .constDef "!" <| lam "P" (.fn A .bool) <|
  mkEq (v "P" (.fn A .bool)) (lam "x" A tT)
/-- `(?) = \P:A->bool. !q. (!x. P x ==> q) ==> q` -/
def defEx : Decl := .constDef "?" <| lam "P" (.fn A .bool) <| all "q" .bool <|
  imp (all "x" A (imp (.comb (v "P" (.fn A .bool)) (v "x" A)) (v "q" .bool))) (v "q" .bool)
/-- `(\/) = \p q. !r. (p ==> r) ==> (q ==> r) ==> r` -/
def defOr : Decl := .constDef "\\/" <| lam "p" .bool <| lam "q" .bool <| all "r" .bool <|
  imp (imp (v "p" .bool) (v "r" .bool)) (imp (imp (v "q" .bool) (v "r" .bool)) (v "r" .bool))
/-- `F = !p:bool. p` -/
def defF : Decl := .constDef "F" <| all "p" .bool (v "p" .bool)
/-- `(~) = \p. p ==> F` -/
def defNot : Decl := .constDef "~" <| lam "p" .bool <| imp (v "p" .bool) tF
/-- `ONE_ONE = \f:A->B. !x1 x2. (f x1 = f x2) ==> (x1 = x2)` -/
def defOneOne : Decl := .constDef "ONE_ONE" <| lam "f" (.fn A B) <| all "x1" A <| all "x2" A <|
  imp (mkEq (.comb (v "f" (.fn A B)) (v "x1" A)) (.comb (v "f" (.fn A B)) (v "x2" A)))
      (mkEq (v "x1" A) (v "x2" A))
/-- `ONTO = \f:A->B. !y. ?x. y = f x` -/
def defOnto : Decl := .constDef "ONTO" <| lam "f" (.fn A B) <| all "y" B <| ex "x" A <|
  mkEq (v "y" B) (.comb (v "f" (.fn A B)) (v "x" A))
/-- `new_constant("@",`:(A->bool)->A`)` -/
def declSelect : Decl := .newConst "@" selTy
/-- `new_type("ind",0)` -/
def declInd : Decl := .newType "ind" 0

/-- `!t:A->B. (\x. t x) = t` -/
def etaAx : Term := all "t" (.fn A B) <|
  mkEq (lam "x" A (.comb (v "t" (.fn A B)) (v "x" A))) (v "t" (.fn A B))
/-- `!P (x:A). P x ==> P((@) P)` -/
def selectAx : Term := all "P" (.fn A .bool) <| all "x" A <|
  imp (.comb (v "P" (.fn A .bool)) (v "x" A))
      (.comb (v "P" (.fn A .bool)) (.comb (.const "@" selTy) (v "P" (.fn A .bool))))
/-- `?f:ind->ind. ONE_ONE f /\ ~(ONTO f)` -/
def infinityAx : Term := ex "f" (.fn ind ind) <|
  and (.comb (.const "ONE_ONE" (.fn (.fn ind ind) .bool)) (v "f" (.fn ind ind)))
      (not (.comb (.const "ONTO" (.fn (.fn ind ind) .bool)) (v "f" (.fn ind ind))))

/-- The permitted axioms, each with the declarations giving it its meaning. -/
def allowed : List (Term × List Decl) :=
  [ (etaAx, [defT, defAll]),
    (selectAx, [defT, defAnd, defImp, defAll, declSelect]),
    (infinityAx, [defT, defAnd, defImp, defAll, defEx, defF, defNot, defOneOne, defOnto, declInd]) ]

/-- A declaration is standard if it is not an axiom, or is one of the three
axioms of HOL Light, stated in the intended context (`T` contains the declarations listed
for it in `allowed`). -/
def okDecl (T : Decls) : Decl → Bool
  | .newAxiom φ => allowed.any fun p => decide (p.1 = φ) && p.2.all fun d => decide (d ∈ T)
  | _ => true

end Std

/-- Theories whose only axioms are the three of HOL Light, stated in the intended context.
This restricts nothing but `new_axiom`: besides definitions and type definitions, any
undefined constants (`new_constant`) and types (`new_type`) are permitted.  Without axioms
about them these are harmless, being interpreted arbitrarily.  The declarations of `@` and
`ind` are of this kind. -/
def Decls.standard : Decls → Bool
  | [] => true
  | d :: T => Std.okDecl T d && Decls.standard T

end HOL
