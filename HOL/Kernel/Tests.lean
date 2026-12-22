import HOL.Kernel.CTerm
/-
Tests of the kernel: every rule, the resulting sequents, and the rejected cases.
-/
namespace HOL.Kernel.Tests
open Term

abbrev T₀ : Theory := .initial
abbrev A : Ty := .var "A"
abbrev B : Ty := .var "B"
abbrev p : Term := .var "p" .bool
abbrev q : Term := .var "q" .bool
abbrev r : Term := .var "r" .bool
abbrev x : Term := .var "x" A
abbrev y : Term := .var "y" A
abbrev f : Term := .var "f" (.fn A A)

/-- The rule succeeds with the given sequent. -/
def proves (e : Except String Thm) (hyps : List Term) (concl : Term) : Bool :=
  match e with
  | .ok th => th.hyps == hyps && th.concl == concl
  | .error _ => false

/-- The rule fails with the given message. -/
def fails {α : Type} (e : Except String α) (msg : String) : Bool :=
  match e with
  | .ok _ => false
  | .error m => m == msg

/-! ### Orders -/

-- constants < variables < combinations < abstractions
#guard alphaorder (.const "z" .bool) (.var "a" .bool) = .lt
#guard alphaorder p (.comb f x) = .lt
#guard alphaorder (.comb f x) (.abs "x" A x) = .lt
#guard alphaorder p q = .lt && alphaorder q p = .gt && alphaorder p p = .eq
-- names are compared before types, and `Tyvar` is below `Tyapp`
#guard alphaorder (.var "p" .bool) (.var "q" A) = .lt
#guard alphaorder (.var "p" A) (.var "p" .bool) = .lt
#guard Ty.cmp .bool (.fn .bool .bool) = .lt
#guard Ty.cmp (.app "bopl" []) (.fn .bool .bool) = .lt
#guard Ty.cmp (.app "a" []) .bool = .lt && Ty.cmp (.app "ind" []) (.fn A A) = .gt
-- α-equivalence, bound against free variables
#guard aconv (.abs "x" A x) (.abs "y" A y)
#guard !aconv (.abs "x" A x) (.abs "x" .bool (.var "x" .bool))
#guard !aconv (.abs "x" A y) (.abs "y" A y)
#guard !aconv (.abs "x" A (.abs "y" A x)) (.abs "x" A (.abs "y" A y))
#guard aconv (.abs "x" A (.abs "y" A x)) (.abs "y" A (.abs "x" A y))
#guard alphaorder (.abs "x" A y) (.abs "y" A y) = .gt

#guard termUnion [p, r] [q, r] = [p, q, r]
-- the representative of the first list is kept
#guard termUnion [.abs "x" A x] [.abs "y" A y] = [.abs "x" A x]
#guard termRemove q [p, q, r] = [p, r]
#guard termRemove (.abs "y" A y) [p, .abs "x" A x] = [p]
#guard termRemove (.var "a" .bool) [p, q] = [p, q]

/-! ### Primitive rules -/

#guard proves (REFL T₀ x) [] (mkEq x x)
#guard fails (REFL T₀ (.comb x y)) "mk_comb: types do not agree"
#guard fails (REFL T₀ (.comb f p)) "mk_comb: types do not agree"
#guard fails (REFL T₀ (.const "c" .bool)) "mk_const: not a constant name"
#guard fails (REFL T₀ (.const "=" (.fn A (.fn B .bool))))
  "mk_const: not an instance of the generic type of ="
#guard fails (REFL T₀ (.var "x" (.app "ind" []))) "mk_type: type ind has not been defined"
#guard (REFL T₀ (eqConst (.fn .bool A))).isOk

#guard proves (ASSUME T₀ p) [p] p
#guard fails (ASSUME T₀ x) "ASSUME: not a proposition"

/-- Assume an equation. -/
def eqn (s t : Term) : Except String Thm := ASSUME T₀ (mkEq s t)

#guard proves (do TRANS (← eqn p q) (← eqn q r)) [mkEq p q, mkEq q r] (mkEq p r)
#guard fails (do TRANS (← eqn p q) (← eqn r q)) "TRANS"
#guard fails (do TRANS (← ASSUME T₀ p) (← eqn r q)) "TRANS"
-- hypotheses are sorted, not concatenated
#guard proves (do TRANS (← eqn q p) (← eqn p r)) [mkEq p r, mkEq q p] (mkEq q r)
-- the middle terms only have to be α-equivalent
#guard proves (do TRANS (← eqn f (.abs "x" A x)) (← eqn (.abs "y" A y) f))
  [mkEq f (.abs "x" A x), mkEq (.abs "y" A y) f] (mkEq f f)

#guard proves (do MK_COMB (← REFL T₀ f) (← eqn x y)) [mkEq x y]
  (mkEq (.comb f x) (.comb f y))
#guard fails (do MK_COMB (← REFL T₀ f) (← REFL T₀ p)) "MK_COMB: types do not agree"
#guard fails (do MK_COMB (← REFL T₀ x) (← REFL T₀ x)) "MK_COMB: types do not agree"
#guard fails (do MK_COMB (← ASSUME T₀ p) (← REFL T₀ x)) "MK_COMB: not both equations"

#guard proves (do ABS ("z", A) (← eqn x y)) [mkEq x y] (mkEq (.abs "z" A x) (.abs "z" A y))
#guard proves (do ABS ("x", A) (← REFL T₀ x)) [] (mkEq (.abs "x" A x) (.abs "x" A x))
-- the variable is free in a hypothesis
#guard fails (do ABS ("x", A) (← eqn x y)) "ABS"
-- ... but a variable of the same name and another type is not
#guard (do ABS ("x", B) (← eqn x y)).isOk
#guard fails (do ABS ("x", .app "ind" []) (← eqn x y))
  "mk_type: type ind has not been defined (in the theory of the theorem; ABS_IN takes a later theory)"
#guard fails (do ABS ("x", A) (← ASSUME T₀ p)) "ABS"

#guard proves (BETA T₀ (.comb (.abs "x" A (.comb f x)) x)) []
  (mkEq (.comb (.abs "x" A (.comb f x)) x) (.comb f x))
#guard fails (BETA T₀ (.comb (.abs "x" A x) y)) "BETA: not a trivial beta-redex"
#guard fails (BETA T₀ (.comb (.abs "x" A x) (.var "x" B))) "BETA: not a trivial beta-redex"
#guard fails (BETA T₀ x) "BETA: not a trivial beta-redex"

#guard proves (do EQ_MP (← eqn p q) (← ASSUME T₀ p)) [p, mkEq p q] q
#guard fails (do EQ_MP (← eqn p q) (← ASSUME T₀ q)) "EQ_MP"
#guard fails (do EQ_MP (← ASSUME T₀ p) (← ASSUME T₀ p)) "EQ_MP"

#guard proves (do DEDUCT_ANTISYM_RULE (← ASSUME T₀ p) (← ASSUME T₀ q)) [p, q] (mkEq p q)
#guard proves (do DEDUCT_ANTISYM_RULE (← ASSUME T₀ p) (← ASSUME T₀ p)) [] (mkEq p p)
-- p, p = q ⊢ q  and  q, p = q ⊢ p: the hypotheses p and q are discharged
#guard proves (do
    let pq ← eqn p q
    let qp ← EQ_MP (← MK_COMB (← MK_COMB (← REFL T₀ (eqConst .bool)) pq) (← REFL T₀ p)) (← REFL T₀ p)
    DEDUCT_ANTISYM_RULE (← EQ_MP qp (← ASSUME T₀ q)) (← EQ_MP pq (← ASSUME T₀ p)))
  [mkEq p q] (mkEq p q)

/-! ### Instantiation -/

#guard proves (do INST [(q, ("p", .bool))] (← ASSUME T₀ p)) [q] q
-- simultaneous substitution
#guard proves (do INST [(q, ("p", .bool)), (p, ("q", .bool))] (← eqn p q)) [mkEq q p] (mkEq q p)
-- the first entry for a variable counts
#guard proves (do INST [(q, ("p", .bool)), (r, ("p", .bool))] (← ASSUME T₀ p)) [q] q
#guard fails (do INST [(x, ("p", .bool))] (← ASSUME T₀ p)) "vsubst: Bad substitution list"
#guard fails (do INST [(.comb p p, ("p", .bool))] (← ASSUME T₀ p)) "mk_comb: types do not agree"
-- hypotheses that become equal are merged
#guard proves (do INST [(q, ("p", .bool))] (← DEDUCT_ANTISYM_RULE (← ASSUME T₀ p) (← ASSUME T₀ q)))
  [q] (mkEq q q)
-- hypotheses are sorted again
#guard proves (do INST [(r, ("p", .bool))] (← DEDUCT_ANTISYM_RULE (← ASSUME T₀ p) (← ASSUME T₀ q)))
  [q, r] (mkEq r q)
-- capture: (\y. x)[y/x] = \y'. y
#guard proves (do INST [(y, ("x", A))] (← REFL T₀ (.abs "y" A x))) []
  (mkEq (.abs "y'" A y) (.abs "y'" A y))
-- the primed name is in use as well
#guard vsubst? [(.comb (.var "g" (.fn A A)) y, ("x", A)), (y, ("z", A))]
    (.abs "y" A (.comb (.comb (.var "h" (.fn A (.fn A A))) x) (.var "y'" A))) =
  some (.abs "y''" A (.comb (.comb (.var "h" (.fn A (.fn A A))) (.comb (.var "g" (.fn A A)) y))
    (.var "y'" A)))
-- a bound variable is not replaced, and nothing is renamed without need
#guard proves (do INST [(y, ("x", A))] (← REFL T₀ (.abs "x" A x))) []
  (mkEq (.abs "x" A x) (.abs "x" A x))
#guard proves (do INST [(y, ("x", A))] (← REFL T₀ (.abs "y" A y))) []
  (mkEq (.abs "y" A y) (.abs "y" A y))
-- the empty substitution
#guard proves (do INST [] (← ASSUME T₀ p)) [p] p
#guard proves (do INST_TYPE [] (← ASSUME T₀ p)) [p] p

#guard proves (do INST_TYPE [(.bool, "A")] (← eqn x y))
  [mkEq (.var "x" .bool) (.var "y" .bool)] (mkEq (.var "x" .bool) (.var "y" .bool))
#guard proves (do INST_TYPE [(B, "A"), (A, "B")] (← REFL T₀ (.abs "x" A (.var "y" B)))) []
  (mkEq (.abs "x" B (.var "y" A)) (.abs "x" B (.var "y" A)))
#guard fails (do INST_TYPE [(.app "ind" [], "A")] (← eqn x y))
  "mk_type: type ind has not been defined (in the theory of the theorem; INST_TYPE_IN takes a later theory)"
-- clash: with A := bool the free x : bool would be captured in \x:A. x:bool
#guard proves (do INST_TYPE [(.bool, "A")] (← REFL T₀ (.abs "x" A (.var "x" .bool)))) []
  (mkEq (.abs "x'" .bool (.var "x" .bool)) (.abs "x'" .bool (.var "x" .bool)))
-- the same below a binder that does not clash, and with x' in use
#guard (inst [(.bool, "A")] (.abs "z" A (.abs "x" A (.comb (.var "x'" (.fn A .bool)) x)))).get? p =
  some (.abs "z" .bool (.abs "x" .bool (.comb (.var "x'" (.fn .bool .bool)) (.var "x" .bool))))
#guard (inst [(.bool, "A")]
    (.abs "x" A (.comb (.comb (eqConst .bool) (.var "x" .bool)) (.var "x'" .bool)))).get? p =
  some (.abs "x''" .bool (.comb (.comb (eqConst .bool) (.var "x" .bool)) (.var "x'" .bool)))
-- clash with an outer binder: \x:bool. \x:A. (x:bool) renames the inner one
#guard (inst [(.bool, "A")] (.abs "x" .bool (.abs "x" A (.var "x" .bool)))).get? p =
  some (.abs "x" .bool (.abs "x'" .bool (.var "x" .bool)))
-- an unchanged term is recognised
#guard inst [(.bool, "A")] (.abs "x" B (.var "x" B)) matches .same

/-! ### Declarations -/

#guard fails (newType T₀ "bool" 0) "new_type: type bool has already been declared"
#guard fails (newType T₀ "fun" 2) "new_type: type fun has already been declared"
#guard fails (do newType (← newType T₀ "ind" 0) "ind" 1)
  "new_type: type ind has already been declared"
#guard fails (do REFL (← newType T₀ "list" 1) (.var "x" (.app "list" [])))
  "mk_type: wrong number of arguments to list"
#guard (do REFL (← newType T₀ "list" 1) (.var "x" (.app "list" [.app "list" [A]]))).isOk

#guard fails (newConstant T₀ "=" .bool) "new_constant: constant = has already been declared"
#guard fails (newConstant T₀ "c" (.app "ind" [])) "mk_type: type ind has not been defined"
#guard fails (do newConstant (← newConstant T₀ "c" .bool) "c" A)
  "new_constant: constant c has already been declared"
-- constants are used at instances of their generic type only
#guard (do REFL (← newConstant T₀ "c" (.fn A A)) (.const "c" (.fn B B))).isOk
#guard fails (do REFL (← newConstant T₀ "c" (.fn A A)) (.const "c" (.fn A B)))
  "mk_const: not an instance of the generic type of c"

#guard proves (do return (← newAxiom T₀ p).2) [] p
#guard fails (newAxiom T₀ x) "new_axiom: Not a proposition"

/-- `T = ((\p. p) = (\p. p))`, with `T` a variable. -/
def defT : Term := mkEq (.var "T" .bool) (mkEq (.abs "p" .bool p) (.abs "p" .bool p))
/-- The theory with the constant `T`, and its definition. -/
def withT : Except String (Theory × Thm) := newBasicDefinition T₀ defT

#guard proves (do return (← withT).2) []
  (mkEq (.const "T" .bool) (mkEq (.abs "p" .bool p) (.abs "p" .bool p)))
-- redefinition, both with a variable and with the constant on the left
#guard fails (do newBasicDefinition (← withT).1 defT)
  "new_constant: constant T has already been declared"
#guard fails (do newBasicDefinition (← withT).1 (mkEq (.const "T" .bool) (.const "T" .bool)))
  "new_basic_definition: 'T' is already defined"
#guard fails (newBasicDefinition T₀ (mkEq (.var "c" .bool) (mkEq p q)))
  "new_definition: term not closed: p, q"
-- `c = c`: the right hand side is a variable, hence not closed
#guard fails (newBasicDefinition T₀ (mkEq (.var "c" .bool) (.var "c" .bool)))
  "new_definition: term not closed: c"
#guard fails (newBasicDefinition T₀ (mkEq (.var "=" .bool) (mkEq (.abs "p" .bool p) (.abs "p" .bool p))))
  "new_constant: constant = has already been declared"
#guard fails (newBasicDefinition T₀ (mkEq (.var "c" .bool) (mkEq (.abs "x" A x) (.abs "x" A x))))
  "new_definition: Type variables not reflected in constant"
#guard fails (newBasicDefinition T₀ p) "new_basic_definition"
#guard fails (newBasicDefinition T₀ (.comb (.comb (eqConst A) (.var "c" .bool)) p))
  "mk_comb: types do not agree"

/-- From `⊢ s = t` infer `⊢ t = s`. -/
def SYM (th : Thm) : Except String Thm := do
  let .comb (.comb _ s) _ := th.concl | throw "SYM"
  let rfl_s ← REFL th.thy s
  EQ_MP (← MK_COMB (← MK_COMB (← REFL th.thy (eqConst s.typeOf)) th) rfl_s) rfl_s

/-- The identity on `bool`. -/
def idBool : Term := .abs "p" .bool p

/-- The theorem `⊢ (\p. p) T`, derived from the definition of `T`. -/
def inhabited : Except String (Theory × Thm) := do
  let (T, d) ← withT
  let truth ← EQ_MP (← SYM d) (← REFL T idBool)
  let b ← INST [(.const "T" .bool, ("p", .bool))] (← BETA T (.comb idBool p))
  return (T, ← EQ_MP (← SYM b) truth)

#guard proves (do return (← inhabited).2) [] (.comb idBool (.const "T" .bool))

abbrev one : Ty := .app "1" []
/-- A type definition over `inhabited`. -/
def typeOne : Except String (Theory × Thm × Thm) := do
  let (T, th) ← inhabited
  newBasicTypeDefinition T "1" ("one_ABS", "one_REP") th

#guard proves (do return (← typeOne).2.1) []
  (mkEq (.comb (.const "one_ABS" (.fn .bool one)) (.comb (.const "one_REP" (.fn one .bool)) (.var "a" one)))
    (.var "a" one))
#guard proves (do return (← typeOne).2.2) []
  (mkEq (.comb idBool r) (mkEq (.comb (.const "one_REP" (.fn one .bool))
    (.comb (.const "one_ABS" (.fn .bool one)) r)) r))

/-- `new_basic_type_definition` applied to `inhabited`. -/
def tryType (n abs rep : String) : Except String (Theory × Thm × Thm) := do
  let (T, th) ← inhabited
  newBasicTypeDefinition T n (abs, rep) th

#guard fails (tryType "bool" "f" "g") "new_basic_type_definition: Type already defined"
#guard fails (tryType "fun" "f" "g") "new_basic_type_definition: Type already defined"
#guard fails (tryType "1" "f" "T") "new_basic_type_definition: Constant(s) already in use"
#guard fails (tryType "1" "f" "f") "new_constant: constant f has already been declared"
#guard fails (do
    let (T, _) ← typeOne
    newBasicTypeDefinition T "1" ("f", "g") (← inhabited).2)
  "new_basic_type_definition: Type already defined"
#guard fails (do newBasicTypeDefinition T₀ "1" ("f", "g") (← ASSUME T₀ (.comb idBool p)))
  "new_basic_type_definition: Assumptions in theorem"
#guard fails (do let (T, th) ← newAxiom T₀ p; newBasicTypeDefinition T "1" ("f", "g") th)
  "new_basic_type_definition: Not a combination"
#guard fails (do
    let (T, th) ← newAxiom T₀ (.comb (.var "P" (.fn .bool .bool)) p)
    newBasicTypeDefinition T "1" ("f", "g") th)
  "new_basic_type_definition: Predicate is not closed"
-- the type variables of the predicate become the arguments, sorted by name
#guard (do
    let idA : Term := .abs "x" A x
    let (T, th) ← newAxiom T₀
      (.comb (.abs "f" (.fn B A) (mkEq idA idA)) (.var "f" (.fn B A)))
    let (_, th₁, _) ← newBasicTypeDefinition T "t" ("mk", "dest") th
    match th₁.concl with
    | .comb _ (.var "a" ty) => pure (ty == .app "t" [A, B])
    | _ => throw "shape" : Except String Bool) matches .ok true

/-! ### Theories -/

-- theorems of an earlier theory can be used in a later one
#guard proves (do
    let (T, d) ← withT
    let _ ← TRANS (← REFL T₀ (eqConst A)) (← REFL T (eqConst A))
    EQ_MP (← SYM d) (← REFL T₀ idBool)) [] (.const "T" .bool)
-- ... but theorems of incompatible theories cannot be combined
#guard fails (do
    let T ← newConstant T₀ "c" .bool
    let T' ← newConstant T₀ "c" (.fn .bool .bool)
    DEDUCT_ANTISYM_RULE (← ASSUME T p) (← ASSUME T' q))
  "DEDUCT_ANTISYM_RULE: theorems of different theories"
-- equal theories built independently are compatible
#guard (do
    let T ← newConstant T₀ "c" .bool
    let T' ← newConstant T₀ "c" .bool
    DEDUCT_ANTISYM_RULE (← ASSUME T p) (← ASSUME T' q)).isOk
#guard (do (← ASSUME T₀ p).lift (← typeOne).1).isOk
#guard fails (do (← ASSUME (← typeOne).1 p).lift T₀) "lift: theorem of a different theory"
#guard (do return (← inhabited).2.store "foo" : Except String Thm).toOption.map (·.prf) =
  some (.stored "foo")

-- comparison of theories by jump pointers, over a longer history
#guard (do
    let mut Ts := #[T₀]
    for i in [0:60] do
      Ts := Ts.push (← newConstant Ts.back! s!"c{i}" .bool)
    return Ts.all fun a => Ts.all fun b => (Theory.join a b).elim false fun c =>
      c.1.size == max a.size b.size : Except String Bool) matches .ok true
#guard (do
    let mut Ts := #[T₀]
    for i in [0:60] do
      Ts := Ts.push (← newConstant Ts.back! s!"c{i}" .bool)
    -- the state found is the state asked for, without the fallback of `isSuffix`
    let T := Ts.back!
    return Ts.all fun a => (T.history.find a.size) == a.decls : Except String Bool) matches .ok true

/-! ### Theorems of an older theory with new symbols -/

abbrev ind : Ty := .app "ind" []
/-- `T₀` with the type `ind` and the constant `c : bool`. -/
def later : Except String Theory := do newConstant (← newType T₀ "ind" 0) "c" .bool

#guard fails (do INST [(.const "c" .bool, ("p", .bool))] (← ASSUME T₀ p))
  "mk_const: not a constant name (in the theory of the theorem; INST_IN takes a later theory)"
#guard proves (do INST_IN (← later) [(.const "c" .bool, ("p", .bool))] (← ASSUME T₀ p))
  [.const "c" .bool] (.const "c" .bool)
#guard proves (do INST_TYPE_IN (← later) [(ind, "A")] (← REFL T₀ x)) []
  (mkEq (.var "x" ind) (.var "x" ind))
#guard proves (do ABS_IN (← later) ("z", ind) (← REFL T₀ x)) []
  (mkEq (.abs "z" ind x) (.abs "z" ind x))
#guard fails (do INST_IN T₀ [] (← ASSUME (← later) p))
  "INST_IN: the given theory does not extend the theory of the theorem"
-- the result is a theorem of the given theory, also for the empty substitution
#guard (do return (← INST_IN (← later) [] (← ASSUME T₀ p)).thy.size : Except String Nat) matches .ok 2

/-! ### Large terms with shared subterms -/

/-- `n` nodes, but `2 ^ n` as a tree. -/
def dag : Nat → Term
  | 0 => .var "x" A
  | n+1 => let t := dag n; .comb (.comb (.var "f" (.fn A (.fn A A))) t) t
/-- The same for types. -/
def dagTy : Nat → Ty
  | 0 => A
  | n+1 => let a := dagTy n; .fn a a

/-- Ends in a type error, or an unknown constant. -/
def badDag (t : Term) : Nat → Term
  | 0 => t
  | n+1 => let t := badDag t n; .comb (.comb (.var "f" (.fn A (.fn A A))) t) t

#guard (REFL T₀ (dag 200)).isOk
#guard (REFL T₀ (.var "x" (dagTy 200))).isOk
#guard (BETA T₀ (.comb (.abs "x" A (dag 200)) x)).isOk
#guard (ASSUME T₀ (.comb (.var "P" (.fn A .bool)) (dag 200))).isOk
#guard (do INST [(dag 200, ("y", A))] (← REFL T₀ y)).isOk
#guard (do INST_TYPE [(dagTy 200, "A")] (← REFL T₀ (.const "=" (.fn A (.fn A .bool))))).isOk
#guard fails (REFL T₀ (badDag p 200)) "mk_comb: types do not agree"
#guard fails (REFL T₀ (badDag (.const "c" A) 200)) "mk_const: not a constant name"
-- equality, α-equivalence and the order skip shared subterms, also below binders
#guard (let t := dag 200; aconv (.abs "z" A t) (.abs "z" A t))
#guard (let t := dag 200; alphaorder (.comb (.comb f t) x) (.comb (.comb f t) y)) = .lt
#guard (do let th ← REFL T₀ (dag 200); return th.equals th : Except String Bool) matches .ok true

/-- `c x x x ...` -/
def spine (c : String) (n : Nat) : Term := n.fold (fun _ _ t => .comb t x) (.const c A)
-- one pass, though the difference is at the bottom
#guard alphaorder (spine "a" 20000) (spine "b" 20000) = .lt
#guard alphaorder (spine "b" 20000) (spine "a" 20000) = .gt

-- the check with a table agrees with the plain one, also on small terms
#guard [x, p, .comb f x, .comb f p, .comb x y, .abs "x" A (.comb f x), eqConst A, eqConst ind,
    .const "c" A, .const "=" A, .abs "x" ind x, .comb (eqConst A) x, dag 5, badDag p 5].all fun t =>
  match (Theory.Memo.run (Theory.Memo.checkTerm (T := T₀) t)).1, T₀.checkTerm t with
  | .ok a, .ok b => a.1 == b.1
  | .error a, .error b => a == b
  | _, _ => false

/-! ### Certified terms -/

#guard proves (do
    let f ← CTerm.var T₀ "f" (.fn A A)
    let x ← CTerm.var T₀ "x" A
    return (← f.comb x).REFL) [] (mkEq (.comb f x) (.comb f x))
#guard fails (do (← CTerm.check T₀ f).comb (← CTerm.check T₀ p)) "mk_comb: types do not agree"
#guard proves (do
    let b ← (← CTerm.check T₀ (.comb f x)).abs "x" A
    (← b.comb (← CTerm.var T₀ "x" A)).BETA) []
  (mkEq (.comb (.abs "x" A (.comb f x)) x) (.comb f x))
#guard proves (do
    let T ← later
    CTerm.INST [(← CTerm.const T "c" .bool, ("p", .bool))] (← ASSUME T₀ p))
  [.const "c" .bool] (.const "c" .bool)
#guard fails (do CTerm.INST [(← CTerm.check T₀ x, ("p", .bool))] (← ASSUME T₀ p))
  "vsubst: Bad substitution list"
#guard fails (do (← CTerm.check T₀ x).ASSUME) "ASSUME: not a proposition"
#guard proves (do
    let (s, _) ← (CTerm.ofConcl (← eqn p q)).destComb
    let (_, l) ← s.destComb
    l.ASSUME) [p] p

/-! ### Reduction in Lean's own kernel

The rules, declarations and lookups all reduce in the kernel; see also
`HOL.Tests.Nonvacuous`.  (The exception are terms with more than 500 nodes, whose check
uses a hash table of addresses.) -/

-- declare a constant and look it up
example : (do
    let T ← newConstant (← newType T₀ "ind" 0) "c" (.fn A ind)
    REFL T (.comb (.const "c" (.fn .bool ind)) p) : Except String Thm).isOk = true := by
  decide +kernel
example : (do
    let T ← newConstant T₀ "c" .bool
    return (T.consts["c"]?, T.consts["d"]?) : Except String _).toOption =
      some (some .bool, none) := by decide +kernel
example : (do
    let a ← ASSUME T₀ p
    let e ← DEDUCT_ANTISYM_RULE a a
    EQ_MP e a : Except String Thm).isOk = true := by decide +kernel
example : proves (do
    let a ← ASSUME T₀ p
    let e ← DEDUCT_ANTISYM_RULE a (← ASSUME T₀ q)
    INST_TYPE [(.bool, "A")] (← INST [(r, ("p", .bool))] e)) [q, r] (mkEq r q) = true := by
  decide +kernel

/-! ### Soundness of a concrete theorem -/

/-- The truth constant, as defined in HOL, is true in some model of its theory. -/
example (th : Thm) (h : th.thy.decls.standard = true) (hh : th.hyps = []) :
    ∃ M : Interp, Model th.thy.decls M ∧ Valid M [] th.concl := by
  have ⟨M, hM, hv⟩ := th.sound h
  exact ⟨M, hM, hh ▸ hv⟩

/-- Any two theorems of a standard theory and a theory below it hold in a common model. -/
example (th th' : Thm) (h : th'.thy.decls.standard = true) (hs : th.thy.decls <:+ th'.thy.decls) :
    ∃ M : Interp, Valid M th.hyps th.concl ∧ Valid M th'.hyps th'.concl :=
  have ⟨M, _, hv⟩ := th'.thy.sound h
  ⟨M, hv th hs, hv th' (List.suffix_refl _)⟩

end HOL.Kernel.Tests
