import HOL.Proof.Ind_types
/-
Tests of the definition of types and of the other tools of `ind_types.ml`.  A comparison with
upstream HOL Light, of the statements of all its theorems and of several hundred types, is in
test/ind.
-/
namespace HOL.Tests.IndTypes
open HOL

def pp (x : HolM Thm) : HolM String := x >>= string_of_thm

/-- Definitions of types, one after another -/
def specs : List String := [
  "tree = Leaf A | Node tree tree",
  "term = Var num | Fn num (term list)",
  "even = Zero | Even odd; odd = Odd even",
  "rose = Rose A ((rose # num)list) (rose)option | Rnone (num->A)",
  "day = Sunday | Monday | Tuesday | Wednesday | Thursday | Friday | Saturday",
  "deep = Deep (((deep)list + deep)option)list | Flat"]

def defs : HolM Unit := do
  loadIndTypes
  specs.forM fun s => do
    let (ith, rth) ← define_type s
    let name ← dest_vartype (← hd (← parse_inductive_type_specification s)).1
    save_thm (name ++ "_INDUCT") ith
    save_thm (name ++ "_RECURSION") rth
  save_thm "SIZE" (← new_recursive_definition (thm "tree_RECURSION")
    hol!`(!x:A. SIZE (Leaf x) = 1) /\ (!l r. SIZE (Node l r) = SIZE l + SIZE r)`)

def checks (st : HolState) : List (String × Bool) := [
  ("axioms", st.theory.decls.reverse.filterMap (fun
      | .newAxiom φ => some φ
      | _ => none) = [Std.etaAx, Std.selectAx, Std.infinityAx]),
  ("standard", st.theory.decls.standard),
  ("theorems", st.theorems.toList.all fun (_, th) => th.thy.decls.standard),
  ("stores", st.the_inductive_types.length == specs.length + 3 &&
    st.inductive_type_store.length == specs.length + 1 + 7),
  -- the conversions in the net are numbered as `distinct_groups` is
  ("groups", st.distinct_groups.all fun g => g.pats.size == g.cths.size)]

def fails (x : HolM (Thm × Thm)) : HolM String := do pp (return (← x).1)

def cases : List (HolM String × String) := [
  (pp list_INDUCT, "|- forall P.\n       P [] /\\ (forall a0 a1. P a1 ==> P (CONS a0 a1)) ==> (forall x. P x)"),
  (pp option_INJ, "|- forall a b. SOME a = SOME b <=> a = b"),
  (pp ISO, "|- forall g f. ISO f g <=> (forall x. f (g x) = x) /\\ (forall y. g (f y) = y)"),
  (pp (thm "term_RECURSION"),
    "|- forall f0 f1 f2 f3.\n       exists fn0 fn1.\n           (forall a. fn1 (Var a) = f0 a) /\\\n" ++
    "           (forall a0 a1. fn1 (Fn a0 a1) = f1 a0 a1 (fn0 a1)) /\\\n           fn0 [] = f2 /\\\n" ++
    "           (forall a0 a1. fn0 (CONS a0 a1) = f3 a0 a1 (fn1 a0) (fn0 a1))"),
  (pp (distinctness "tree"), "|- forall a a0' a1'. ~(Leaf a = Node a0' a1')"),
  (pp (injectivity "even"), "|- (forall a a'. Even a = Even a' <=> a = a') /\\\n   (forall a a'. Odd a = Odd a' <=> a = a')"),
  (pp (injectivity "odd"), "|- (forall a a'. Even a = Even a' <=> a = a') /\\\n   (forall a a'. Odd a = Odd a' <=> a = a')"),
  (pp (injectivity "day"), "Failure: find"),
  (pp (HOL.cases "tree"), "|- forall x. (exists a. x = Leaf a) \\/ (exists a0 a1. x = Node a0 a1)"),
  (pp (apply_conv CONSTRUCTORS_DISTINCT_CONV hol!`Monday = Friday`), "|- Monday = Friday <=> false"),
  (pp (apply_conv CONSTRUCTORS_DISTINCT_CONV hol!`Monday = Monday`), "Failure: CONSTRUCTORS_DISTINCT_CONV"),
  (pp (apply_conv (TOP_SWEEP_CONV (do REWRITES_CONV (← basic_rectype_net))) hol!`Node (Leaf x) l = Node (Leaf 1) (Node m n) \/ Leaf x = Node l m`),
    "|- Node (Leaf x) l = Node (Leaf 1) (Node m n) \\/ Leaf x = Node l m <=>\n   x = 1 /\\ l = Node m n \\/ false"),
  (pp (apply_conv (REWRITE_CONV []) hol!`match Node (Leaf 3) l with Leaf x -> x | Node (Leaf x) _ -> x + 1`),
    "|- (match Node (Leaf 3) l with Leaf x -> x | Node (Leaf x) _ -> x + 1) =\n   3 + 1"),
  (pp (apply_conv (REWRITE_CONV [thm "SIZE"]) hol!`SIZE (Node (Leaf (x:num)) t)`),
    "|- SIZE (Node (Leaf x) t) = 1 + SIZE t"),
  (pp (apply_conv UNWIND_CONV hol!`?x y. x = SUC y /\ P x /\ y = 2`),
    "|- (exists x y. x = SUC y /\\ P x /\\ y = 2) <=> P (SUC 2)"),
  (pp (apply_conv FORALL_UNWIND_CONV hol!`!x y. x = SUC y /\ P x /\ y = 2 ==> Q x y`),
    "|- (forall x y. x = SUC y /\\ P x /\\ y = 2 ==> Q x y) <=>\n   P (SUC 2) ==> Q (SUC 2) 2"),
  (pp (SMT [] hol!`(f:num->(A)tree) x = Node (Leaf (a:A)) t /\ x = y /\ f y = Node (Leaf b) u ==> a = b /\ t = u`),
    "|- f x = Node (Leaf a) t /\\ x = y /\\ f y = Node (Leaf b) u ==> a = b /\\ t = u"),
  (pp (prove (hol!`!t:(A)tree. 1 <= SIZE t`, do
      MATCH_MP_TAC (thm "tree_INDUCT") THEN REWRITE_TAC [thm "SIZE", LE_REFL] THEN
      MESON_TAC [LE_ADD, LE_TRANS])),
    "|- forall t. 1 <= SIZE t"),
  (fails (define_type "x1 = X1 | X1"), "Failure: define_type: multiple instances of a constructor"),
  (fails (define_type "x1 = X1 ; x1 = X2"), "Failure: define_type: multiple definitions of a type"),
  (fails (define_type "tree = X1"), "Failure: define_type: type :tree already defined"),
  (fails (define_type "x1 = Leaf"), "Failure: define_type: constant Leaf already defined"),
  -- the type would be empty
  (fails (define_type "x1 = X1 x1"), "Failure: tryfind"),
  (fails (define_type "x1 = X1 (x1->bool) | X2"), "Failure: Can't find definition for nested type: fun"),
  (fails (define_type "x1 = X1 )"), "Failure: parse_inductive_type_specification: junk after def"),
  (fails (define_type "tree = Leaf A | Node tree tree"),
    "|- forall P.\n       (forall a. P (Leaf a)) /\\\n       (forall a0 a1. P a0 /\\ P a1 ==> P (Node a0 a1))\n" ++
    "       ==> (forall x. P x)")]

run_meta do
  let st ← Lean.ofExcept defs.exec
  for (n, b) in checks st do
    unless b do Lean.logError m!"{n}"
  let mut n : Nat := 0
  for (x, expected) in cases do
    let actual := match x.eval st with
      | .ok s => s
      | .error e => "Failure: " ++ e
    n := n + 1
    unless actual = expected do
      Lean.logError m!"case {n}: expected\n{expected}\nbut got\n{actual}"

end HOL.Tests.IndTypes
