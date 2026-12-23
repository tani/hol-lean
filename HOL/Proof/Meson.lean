import HOL.Proof.Canon
/-
Version of the MESON procedure a la PTTP.  Various search options.  This is `meson.ml` of
HOL Light (John Harrison, University of Cambridge Computer Laboratory; copyright
University of Cambridge 1998, John Harrison 1998-2007; see its LICENSE).

The search makes the same inferences in the same order as upstream.  The parameters
(`meson_depth` etc.) are fields of `HolState`.

Upstream's search is written in continuation passing style, with exceptions and with
references for the caches of continuations.  Here it is a computation in `EST`, the
monad of Lean with exceptions and local references that can be run in pure code.  Its
two exceptions are `Failure`, whose messages are never seen, and `Cut`.
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq

/-! ### Shadow syntax for FOL terms in NNF

Functions and predicates have numeric codes, and negation is done by negating the
predicate code. -/

inductive FolTerm where
  | fvar (v : Nat)
  | fnapp (f : Nat) (args : List FolTerm)
  deriving Inhabited

abbrev FolAtom := Int × List FolTerm

/-- Instantiations are lists of (term,variable) pairs, extended at the front, so they
typically share long tails. -/
abbrev FolInsts := List (FolTerm × Nat)

/-- A clause with its literals `hyps ⊢ conc` (a contrapositive), the number of the
literal of the theorem that is `conc`, and the theorem. -/
structure MesonRule where
  hyps : List FolAtom
  /-- the length of `hyps` -/
  nhyps : Nat
  conc : FolAtom
  tag : Int × Thm

/-- Type for recording a MESON proof tree. -/
inductive FolGoal where
  | subgoal (g : FolAtom) (gs : List FolGoal) (tag : Int × Thm) (offset : Nat)
      (locin : FolInsts)

namespace Meson

def offinc : Nat := 10000

/-! ### Equality, with shortcuts for equal pointers

`withPtrEqDecEq` compares pointers first; by its type it cannot change the result. -/

mutual
@[instance_reducible] def termEq (a b : FolTerm) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ => match a, b with
    | .fvar x, .fvar y => if h : x = y then isTrue (h ▸ rfl) else isFalse (by simp [h])
    | .fnapp f l, .fnapp g m =>
      if h : f = g then match termsEq l m with
        | isTrue h' => isTrue (h ▸ h' ▸ rfl)
        | isFalse h' => isFalse (by simp [h'])
      else isFalse (by simp [h])
    | .fvar _, .fnapp .. => isFalse (by simp)
    | .fnapp .., .fvar _ => isFalse (by simp)
@[instance_reducible] def termsEq : (a b : List FolTerm) → Decidable (a = b)
  | [], [] => isTrue rfl
  | a :: l, b :: m => match termEq a b with
    | isTrue h => match termsEq l m with
      | isTrue h' => isTrue (h ▸ h' ▸ rfl)
      | isFalse h' => isFalse (by simp [h'])
    | isFalse h => isFalse (by simp [h])
  | [], _ :: _ => isFalse (by simp)
  | _ :: _, [] => isFalse (by simp)
end
instance : DecidableEq FolTerm := termEq

@[instance_reducible] def instsEq (a b : FolInsts) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ => match a, b with
    | [], [] => isTrue rfl
    | (t, x) :: l, (u, y) :: m =>
      if h : x = y then match termEq t u with
        | isTrue h' => match instsEq l m with
          | isTrue h'' => isTrue (h ▸ h' ▸ h'' ▸ rfl)
          | isFalse h'' => isFalse (by simp [h''])
        | isFalse h' => isFalse (by simp [h'])
      else isFalse (by simp [h])
    | [], _ :: _ => isFalse (by simp)
    | _ :: _, [] => isFalse (by simp)

def insts_eq (a b : FolInsts) : Bool := @decide _ (instsEq a b)

/-! ### Operations on the shadow syntax -/

/-- Negate a clause. -/
def mk_negated : FolAtom → FolAtom
  | (p, a) => (-p, a)

/-- Find the instantiation of a variable. -/
def lookup_inst (x : Nat) : FolInsts → Option FolTerm
  | [] => none
  | (t, y) :: rest => if y == x then some t else lookup_inst x rest

/-- `qmap`: `none` if nothing changes, so that unchanged lists are shared. -/
@[specialize] def qmap? {α : Type} (f : α → Option α) : List α → Option (List α)
  | [] => none
  | a :: l =>
    match f a, qmap? f l with
    | none, none => none
    | some a', none => some (a' :: l)
    | none, some l' => some (a :: l')
    | some a', some l' => some (a' :: l')

partial def fol_subst? (theta : FolInsts) : FolTerm → Option FolTerm
  | .fvar v => lookup_inst v theta
  | .fnapp f args => (qmap? (fol_subst? theta) args).map (.fnapp f)

def fol_subst (theta : FolInsts) (tm : FolTerm) : FolTerm := (fol_subst? theta tm).getD tm

def fol_inst (theta : FolInsts) : FolAtom → FolAtom
  | (p, args) => (p, (qmap? (fol_subst? theta) args).getD args)

/-- Substitution with an offset added to the variables of a rule. -/
partial def fol_subst_bump? (offset : Nat) (theta : FolInsts) : FolTerm → Option FolTerm
  | .fvar v =>
    if v < offinc then
      let v' := v + offset
      some ((lookup_inst v' theta).getD (.fvar v'))
    else lookup_inst v theta
  | .fnapp f args => (qmap? (fol_subst_bump? offset theta) args).map (.fnapp f)

def fol_inst_bump (offset : Nat) (theta : FolInsts) : FolAtom → FolAtom
  | (p, args) => (p, (qmap? (fol_subst_bump? offset theta) args).getD args)

/-! ### Main unification function, maintaining a "graph" instantiation

We implicitly apply an offset to variables in the second term, so this is not symmetric
between the arguments. -/

/-- Whether binding `x` to a term is trivial; `cyclic` is a failure upstream. -/
inductive Istriv where
  | yes | no | cyclic
  deriving BEq, Inhabited

partial def istriv (env : FolInsts) (x : Nat) : FolTerm → Istriv
  | .fvar y =>
    if y == x then .yes else
    match lookup_inst y env with
    | some t' => istriv env x t'
    | none => .no
  | .fnapp _ args => if args.any fun t => istriv env x t != .no then .cyclic else .no

/-- `none` is failure. -/
partial def fol_unify (offset : Nat) (tm1 tm2 : FolTerm) (sofar : FolInsts) : Option FolInsts :=
  match tm1, tm2 with
  | .fnapp f fargs, .fnapp g gargs => if f != g then none else args fargs gargs sofar
  | _, .fvar x =>
    let x' := x + offset
    match lookup_inst x' sofar with
    | some tm2' => fol_unify 0 tm1 tm2' sofar
    | none => match istriv sofar x' tm1 with
      | .yes => some sofar
      | .no => some ((tm1, x') :: sofar)
      | .cyclic => none
  | .fvar x, _ =>
    match lookup_inst x sofar with
    | some tm1' => fol_unify offset tm1' tm2 sofar
    | none =>
      let tm2' := (fol_subst_bump? offset [] tm2).getD tm2
      match istriv sofar x tm2' with
      | .yes => some sofar
      | .no => some ((tm2', x) :: sofar)
      | .cyclic => none
where
  /-- as `itlist2`, from the last arguments to the first -/
  args : List FolTerm → List FolTerm → FolInsts → Option FolInsts
    | [], [], sofar => some sofar
    | a :: l, b :: m, sofar => do fol_unify offset a b (← args l m sofar)
    | _, _, _ => none

/-- Unify the arguments of two atoms, from the first to the last. -/
def unify_args (offset : Nat) : List FolTerm → List FolTerm → FolInsts → Option FolInsts
  | [], [], sofar => some sofar
  | a :: l, b :: m, sofar =>
    match fol_unify offset a b sofar with
    | some sofar => unify_args offset l m sofar
    | none => none
  | _, _, _ => none

/-- Test for equality under the pending instantiations. -/
partial def fol_eq (insts : FolInsts) : FolTerm → FolTerm → Bool
  | .fnapp f fargs, .fnapp g gargs => f == g && all fargs gargs
  | tm1, .fvar x =>
    match lookup_inst x insts with
    | some tm2' => fol_eq insts tm1 tm2'
    | none => istriv insts x tm1 == .yes
  | .fvar x, tm2 =>
    match lookup_inst x insts with
    | some tm1' => fol_eq insts tm1' tm2
    | none => istriv insts x tm2 == .yes
where
  all : List FolTerm → List FolTerm → Bool
    | [], [] => true
    | a :: l, b :: m => fol_eq insts a b && all l m
    | _, _ => false

def fol_atom_eq (insts : FolInsts) (a b : FolAtom) : Bool :=
  a.1 == b.1 && fol_eq.all insts a.2 b.2

/-- The rules for ancestors, by predicate. -/
abbrev Ancestors := List (Int × List MesonRule)

/-- Check ancestor list for repetition.  (Upstream fails if there is one, and returns the
ancestors otherwise.) -/
def checkan (insts : FolInsts) (a : FolAtom) (ancestors : Ancestors) : Bool :=
  let t' := mk_negated a
  match assoc? t'.1 ancestors with
  | some ours => !ours.any fun u => fol_atom_eq insts t' u.conc
  | none => true

/-- Insert new goal's negation in ancestor clause, given refinement. -/
def insertan (truth : Thm) (insts : FolInsts) (a : FolAtom) (ancestors : Ancestors) :
    Option Ancestors :=
  let t' := mk_negated a
  let ouranc := (assoc? t'.1 ancestors).getD []
  if ouranc.any fun u => fol_atom_eq insts t' u.conc then none else
  some ((t'.1, ⟨[], 0, t', (0, truth)⟩ :: ouranc) :: ancestors.eraseP (·.1 == t'.1))

/-- Apply a multi-level "graph" instantiation. -/
partial def fol_subst_partial (insts : FolInsts) (tm : FolTerm) : FolTerm :=
  match tm with
  | .fvar v => match lookup_inst v insts with
    | some t => fol_subst_partial insts t
    | none => tm
  | .fnapp f args => .fnapp f (args.map (fol_subst_partial insts))

/-- Like partition of `l`, but stops at the tail `m`, which has no elements with the
property. -/
def qpartition (offset : Nat) (m : FolInsts) : FolInsts → FolInsts × FolInsts
  | [] => ([], [])
  | l@((t, v) :: r) =>
    if insts_eq l m then ([], l) else
    let (yes, no) := qpartition offset m r
    if offset ≤ v then ((t, v) :: yes, no) else (yes, (t, v) :: no)

/-- Tease apart local and global instantiations.  At the moment we also force a full
evaluation; should eliminate this. -/
def separate_insts (offset : Nat) (oldinsts newinsts : FolInsts) : FolInsts × FolInsts :=
  let (locins, globins) := qpartition offset oldinsts newinsts
  let full (l : FolInsts) : FolInsts := l.map fun (t, x) => (fol_subst_partial newinsts t, x)
  if insts_eq globins oldinsts then (full locins, oldinsts) else (full locins, full globins)

/-- Table of the input clauses, indexed by (signed) predicate code; each entry lists the
contrapositives for that predicate in order of increasing number of hypotheses (see
`optimize_rules`). -/
structure RuleTable where
  bound : Nat
  rules : Array (List MesonRule)

def make_rule_table (rules : List (Int × List MesonRule)) : RuleTable :=
  let bound := rules.foldl (fun m (p, _) => max p.natAbs m) 0
  let tab := Array.replicate (2 * bound + 1) []
  { bound, rules := rules.reverse.foldl (fun tab (p, cls) => tab.setIfInBounds (p + bound).toNat cls) tab }

def rules_of_pred (table : RuleTable) (p : Int) : List MesonRule :=
  if p.natAbs > table.bound then [] else (table.rules[(p + table.bound).toNat]?).getD []

/-! ### The search -/

inductive Exn where
  | failure
  | cut
  deriving Inhabited

abbrev M (σ : Type) := EST Exn σ

/-- `try x with Failure _ -> y` -/
@[inline] def orFail {σ α : Type} (x y : M σ α) : M σ α := tryCatch x fun
  | .failure => y
  | .cut => throw .cut
/-- `try x with _ -> failwith ...` -/
@[inline] def noCut {σ α : Type} (x : M σ α) : M σ α := tryCatch x fun _ => throw .failure

/-- What stays fixed during a search. -/
structure Ctx (σ : Type) where
  rules : RuleTable
  truth : Thm
  inferences : ST.Ref σ Nat
  search_limit : Option Nat
  meson_depth : Bool
  meson_prefine : Bool
  meson_dcutin : Nat
  meson_skew : Nat

/-- Instantiation, offset and size. -/
structure Tup where
  insts : FolInsts
  offset : Nat
  size : Nat

/-- The final result of a search. -/
abbrev Result := FolGoal × Tup

variable {σ : Type}

/-- Cacheing continuations.  Very crude, but it works remarkably well. -/
def cacheconts {α : Type} (c : Ctx σ) (f : α → Tup → M σ Result) :
    M σ (α → Tup → M σ Result) := do
  let memory : ST.Ref σ (List (FolInsts × Nat)) ← ST.mkRef []
  return fun gg tup => do
    let mem ← memory.get
    if mem.any fun (insts', size') =>
        (tup.size ≤ size' || c.meson_depth) && insts_eq tup.insts insts' then
      throw .failure
    else
      memory.set ((tup.insts, tup.size) :: mem)
      f gg tup

/-- Perform basic MESON expansion. -/
def meson_single_expand (c : Ctx σ) (loffset : Nat) (rule : MesonRule) (g : FolAtom)
    (ancestors : Ancestors) (tup : Tup) : M σ (List (FolAtom × Ancestors) × Tup) := do
  if let some limit := c.search_limit then
    if (← c.inferences.get) ≥ limit then throw .failure
  match unify_args loffset g.2 rule.conc.2 tup.insts with
  | none => throw .failure
  | some allins =>
    let (locin, globin) := separate_insts tup.offset tup.insts allins
    let newhyps ← rule.hyps.mapM fun h => do
      let h' := fol_inst_bump tup.offset locin h
      if checkan tup.insts h' ancestors then return (h', ancestors) else throw .failure
    c.inferences.modify (· + 1)
    return (newhyps, ⟨globin, tup.offset + offinc, tup.size - rule.nhyps⟩)

/-- A continuation that gets the rule applied. -/
abbrev ExpandCont (σ : Type) :=
  Int × Thm → List (FolAtom × Ancestors) → Tup → M σ Result

/-- Perform first basic expansion which allows continuation call. -/
def meson_expand_cont (c : Ctx σ) (loffset : Nat) (g : FolAtom) (ancestors : Ancestors)
    (tup : Tup) (cont : ExpandCont σ) : List MesonRule → M σ Result
  | [] => throw .failure
  | r :: rules =>
    orFail (do
      let (gs, tup') ← meson_single_expand c loffset r g ancestors tup
      cont r.tag gs tup')
      (meson_expand_cont c loffset g ancestors tup cont rules)

/-- Try expansion and continuation call with ancestor or initial rule. -/
def meson_expand (c : Ctx σ) (g : FolAtom) (ancestors : Ancestors) (tup : Tup)
    (cont : ExpandCont σ) : M σ Result := do
  let some newancestors := insertan c.truth tup.insts g ancestors | throw .failure
  let initial : M σ Result :=
    -- the clauses with at most `size` hypotheses: a prefix of the sorted list
    let crules := (rules_of_pred c.rules g.1).takeWhile (·.nhyps ≤ tup.size)
    noCut (meson_expand_cont c tup.offset g newancestors tup cont crules)
  if c.meson_prefine && g.1 > 0 then initial else
  match assoc? g.1 ancestors with
  | none => initial
  | some arules =>
    tryCatch (meson_expand_cont c 0 g newancestors tup cont arules) fun
      | .cut => throw .failure
      | .failure => initial

/-! Simple Prolog engine organizing search and backtracking. -/

mutual
partial def expand_goal (c : Ctx σ) (depth : Int) (g : FolAtom) (ancestors : Ancestors)
    (tup : Tup) (cont : FolGoal → Tup → M σ Result) : M σ Result := do
  if depth < 0 then throw .failure else
  meson_expand c g ancestors tup fun apprule newhyps newtup => do
    let cont' ← cacheconts c fun (gs : List FolGoal) tup' => do
      let (locin, globin) := separate_insts tup.offset newtup.insts tup'.insts
      let g' := FolGoal.subgoal g gs apprule tup.offset locin
      if insts_eq globin tup.insts && gs.isEmpty then
        orFail (cont g' ⟨globin, tup'.offset, tup.size⟩) (throw .cut)
      else noCut (cont g' ⟨globin, tup'.offset, tup'.size⟩)
    expand_goals c (depth - 1) newhyps newtup cont'

partial def expand_goals (c : Ctx σ) (depth : Int) (gl : List (FolAtom × Ancestors))
    (tup : Tup) (cont : List FolGoal → Tup → M σ Result) : M σ Result := do
  match gl with
  | [] => cont [] tup
  | [(g, anc)] => expand_goal c depth g anc tup fun g' stup => cont [g'] stup
  | (g, anc) :: gs =>
    if tup.size ≥ c.meson_dcutin then
      let lsize := tup.size / c.meson_skew
      let rsize := tup.size - lsize
      let n := gl.length / 2
      let lgoals := gl.take n
      let rgoals := gl.drop n
      orFail (do
        let k ← cacheconts c fun lg' tup1 => do
          let k' ← cacheconts c fun rg' ztup => cont (lg' ++ rg') ztup
          expand_goals c depth rgoals { tup1 with size := tup1.size + rsize } k'
        expand_goals c depth lgoals { tup with size := lsize } k) do
      let k ← cacheconts c fun rg' tup1 => do
        let k' ← cacheconts c fun lg' ztup => do
          if tup1.size + rsize ≤ lsize + ztup.size then throw .failure -- repetition of demigoal pair
          else cont (lg' ++ rg') ztup
        expand_goals c depth lgoals { tup1 with size := tup1.size + rsize } k'
      expand_goals c depth rgoals { tup with size := lsize } k
    else
      let k ← cacheconts c fun g' stup => do
        let k' ← cacheconts c fun gs' ftup => cont (g' :: gs') ftup
        expand_goals c depth gs stup k'
      expand_goal c depth g anc tup k
end

/-- With iterative deepening of inferences or depth.  Returns the numbers of inferences
before each round and at the end, newest first, and the proof unless the search is too
deep.  The parameters of the search are those of `st`. -/
def solve_goal (st : HolState) (truth : Thm) (rules : RuleTable) (min max incsize : Nat)
    (g : FolAtom) : List Nat × Option Result :=
  match runEST fun σ => do
      let c : Ctx σ := { st with
        rules, truth, inferences := ← ST.mkRef 0
        meson_dcutin := if st.meson_depth then 100001 else st.meson_dcutin }
      go c (max + 1 - min) min [] with
  | .ok r => r
  | .error _ => ([], none)
where
  go {σ : Type} (c : Ctx σ) : Nat → Nat → List Nat → M σ (List Nat × Option Result)
    | 0, _, l => return (l, none)
    | k + 1, n, l => do
      if n > max then return (l, none) else
      let l := (← c.inferences.get) :: l
      let start (depth size : Nat) : M σ Result :=
        expand_goal c depth g [] ⟨[], 2 * offinc, size⟩ fun g tup => return (g, tup)
      let r : Option Result ← tryCatch
        (some <$> if st.meson_depth then start n 100000 else start 100000 n)
        fun _ => return none
      match r with
      | some r => return ((← c.inferences.get) :: l, some r)
      | none =>
        if let some limit := c.search_limit then
          let i ← c.inferences.get
          if i ≥ limit then return (i :: l, none)
        go c k (n + incsize) l

/-! ### Translation between HOL and the shadow syntax -/

/-- The codes of variables and constants (`vstore`, `cstore` etc.); 0 is not the code of a
constant, and 1 is that of falsity. -/
structure Codes where
  vars : Array Term := #[]
  vtable : Std.TreeMap Term Nat compare_term := {}
  consts : Array Term := #[.const "F" .bool, .const "F" .bool]
  ctable : Std.TreeMap Term Nat compare_term := 
    ({} : Std.TreeMap Term Nat compare_term).insert (.const "F" .bool) 1

abbrev CodeM := StateT Codes HolM

def fol_of_var (v : Term) : CodeM Nat := do
  let s ← get
  match s.vtable[v]? with
  | some n => return n
  | none =>
    let n := s.vars.size
    if n + 1 ≥ offinc then failwith (α := Nat) "inc_vcounter: too many variables" else
    set { s with vars := s.vars.push v, vtable := s.vtable.insert v n }
    return n

def hol_of_var (s : Codes) (v : Nat) : Option Term := s.vars[v]?

def fol_of_const (c : Term) : CodeM Nat := do
  let s ← get
  match s.ctable[c]? with
  | some n => return n
  | none =>
    let n := s.consts.size
    set { s with consts := s.consts.push c, ctable := s.ctable.insert c n }
    return n

def hol_of_const (s : Codes) (c : Nat) : HolM Term := getOrFail "find" s.consts[c]?

/-- The variables `consts` are treated as constants.  (Upstream has another argument, the
list of the variables bound in the formula around the term, which is always empty.) -/
partial def fol_of_term (consts : List Term) (tm : Term) : CodeM FolTerm := do
  if is_var tm && !mem tm consts then return .fvar (← fol_of_var tm) else
  let (f, args) := strip_comb tm
  let ff ← fol_of_const f
  return .fnapp ff (← args.mapM (fol_of_term consts))

def fol_of_atom (consts : List Term) (tm : Term) : CodeM FolAtom := do
  let (f, args) := strip_comb tm
  let ff ← fol_of_const f
  return (ff, ← args.mapM (fol_of_term consts))

def fol_of_literal (consts : List Term) : Term → CodeM FolAtom
  | .comb (.const "~" _) tm' => return mk_negated (← fol_of_atom consts tm')
  | tm => fol_of_atom consts tm

/-- Further translation functions for HOL formulas, where the function `hv` maps shadow
variables to HOL variables. -/
partial def hol_of_term {m : Type → Type} [Monad m] [MonadLiftT HolM m] (s : Codes)
    (hv : Nat → m Term) : FolTerm → m Term
  | .fvar v => hv v
  | .fnapp f args => do
    let f ← hol_of_const s f
    let args ← args.mapM (hol_of_term s hv)
    list_mk_comb (f, args)

def hol_of_literal {m : Type → Type} [Monad m] [MonadLiftT HolM m] (s : Codes)
    (hv : Nat → m Term) : FolAtom → m Term
  | (p, args) => do
    let tm ← hol_of_term s hv (.fnapp p.natAbs args)
    if p < 0 then mk_neg tm else return tm

/-! ### Creation of tagged contrapositives from a HOL clause

This includes any possible support clauses (1 = falsity).  The rules are partitioned
into association lists. -/

/-- `union'` with an explicit equality -/
def unionBy {α : Type} (eq : α → α → Bool) (l₁ l₂ : List α) : List α :=
  itlist (fun x l => if l.any (eq x) then l else x :: l) l₁ l₂

def ruleEq (r s : MesonRule) : Bool :=
  r.tag.1 == s.tag.1 && r.conc.1 == s.conc.1 && r.nhyps == s.nhyps && r.conc == s.conc &&
    r.hyps == s.hyps && equals_thm r.tag.2 s.tag.2

def fol_of_hol_clause (th : Thm) : CodeM (List MesonRule) := do
  let flits ← (disjuncts (concl th)).mapM (fol_of_literal (freesl (hyp th)))
  let k := flits.length - 1
  let rec mk_contraposes (n : Nat) (used : List FolAtom) :
      List FolAtom → List MesonRule → List MesonRule
    | [], sofar => sofar
    | h :: t, sofar =>
      mk_contraposes (n + 1) (used ++ [h]) t (⟨(used ++ t).map mk_negated, k, h, (n, th)⟩ :: sofar)
  let basics := mk_contraposes 0 [] flits []
  if flits.all (·.1 < 0) then
    return ⟨flits.map mk_negated, k + 1, (1, []), (-1, th)⟩ :: basics
  else return basics

def fol_of_hol_clauses (thms : List Thm) : CodeM (List (Int × List MesonRule)) := do
  let rawrules ← thms.foldrM (init := []) fun th acc =>
    return unionBy ruleEq (← fol_of_hol_clause th) acc
  let prs := setify compare (rawrules.map (·.conc.1))
  let prules := prs.map fun t => (t, rawrules.filter (·.conc.1 == t))
  return sort (fun a b => a.1.natAbs ≤ b.1.natAbs) prules

/-- Optimize set of clauses; changing literal order complicates HOL stuff. -/
def optimize_rules (l : List (Int × List MesonRule)) : List (Int × List MesonRule) :=
  l.map fun (a, b) => (a, sort (fun r s => r.nhyps ≤ s.nhyps) b)

end Meson

/-! ### Create a HOL contrapositive on demand, with a cache -/

hol_step freeze_net "Meson.DISJ_AC" [DISJ_ACI, REFL_CLAUSE] (rep := true)
hol_step freeze_net "Meson.imp_CONV" [TAUT hol!`a \/ b <=> ~b ==> a`]
hol_step freeze_net "Meson.push_CONV"
       [TAUT hol!`~(a \/ b) <=> ~a /\ ~b`, TAUT hol!`~(~a) <=> a`]
hol_step freeze_net "Meson.pull_CONV" [TAUT hol!`~a \/ ~b <=> ~(a /\ b)`]
hol_step freeze_net "Meson.imf_CONV" [TAUT hol!`~p <=> p ==> F`]
hol_step freeze_net "Meson.finish_RULE"
       [TAUT hol!`(~p ==> p) <=> p`, TAUT hol!`(p ==> ~p) <=> ~p`]

namespace Meson

/-- `AC DISJ_ACI` -/
def DISJ_AC (tm : HolM Term) : HolM Thm :=
  EQT_ELIM (apply_conv (FROZEN_REWRITE_CONV "Meson.DISJ_AC" TOP_DEPTH_CONV) tm)

/-- The state of the translation of a proof. -/
structure ProofState where
  /-- the cache of `make_hol_contrapos` -/
  memory : List ((Int × Term) × Thm) := []
  /-- the number of the next new variable, when known -/
  next : Option Nat := none
  newvars : List (Term × Nat) := []

abbrev ProofM := StateT ProofState HolM

def make_hol_contrapos (n : Int) (th : Thm) : ProofM Thm := do
  let tm := concl th
  let key := (n, tm)
  match assoc? key (← get).memory with
  | some fth => return fth
  | none =>
  if n < 0 then
    CONV_RULE (FROZEN_REWRITE_CONV "Meson.pull_CONV" DEPTH_CONV THENC
      FROZEN_REWRITE_CONV "Meson.imf_CONV" I) th
  else
    let djs := disjuncts tm
    let acth : Thm ←
      if n = 0 then pure th else do
        let (ldjs, rdjs) ← chop_list n.toNat djs
        let ndjs := (← hd rdjs) :: (ldjs ++ (← tl rdjs))
        EQ_MP (DISJ_AC (mk_eq (tm, ← list_mk_disj ndjs))) th
    let fth : Thm ←
      if djs.length = 1 then pure acth
      else CONV_RULE (FROZEN_REWRITE_CONV "Meson.imp_CONV" I THENC
        FROZEN_REWRITE_CONV "Meson.push_CONV" TOP_SWEEP_CONV) acth
    modify fun s => { s with memory := (key, fth) :: s.memory }
    return fth

/-- Handle trivial start/finish stuff. -/
def finish_RULE (th : HolM Thm) : HolM Thm :=
  CONV_RULE (FROZEN_REWRITE_CONV "Meson.finish_RULE" I) th

/-! ### Translate back the saved proof into HOL

A variable that the proof leaves uninstantiated becomes a new variable, the same one at
each occurrence, numbered upwards from the `genvar_index` of the clauses `ths`
(conclusions and hypotheses).  The proof is built from those clauses, so the new
variables are distinct from all the variables it involves and from each other. -/

partial def meson_to_hol (codes : Codes) (truth : Thm) (ths : List Thm) (insts : FolInsts)
    (proof : FolGoal) : HolM Thm := do
  let (th, _) ← (go insts proof).run {}
  return th
where
  hv (v : Nat) : ProofM Term := do
    match hol_of_var codes v with
    | some x => return x
    | none =>
    let s ← get
    match rev_assoc? v s.newvars with
    | some x => return x
    | none =>
    let n := s.next.getD (ths.foldl (fun n th => max n (genvar_index (concl th :: hyp th))) 1)
    let some x := hol_of_var codes (v % offinc) | failwith (α := Term) "find"
    let gv := mk_genvar (n, type_of x)
    set { s with next := some (n + 1), newvars := (gv, v) :: s.newvars }
    return gv
  go (insts : FolInsts) : FolGoal → ProofM Thm
    | .subgoal g gs (n, th) _ locin => do
      let newins := itlist (fun (t, x) current => (fol_subst current t, x) :: current) locin insts
      let g' := fol_inst newins g
      let hol_g ← hol_of_literal codes hv g'
      let ths ← gs.mapM (go newins)
      let hth : Thm ←
        if equals_thm th truth then ASSUME hol_g else do
          let cth ← make_hol_contrapos n th
          if ths.isEmpty then pure cth
          else MATCH_MP cth (end_itlistM (fun a b => CONJ a b) ths)
      let ith : Thm ← apply_conv (PART_MATCH pure hth) hol_g
      let neg ← match concl ith with
        | .comb (.const "~" _) p => pure p
        | p => mk_neg p
      finish_RULE (DISCH neg ith)

end Meson

/-! ### Create equality axioms for all the function and predicate symbols in a HOL term

Not very efficient (but then neither is throwing them into automated proof search!)

The variables of an axiom are those of a clause, which are renamed apart whenever the
clause is used, so like the variables `x`, `y` and `z` of the equivalence axioms they need
only be distinct from each other and from those of the function or predicate itself. -/

hol_thm Meson.eq_thms := prove
     (hol!`(x:A = x) /\
       (~(x:A = y) \/ ~(x = z) \/ (y = z))`,
      REWRITE_TAC [] THEN ASM_CASES_TAC hol!`x:A = y` THEN
      ASM_REWRITE_TAC [] THEN CONV_TAC (return fun tm => TAUT tm))
hol_thm Meson.eq_elim := TAUT hol!`(a <=> b) ==> b \/ ~a`
hol_step freeze_net "Meson.imp_elim_CONV" [TAUT hol!`(a ==> b) <=> ~a \/ b`]

namespace Meson

/-- Pairs of functions or predicates and numbers of arguments. -/
abbrev Symbols := List (Term × Nat)

/-- `|- ~a \/ b` from `|- a ==> b` -/
def imp_elim_RULE (th : HolM Thm) : HolM Thm :=
  CONV_RULE (FROZEN_REWRITE_CONV "Meson.imp_elim_CONV" I) th

private def isEqConst : Term → Bool
  | .const "=" _ => true
  | _ => false

partial def tm_consts (tm : Term) (acc : Symbols) : Symbols :=
  let (fn, args) := strip_comb tm
  if args.isEmpty then acc else itlist tm_consts args (insert (fn, args.length) acc)

partial def fm_consts (tm : Term) (acc : Symbols × Symbols) : Symbols × Symbols :=
  match tm with
  | .comb (.const "!" _) (.abs _ _ bod) | .comb (.const "?" _) (.abs _ _ bod) => fm_consts bod acc
  | .comb (.comb (.const "/\\" _) l) r | .comb (.comb (.const "\\/" _) l) r
  | .comb (.comb (.const "==>" _) l) r => fm_consts l (fm_consts r acc)
  | .comb (.const "~" _) t => fm_consts t acc
  | .comb (.comb (.const "=" (.fn .bool _)) l) r => fm_consts r (fm_consts l acc)
  | _ =>
    let (pred, args) := strip_comb tm
    if args.isEmpty then acc else
    let (preds, funs) := acc
    (insert (pred, args.length) preds, itlist tm_consts args funs)

def create_congruence_axiom (pflag : Bool) : Term × Nat → HolM Thm
  | (tm, len) => do
    let (atys, _) ← splitlist dest_fun_ty (type_of tm)
    let (ctys, _) ← chop_list len atys
    let largs := make_args "x" [tm] ctys
    let rargs := make_args "y" [tm] ctys
    let th1 ← rev_itlist2M (fun l r th => MK_COMB (th, ASSUME (mk_eq (l, r)))) largs rargs
      (← REFL tm)
    let th2 : Thm ← if pflag then MATCH_MP eq_elim th1 else pure th1
    itlistM (fun e th => imp_elim_RULE (DISCH e th)) (hyp th2) th2

/-- `create_equality_axioms` with the theorems about an equality `(=):A->A->bool` that are
taken for each equality -/
def create_equality_axioms_with (eq_thms : HolM Thm) (tms : List Term) : HolM (List Thm) := do
  let (preds, funs) := itlist fm_consts tms ([], [])
  let (eqs0, noneqs) := preds.partition fun (t, _) => isEqConst t
  if eqs0.isEmpty then return [] else
  let pcongs ← noneqs.mapM (create_congruence_axiom true)
  let fcongs ← funs.mapM (create_congruence_axiom false)
  let (preds1, _) := itlist fm_consts ((pcongs ++ fcongs).map concl) ([], [])
  let eqs1 := preds1.filter fun (t, _) => isEqConst t
  let eqs := union eqs0 eqs1
  let eq_thms ← CONJUNCTS eq_thms
  let equivs ← itlistM (fun (eq, _) acc => do
    let tyins ← type_match (.fn aty (.fn aty .bool)) (type_of eq) []
    return unionBy equals_thm (← eq_thms.mapM fun th => INST_TYPE tyins th) acc) eqs []
  return equivs ++ pcongs ++ fcongs

def create_equality_axioms : List Term → HolM (List Thm) := create_equality_axioms_with eq_thms

end Meson

/-! ### Brand's transformation

The new variables are numbered upwards from the `genvar_index` of the input clauses
(conclusions and hypotheses), so they are distinct from each other and from all the
variables of the clauses that they are added to.  (They are made by `new_metavar`.) -/

hol_step freeze_net "Meson.ASSOCIATE" [GSYM DISJ_ASSOC]

namespace Meson.Brand

mutual
partial def subterms_irrefl (lconsts : List Term) (tm : Term) (acc : List Term) : List Term :=
  if is_var tm || is_const tm then acc else
  itlist (subterms_refl lconsts) (strip_comb tm).2 acc
partial def subterms_refl (lconsts : List Term) (tm : Term) (acc : List Term) : List Term :=
  if is_var tm then if mem tm lconsts then insert tm acc else acc
  else if is_const tm then insert tm acc else
  itlist (subterms_refl lconsts) (strip_comb tm).2 (insert tm acc)
end

partial def BRAND (tms : List Term) (th : Thm) : HolM Thm := do
  match tms with
  | [] => return th
  | tm :: tms =>
    let v ← new_metavar (type_of tm)
    let eq ← mk_eq (v, tm)
    let th' ← imp_elim_RULE (DISCH eq (SUBS [SYM (ASSUME eq)] th))
    BRAND (← tms.mapM (subst [(v, tm)])) th'

def BRAND_CONGS (th : Thm) : HolM Thm := do
  let lconsts := freesl (hyp th)
  let atoms := (disjuncts (concl th)).map fun
    | .comb (.const "~" _) t => t
    | t => t
  let (eqs, noneqs) := atoms.partition fun t => isEqConst (strip_comb t).1
  let acc := itlist (subterms_irrefl lconsts) noneqs []
  let uts := itlist (fun t => itlist (subterms_irrefl lconsts) (strip_comb t).2) eqs acc
  BRAND (sort (fun s t => !free_in s t) uts) th

def BRANDE (th : HolM Thm) : HolM Thm := do
  let th ← th
  let tm := concl th
  let (l, r) ← dest_eq tm
  let eq ← mk_eq (r, ← new_metavar (type_of l))
  imp_elim_RULE (DISCH eq (EQ_MP (AP_TERM (rator tm) (ASSUME eq)) th))

def LDISJ_CASES (th lth rth : Thm) : HolM Thm :=
  DISJ_CASES th (DISJ1 lth (concl rth)) (DISJ2 (concl lth) rth)

def ASSOCIATE (th : HolM Thm) : HolM Thm := CONV_RULE (FROZEN_REWRITE_CONV "Meson.ASSOCIATE" I) th

partial def BRAND_TRANS (th : Thm) : HolM (List Thm) := do
  let tm := concl th
  let disj : HolM (List Thm) := do
    let (l, r) ← dest_disj tm
    if is_eq l then
      let lth ← ASSUME l
      let lth1 ← BRANDE lth
      let lth2 ← BRANDE (SYM lth)
      let rth ← BRAND_TRANS (← ASSUME r)
      return (← rth.mapM fun r => ASSOCIATE (LDISJ_CASES th lth1 r)) ++
        (← rth.mapM fun r => ASSOCIATE (LDISJ_CASES th lth2 r))
    else
      let rth ← BRAND_TRANS (← ASSUME r)
      let lth ← ASSUME l
      rth.mapM (LDISJ_CASES th lth)
  tryCatch disj fun _ => do
    if is_eq tm then return [← BRANDE th, ← BRANDE (SYM th)] else return [th]

def REFLEXATE (ths : List Thm) : HolM (List Thm) := do
  let eqs := itlist (fun th => union (find_terms isEqConst (concl th))) ths []
  let gvs ← eqs.mapM fun t => do new_metavar (← dest_fun_ty (type_of t)).1
  return (← gvs.mapM fun v => REFL v) ++ ths

end Meson.Brand

namespace Meson

open Brand in
def perform_brand_modification (ths : List Thm) : HolM (List Thm) := do
  if ths.any fun th => (find_term? is_eq (concl th)).isSome then
    let n0 := ths.foldl (fun n th => max n (genvar_index (concl th :: hyp th))) 1
    modify fun st => { st with next_metavar := n0 }
    let ths' ← ths.mapM BRAND_CONGS
    let ths'' ← itlistM (fun th acc => return unionBy equals_thm (← BRAND_TRANS th) acc) ths' []
    REFLEXATE ths''
  else return ths

/-! ### Push duplicated copies of poly theorems to match existing assumptions -/

/-- OCaml's polymorphic `compare` on theorems. -/
def compare_thm (th th' : Thm) : Ordering :=
  (list (hyp th) (hyp th')).then (compare_term (concl th) (concl th'))
where
  list : List Term → List Term → Ordering
    | [], [] => .eq
    | [], _ => .lt
    | _, [] => .gt
    | a :: l, b :: m => (compare_term a b).then (list l m)

partial def grab_constants (tm : Term) (acc : List Term) : List Term :=
  match tm with
  | .comb (.const "!" _) (.abs _ _ bod) | .comb (.const "?" _) (.abs _ _ bod) =>
    grab_constants bod acc
  | .comb (.comb (.const "=" (.fn .bool _)) l) r | .comb (.comb (.const "==>" _) l) r
  | .comb (.comb (.const "/\\" _) l) r | .comb (.comb (.const "\\/" _) l) r =>
    grab_constants r (grab_constants l acc)
  | .comb (.const "~" _) t => grab_constants t acc
  | _ => union (find_terms is_const tm) acc

def polymorph (mconsts : List Term) (th : Thm) : HolM (List Thm) := do
  let tvs := subtract (type_vars_in_term (concl th)) (unions ((hyp th).map type_vars_in_term))
  if tvs.isEmpty then return [th] else
  let pconsts := grab_constants (concl th) []
  let tyins := pconsts.flatMap fun p => mconsts.filterMap fun m =>
    match p, m with
    | .const s1 ty1, .const s2 ty2 => if s1 == s2 then type_match? ty1 ty2 [] else none
    | _, _ => none
  let ths' := setify compare_thm (← mapfilter (fun i => INST_TYPE i th) tyins)
  if ths'.isEmpty then
    warn true "No useful-looking instantiations of lemma"
    return [th]
  else return ths'

def polymorph_all (mconsts : List Term) : List Thm → List Thm → HolM (List Thm)
  | [], acc => return acc
  | th :: ths, acc => do
    let ths' ← polymorph mconsts th
    let mconsts' := itlist grab_constants (ths'.map concl) mconsts
    polymorph_all mconsts' ths (unionBy equals_thm ths' acc)

def POLY_ASSUME_TAC (ths : List (HolM Thm)) : Tactic := do
  let ths ← runAll ths
  return fun gl => do
    let mconsts := itlist (fun (_, th) => grab_constants (concl th)) gl.1 []
    let ths' ← polymorph_all mconsts ths []
    (← MAP_EVERY (fun th => ASSUME_TAC (pure th)) ths') gl

/-! ### Basic HOL MESON procedure -/

/-- Refute the clauses `ths`: `|- F` with their hypotheses. -/
def SIMPLE_MESON_REFUTE (min max inc : Nat) (ths : List Thm) : HolM Thm := do
  let st ← get
  let ths' ← if st.meson_brand then perform_brand_modification ths
    else pure (ths ++ (← create_equality_axioms (ths.map concl)))
  let (rules, codes) ← (fol_of_hol_clauses ths').run {}
  let truth ← TRUTH
  let (infs, result) := solve_goal st truth (make_rule_table (optimize_rules rules)) min max inc
    (1, [])
  let limited := result.isNone && st.search_limit.any (infs.headD 0 ≥ ·)
  modify fun st => { st with inferences := infs.headD 0, search_limited := st.search_limited || limited }
  if st.verbose then
    match result with
    | some _ =>
      if st.meson_chatty then
        infs.tail.reverse.zipIdx.forM fun (i, k) =>
          report s!"{i} inferences so far. Searching with maximum size {min + k * inc}."
        report s!"Goal solved with {infs.headD 0} inferences."
      else
        report (String.join (infs.tail.reverse.map fun i => s!"{i}..") ++ s!"solved at {infs.headD 0}")
    | none => report (String.join (infs.reverse.map fun i => s!"{i}.."))
  match result with
  | some (proof, tup) => meson_to_hol codes truth ths' tup.insts proof
  | none => failwith (if limited then "solve_goal: too many inferences" else "solve_goal: Too deep")

def CONJUNCTS_THEN' : Thm_tactical := fun ttac cth => do
  let cth ← cth
  ttac (CONJUNCT1 cth) THEN ttac (CONJUNCT2 cth)

def PURE_MESON_TAC (min max inc : Nat) : Tactic :=
  FIRST_ASSUM CONTR_TAC ORELSE
  return fun gl => do
    (← ACCEPT_TAC (SIMPLE_MESON_REFUTE min max inc (gl.1.map (·.2)))) gl

end Meson

hol_step freeze_net "Meson.QUANT_BOOL_CONV" (rep := true)
   [FORALL_BOOL_THM, EXISTS_BOOL_THM, COND_CLAUSES,
    NOT_CLAUSES, IMP_CLAUSES, AND_CLAUSES, OR_CLAUSES,
    EQ_CLAUSES, FORALL_SIMP, EXISTS_SIMP]

namespace Meson

def QUANT_BOOL_CONV : Conv := FROZEN_REWRITE_CONV "Meson.QUANT_BOOL_CONV" TOP_DEPTH_CONV

partial def SPLIT_TAC (n : Nat) : Tactic := return fun g => do
  (← (FIRST_X_ASSUM (CONJUNCTS_THEN' ASSUME_TAC) THEN SPLIT_TAC n) ORELSE
     (if n > 0 then FIRST_X_ASSUM DISJ_CASES_TAC THEN SPLIT_TAC (n - 1)
      else NO_TAC) ORELSE
     ALL_TAC) g

/-- Strip the outer universal quantifiers of all the assumptions, using new variables
numbered upwards from the `genvar_index_goal` of the goal, so they are distinct from each
other and from all the variables of the goal, free or bound, hypotheses of the
assumptions included. -/
def SPEC_ASSUMS_TAC : Tactic := return fun gl => do
  if gl.1.all fun (_, th) => !is_forall (concl th) then (← ALL_TAC) gl else
  modify fun st => { st with next_metavar := genvar_index_goal gl }
  let SPEC_NEW (th : Thm) : HolM Thm := do
    let (v, _) ← dest_forall (concl th)
    SPEC (new_metavar (type_of v)) th
  (← RULE_ASSUM_TAC fun th => do repeatM SPEC_NEW (← th)) gl

end Meson

/-! ### Basic MESON tactic with settable parameters -/

def GEN_MESON_TAC (min max step : Nat) (ths : List (HolM Thm)) : Tactic :=
  REFUTE_THEN ASSUME_TAC THEN
  Meson.POLY_ASSUME_TAC (ths.map GEN_ALL) THEN
  (return fun gl => do (← MAP_EVERY (fun p => UNDISCH_TAC (concl p.2)) gl.1) gl) THEN
  SELECT_ELIM_TAC THEN
  (return fun gl => do (← MAP_EVERY (fun v => SPEC_TAC (v, v)) (frees gl.2)) gl) THEN
  CONV_TAC (PRESIMP_CONV THENC
           TOP_DEPTH_CONV BETA_CONV THENC
           LAMBDA_ELIM_CONV THENC
           CONDS_CELIM_CONV THENC
           Meson.QUANT_BOOL_CONV) THEN
  REPEAT (GEN_TAC ORELSE DISCH_TAC) THEN
  REFUTE_THEN ASSUME_TAC THEN
  RULE_ASSUM_TAC (CONV_RULE (NNF_CONV THENC SKOLEM_CONV)) THEN
  REPEAT (FIRST_X_ASSUM CHOOSE_TAC) THEN
  ASM_FOL_TAC THEN
  (do Meson.SPLIT_TAC (← get).meson_split_limit) THEN
  RULE_ASSUM_TAC (CONV_RULE (PRENEX_CONV THENC WEAK_CNF_CONV)) THEN
  Meson.SPEC_ASSUMS_TAC THEN
  REPEAT (FIRST_X_ASSUM (Meson.CONJUNCTS_THEN' ASSUME_TAC)) THEN
  RULE_ASSUM_TAC (CONV_RULE (ASSOC_CONV DISJ_ASSOC)) THEN
  REPEAT (FIRST_X_ASSUM SUBST_VAR_TAC) THEN
  Meson.PURE_MESON_TAC min max step

/-! ### Common cases -/

def ASM_MESON_TAC : List (HolM Thm) → Tactic := GEN_MESON_TAC 0 50 1

def MESON_TAC (ths : List (HolM Thm)) : Tactic :=
  POP_ASSUM_LIST (fun _ => ALL_TAC) THEN ASM_MESON_TAC ths

/-! ### Also introduce a rule -/

def MESON (ths : List (HolM Thm)) (tm : HolM Term) : HolM Thm := do
  let ths ← runAll ths
  let tm ← tm
  let th ← TAC_PROOF (([], tm), MESON_TAC ths)
  let (asl, tm') := dest_thm th
  if !asl.isEmpty && !subset asl (unions (ths.map hyp)) then
    failwith "MESON: too many assumptions in result"
  else if tm' == tm then return th else
  withFailure "MESON: the wrong result" do EQ_MP (ALPHA tm' tm) th

hol_load loadMeson

end HOL
