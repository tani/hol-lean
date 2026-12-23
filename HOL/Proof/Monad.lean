import HOL.Proof.Compset
import HOL.Proof.ConvNet
import HOL.Proof.Hashtbl
import Std.Data.TreeMap
/-
The state of a HOL Light session and the monad in which everything runs.

HOL Light, by John Harrison and others (see its LICENSE), keeps its state in
references spread over `fusion.ml`, `printer.ml`, `preterm.ml`, `parser.ml` and
so on.  Here all of them are the fields of one structure `HolState`, and ML
functions with side effects or exceptions are functions into `HolM`.

`HolState` is pure data: it contains no functions, so that it can be stored in
`.olean` files.  Hence user parsers and printers cannot be installed in it.

The second half of the file has the parts of `lib.ml` that are needed.  Library
functions that cannot fail are pure; the others are in `HolM`, with the messages
of upstream.
-/
namespace HOL

/-- Theorems that a rule needs at every step, in an array, so that they need not be looked up
by name.  The theorem with the number `i` of the table `T` is `"T#i"` in proof objects. -/
structure ThmTable where
  /-- the theorems with their proof objects -/
  full : Array Thm
  /-- the theorems with references as proof objects -/
  ths : Array Thm
  deriving Inhabited

/-- How the constants for integers are written in a type -/
inductive IntSyntax where
  /-- numerals of type `num`, for those that are not negative -/
  | numeral
  /-- `&n` and `--(&n)` with the given functions `&` and `--` -/
  | embedded (amp neg : Term)
  deriving Inhabited

/-- A type that the solver for linear arithmetic of `SMT` deals with; see `extend_smt_arith` in
`HOL/Proof/Smt_arith.lean`.  The theorems are in the table `"SMT_ARITH <name>"`. -/
structure SmtArithType where
  /-- the name of the type -/
  name : String
  /-- the name of the conversion that takes literals over the type to the reals -/
  conv : String
  zero : Term
  /-- how to make a constant for an integer: nothing if the type is dense -/
  ints : Option IntSyntax
  deriving Inhabited

/-- What that solver knows: `syntax`, `types` and `specials` of upstream's `extend_smt_arith` -/
structure SmtArith where
  rels : List String := []
  bins : List String := []
  muls : List String := []
  pows : List String := []
  unops : List String := []
  types : List SmtArithType := []
  /-- functions given by cases, with 1 if they have the least value that their bounds allow,
  and 2 for the greatest -/
  specials : List (String × Nat) := []
  deriving Inhabited

/-- The results of functions of terms that the solver keeps during a call of `SMT` -/
structure SmtMemo where
  norm : TermMap Thm := {}
  apps : TermMap (List (Term × Term)) := {}
  bounds : TermMap (List Thm) := {}
  deriving Inhabited

/-- The `prefix`/`infix`/`binder` status and the other global references of upstream. -/
structure HolState where
  -- `fusion.ml`
  /-- the current theory -/
  theory : Theory := .initial
  /-- `axioms()`, newest first -/
  the_axioms : List Thm := []
  /-- `definitions()`, newest first -/
  the_definitions : List Thm := []
  -- `basics.ml`
  /-- `gcounter`, the number of the next `genvar` -/
  gcounter : Nat := 1
  -- `printer.ml`
  reswords : List String :=
    ["(", ")", "[", "]", "{", "}", ":", ";", ".", "|", "let", "in", "and", "if", "then",
     "else", "match", "with", "function", "->", "when", "//"]
  binder_list : List String := []
  prefix_list : List String := []
  /-- sorted by precedence, associativity and name; `parser.ml` declares `,` -/
  infix_list : List (String × Nat × String) := [(",", 14, "right")]
  the_interface : List (String × String × Ty) := []
  the_overload_skeletons : List (String × Ty) := []
  /-- Read letters and subscripts beyond ASCII, such as `α` and `₁`, as parts of identifiers.  Upstream does
  not; the state in `HOL/Library/Core.lean` does. -/
  unicode_identifiers : Bool := false
  reverse_interface_mapping : Bool := true
  unspaced_binops : List String := [",", "..", "$"]
  prebroken_binops : List String := ["==>"]
  print_unambiguous_comprehensions : Bool := false
  typify_universal_set : Bool := true
  print_all_thm : Bool := true
  /-- 0: never, 1: only with invented type variables, 2: always -/
  print_types_of_subterms : Nat := 1
  /-- the right margin (`Format.get_margin ()`) -/
  margin : Nat := 78
  -- `preterm.ml`
  ignore_constant_varstruct : Bool := true
  type_invention_warning : Bool := true
  type_invention_error : Bool := false
  the_implicit_types : List (String × Ty) := []
  the_type_abbreviations : List (String × Ty) := []
  /-- the hidden constants -/
  hcs : List String := []
  /-- the number of the next system type variable -/
  tyv_num : Nat := 0
  -- Stores of later files
  /-- Theorems that are ML toplevel values upstream, by name. -/
  theorems : Std.TreeMap String Thm := {}
  /-- Tables of lemmas, by name. -/
  thm_tables : Std.TreeMap String ThmTable := {}
  /-- `inductive_type_store` of `ind_types.ml`: for each type the number of its
  constructors, the induction theorem and the recursion theorem -/
  inductive_type_store : List (String × Nat × Thm × Thm) := []
  /-- `basic_rectype_net` of `ind_types.ml`: injectivity and distinctness of constructors.  The
  conversion number `i` in it belongs to the element `i` of `distinct_groups`. -/
  the_rectype_net : Net PGconv := empty_net
  /-- `constructors_distinct_net`: only the conversions -/
  the_distinct_net : Net PGconv := empty_net
  /-- the data of the conversions made by `constructors_distinct_convs` -/
  distinct_groups : Array DistinctGroup := #[]
  /-- the theorems these conversions have proved: for each group and each constructor, those
  about the other constructors -/
  distinct_rows : Std.TreeMap (Nat × Nat) (Array Thm) rowCmp := {}
  distinctness_store : List (String × Distinctness) := []
  /-- the distinctness theorems that have been asked for, by the number in `distinctness_store` -/
  distinctness_cache : List (Nat × Thm) := []
  injectivity_store : List (String × Thm) := []
  /-- `the_inductive_types`: the types made by `define_type`, by their specifications -/
  the_inductive_types : List (String × Thm × Thm) := []
  /-- the constructors for the theory solver `SMT_CONSTRUCTORS`, and the number of types they
  were collected from -/
  smt_constructors : Nat × List String := (0, [])
  /-- `basic_rewrites()` of `simp.ml` -/
  the_rewrites : List Thm := []
  /-- `basic_convs()` of `simp.ml`: names and patterns; see `BasicConvs` -/
  the_basic_convs : List (String × Term) := []
  /-- `basic_net()` of `simp.ml`, made from the previous two -/
  the_basic_net : Net PGconv := empty_net
  /-- `basic_congs()` of `simp.ml` -/
  the_congs : List Thm := []
  /-- the net of `basic_ss []`: the basic net with the basic congruences -/
  the_cong_net : Net PGconv := empty_net
  /-- the net of basic rewrites that `TAUT` was defined with (`class.ml`) -/
  the_taut_net : Net PGconv := empty_net
  /-- the number of the next metavariable of a proof search (`itab.ml`) -/
  next_metavar : Nat := 0
  /-- `monotonicity_theorems` of `ind_defs.ml` -/
  monotonicity_theorems : List Thm := []
  the_inductive_definitions : List (Thm × Thm × Thm) := []
  the_coinductive_definitions : List (Thm × Thm × Thm) := []
  /-- `the_type_definitions` of `class.ml`: names of the type and its bijections, the
  existence theorem and the resulting theorem -/
  the_type_definitions : List ((String × String × String) × Thm × Thm) := []
  /-- the nets of `GEN_REWRITE_CONV` etc. for fixed lists of theorems, which upstream makes
  once when a conversion is defined; see `freeze_net` in `simp.ml` -/
  the_nets : Std.TreeMap String (Net PGconv) := {}
  -- `meson.ml`
  /-- Use depth not inference bound. -/
  meson_depth : Bool := false
  /-- Use Plaisted's positive refinement. -/
  meson_prefine : Bool := true
  /-- Min size for d-and-c optimization cut-in. -/
  meson_dcutin : Nat := 1
  /-- Skew proof bias (one side is `<= n / skew`) -/
  meson_skew : Nat := 3
  /-- Use Brand transformation -/
  meson_brand : Bool := false
  /-- Limit of case splits before MESON proper -/
  meson_split_limit : Nat := 8
  /-- Old-style verbose MESON output -/
  meson_chatty : Bool := false
  /-- `Meson.inferences`: the number of inferences of the last search -/
  inferences : Nat := 0
  /-- If this is set, a search of MESON, METIS, leanCoP or nanoCoP fails after so many steps.  Upstream has no such
  limit; `hol_light` uses it to try several translations of a goal in turn. -/
  search_limit : Option Nat := none
  /-- whether a search has failed for this reason -/
  search_limited : Bool := false
  -- `firstorder.ml`
  /-- Controls output verbosity of the CoPs -/
  copverb : Bool := false
  -- `metis.ml`
  metisverb : Bool := false
  /-- `Metis.split_limit`: limit of case splits before Metis proper -/
  metis_split_limit : Nat := 0
  /-- `Useful.generator` of Metis: the number of the next new variable.  Like the next one,
  this counter is not reset between the calls of the prover, whose search depends on it. -/
  metis_generator : Nat := 0
  /-- the number of the next clause of Metis -/
  metis_clause_id : Nat := 0
  /-- `sat_max_conflicts` of `sat.ml`: the limit on conflicts in a search -/
  sat_max_conflicts : Nat := 200000
  /-- the numbers of variables, clauses, decisions and conflicts of the last search of
  `SAT_RULE`, and for `SMT` also those of checks, lemmas and terms -/
  sat_stats : List Nat := []
  -- `smt.ml`
  /-- report statistics for each call -/
  smt_verbose : Bool := false
  /-- report each clause that is added -/
  smt_trace : Bool := false
  /-- limit on clauses added, for `SMT` -/
  smt_max_instances : Nat := 20000
  /-- limit on chains of instances -/
  smt_depth : Nat := 5
  /-- limit on splits for integrality -/
  smt_max_branches : Nat := 30
  /-- number of those in this call -/
  smt_branches : Nat := 0
  /-- functions that theory solvers interpret -/
  smt_interpreted : List String := ["="]
  /-- those that are commutative -/
  smt_commutative : List String := ["="]
  /-- names of the functions that recognize the constants of types; see `BasicConvs` -/
  smt_values : List String := []
  smt_simp_net : Net PGconv := empty_net
  smt_simp_heads : List String := []
  smt_simp_ops : List String := []
  smt_lemmas : List SmtQuant := []
  /-- the index beyond those of all variables of the lemmas -/
  smt_lemma_index : Nat := 1
  /-- names of the theory solvers; see `BasicConvs` -/
  smt_theories : List String := []
  smt_arith : SmtArith := {}
  smt_memo : SmtMemo := {}
  -- `compute.ml`
  /-- the global set of rewrites for `EVAL_CONV` -/
  the_compset : Compute.Compset := {}
  /-- other such sets, by name -/
  compsets : List (String × Compute.Compset) := []
  /-- report the rewrites for the constants with these names -/
  compute_monitoring : Option (List String) := none
  /-- use no rewrites for the constants with these names -/
  compute_stoppers : Option (List String) := none
  /-- `the_definitions` of `pair.ml`, for the check of benignity in `new_definition` -/
  the_pair_definitions : List Thm := []
  /-- `projection_cache` of `GEN_BETA_CONV` -/
  projection_cache : List (String × List Thm) := []
  /-- `the_specifications` of `nums.ml` -/
  the_specifications : List ((List String × Thm) × Thm) := []
  /-- `the_recursive_definitions` of `recursion.ml` -/
  the_recursive_definitions : List Thm := []
  /-- whether `remark` prints; upstream it does by default -/
  verbose : Bool := false
  /-- warnings and remarks that upstream prints, newest first -/
  messages : List String := []
  /-- the goal at which the last tactic failed, for error messages (`HOL/Frontend`) -/
  failed_goal : Option (List (String × Thm) × Term) := none
  deriving Inhabited

/-- Computations with the state of HOL Light that may fail (`Failure s`).  As in
ML, changes of the state are not undone when an exception is caught. -/
abbrev HolM := EStateM String HolState

/-- Run a computation from the given state, keeping only the value. -/
def HolM.eval {α : Type} (x : HolM α) (s : HolState := {}) : Except String α :=
  match x.run s with
  | .ok a _ => .ok a
  | .error e _ => .error e

/-- Run a computation from the given state, keeping only the new state. -/
def HolM.exec {α : Type} (x : HolM α) (s : HolState := {}) : Except String HolState :=
  match x.run s with
  | .ok _ s => .ok s
  | .error e _ => .error e

/-- `failwith` -/
@[inline] def failwith {α : Type} (s : String) : HolM α := throw s
/-- `fail` -/
@[inline] def fail {α : Type} : HolM α := throw ""

/-- Kernel functions report failures with `Except`. -/
@[inline] def ofExcept {α : Type} : Except String α → HolM α
  | .ok a => pure a
  | .error e => throw e

instance : MonadLift (Except String) HolM := ⟨ofExcept⟩

/-- `can f x` is written `can (f x)`. -/
@[inline] def can {α : Type} (x : HolM α) : HolM Bool :=
  tryCatch (x *> pure true) fun _ => pure false

/-- `x` if it succeeds. -/
@[inline] def attempt? {α : Type} (x : HolM α) : HolM (Option α) :=
  tryCatch (some <$> x) fun _ => pure none

/-- `try x with Failure _ -> failwith s` -/
@[inline] def withFailure {α : Type} (s : String) (x : HolM α) : HolM α :=
  tryCatch x fun _ => throw s

/-- `Option` to `HolM`, with an error message for `none`. -/
@[inline] def getOrFail {α : Type} (s : String) : Option α → HolM α
  | some a => pure a
  | none => throw s

/-- Print a message (upstream: on standard output), here into the state. -/
def report (s : String) : HolM Unit := modify fun st => { st with messages := s :: st.messages }
/-- `remark` -/
def remark (s : String) : HolM Unit := do if (← get).verbose then report s
/-- `warn` -/
def warn (cond : Bool) (s : String) : HolM Unit := if cond then report ("Warning: " ++ s) else pure ()

/-! ### `lib.ml`: combinators and lists -/

section Lib
variable {α β γ δ : Type}

@[inline] def I (x : α) : α := x
@[inline] def K (x : α) (_ : β) : α := x
@[inline] def C (f : α → β → γ) (x : β) (y : α) : γ := f y x
@[inline] def W (f : α → α → β) (x : α) : β := f x x

/-- `check` -/
def check (p : α → Bool) (x : α) : HolM α := if p x then pure x else failwith "check"

def hd : List α → HolM α
  | [] => failwith "hd"
  | a :: _ => pure a
def tl : List α → HolM (List α)
  | [] => failwith "tl"
  | _ :: l => pure l
def last (l : List α) : HolM α := getOrFail "last" l.getLast?
def butlast : List α → HolM (List α)
  | [] => failwith "butlast"
  | l => pure l.dropLast
/-- `el n l`, counting from 0 -/
def el (n : Nat) (l : List α) : HolM α :=
  getOrFail (if n = l.length then "hd" else "tl") l[n]?

/-- `itlist f [x1; ...; xn] b = f x1 (... (f xn b))`; see also `List.foldrM` -/
def itlist (f : α → β → β) (l : List α) (b : β) : β := l.foldr f b
/-- `rev_itlist f [x1; ...; xn] b = f xn (... (f x1 b))` -/
def rev_itlist (f : α → β → β) (l : List α) (b : β) : β := l.foldl (fun b a => f a b) b
/-- `itlist` for functions with effects; the last element is processed first. -/
def itlistM (f : α → β → HolM β) (l : List α) (b : β) : HolM β := l.foldrM f b
def rev_itlistM (f : α → β → HolM β) (l : List α) (b : β) : HolM β :=
  l.foldlM (fun b a => f a b) b
/-- `end_itlist f [x1; ...; xn] = f x1 (... (f x(n-1) xn))` -/
def end_itlistM (f : α → α → HolM α) : List α → HolM α
  | [] => failwith "end_itlist"
  | [x] => pure x
  | x :: l => do f x (← end_itlistM f l)
def end_itlist (f : α → α → α) (l : List α) : HolM α := end_itlistM (fun a b => pure (f a b)) l
def itlist2M (f : α → β → γ → HolM γ) : List α → List β → γ → HolM γ
  | [], [], b => pure b
  | x :: l, y :: m, b => do f x y (← itlist2M f l m b)
  | _, _, _ => failwith "itlist2"
def rev_itlist2M (f : α → β → γ → HolM γ) : List α → List β → γ → HolM γ
  | [], [], b => pure b
  | x :: l, y :: m, b => do rev_itlist2M f l m (← f x y b)
  | _, _, _ => failwith "rev_itlist2"
def map2M (f : α → β → HolM γ) : List α → List β → HolM (List γ)
  | [], [] => pure []
  | x :: l, y :: m => do
    let z ← f x y
    return z :: (← map2M f l m)
  | _, _ => failwith "map2: length mismatch"
def map2 (f : α → β → γ) (l : List α) (m : List β) : HolM (List γ) :=
  map2M (fun a b => pure (f a b)) l m
def zip (l : List α) (m : List β) : HolM (List (α × β)) := map2 Prod.mk l m <|> failwith "zip"
/-- `shareout` -/
def shareout : List (List α) → List β → HolM (List (List β))
  | [], _ => pure []
  | p :: pat, l => do
    if l.length < p.length then failwith "chop_list" else
    return l.take p.length :: (← shareout pat (l.drop p.length))

/-- `chop_list` -/
def chop_list (n : Nat) (l : List α) : HolM (List α × List α) :=
  if n ≤ l.length then pure (l.take n, l.drop n) else failwith "chop_list"

/-- Iterate a destructor on the right component. -/
partial def splitlist (dest : β → HolM (α × β)) (x : β) : HolM (List α × β) := do
  match ← attempt? (dest x) with
  | none => return ([], x)
  | some (l, r) =>
    let (ls, res) ← splitlist dest r
    return (l :: ls, res)
/-- Iterate a destructor on the left component. -/
partial def rev_splitlist (dest : β → HolM (β × α)) (x : β) : HolM (β × List α) := go [] x
where
  go (ls : List α) (x : β) : HolM (β × List α) := do
    match ← attempt? (dest x) with
    | none => return (x, ls)
    | some (l, r) => go (r :: ls) l
/-- Iterate a destructor on both components. -/
partial def striplist (dest : α → HolM (α × α)) (x : α) : HolM (List α) := strip x []
where
  strip (x : α) (acc : List α) : HolM (List α) := do
    match ← attempt? (dest x) with
    | none => return x :: acc
    | some (l, r) => strip l (← strip r acc)
/-- Apply a destructor as many times as there are elements in the list. -/
def nsplit (dest : β → HolM (α × β)) : List γ → β → HolM (List α × β)
  | [], x => pure ([], x)
  | _ :: c, x => do
    let (l, r) ← dest x
    let (ll, y) ← nsplit dest c r
    return (l :: ll, y)

/-- `funpow` -/
def funpowM : Nat → (α → HolM α) → α → HolM α
  | 0, _, x => pure x
  | n+1, f, x => do funpowM n f (← f x)
/-- Apply a function until it fails. -/
partial def repeatM (f : α → HolM α) (x : α) : HolM α := do
  match ← attempt? (f x) with
  | none => return x
  | some y => repeatM f y

/-- The results of the applications that succeed. -/
def mapfilter (f : α → HolM β) (l : List α) : HolM (List β) :=
  l.foldrM (init := []) fun a acc => do
    match ← attempt? (f a) with
    | none => return acc
    | some b => return b :: acc
def find (p : α → Bool) (l : List α) : HolM α := getOrFail "find" (l.find? p)
def findM (p : α → HolM Bool) : List α → HolM α
  | [] => failwith "find"
  | a :: l => do if ← p a then return a else findM p l
/-- The first successful application. -/
def tryfind (f : α → HolM β) : List α → HolM β
  | [] => failwith "tryfind"
  | a :: l => tryCatch (f a) fun _ => tryfind f l
/-- Remove the first element with the property. -/
def remove (p : α → Bool) : List α → HolM (α × List α)
  | [] => failwith "remove"
  | a :: l => do
    if p a then return (a, l) else
    let (y, n) ← remove p l
    return (y, a :: n)
/-- `sort cmp l`, for a reflexive (`≤`) or an irreflexive (`<`) comparison: the first
element stands before those it is related to. -/
partial def sort (cmp : α → α → Bool) : List α → List α
  | [] => []
  | piv :: rest =>
    let (r, l) := rest.partition (cmp piv)
    sort cmp l ++ piv :: sort cmp r
/-- `setify` with an explicit comparison: sort and remove duplicates. -/
def setify (cmp : α → α → Ordering) (l : List α) : List α :=
  uniq (sort (fun x y => cmp x y != .gt) l)
where
  uniq : List α → List α
    | x :: y :: l => if cmp x y == .eq then uniq (y :: l) else x :: uniq (y :: l)
    | l => l

variable [BEq α]

/-- `index x l`, counting from 0 -/
def index (x : α) (l : List α) : HolM Nat := getOrFail "index" (l.findIdx? (· == x))
def mem (x : α) (l : List α) : Bool := l.elem x
def insert (x : α) (l : List α) : List α := if mem x l then l else x :: l
def union (l₁ l₂ : List α) : List α := itlist insert l₁ l₂
def unions (l : List (List α)) : List α := itlist union l []
def intersect (l₁ l₂ : List α) : List α := l₁.filter fun x => mem x l₂
def subtract (l₁ l₂ : List α) : List α := l₁.filter fun x => !mem x l₂
def subset (l₁ l₂ : List α) : Bool := l₁.all fun x => mem x l₂
def set_eq (l₁ l₂ : List α) : Bool := subset l₁ l₂ && subset l₂ l₁

def assoc? (a : α) (l : List (α × β)) : Option β := l.lookup a
def rev_assoc? (a : α) : List (β × α) → Option β
  | [] => none
  | (x, y) :: t => if y == a then some x else rev_assoc? a t
/-- `assoc`; upstream it fails with the message of `find`. -/
def assoc (a : α) (l : List (α × β)) : HolM β := getOrFail "find" (assoc? a l)
def rev_assoc (a : α) (l : List (β × α)) : HolM β := getOrFail "find" (rev_assoc? a l)
def assocd (a : α) (l : List (α × β)) (d : β) : β := (assoc? a l).getD d
def rev_assocd (a : α) (l : List (β × α)) (d : β) : β := (rev_assoc? a l).getD d

end Lib

/-- `num_of_string`: decimal, or hexadecimal `0x...`, or binary `0b...`. -/
def num_of_string (s : String) : Option Nat :=
  let val (b : Nat) (c : Char) : Option Nat :=
    let v? := if c.isDigit then some (c.toNat - 48)
      else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
      else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55) else none
    v?.bind fun v => if v < b then some v else none
  let go (b : Nat) (l : List Char) : Option Nat :=
    if l.isEmpty then none else l.foldlM (init := 0) fun n c => (b * n + ·) <$> val b c
  match s.toList with
  | '0' :: 'x' :: l => go 16 l
  | '0' :: 'b' :: l => go 2 l
  | l => go 10 l

/-! ### The theorem store -/

/-- The theorem that a proof object refers to by the given name. -/
def HolState.stored? (st : HolState) (name : String) : Option Thm :=
  match st.theorems[name]? with
  | some th => some th
  | none => match name.splitOn "#" with
    | [t, i] => do (← st.thm_tables[t]?).full[← i.toNat?]?
    | _ => none

/-- Store an array of lemmas; see `ThmTable`. -/
def save_table (name : String) (ths : Array Thm) : HolM Unit :=
  modify fun st => { st with thm_tables := st.thm_tables.insert name {
    full := ths, ths := ths.mapIdx fun i th => th.store s!"{name}#{i}" } }

/-- The lemmas stored by `save_table`.  They may belong to an earlier theory. -/
def thm_table (name : String) : HolM (Array Thm) := do
  match (← get).thm_tables[name]? with
  | some t => return t.ths
  | none => failwith s!"there is no table {name}"

/-- Fetch a theorem that is an ML toplevel value upstream: `thm "AND_DEF"`.  It is
returned as a theorem of the current theory, and its proof object is only the
reference `.stored "AND_DEF"`; the full one is in the state. -/
def thm (name : String) : HolM Thm := do
  let st ← get
  match st.theorems[name]? with
  | some th => (th.store name).lift st.theory
  | none => failwith s!"thm: there is no theorem {name}"

/-- `let name = th;;` at toplevel.  As there, a name can be used again. -/
def save_thm (name : String) (th : Thm) : HolM Unit :=
  modify fun st => { st with theorems := st.theorems.insert name th }

/-- `let name = prove ...;;` at toplevel. -/
def define_thm (name : String) (th : HolM Thm) : HolM Unit := do
  let th ← tryCatch th fun e => failwith s!"{name}: {e}"
  save_thm name th

/-- `let name1,name2 = ...;;` at toplevel. -/
def define_thm2 (name1 name2 : String) (ths : HolM (Thm × Thm)) : HolM Unit := do
  let (th1, th2) ← tryCatch ths fun e => failwith s!"{name1}: {e}"
  save_thm name1 th1
  save_thm name2 th2

/-- `let name1,name2,name3 = ...;;` at toplevel. -/
def define_thm3 (name1 name2 name3 : String) (ths : HolM (Thm × Thm × Thm)) : HolM Unit := do
  let (th1, th2, th3) ← tryCatch ths fun e => failwith s!"{name1}: {e}"
  save_thm name1 th1
  save_thm name2 th2
  save_thm name3 th3

end HOL
