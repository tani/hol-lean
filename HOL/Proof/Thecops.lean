import HOL.Proof.Metis
/-
Proof-producing HOL Light implementations of leanCoP and nanoCoP.  This is `thecops.ml` of
HOL Light (copyright Michael Faerber 2018, Cezary Kaliszyk 2014; distributed under the same
license as HOL Light).

The modules of upstream are namespaces here.  The search makes the same inferences in the same
order as upstream.  It runs in the monad `M` with the array of the substitution as state.  With
`copverb` it makes the same messages as upstream; they are reported after the search, or when it
fails.  The assertions of upstream are failures with the message "assertion".
-/
namespace HOL
open Drule (new_definition)
attribute [local instance 10000] Ty.fastEq Term.fastEq
open Meson (Codes)

/-! ### hashek.ml -/

hol_thm Hashek.hashek_def := new_definition hol!`hashek = T`
hol_thm Hashek.hashek_thm := prove (hol!`hashek`, SIMP_TAC [Hashek.hashek_def])
hol_thm Hashek.hashek_prop :=
  prove (hol!`((x /\ hashek) ==> (y /\ hashek)) ==> (x ==> y)`, SIMP_TAC [Hashek.hashek_def])
hol_thm Hashek.hashek_eq := prove (hol!`~ hashek <=> F`, SIMP_TAC [Hashek.hashek_def])
hol_thm Hashek.not_imp_F := TAUT hol!`!t. (~t ==> F <=> t)`

/-- `assert` -/
def cop_assert (b : Bool) : HolM Unit := unless b do failwith "assertion"

namespace Hashek

def hashek_tm : Term := .const "hashek" .bool

def MARK_CONCL (label : String) : Tactic :=
  USE_THEN label (fun th => do UNDISCH_TAC (pure (concl (← th)))) THEN
  (return fun g => do
    cop_assert (is_imp g.2)
    -- the first part of the implication *may* be a negation, but does not necessarily have to be
    cop_assert ((← dest_imp g.2).2 == .const "F" .bool)
    (← ALL_TAC) g) THEN
  REWRITE_TAC [not_imp_F] THEN
  POP_ASSUM_LIST (fun l =>
    ASSUME_TAC (if l.isEmpty then TRUTH else do end_itlistM (fun a b => CONJ a b) (← runAll l))) THEN
  (return fun g => do
    cop_assert (g.1.length == 1)
    (← ALL_TAC) g) THEN
  (return fun gl => do (← MAP_EVERY (fun p => UNDISCH_TAC (concl p.2)) gl.1) gl) THEN
  MATCH_MP_TAC hashek_prop THEN
  DISCH_THEN (fun th => do EVERY ((← CONJUNCTS th).map fun th => ASSUME_TAC (pure th))) THEN
  REFUTE_THEN ASSUME_TAC

def MARK_ASSUMS : Tactic := RULE_ASSUM_TAC (DISCH (pure hashek_tm))

end Hashek

/-! ### The monad of the search -/

namespace Cop

/-- The exceptions of the search -/
inductive Exn where
  | Unify
  | Failure (s : String)

/-- The array of a substitution (`Substarray`), which grows on demand, the variables that are
bound, and the messages. -/
structure Store where
  /-- the number of elements that the array has upstream -/
  size : Nat := 0
  suba : Array (Option FolTerm) := #[]
  /-- the bound variables, the last one at the end -/
  env : Array Nat := #[]
  out : Array String := #[]
  /-- the steps that are left, if they are limited, see `HolState.search_limit` -/
  steps : Option Nat := none

abbrev M := EStateM Exn Store

def failure' {α : Type} (s : String) : M α := throw (.Failure s)

/-- Count a step of the search. -/
@[inline] def step : M Unit := fun s =>
  match s.steps with
  | none => .ok () s
  | some 0 => .error (.Failure "too many steps") s
  | some (n + 1) => .ok () { s with steps := some n }

/-- `try Some x with Unify -> None` -/
@[inline] def try_unify {α : Type} (x : M α) : M (Option α) := fun s =>
  match x s with
  | .ok a s => .ok (some a) s
  | .error .Unify s => .ok none s
  | .error e s => .error e s

/-- What the messages need -/
structure Ctx where
  st : HolState
  codes : Codes

/-- A message, if `copverb` is set -/
@[inline] def Ctx.say (c : Ctx) (msg : Unit → M String) : M Unit := do
  if c.st.copverb then
    let s ← msg ()
    modify fun st => { st with out := st.out.push s }

/-- Run a search and report its messages. -/
def run {α : Type} (x : M α) : HolM (α × Store) := do
  let messages (s : Store) : HolM Unit := s.out.forM report
  match x { steps := (← get).search_limit } with
  | .ok a s => messages s; return (a, { s with out := #[] })
  | .error e s =>
    messages s
    if s.steps == some 0 then modify fun st => { st with search_limited := true }
    match e with
    | .Unify => failwith "Unify"
    | .Failure s => failwith s

end Cop

/-! ### strom.ml

Lazy lists.  A stream of upstream is a function that returns the next element at each call;
here it returns also the rest.  The exception `End_of_strom` is `none`. -/

inductive Strom (α : Type) where
  | mk (pull : Cop.Store → EStateM.Result Cop.Exn Cop.Store (Option (α × Strom α)))

namespace Strom
open Cop (M)
variable {α β : Type}

@[inline] def next_opt : Strom α → M (Option (α × Strom α))
  | mk pull => pull
@[inline] def ofM (x : M (Option (α × Strom α))) : Strom α := mk x

def nil : Strom α := ofM (return none)
instance : Inhabited (Strom α) := ⟨nil⟩

def cons (x : α) (l : Strom α) : Strom α := ofM (return some (x, l))

partial def append (xs ys : Strom α) : Strom α := ofM do
  match ← xs.next_opt with
  | some (x, xs) => return some (x, append xs ys)
  | none => ys.next_opt

def of_list : List α → Strom α
  | [] => nil
  | x :: xs => ofM fun s => .ok (some (x, of_list xs)) s

partial def to_list (l : Strom α) : M (List α) := do
  match ← l.next_opt with
  | some (x, l) => return x :: (← to_list l)
  | none => return []

partial def iter (f : α → M Unit) (l : Strom α) : M Unit := do
  match ← l.next_opt with
  | some (x, l) => f x; iter f l
  | none => return ()

partial def map (f : α → M β) (l : Strom α) : Strom β := ofM do
  match ← l.next_opt with
  | some (x, l) => return some (← f x, map f l)
  | none => return none

partial def mapi (f : Nat → α → M β) (l : Strom α) (i : Nat := 0) : Strom β := ofM do
  match ← l.next_opt with
  | some (x, l) => return some (← f i x, mapi f l (i + 1))
  | none => return none

def take : Nat → Strom α → Strom α
  | 0, _ => nil
  | n + 1, l => ofM do
    match ← l.next_opt with
    | some (x, l) => return some (x, take n l)
    | none => return none

partial def take_while (p : α → M Bool) (l : Strom α) : Strom α := ofM do
  match ← l.next_opt with
  | some (x, l) => if ← p x then return some (x, take_while p l) else return none
  | none => return none

partial def filter_map (f : α → M (Option β)) (l : Strom α) : Strom β := ofM (go l)
where
  go (l : Strom α) : M (Option (β × Strom β)) := do
    match ← l.next_opt with
    | some (x, l) => match ← f x with
      | some y => return some (y, ofM (go l))
      | none => go l
    | none => return none

def filter (p : α → M Bool) : Strom α → Strom α :=
  filter_map fun x => return if ← p x then some x else none

partial def concat_map (f : α → M (Strom β)) (l : Strom α) : Strom β := ofM (go nil l)
where
  go (last : Strom β) (l : Strom α) : M (Option (β × Strom β)) := do
    match ← last.next_opt with
    | some (y, last) => return some (y, ofM (go last l))
    | none => match ← l.next_opt with
      | some (x, l) => go (← f x) l
      | none => return none

def concat (ls : Strom (Strom α)) : Strom α := concat_map (fun l => return l) ls

/-- The stream is made when its first element is needed. -/
def cache (f : Unit → M (Strom α)) : Strom α := ofM do (← f ()).next_opt

/-- The first element of `xs`, or `ys` if there is none -/
def cut (xs ys : Strom α) : Strom α := ofM do
  match ← xs.next_opt with
  | some (x, _) => return some (x, nil)
  | none => ys.next_opt

partial def integers_from (n : Nat) : Strom Nat := ofM fun s => .ok (some (n, integers_from (n + 1))) s

end Strom

/-! ### term.ml -/

namespace Fol_term

def var (v : Nat) : FolTerm := .fvar v

def negate_lit : FolAtom → FolAtom
  | (i, l) => (-i, l)

partial def term_max_var (acc : Int) : FolTerm → Int
  | .fvar x => max acc x
  | .fnapp _ l => l.foldl term_max_var acc
def lit_max_var (acc : Int) (a : FolAtom) : Int := a.2.foldl term_max_var acc

partial def map_term_vars (f : Nat → FolTerm) : FolTerm → FolTerm
  | .fvar v => f v
  | .fnapp p t => .fnapp p (t.map (map_term_vars f))
def map_lit_vars (f : Nat → FolTerm) : FolAtom → FolAtom
  | (p, a) => (p, a.map (map_term_vars f))

def map_term {α : Type} (fv : Nat → α) (fa : Nat × List FolTerm → α) : FolTerm → α
  | .fvar v => fv v
  | .fnapp p a => fa (p, a)

partial def term_ground (t : FolTerm) : Bool := map_term (fun _ => false) (fun p => p.2.all term_ground) t
def lit_ground (a : FolAtom) : Bool := a.2.all term_ground

end Fol_term

/-! ### print.ml

The printers have no argument for the formatter. -/

namespace Print
open Printer (PP str brk space opn cls)
variable {α : Type}

def pp_interleave (sep : PP Unit) (fn : α → PP Unit) : List α → PP Unit
  | x :: xs@(_ :: _) => do fn x; sep; pp_interleave sep fn xs
  | [x] => fn x
  | [] => return

def pp_iter (sep : String) : (α → PP Unit) → List α → PP Unit := pp_interleave (str sep)

def pp_iter_sp (sep : String) : (α → PP Unit) → List α → PP Unit :=
  pp_interleave (do str " "; str sep; space)

def pp_enclose (start stop : String) (fn : α → PP Unit) (x : α) : PP Unit := do
  str start; fn x; str stop

def pp_enclose_cut (start stop : String) (fn : α → PP Unit) : α → PP Unit :=
  pp_enclose start stop fun x => do fn x; brk 0 0

def pp_enum (sep start stop : String) (fn : α → PP Unit) : List α → PP Unit :=
  pp_enclose start stop (pp_iter sep fn)

def pp_with_box (i : Int) (fn : α → PP Unit) (x : α) : PP Unit := do
  opn .box i; fn x; cls

def pp_print_null (_ : α) : PP Unit := return

def pp_print_var (i : Nat) : PP Unit := do
  str (String.singleton (Char.ofNat (65 + i % 26)))
  if i > 25 then str (toString (i / 26))

/-- The constant with the given code; all codes in shadow terms belong to constants. -/
def pp_print_const (codes : Codes) (i : Nat) : PP Unit :=
  Printer.print_term 0 (codes.consts.getD i (.const "F" .bool))

partial def pp_print_fterm (codes : Codes) : FolTerm → PP Unit
  | .fvar i => pp_print_var i
  | .fnapp i l => do
    pp_print_const codes i
    unless l.isEmpty do pp_enum "," "(" ")" (pp_print_fterm codes) l

def pp_print_lit (codes : Codes) : FolAtom → PP Unit
  | (i, l) => do
    if i < 0 then str "~"
    pp_print_const codes i.natAbs
    unless l.isEmpty do pp_enum "," "(" ")" (pp_print_fterm codes) l

def string_of_fterm (c : Cop.Ctx) (t : FolTerm) : String := Printer.run c.st (pp_print_fterm c.codes t)
def string_of_lit (c : Cop.Ctx) (l : FolAtom) : String := Printer.run c.st (pp_print_lit c.codes l)
def string_of_lits (c : Cop.Ctx) (l : List FolAtom) : String :=
  Printer.run c.st (pp_iter ", " (pp_print_lit c.codes) l)

end Print

/-! ### database.ml -/

namespace Database

/-- The other literals of a clause, for a literal with the arguments `args` -/
structure contrapositive where
  args : List FolTerm
  rest : List FolAtom
  /-- the number of variables -/
  vars : Nat
  tag : Int × Thm

def clause_max_var (cl : List FolAtom) : Nat := (1 + cl.foldl Fol_term.lit_max_var (-1)).toNat

def mapentry (r : MesonRule) : contrapositive :=
  ⟨r.conc.2, r.hyps, clause_max_var (r.conc :: r.hyps), r.tag⟩

/-- for every predicate, store list of possible contrapositives -/
abbrev Db := Std.TreeMap Int (List contrapositive)

def axioms2db (ths : List Thm) : Mapping.MapM Db := do
  return (← Mapping.fol_of_hol_clauses ths).foldl (fun db (p, l) => db.insert (-p) (l.map mapentry)) {}

def db_entries (db : Db) (lit : FolAtom) : List contrapositive := db.getD lit.1 []

end Database

/-! ### substitution.ml

`Substlist` has substitutions as lists, `Substarray` as an array in the state of the search. -/

partial def offset_term (off : Nat) : FolTerm → FolTerm
  | .fvar v => .fvar (v + off)
  | .fnapp f a => .fnapp f (a.map (offset_term off))

def offset_lit (off : Nat) : FolAtom → FolAtom
  | (p, pa) => (p, pa.map (offset_term off))

section
variable {α β γ : Type} {m : Type → Type} [Monad m]

/-- `List.fold_left2`; `err` is its failure if the lists have different lengths. -/
@[specialize] def fold_left2 (err : m γ) (f : γ → α → β → m γ) (a : γ) : List α → List β → m γ
  | [], [] => return a
  | x :: l, y :: k => do fold_left2 err f (← f a x y) l k
  | _, _ => err

/-- `List.for_all2` -/
@[specialize] def for_all2 (err : m Bool) (f : α → β → m Bool) : List α → List β → m Bool
  | [], [] => return true
  | x :: l, y :: k => do if ← f x y then for_all2 err f l k else return false
  | _, _ => err
end

namespace Substlist
open Cop (Exn)

abbrev t := List (Nat × FolTerm)
abbrev E := Except Exn

partial def istriv (sub : t) (x : Nat) : FolTerm → E Bool
  | .fvar y =>
    if y == x then return true else
    match sub.lookup y with
    | some t => istriv sub x t
    | none => return false
  | .fnapp _ a => do if ← a.anyM (istriv sub x) then throw .Unify else return false

def add_subst (sub : t) (x : Nat) (t : FolTerm) : E Substlist.t := do
  return if ← istriv sub x t then sub else (x, t) :: sub

private def err {α : Type} : E α := throw (.Failure "List.fold_left2")

partial def unify_tm (sub : t) (tm1 tm2 : FolTerm) : E t :=
  match tm1, tm2 with
  | .fnapp f fargs, .fnapp g gargs =>
    if f ≠ g then throw .Unify else fold_left2 err unify_tm sub fargs gargs
  | tm, .fvar x | .fvar x, tm =>
    match sub.lookup x with
    | some t => unify_tm sub tm t
    | none => add_subst sub x tm
def unify_tms (sub : t) : List FolTerm → List FolTerm → E t := fold_left2 err unify_tm sub

def unify_lit (env : t) (a b : FolAtom) : E t :=
  if a.1 ≠ b.1 then throw .Unify else unify_tms env a.2 b.2

/-- Unification with renaming of the second argument -/
partial def unify_tm_off (off : Nat) (sub : t) (t1 t2 : FolTerm) : E t :=
  match t1, t2 with
  | .fnapp f fargs, .fnapp g gargs =>
    if f ≠ g then throw .Unify else fold_left2 err (unify_tm_off off) sub fargs gargs
  | _, .fvar x =>
    let x := x + off
    match sub.lookup x with
    | some t => unify_tm_off 0 sub t1 t
    | none => add_subst sub x t1
  | .fvar x, _ =>
    match sub.lookup x with
    | some t => unify_tm_off off sub t t2
    | none => add_subst sub x (offset_term off t2)
def unify_tms_off (off : Nat) (sub : t) : List FolTerm → List FolTerm → E t :=
  fold_left2 err (unify_tm_off off) sub

partial def eq_var_tm (sub : t) (x : Nat) : FolTerm → Bool
  | .fvar y => y == x || match sub.lookup y with
    | some t => eq_var_tm sub x t
    | none => false
  | .fnapp .. => false

partial def eq_term (sub : t) (tm1 tm2 : FolTerm) : E Bool :=
  match tm1, tm2 with
  | .fnapp f fa, .fnapp g ga =>
    if f == g then for_all2 (throw (.Failure "List.for_all2")) (eq_term sub) fa ga else return false
  | _, .fvar x => match sub.lookup x with
    | some t => eq_term sub tm1 t
    | none => return eq_var_tm sub x tm1
  | .fvar x, _ => match sub.lookup x with
    | some t => eq_term sub t tm2
    | none => return eq_var_tm sub x tm2
def eq_terms (sub : t) : List FolTerm → List FolTerm → E Bool :=
  for_all2 (throw (.Failure "List.for_all2")) (eq_term sub)

def eq_lit (sub : t) (a b : FolAtom) : E Bool :=
  if a.1 == b.1 then eq_terms sub a.2 b.2 else return false

partial def inst_tm (sub : t) : FolTerm → FolTerm
  | .fvar v => match sub.lookup v with
    | some t => inst_tm sub t
    | none => .fvar v
  | .fnapp f args => .fnapp f (args.map (inst_tm sub))
def inst_lit (sub : t) : FolAtom → FolAtom
  | (p, l) => (p, l.map (inst_tm sub))

partial def ground_tm (sub : t) : FolTerm → Bool
  | .fvar v => match sub.lookup v with
    | some t => ground_tm sub t
    | none => false
  | .fnapp _ args => args.all (ground_tm sub)
def ground_lit (sub : t) (a : FolAtom) : Bool := a.2.all (ground_tm sub)

def empty (_ : Nat) : t := []
def to_list (sub : t) : List (Nat × FolTerm) := sub

end Substlist

namespace Substarray
open Cop (M Store failure')

/-- A substitution is the number of the variables bound in the state of the search (upstream:
the list of them, which is a tail of the present one).  Substitutions that are longer than the
one in use are not used again. -/
abbrev t := Nat

/-- `suba.(x)` -/
@[inline] def lookup (x : Nat) : M (Option FolTerm) := fun s =>
  if h : x < s.suba.size then .ok s.suba[x] s
  else if x < s.size then .ok none s
  else .error (.Failure "index out of bounds") s

partial def restore_subst (sub : t) : M Unit := fun s =>
  if s.env.size == sub then .ok () s
  else if s.env.size < sub then .error (.Failure "restore_subst") s
  else
    let ⟨size, suba, env, out, steps⟩ := s
    let x := env.back!
    restore_subst sub ⟨size, suba.set! x none, env.pop, out, steps⟩

partial def istriv (x : Nat) : FolTerm → M Bool
  | .fvar y => do
    if y == x then return true else
    match ← lookup y with
    | some t => istriv x t
    | none => return false
  | .fnapp _ a => do if ← a.anyM (istriv x) then throw .Unify else return false

def bind (x : Nat) (tm : FolTerm) : M Unit := modify fun ⟨size, suba, env, out, steps⟩ =>
  let suba := if x < suba.size then suba else suba ++ Array.replicate (x + 1 - suba.size) none
  ⟨size, suba.set! x (some tm), env.push x, out, steps⟩

def add_subst (x : Nat) (tm : FolTerm) : M Unit := do
  unless ← istriv x tm do bind x tm

private def err {α : Type} : M α := failure' "List.fold_left2"

partial def unify_tm (tm1 tm2 : FolTerm) : M Unit := do
  match tm1, tm2 with
  | .fnapp f fargs, .fnapp g gargs =>
    if f ≠ g then throw .Unify else fold_left2 err (fun _ => unify_tm) () fargs gargs
  | tm, .fvar x | .fvar x, tm =>
    match ← lookup x with
    | some t => unify_tm tm t
    | none => add_subst x tm

/-- The present substitution -/
def current : M t := return (← get).env.size

def unify_tms (sub : t) (l1 l2 : List FolTerm) : M t := do
  restore_subst sub
  fold_left2 err (fun _ => unify_tm) () l1 l2
  current

def unify_lit (env : t) (a b : FolAtom) : M t :=
  if a.1 ≠ b.1 then throw .Unify else unify_tms env a.2 b.2

def offset_vars : Nat → FolTerm → FolTerm := offset_term

/-- Unification with renaming of the second argument -/
partial def unify_tm_off (off : Nat) (t1 t2 : FolTerm) : M Unit := do
  match t1, t2 with
  | .fnapp f fargs, .fnapp g gargs =>
    if f ≠ g then throw .Unify else fold_left2 err (fun _ => unify_tm_off off) () fargs gargs
  | _, .fvar x =>
    let x := x + off
    match ← lookup x with
    | some t => unify_tm_off 0 t1 t
    | none => add_subst x t1
  | .fvar x, _ =>
    match ← lookup x with
    | some t => unify_tm_off off t t2
    | none => add_subst x (offset_vars off t2)

def unify_tms_off (off : Nat) (sub : t) (l1 l2 : List FolTerm) : M t := do
  restore_subst sub
  fold_left2 err (fun _ => unify_tm_off off) () l1 l2
  current

partial def eq_var_tm (x : Nat) : FolTerm → M Bool
  | .fvar y => do
    if y == x then return true else
    match ← lookup y with
    | some t => eq_var_tm x t
    | none => return false
  | .fnapp .. => return false

partial def eq_tm (tm1 tm2 : FolTerm) : M Bool := do
  match tm1, tm2 with
  | .fnapp f fargs, .fnapp g gargs =>
    if f == g then for_all2 (failure' "List.for_all2") eq_tm fargs gargs else return false
  | _, .fvar x => match ← lookup x with
    | some t => eq_tm tm1 t
    | none => eq_var_tm x tm1
  | .fvar x, _ => match ← lookup x with
    | some t => eq_tm t tm2
    | none => eq_var_tm x tm2

def eq_lit (sub : t) (a b : FolAtom) : M Bool := do
  if a.1 == b.1 then
    restore_subst sub
    for_all2 (failure' "List.for_all2") eq_tm a.2 b.2
  else return false

def empty (n : Nat) : M t := do
  modify fun s => { s with size := n, suba := #[], env := #[] }
  return 0

def to_list (sub : t) : M (List (Nat × FolTerm)) := do
  ((← get).env.extract 0 sub).toList.reverse.mapM fun v => do
    match ← lookup v with
    | some t => return (v, t)
    | none => failure' "convert_subst"

partial def inst_term : FolTerm → M FolTerm
  | .fvar x => do
    match ← lookup x with
    | some t => inst_term t
    | none => return .fvar x
  | .fnapp f a => return .fnapp f (← a.mapM inst_term)

def inst_tm (sub : t) (tm : FolTerm) : M FolTerm := do restore_subst sub; inst_term tm

def inst_lit (sub : t) (a : FolAtom) : M FolAtom := do
  restore_subst sub
  return (a.1, ← a.2.mapM inst_term)

partial def ground_tm : FolTerm → M Bool
  | .fvar x => do
    match ← lookup x with
    | some t => ground_tm t
    | none => return false
  | .fnapp _ a => a.allM ground_tm

def ground_lit (sub : t) (a : FolAtom) : M Bool := do restore_subst sub; a.2.allM ground_tm

end Substarray

/-! ### cop.ml -/

namespace Cop

/-! `Substoff (Substarray)`: substitutions with the number of variables in use -/
namespace Subst
export Substarray (unify_lit unify_tms unify_tms_off eq_lit inst_tm inst_lit ground_lit empty to_list)
open Database (contrapositive)

abbrev t := Substarray.t × Nat

def eq (sub : t) (l1 l2 : FolAtom) : M Bool := eq_lit sub.1 l1 l2

def unify (sub : t) (l1 l2 : FolAtom) : M (Option t) :=
  try_unify do return (← unify_lit sub.1 l1 l2, sub.2)

def unify_rename_subst (off : Nat) (l1 l2 : List FolTerm) (sub : Substarray.t) (list : List FolAtom) :
    M (Substarray.t × List FolAtom) := do
  return (← unify_tms_off off sub l1 l2, list.map (offset_lit off))

def unify_rename (sub : t) (args1 : List FolTerm) (c : contrapositive) : M (Option (t × List FolAtom)) :=
  let (s, off) := sub
  try_unify do
    if c.vars = 0 then return ((← unify_tms s args1 c.args, off), c.rest) else
    let (s, rest) ← unify_rename_subst off args1 c.args s c.rest
    return ((s, off + c.vars), rest)

end Subst

structure Search_opts where
  /-- no other proof of a literal after one by a lemma, -/
  cut1 : Bool
  /-- by a reduction, -/
  cut2 : Bool
  /-- or by an extension -/
  cut3 : Bool
  /-- the limit of the search with cuts, before the complete one -/
  comp : Nat
  improved_lemmas : Bool
  improved_regularity : Bool
  add_eq_symmetry : Bool

def search_opts : Search_opts where
  cut1 := true
  cut2 := true
  cut3 := true
  comp := 7
  improved_lemmas := true
  improved_regularity := true
  add_eq_symmetry := true

variable {α : Type}

partial def deepen [Inhabited α] (f : Nat → M (Option α)) (i : Nat) : M α := do
  match ← f i with
  | some x => return x
  | none => deepen f (i + 1)
partial def deepen_to (n : Nat) (f : Nat → M (Option α)) (i : Nat) : M (Option α) := do
  if i > n then return none else
  match ← f i with
  | none => deepen_to n f (i + 1)
  | s => return s

def strategy [Inhabited α] (opt : Search_opts) (f : Search_opts → Nat → M (Option α)) : M α := do
  if opt.cut1 || opt.cut2 || opt.cut3 then
    match ← deepen_to opt.comp (f opt) 0 with
    | none => deepen (f { opt with cut1 := false, cut2 := false, cut3 := false }) 0
    | some prf => return prf
  else deepen (f opt) 0

end Cop

/-! ### equality.ml -/

hol_thm Equality.eq_thms := prove
   (hol!`(x:A = x) /\ (~(x = y) \/ y = x) /\
     (~(x:A = y) \/ ~(x = z) \/ (y = z))`,
    REWRITE_TAC [] THEN ASM_CASES_TAC hol!`x:A = y` THEN
    ASM_REWRITE_TAC [] THEN CONV_TAC (return fun tm => TAUT tm))

namespace Equality

/-- Version of `Meson.create_equality_axioms` with added symmetry rule -/
def create_equality_axioms : List Term → HolM (List Thm) := Meson.create_equality_axioms_with eq_thms

def create_eq_axs (sym : Bool) : List Term → HolM (List Thm) :=
  if sym then create_equality_axioms else Meson.create_equality_axioms

end Equality

/-! ### prepare.ml -/

namespace Prepare

def PREPARE_COP_TAC (ths : List (HolM Thm)) : Tactic :=
  -- mostly from Meson
  REFUTE_THEN (LABEL_TAC "copconcl") THEN
  Meson.POLY_ASSUME_TAC (ths.map GEN_ALL) THEN
  -- CoP-specific part
  (Hashek.MARK_CONCL "copconcl" ORELSE Hashek.MARK_ASSUMS) THEN
  -- unmodified Meson parts start here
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
  ASM_FOL_TAC

end Prepare

/-! ### proof.ml -/

inductive Proof.proof (l c : Type) where
  | Lemma
  | Reduction
  | Extension (contra : c) (prfs : List (l × Proof.proof l c))
  deriving Inhabited

/-! ### search.ml -/

namespace Search
open Cop Print Fol_term Database

/-- A literal with the clause used for it, and the proofs of the other literals -/
abbrev Prf := Proof.proof FolAtom (Int × Thm)

def cut {α : Type} (p : Bool) (xs ys : Strom α) : Strom α := if p then .cut xs ys else .append xs ys

mutual
partial def prove_lit (c : Ctx) (db : Db) (opt : Search_opts) (sub : Subst.t)
    (st : List FolAtom × List FolAtom × Int) (lit : FolAtom) :
    M (Strom (Subst.t × List FolAtom × Prf)) := do
  step
  let (path, lem, lim) := st
  c.say fun _ => return s!"Lit: {string_of_lit c (← Subst.inst_lit sub.1 lit)}"
  c.say fun _ => return s!"Path: {string_of_lits c (← path.mapM (Subst.inst_lit sub.1))}"
  c.say fun _ => return s!"Lemmas: {string_of_lits c (← lem.mapM (Subst.inst_lit sub.1))}"
  let neglit := negate_lit lit
  let lemmas : Strom _ ←
    if opt.improved_lemmas then do
      if ← lem.anyM (Subst.eq sub lit) then
        c.say fun _ => return "lemma"
        pure (.cons (sub, lem, .Lemma) .nil)
      else pure .nil
    else pure <|
      (Strom.of_list lem |>.filter (Subst.eq sub lit)).map fun _ => do
        c.say fun _ => return "lemma"
        return (sub, lit :: lem, .Lemma)
  let reductions := (Strom.of_list path).filter_map fun p => do
    c.say fun _ => return s!"Reduction try {string_of_lit c p} (for lit {
      string_of_lit c (← Subst.inst_lit sub.1 lit)}, lim {lim})"
    match ← Subst.unify sub neglit p with
    | some sub1 =>
      c.say fun _ => return "Reduction works"
      return some (sub1, lit :: lem, .Reduction)
    | none => return none
  let extensions := (Strom.of_list (db_entries db neglit)).concat_map fun contra => do
    if lim < 0 && contra.vars > 0 then return .nil else
    match ← Subst.unify_rename sub lit.2 contra with
    | some (sub1, cla1) =>
      return (← prove_clause c db opt sub1 (lit :: path, lem, lim - 1) cla1).map
        fun (sub2, prfs) => return (sub2, lit :: lem, .Extension contra.tag prfs)
    | none => return .nil
  return cut opt.cut1 lemmas (cut opt.cut2 reductions (cut opt.cut3 extensions .nil))
partial def prove_clause (c : Ctx) (db : Db) (opt : Search_opts) (sub : Subst.t)
    (st : List FolAtom × List FolAtom × Int) (cl : List FolAtom) :
    M (Strom (Subst.t × List (FolAtom × Prf))) := do
  match cl with
  | [] => return .cons (sub, []) .nil
  | lit :: lits =>
    let (path, _, lim) := st
    if ← cl.anyM fun x => path.anyM (Subst.eq sub x) then
      c.say fun _ => return "regularity"
      return .nil
    else
      return (← prove_lit c db opt sub st lit).concat_map fun (sub1, lem1, prf1) => do
        return (← prove_clause c db opt sub1 (path, lem1, lim) lits).map
          fun (sub2, prfs) => return (sub2, (lit, prf1) :: prfs)
end

end Search

/-! ### recon.ml -/

namespace Recon
open Cop (Store)

def hol_negate : Term → HolM Term
  | .comb (.const "~" _) p => return p
  | tm => mk_neg tm

/-- The state of the reconstruction: variables for shadow variables, and contrapositives -/
abbrev R := StateT Mapping.HolOfVar Meson.ProofM

def hol_of_var (ths : List Thm) (v : Nat) (ty : Ty) : R Term := fun s =>
  liftM (m := HolM) ((Mapping.hol_of_var ths v ty).run s)

/-- Use the substitution that a search has made. -/
def subst {α : Type} (store : Store) (x : Cop.M α) : HolM α :=
  match x store with
  | .ok a _ => return a
  | .error .Unify _ => failwith "Unify"
  | .error (.Failure s) _ => failwith s

partial def hashek_of_proof (codes : Codes) (hv : Nat → Ty → R Term) (store : Store) (sub : Substarray.t)
    (lem : List Thm) (lit : FolAtom) (prf : Search.Prf) : R Thm := do
  let liti ← Mapping.hol_of_literal codes hv (← subst store (Substarray.inst_lit sub lit))
  match prf with
  | .Lemma => find (fun x => concl x == liti) lem
  | .Reduction => ASSUME liti
  | .Extension contra prfs => do
    let mut lem := lem
    let mut ths := #[]
    for (lit, prf) in prfs do
      let p ← hashek_of_proof codes hv store sub lem lit prf
      lem := p :: lem
      ths := ths.push p
    let cth ← liftM (Meson.make_hol_contrapos contra.1 contra.2)
    let hth : Thm ←
      if ths.isEmpty then pure cth
      else MATCH_MP cth (end_itlistM (fun a b => CONJ a b) ths.toList)
    let ith : Thm ← apply_conv (PART_MATCH pure hth) liti
    Meson.finish_RULE (DISCH (hol_negate (concl ith)) ith)

end Recon

/-! ### leancop.ml -/

/-- Run a translation of formulas to shadow formulas. -/
def Mapping.MapM.exec {α : Type} (x : Mapping.MapM α) : HolM (α × Codes) := do
  match ← (x.run).run {} with
  | (.ok a, codes) => return (a, codes)
  | (.error e, _) => failwith e

/-
Some examples that are not provable by MESON or METIS in reasonable time:
   LEANCOP [EXTENSION; IN_INSERT] (concl INSERT_COMM);;
   LEANCOP [EXTENSION; IN_DELETE] (concl DELETE_COMM);;
   LEANCOP [EXTENSION; IN_DELETE; IN_INTER] (concl DELETE_INTER);;
   LEANCOP [SUM_SUPERSET; SUBSET; IN_UNION] (concl SUM_UNION_RZERO);;
   LEANCOP [SUBSET; NSUM_SUPERSET; IN_UNION] (concl NSUM_UNION_RZERO);;
   LEANCOP [EXTENSION; NOT_IN_EMPTY; IN_INTERS; IN_INSERT] (concl INTERS_1);;
-/

namespace Leancop
open Cop

/-- Search for a refutation with the given limit.  `hashek_neg` is the literal `~hashek`. -/
def start (c : Ctx) (db : Database.Db) (hashek_neg : FolAtom) (opt : Search_opts) (lim : Nat) :
    M (Option (Substarray.t × Search.Prf)) := do
  c.say fun _ => return s!"Start {lim + 1}"
  let sub0 ← Subst.empty 1000000
  let prfs ← Search.prove_lit c db opt (sub0, 0) ([], [], lim) hashek_neg
  match ← prfs.next_opt with
  | some ((sub, _, prf), _) => return some (sub.1, prf)
  | none => return none

/-- Refute the clauses `ths`: `|- F` with their hypotheses. -/
def LEANCOP_DEEPEN (opt : Search_opts) (ths : List Thm) : HolM Thm := do
  let ths' := ths ++ (← Equality.create_eq_axs opt.add_eq_symmetry (ths.map concl))
  let ((db, hashek), codes) ← Mapping.MapM.exec do
    let db ← Database.axioms2db ths'
    return (db, ← Mapping.fol_of_literal [] [] Hashek.hashek_tm)
  let hashek_neg := Fol_term.negate_lit hashek
  let c : Ctx := { st := ← get, codes }
  let ((sub, prf), store) ← run (strategy opt (start c db hashek_neg))
  let r := Recon.hashek_of_proof codes (Recon.hol_of_var ths') store sub [] hashek_neg prf
  let th ← (r.run' {}).run' {}
  EQ_MP Hashek.hashek_eq th

def PREPARE_LEAN_TAC (ths : List (HolM Thm)) : Tactic :=
  Prepare.PREPARE_COP_TAC ths THEN
  RULE_ASSUM_TAC (CONV_RULE (PRENEX_CONV THENC WEAK_CNF_CONV)) THEN
  Meson.SPEC_ASSUMS_TAC THEN
  REPEAT (FIRST_X_ASSUM (Meson.CONJUNCTS_THEN' ASSUME_TAC)) THEN
  RULE_ASSUM_TAC (CONV_RULE (ASSOC_CONV DISJ_ASSOC)) THEN
  REPEAT (FIRST_X_ASSUM SUBST_VAR_TAC)

def PURE_LEANCOP (opt : Search_opts) : Tactic :=
  FIRST_ASSUM CONTR_TAC ORELSE
  return fun gl => do (← ACCEPT_TAC (LEANCOP_DEEPEN opt (gl.1.map (·.2)))) gl

def GEN_LEANCOP_TAC (opt : Search_opts) (ths : List (HolM Thm)) : Tactic :=
  PREPARE_LEAN_TAC ths THEN PURE_LEANCOP opt
def LEANCOP_TAC : List (HolM Thm) → Tactic := GEN_LEANCOP_TAC Cop.search_opts
def LEANCOP (ths : List (HolM Thm)) (tm : HolM Term) : HolM Thm := prove (tm, LEANCOP_TAC ths)

end Leancop

/-! ### ncmatrix.ml -/

namespace Ncmatrix
open Fol_term

/-- A literal or a matrix.  Matrices and clauses have indices of the type `t`; each clause has
the variables that are universally quantified in it. -/
inductive Litmat (t : Type) where
  | Lit (l : FolAtom)
  | Mat (m : t × List ((t × List Nat) × List (Litmat t)))
  deriving BEq
instance {t : Type} : Inhabited (Litmat t) := ⟨.Lit (0, [])⟩

abbrev Clause (t : Type) := List (Litmat t)
abbrev Iclause (t : Type) := (t × List Nat) × Clause t
abbrev Matrix (t : Type) := List (Iclause t)
abbrev Imatrix (t : Type) := t × Matrix t

variable {t u α : Type}

@[inline] def map_litmat (fl : FolAtom → α) (fm : Imatrix t → α) : Litmat t → α
  | .Lit lit => fl lit
  | .Mat mat => fm mat

def lit (x : FolAtom) : Litmat t := .Lit x
def mat (x : Imatrix t) : Litmat t := .Mat x

def lit_of_litmat : Litmat t → Option FolAtom
  | .Lit l => some l
  | .Mat _ => none
def clause_lits (c : Clause t) : List FolAtom := c.filterMap lit_of_litmat

def clause_of_matrix : Matrix Unit → Clause Unit
  | [((_, []), c)] => c
  | lm => [.Mat ((), lm)]

def strip_disj : FolForm → List FolForm
  | .Disj l r => strip_disj l ++ strip_disj r
  | x => [x]
def strip_conj : FolForm → List FolForm
  | .Conj l r => strip_conj l ++ strip_conj r
  | x => [x]
def strip_forallq (acc : List Nat) : FolForm → List Nat × FolForm
  | .Forallq x t => strip_forallq (x :: acc) t
  | t => (acc.reverse, t)

mutual
partial def litmat_of_form : FolForm → HolM (Litmat Unit)
  | .Atom t => return .Lit t
  | t@(.Conj ..) | t@(.Forallq ..) => return .Mat ((), ← matrix_of_form t)
  | _ => failwith "litmat_of_form"
partial def matrix_of_form (t : FolForm) : HolM (Matrix Unit) := (strip_conj t).mapM iclause_of_form
partial def clause_of_form (t : FolForm) : HolM (Clause Unit) := (strip_disj t).mapM litmat_of_form
partial def iclause_of_form (t : FolForm) : HolM (Iclause Unit) := do
  let (univ, t') := strip_forallq [] t
  return (((), univ), ← clause_of_form t')
end

mutual
partial def litmat_max_var (acc : Int) (lm : Litmat t) : Int :=
  map_litmat (lit_max_var acc) (imatrix_max_var acc) lm
partial def imatrix_max_var (acc : Int) (m : Imatrix t) : Int := matrix_max_var acc m.2
partial def iclause_max_var (acc : Int) (c : Iclause t) : Int := clause_max_var acc c.2
partial def matrix_max_var (acc : Int) (m : Matrix t) : Int := m.foldl iclause_max_var acc
partial def clause_max_var (acc : Int) (c : Clause t) : Int := c.foldl litmat_max_var acc
end

def clause_offset (c : Clause t) : Int := 1 + clause_max_var (-1) c
def iclause_offset (c : Iclause t) : Int := 1 + iclause_max_var (-1) c

def clause_ground (c : Clause t) : Bool := c.all fun
  | .Lit l => lit_ground l
  | .Mat _ => false

namespace Index
open Utils.List (fold_map)
mutual
partial def index_imatrix (i : Int) (m : Imatrix t) : Int × Imatrix Int :=
  let (j, m') := index_matrix (i + 1) m.2
  (j, (i, m'))
partial def index_matrix (i : Int) (m : Matrix t) : Int × Matrix Int := fold_map index_iclause i m
partial def index_iclause (i : Int) (c : Iclause t) : Int × Iclause Int :=
  let (j, c') := index_clause (i + 1) c.2
  (j, ((i, c.1.2), c'))
partial def index_clause (i : Int) (c : Clause t) : Int × Clause Int := fold_map index_litmat i c
partial def index_litmat (i : Int) : Litmat t → Int × Litmat Int
  | .Lit l => (i, .Lit l)
  | .Mat m => let (j, m') := index_imatrix i m; (j, .Mat m')
end
end Index
/-- Number the matrices and clauses. -/
def index_matrix (m : Matrix t) : Matrix Int := (Index.index_matrix 0 m).2

mutual
partial def map_imatrix [Inhabited u] (f : t → u) : Imatrix t → Imatrix u
  | (t, m) => (f t, map_matrix f m)
partial def map_matrix [Inhabited u] (f : t → u) (m : Matrix t) : Matrix u := m.map (map_iclause f)
partial def map_iclause [Inhabited u] (f : t → u) : Iclause t → Iclause u
  | ((t, v), c) => ((f t, v), map_clause f c)
partial def map_clause [Inhabited u] (f : t → u) (c : Clause t) : Clause u :=
  c.map (map_litmat lit fun m => mat (map_imatrix f m))
end

def copy_matrix (k : Int) : Matrix Int → Matrix (Int × Int) := map_matrix fun i => (i, k)
def copy_clause (k : Int) : Clause Int → Clause (Int × Int) := map_clause fun i => (i, k)

def break_map {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs => do
    let y ← f x
    return y :: (← break_map f xs)

mutual
partial def litmat_positive (lm : Litmat t) : Option (Litmat t) := map_litmat lit_positive imatrix_positive lm
partial def lit_positive : FolAtom → Option (Litmat t)
  | (p, a) => if p < 0 then some (.Lit (p, a)) else none
partial def imatrix_positive : Imatrix t → Option (Litmat t)
  | (i, m) => match matrix_positive m with
    | [] => none
    | m' => some (.Mat (i, m'))
partial def matrix_positive (m : Matrix t) : Matrix t := m.filterMap iclause_positive
partial def iclause_positive : Iclause t → Option (Iclause t)
  | (i, c) => (clause_positive c).map (i, ·)
partial def clause_positive (c : Clause t) : Option (Clause t) := break_map litmat_positive c
end

mutual
partial def map_litmat_vars (f : Nat → Nat) (lm : Litmat t) : Litmat t :=
  map_litmat (fun l => lit (map_lit_vars (fun v => var (f v)) l)) (fun m => mat (map_imatrix_vars f m)) lm
partial def map_imatrix_vars (f : Nat → Nat) : Imatrix t → Imatrix t
  | (i, m) => (i, map_matrix_vars f m)
partial def map_matrix_vars (f : Nat → Nat) (m : Matrix t) : Matrix t := m.map (map_iclause_vars f)
partial def map_iclause_vars (f : Nat → Nat) : Iclause t → Iclause t
  | ((i, v), c) => ((i, v.map f), map_clause_vars f c)
partial def map_clause_vars (f : Nat → Nat) (c : Clause t) : Clause t := c.map (map_litmat_vars f)
end

def offset_iclause (off : Nat) : Iclause t → Iclause t := map_iclause_vars (off + ·)
def offset_clause (off : Nat) : Clause t → Clause t := map_clause_vars (off + ·)
def offset_matrix (off : Nat) : Matrix t → Matrix t := map_matrix_vars (off + ·)

end Ncmatrix

/-! ### ncprint.ml -/

namespace Ncprint
open Printer (PP str brk space opn cls)
open Print Ncmatrix
variable {t : Type}

section
variable (codes : Codes) (fi : t → PP Unit)
mutual
partial def pp_print_litmat : Litmat t → PP Unit
  | .Lit l => pp_print_lit codes l
  | .Mat m => pp_print_imatrix m
partial def pp_print_imatrix : Imatrix t → PP Unit
  | (i, m) => do
    opn .box 1
    fi i
    pp_print_matrix m
    cls
partial def pp_print_matrix (m : Matrix t) : PP Unit :=
  pp_with_box 1 (pp_enclose_cut "[" "]" (pp_iter_sp "&" pp_print_iclause)) m
partial def pp_print_iclause : Iclause t → PP Unit
  | ((i, v), c) => do
    opn .box 1
    fi i
    pp_enum "," "{" "}" pp_print_var v; str ":"; space
    pp_print_nclause c
    cls
partial def pp_print_nclause (c : Clause t) : PP Unit :=
  pp_with_box 1 (pp_enclose_cut "[" "]" (pp_iter_sp "|" pp_print_litmat)) c
end
end

def pp_print_index : Int → PP Unit := pp_enclose "<" ">" fun i => str (toString i)

variable (c : Cop.Ctx)
def string_of_litmat (x : Litmat t) : String :=
  Printer.run c.st (pp_print_litmat c.codes pp_print_null x)
def string_of_iclause (x : Iclause t) : String :=
  Printer.run c.st (pp_print_iclause c.codes pp_print_null x)
def string_of_iclause_i (x : Iclause Int) : String :=
  Printer.run c.st (pp_print_iclause c.codes pp_print_index x)
def string_of_nclause (x : Clause t) : String :=
  Printer.run c.st (pp_print_nclause c.codes pp_print_null x)
def string_of_matrix (x : Matrix t) : String :=
  Printer.run c.st (pp_print_matrix c.codes pp_print_null x)

def pp_print_matrix_ni (x : Matrix t) : PP Unit := pp_print_matrix c.codes pp_print_null x

def print_iclause (x : Iclause t) : HolM Unit := report (string_of_iclause c x)
def print_iclause_i (x : Iclause Int) : HolM Unit := report (string_of_iclause_i c x)
def print_nclause (x : Clause t) : HolM Unit := report (string_of_nclause c x)
def print_matrix_i (x : Matrix Int) : HolM Unit :=
  report (Printer.run c.st (pp_print_matrix c.codes pp_print_index x))

end Ncprint

/-! ### ncproof.ml -/

inductive Ncproof.proof (l c rd re : Type) where
  | Lemma
  | Reduction
  | Decomposition (cl : c) (recon : rd) (prfs : List (l × Ncproof.proof l c rd re))
  | Extension (cl : c) (recon : re) (prfs : List (l × Ncproof.proof l c rd re))
  deriving Inhabited

namespace Ncproof
open Printer (PP str brk opn cls)
variable {l c rd re : Type}

section
variable (fl : l → String) (fc : c → String)
mutual
partial def pp_print_proof : l × proof l c rd re → PP Unit
  | (lit, prf) => do
    opn .v 2
    str (fl lit); str " "
    pp_print_prf prf
    cls
partial def pp_print_prf : proof l c rd re → PP Unit
  | .Reduction => str "Red"
  | .Lemma => str "Lem"
  | .Decomposition cl _ prfs => do
    str ("Dec " ++ fc cl)
    pp_print_proofs prfs
  | .Extension cl _ prfs => do
    str ("Ext " ++ fc cl)
    pp_print_proofs prfs
partial def pp_print_proofs (l : List (l × proof l c rd re)) : PP Unit :=
  l.forM fun x => do brk 0 0; pp_print_proof x
end
end

/-- As upstream, this does not use the substitution, which is not an argument here. -/
def string_of_inst_litmat {t : Type} (c : Cop.Ctx) (litmat : Ncmatrix.Litmat t) : String :=
  Ncprint.string_of_litmat c litmat

def print_proofa (st : HolState) (fl : l → String) (fc : c → String) (prf : l × proof l c rd re) : HolM Unit :=
  report (Printer.run st (pp_print_proof fl fc prf))

def print_proof_def {t : Type} (c : Cop.Ctx)
    (prf : Ncmatrix.Litmat t × proof (Ncmatrix.Litmat t) (Ncmatrix.Clause t) rd re) : HolM Unit :=
  print_proofa c.st (string_of_inst_litmat c) (Ncprint.string_of_nclause c) prf

end Ncproof

/-! ### extclause.ml -/

namespace Extclause
open Ncmatrix
open Utils (Pair.mapn)

/-- A literal in a clause, possibly in a matrix in it -/
inductive Litmat_ext where
  /-- beta clause (left & right), whole clause -/
  | Litext (claLR : Clause Int × Clause Int) (claC : Clause Int)
  /-- matrix index, surrounding clause, path in clause -/
  | Matext (j : Int) (claLR : Clause Int × Clause Int)
      (clext : (Int × List Nat) × (Matrix Int × Matrix Int) × Litmat_ext)
instance : Inhabited Litmat_ext := ⟨.Litext ([], []) []⟩

/-- clause index, surrounding matrix, path in litmat -/
abbrev Clause_ext := (Int × List Nat) × (Matrix Int × Matrix Int) × Litmat_ext

def offset_iv (off : Nat) : Int × List Nat → Int × List Nat
  | (i, v) => (i, v.map (off + ·))

mutual
partial def offset_litmat_ext (off : Nat) : Litmat_ext → Litmat_ext
  | .Litext claB claC => .Litext (Pair.mapn (offset_clause off) claB) (offset_clause off claC)
  | .Matext j claLR clext =>
    .Matext j (Pair.mapn (offset_clause off) claLR) (offset_clause_ext off clext)
partial def offset_clause_ext (off : Nat) : Clause_ext → Clause_ext
  | (iv, matLR, lmext) =>
    (offset_iv off iv, Pair.mapn (offset_matrix off) matLR, offset_litmat_ext off lmext)
end

mutual
partial def claBC_of_litmat_ext : Litmat_ext → Clause Int × Clause Int
  | .Litext (claL, claR) claC => (claL.reverseAux claR, claC)
  | .Matext j (claL, claR) clext =>
    let (matB, matC) := matBC_of_clause_ext clext
    let claLR := claL.reverseAux claR
    (matB ++ claLR, .Mat (j, matC) :: claLR)
partial def matBC_of_clause_ext : Clause_ext → Clause Int × Matrix Int
  | (iv, (matL, matR), lmext) =>
    let (claB, claC) := claBC_of_litmat_ext lmext
    (claB, (iv, claC) :: matL.reverseAux matR)
end

partial def litext_of_litmat_ext : Litmat_ext → (Clause Int × Clause Int) × Clause Int
  | .Litext claB claC => (claB, claC)
  | .Matext _ _ (_, _, lmext) => litext_of_litmat_ext lmext
def litext_of_clause_ext : Clause_ext → (Clause Int × Clause Int) × Clause Int
  | (_, _, lmext) => litext_of_litmat_ext lmext

mutual
partial def assert_iclause (matLR : Matrix Int × Matrix Int) : Iclause Int → List (FolAtom × Clause_ext)
  | (iv, c) =>
    ((Utils.List.list_rest c).flatMap fun (lm, claLR) =>
      map_litmat (fun lit => [(lit, .Litext claLR c)]) (assert_imatrix claLR) lm).map
        fun (lit, lmext) => (lit, (iv, matLR, lmext))
partial def assert_imatrix (claLR : Clause Int × Clause Int) : Imatrix Int → List (FolAtom × Litmat_ext)
  | (j, mat) =>
    ((Utils.List.list_rest mat).flatMap fun (cla, matLR) => assert_iclause matLR cla).map
      fun (lit, claext) => (lit, .Matext j claLR claext)
end

/-- WARNING: slightly less efficient version than in nanoCoP for easier reconstruction -/
def assert_matrix (mat : Matrix Int) : List (FolAtom × Clause_ext) :=
  (Utils.List.list_rest mat).flatMap fun (cla, matLR) => assert_iclause matLR cla

end Extclause

/-! ### ncdatabase.ml -/

namespace Ncdatabase
open Ncmatrix Extclause

structure contrapositive where
  /-- position of the literal in matrix -/
  clext : Clause_ext
  args : List FolTerm
  ground : Bool
  /-- variable offset -/
  vars : Nat

abbrev Db := Std.TreeMap Int (List contrapositive)

def insert_db (db : Db) : FolAtom × Clause_ext → Db
  | ((p, a), clext) =>
    let matC := (matBC_of_clause_ext clext).2
    let off := (1 + matrix_max_var (-1) matC).toNat
    let ground := clause_ground (litext_of_clause_ext clext).2
    db.insert p (⟨clext, a, ground, off⟩ :: db.getD p [])

def matrix2db (m : Matrix Int) : Db := (assert_matrix m).reverse.foldl insert_db {}

def db_entries (db : Db) (lit : FolAtom) : List contrapositive := db.getD lit.1 []

end Ncdatabase

/-! ### ncsearch.ml -/

namespace Ncsearch
open Cop Ncmatrix Extclause Fol_term Print Ncprint
open Ncdatabase (Db db_entries)

/-- Clauses and matrices of the search are copies: index and number of the copy. -/
abbrev Ix := Int × Int

/-- The clause of an extension step: the way to it through copies, and the rest in the problem -/
abbrev Position := List ((Int × List Nat) × Int) × Clause_ext

abbrev Prf := Ncproof.proof (Litmat Ix) (Clause Ix) (Ix × List Nat) Position

def cop_assert (b : Bool) : M Unit := unless b do failure' "assertion"

def unify_vars (sub : Subst.t) (l1 l2 : List Nat) : M (Option Subst.t) :=
  try_unify do return (← Subst.unify_tms sub.1 (l1.map var) (l2.map var), sub.2)

def unify_rename (sub : Subst.t) (args1 : List FolTerm) (c : Ncdatabase.contrapositive) :
    M (Option (Subst.t × Clause_ext)) :=
  let (sub, off) := sub
  try_unify do
    if c.vars = 0 then return ((← Subst.unify_tms sub args1 c.args, off), c.clext)
    else return ((← Subst.unify_tms_off off sub args1 c.args, off + c.vars),
      offset_clause_ext off c.clext)

/-- epsilon operator on lists -/
def pick {α β : Type} (f : α → Option β) (l : List α) : M (β × (α → List α)) := go [] l
where
  go (acc : List α) : List α → M (β × (α → List α))
    | x :: xs => match f x with
      | some y => return (y, fun z => acc.reverseAux (z :: xs))
      | none => go (x :: acc) xs
    | [] => failure' "pick: no element found"

def nth_clause (i : Int) (c : Iclause Ix) : Option (Iclause Ix) := if i = c.1.1.1 then some c else none
def nth_matrix (i : Int) : Litmat Ix → Option (Imatrix Ix)
  | .Lit _ => none
  | .Mat m => if i = m.1.1 then some m else none

def unique {α β : Type} (f : α → Option β) (l : List α) : Bool := (l.filterMap f).length == 1

/-- The copies of a clause to which an extension step can go, with the remaining clause and the
new matrix -/
partial def prove_ec (k : Int) (sub : Subst.t) (clext : Clause_ext) (mi : Matrix Ix) (pi : List Ix) :
    M (Strom (Subst.t × Position × Iclause Ix × Matrix Ix)) := do
  let ((i, v), _, lmext) := clext
  cop_assert (unique (nth_clause i) mi)
  cop_assert (pi.length == k)
  let ((((_, k1), v1), cla1), miAB) ← pick (nth_clause i) mi
  let alt1 : Unit → M (Strom (Subst.t × Position × Iclause Ix × Matrix Ix)) := fun _ => do
    match lmext with
    | .Matext j _ clext' =>
      if !pi.contains (j, k1) then return .nil else
      match ← unify_vars sub v v1 with
      | none => return .nil
      | some sub2 =>
        let (((_, k1'), mi2), claDE) ← pick (nth_matrix j) cla1
        cop_assert (unique (nth_matrix j) cla1)
        cop_assert (k1 == k1')
        return (← prove_ec k sub2 clext' mi2 pi).map
          fun (sub3, (pre, post), claB1, mi3) =>
            return (sub3, (((i, v1), j) :: pre, post), claB1,
              miAB (((i, k1), v1), claDE (.Mat ((j, k1), mi3))))
    | .Litext .. => return .nil
  let alt2 : Unit → M (Strom (Subst.t × Position × Iclause Ix × Matrix Ix)) := fun _ => do
    if pi.contains (i, k1) && v.isEmpty then return .nil else
    let (claB, claC) := claBC_of_litmat_ext lmext
    let index (cla : Clause Int) : Iclause Ix := (((i, k), v), copy_clause k cla)
    return .cons (sub, ([], clext), index claB, miAB (index claC)) .nil
  return .append (.cache alt1) (.cache alt2)

def cut {α : Type} (p : Bool) (xs ys : Strom α) : Strom α := if p then .cut xs ys else .append xs ys

/-- The matrix, the active path, the indices of the clauses and matrices on it, the lemmas and
the limit -/
structure St where
  mi : Matrix Ix
  path : List FolAtom
  pi : List Ix
  lem : List FolAtom
  lim : Int

mutual
partial def prove_lit (c : Ctx) (db : Db) (opt : Search_opts) (sub : Subst.t) (st : St) (lit : FolAtom) :
    M (Strom (Subst.t × List FolAtom × Litmat Ix × Prf)) := do
  step
  let ⟨mi, path, pi, lem, lim⟩ := st
  c.say fun _ => return s!"Lit: {string_of_lit c (← Subst.inst_lit sub.1 lit)}"
  c.say fun _ => return s!"Path: {string_of_lits c path}"
  c.say fun _ => return s!"Lemmas: {string_of_lits c lem}"
  let neglit := negate_lit lit
  let lemmas : Strom (Subst.t × List FolAtom × Prf) ←
    if ← lem.anyM (Subst.eq sub lit) then do
      c.say fun _ => return "lemma"
      pure (.cons (sub, lem, .Lemma) .nil)
    else pure .nil
  let reductions : Strom (Subst.t × List FolAtom × Prf) := (Strom.of_list path).filter_map fun p => do
    c.say fun _ => return s!"Reduction try {string_of_lit c p}"
    match ← Subst.unify sub neglit p with
    | some sub1 =>
      c.say fun _ => return "Reduction works"
      return some (sub1, lem, .Reduction)
    | none => return none
  let extensions : Strom (Subst.t × List FolAtom × Prf) :=
    (Strom.of_list (db_entries db neglit)).concat_map fun contra => do
      c.say fun _ => return s!"Extension try (for lit {string_of_lit c (← Subst.inst_lit sub.1 lit)
        }, args ({",".intercalate (contra.args.map (string_of_fterm c))}), lim {lim}, vars {contra.vars})"
      if lim < 0 && !contra.ground then return .nil else
      match ← unify_rename sub lit.2 contra with
      | some (sub1, clext) =>
        c.say fun _ => return s!"Extension works (for lit {
          string_of_lit c (← Subst.inst_lit sub1.1 lit)}, lim {lim})"
        c.say fun _ => return s!"Old/new offsets: {sub.2}/{sub1.2}"
        return (← prove_ec pi.length sub1 clext mi pi).concat_map
          fun (sub2, position, ((i, _), claB1), mi1) => do
            c.say fun _ => return s!"Extension clause {string_of_nclause c claB1} found"
            return (← prove_clause c db opt sub2 ⟨mi1, lit :: path, i :: pi, lem, lim - 1⟩ claB1).map
              fun (sub3, prfs) =>
                return (sub3, lit :: lem, .Extension (.Lit neglit :: claB1) position prfs)
      | none => return .nil
  return (cut (← Subst.ground_lit sub.1 lit)
    (cut opt.cut1 lemmas (cut opt.cut2 reductions (cut opt.cut3 extensions .nil))) .nil).map
      fun (sub1, lem1, prf1) => return (sub1, lem1, .Lit lit, prf1)
/-- decomposition rule -/
partial def prove_mat (c : Ctx) (db : Db) (opt : Search_opts) (sub : Subst.t) (st : St) (m : Imatrix Ix) :
    M (Strom (Subst.t × List FolAtom × Litmat Ix × Prf)) := do
  let (j, mat1) := m
  c.say fun _ => return "prove_mat"
  return (Strom.of_list mat1).concat_map fun (idx, cla1) => do
    c.say fun _ => return s!"Decomposition chose: {string_of_nclause c cla1}"
    return (← prove_clause c db opt sub { st with pi := idx.1 :: j :: st.pi } cla1).map
      fun (sub1, prf1) =>
        return (sub1, st.lem, .Mat (j, mat1), .Decomposition cla1 idx prf1)
partial def prove_litmat (c : Ctx) (db : Db) (opt : Search_opts) (sub : Subst.t) (st : St) :
    Litmat Ix → M (Strom (Subst.t × List FolAtom × Litmat Ix × Prf)) :=
  map_litmat (prove_lit c db opt sub st) (prove_mat c db opt sub st)
partial def prove_clause (c : Ctx) (db : Db) (opt : Search_opts) (sub : Subst.t) (st : St) :
    Clause Ix → M (Strom (Subst.t × List (Litmat Ix × Prf)))
  | lm :: cla => do
    let check (l : List FolAtom) : M Bool := l.anyM fun x => st.path.anyM (Subst.eq sub x)
    let regularity ←
      if opt.improved_regularity then check (clause_lits (lm :: cla))
      else match lm with
        | .Mat _ => pure false
        | .Lit l => check (l :: clause_lits cla)
    if regularity then
      c.say fun _ => return "regularity"
      return .nil
    else
      return (← prove_litmat c db opt sub st lm).concat_map fun (sub1, lem1, prf1) => do
        return (← prove_clause c db opt sub1 { st with lem := lem1 } cla).map
          fun (sub2, prf2) => return (sub2, prf1 :: prf2)
  -- axiom
  | [] => do
    c.say fun _ => return "axiom"
    return .cons (sub, []) .nil
end

end Ncsearch

/-! ### ncrecon.ml -/

namespace Ncrecon
open Ncmatrix Extclause
open Cop (Store)

private def verb (s : HolM String) : HolM Unit := do
  if (← get).copverb then report (← s)

/-- Given a theorem `|- p1 \/ ... \/ pn` as well as theorems `p1 |- c`, ..., `pn |- c`, return
`|- c`. -/
def DISJ_CASES_LIST (th : Thm) (prfs : List Thm) : HolM Thm := do
  let djs := disjuncts (concl th)
  cop_assert (prfs.length == djs.length)
  cop_assert ((djs.zip prfs).all fun (d, p) => mem d (hyp p))
  -- the conclusion of all proofs has to be the same
  let some p := prfs.head? | failwith "hd"
  cop_assert (prfs.all fun q => concl q == concl p)
  match prfs with
  | [] => failwith "DISJ_CASES_LIST"
  | [p] => MP (DISCH (concl th) p) th
  | [p1, p2] => DISJ_CASES th p1 p2
  | p :: ps => do
    let rest ← ASSUME (pure (← dest_disj (concl th)).2)
    DISJ_CASES th p (DISJ_CASES_LIST rest ps)

def CONTRADICTION (x y : Thm) : HolM Thm := do
  let xc := concl x
  let yc := concl y
  verb do return s!"contra: {← string_of_term xc} with {← string_of_term yc}"
  if is_neg xc && !is_neg yc then MP (NOT_ELIM x) y
  else if is_neg yc && !is_neg xc then MP (NOT_ELIM y) x
  else failwith "no contradiction found"

def flip_neg : Term → HolM Term := Recon.hol_negate

def nth_disj (j : Nat) (th : Thm) : HolM (Thm × List Thm × List Thm) := do
  verb do return s!"nth_disj {j} {← string_of_term (concl th)}"
  let ths ← (disjuncts (concl th)).mapM fun d => ASSUME d
  getOrFail "nth_rest" (Utils.List.nth_rest j ths)

def nth_conj (i : Nat) (th : Thm) : HolM Thm := do
  verb do return s!"nth_conj {i} {← string_of_term (concl th)}"
  getOrFail "nth" (← CONJUNCTS th)[i]?

/-- The state of the reconstruction: variables for shadow variables -/
abbrev R := StateT Mapping.HolOfVar HolM

structure recon_data where
  problem : Thm
  /-- the positions of the clauses and matrices with the given indices -/
  mapping : List (Int × Nat)
  sub : Substarray.t
  hv : Nat → Ty → R Term
  store : Store
  codes : Codes

variable (data : recon_data)

def inst_var (ty : Ty) (v : Nat) : R Term := do
  let ftm ← Recon.subst data.store (Substarray.inst_tm data.sub (.fvar v))
  tryCatch (Mapping.hol_of_term data.codes data.hv ty ftm) fun e =>
    liftM (m := HolM) (failwith ("inst_var: " ++ e))

def spec_vars (vs : List Nat) (th : Thm) : R Thm := do
  verb do return s!"spec_vars: |vars| = {vs.length}, th = {← string_of_term (concl th)}"
  let tys := (strip_forall (concl th)).1.map type_of
  cop_assert (tys.length == vs.length)
  (tys.zip vs).foldlM (fun th (ty, v) => do
    let tm ← inst_var data ty v
    liftM (m := HolM) (SPEC tm th)) th

mutual
partial def clause_index_mapping (cl : Clause Int) : List (Int × Nat) :=
  cl.zipIdx.flatMap fun
    | (.Lit _, _) => []
    | (.Mat (j, mat), idx) => (j, idx) :: matrix_index_mapping mat
partial def matrix_index_mapping (mat : Matrix Int) : List (Int × Nat) :=
  mat.zipIdx.flatMap fun (((i, _), cl), idx) => (i, idx) :: clause_index_mapping cl
end

def mk_recon_data (codes : Codes) (store : Store) (problem : Thm) (mat : Matrix Int)
    (sub : Substarray.t) : recon_data where
  problem := problem
  mapping := matrix_index_mapping mat
  sub := sub
  hv := Mapping.hol_of_var [problem]
  store := store
  codes := codes

def rel (i : Int) : HolM Nat := getOrFail "Not_found" (data.mapping.lookup i)

def prefix_problem (pre : List ((Int × List Nat) × Int)) : R Thm :=
  pre.foldlM (fun th ((i, v), j) => do
    let th ← liftM (nth_conj (← rel data i) th)
    let th ← spec_vars data v th
    return (← nth_disj (← rel data j) th).1) data.problem

/-- The lemmas with their refutations, and the proofs that are not yet used -/
abbrev Acc := List (Term × Thm) × List (Litmat Ncsearch.Ix × Ncsearch.Prf)

mutual
partial def eat_proofs (acc : Acc) : List Thm → R (Acc × List Thm)
  | [] => return (acc, [])
  | th :: ths => do
    let (lem, prfs) := acc
    let prf :: prfs := prfs | liftM (m := HolM) (failwith "eat_proofs")
    let bot ← bot_of_proof lem th prf
    let (acc, bots) ← eat_proofs ((concl th, bot) :: lem, prfs) ths
    return (acc, bot :: bots)
partial def bot_of_clause_ext (clext : Clause_ext) (acc : Acc) (th : Thm) : R (Acc × Thm) := do
  let ((i, v), (matL, matR), lmext) := clext
  let i' ← rel data i
  cop_assert (i' == matL.length)
  cop_assert ((← liftM (m := HolM) (CONJUNCTS th)).length == 1 + (matL ++ matR).length)
  let thi ← spec_vars data v (← nth_conj i' th)
  bot_of_litmat_ext acc thi lmext
partial def bot_of_litmat_ext (acc : Acc) (thi : Thm) : Litmat_ext → R (Acc × Thm)
  | .Litext (claL, _) _ => do
    let j := claL.length
    let (thj, thL, thR) ← nth_disj j thi
    let (acc1, botsL) ← eat_proofs acc thL
    let (acc2, botsR) ← eat_proofs acc1 thR
    verb do return s!"bot_of_litmat_ext: thi = {← string_of_thm thi}"
    let tmj := concl thj
    cop_assert (!(is_conj tmj || is_disj tmj))
    let neg ← liftM (m := HolM) do ASSUME (← flip_neg tmj)
    let botj ← CONTRADICTION thj neg
    return (acc2, ← DISJ_CASES_LIST thi (botsL ++ botj :: botsR))
  | .Matext j (claL, _) clext => do
    let j' ← rel data j
    cop_assert (j' == claL.length)
    let (thj, thL, thR) ← nth_disj j' thi
    let (acc1, botj) ← bot_of_clause_ext clext acc thj
    let (acc2, botsL) ← eat_proofs acc1 thL
    let (acc3, botsR) ← eat_proofs acc2 thR
    return (acc3, ← DISJ_CASES_LIST thi (botsL ++ botj :: botsR))
partial def bot_of_proof (lem : List (Term × Thm)) (th : Thm) :
    Litmat Ncsearch.Ix × Ncsearch.Prf → R Thm
  | (.Mat (_, mat), .Decomposition cla ((i, _), v) prfs) => do
    let i' ← rel data i
    cop_assert (i' < mat.length)
    cop_assert (match mat[i']? with
      | some c => c.2 == cla
      | none => false)
    verb do return s!"Decomposition {i'}: {← string_of_term (concl th)}"
    let thi ← spec_vars data v (← nth_conj i' th)
    let djs := disjuncts (concl thi)
    cop_assert (djs.length == prfs.length)
    let (_, bots) ← eat_proofs (lem, prfs) (← liftM (m := HolM) (djs.mapM fun d => ASSUME d))
    DISJ_CASES_LIST thi bots
  | (.Lit lit, prf) => do
    let liti ← Mapping.hol_of_literal data.codes data.hv
      (← Recon.subst data.store (Substarray.inst_lit data.sub lit))
    verb do return s!"bot_of_proof: lit = {← string_of_term liti}"
    cop_assert (liti == concl th)
    match prf with
    | .Reduction => do
      let neg ← liftM (m := HolM) do ASSUME (← flip_neg liti)
      CONTRADICTION th neg
    | .Lemma => do
      let some bot := lem.lookup liti | liftM (m := HolM) (failwith "assertion")
      return bot
    | .Extension _ (pre, post) prfs => do
      let prefix_th ← prefix_problem data pre
      verb do return s!"prefix_th = {← string_of_thm prefix_th}"
      let ((_, prfs'), bot) ← bot_of_clause_ext post (lem, prfs) prefix_th
      cop_assert prfs'.isEmpty
      cop_assert (mem (concl th) (hyp bot))
      liftM (m := HolM) (MP (DISCH (concl th) bot) th)
    | _ => liftM (m := HolM) (failwith "bot_of_proof: not a well-formed proof")
  | _ => liftM (m := HolM) (failwith "bot_of_proof: not a well-formed proof")
end

end Ncrecon

/-! ### nanocop.ml -/

namespace Nanocop
open Cop Ncmatrix

/-- Search for a refutation with the given limit.  `hashek` is the literal `hashek`. -/
def start (c : Ctx) (db : Ncdatabase.Db) (hashek : FolAtom) (mat : Matrix Int) (opt : Search_opts)
    (lim : Nat) : M (Option (Substarray.t × Litmat Ncsearch.Ix × Ncsearch.Prf)) := do
  c.say fun _ => return s!"Start {lim + 1}"
  let mati := copy_matrix 0 mat
  let sub0 ← Subst.empty 1000000
  let proofs := (Strom.of_list mati).filter_map fun
    | (idx, cla@([.Lit lit])) => do
      if lit != hashek then return none else
      let prfs ← Ncsearch.prove_clause c db opt (sub0, 0) ⟨mati, [], [(idx.1.1, 0)], [], lim⟩ cla
      match ← prfs.next_opt with
      | some ((sub, prfs), _) => return some (sub, Ncproof.proof.Decomposition cla idx prfs)
      | none => return none
    | _ => return none
  match ← proofs.next_opt with
  | some ((sub, prf), _) => return some (sub.1, .Mat ((-1, 0), mati), prf)
  | none => return none

def fol_of_thm (th : Thm) : Mapping.MapM FolForm := do
  let lconsts := freesl (hyp th)
  let tm := concl th
  unless subset (frees tm) lconsts do throw "assertion"
  Mapping.fol_of_form [] lconsts tm

/-- Refute the theorems `ths`: `|- F` with their hypotheses. -/
def NANOCOP_DEEPEN (opt : Search_opts) (ths : List Thm) : HolM Thm := do
  let verb := (← get).copverb
  if verb then
    report "NANOCOP_DEEPEN with ths:"
    for th in ths do report s!"  th: {← string_of_thm th}"
  let ths' ← if ths.any fun th => concl th == Hashek.hashek_tm then pure ths
    else pure ((← Hashek.hashek_thm) :: ths)
  let eqs ← (← Equality.create_eq_axs opt.add_eq_symmetry (ths'.map concl)).mapM fun th => GEN_ALL th
  let ths' := setify Meson.compare_thm (ths' ++ eqs)
  let th ← end_itlistM (fun a b => CONJ a b) ths'
  let (fol, codes) ← Mapping.MapM.exec (fol_of_thm th)
  let mat := index_matrix (← matrix_of_form fol)
  let st ← get
  if verb then
    report "Matrix:"
    Ncprint.print_matrix_i { st, codes } mat
  let db := Ncdatabase.matrix2db mat
  if verb then report "Matrix loaded."
  let (hashek, codes) ← (Mapping.fol_of_literal [] [] Hashek.hashek_tm).run codes
  let .ok hashek := hashek | failwith "fol_of_literal"
  let c : Ctx := { st, codes }
  let ((sub, prfs), store) ← run (Cop.strategy opt (start c db hashek mat))
  if verb then
    report "Theorem"
    Ncproof.print_proof_def c prfs
  let data := Ncrecon.mk_recon_data codes store th mat sub
  let bot ← (Ncrecon.bot_of_proof data [] th prfs).run' {}
  if verb then
    report "Reconstruction:"
    report (← string_of_thm bot)
  cop_assert (set_eq (hyp bot) (hyp th))
  cop_assert (concl bot == .const "F" .bool)
  return bot

/-- Debugging tactic. -/
def PRINT_TAC : Tactic := return fun g => do
  if (← get).copverb then report (← string_of_goal g)
  (← ALL_TAC) g
def PRINT_ID_TAC (s : String) : Tactic := return fun g => do
  if (← get).copverb then report s
  (← PRINT_TAC) g

def PREPARE_NANOCOP_TAC (ths : List (HolM Thm)) : Tactic :=
  Prepare.PREPARE_COP_TAC ths THEN
  RULE_ASSUM_TAC (CONV_RULE (DEPTH_CONV (CHANGED_CONV (ASSOC_CONV DISJ_ASSOC)))) THEN
  RULE_ASSUM_TAC (CONV_RULE (DEPTH_CONV (CHANGED_CONV (ASSOC_CONV CONJ_ASSOC)))) THEN
  REPEAT (FIRST_X_ASSUM SUBST_VAR_TAC)

def PURE_NANOCOP (opt : Search_opts) : Tactic :=
  FIRST_ASSUM CONTR_TAC ORELSE
  return fun gl => do (← ACCEPT_TAC (NANOCOP_DEEPEN opt (gl.1.map (·.2)))) gl

def GEN_NANOCOP_TAC (opt : Search_opts) (ths : List (HolM Thm)) : Tactic :=
  PREPARE_NANOCOP_TAC ths THEN PURE_NANOCOP opt
def NANOCOP_TAC : List (HolM Thm) → Tactic := GEN_NANOCOP_TAC Cop.search_opts
def NANOCOP (ths : List (HolM Thm)) (tm : HolM Term) : HolM Thm := prove (tm, NANOCOP_TAC ths)

end Nanocop

/-! ### Expose the key functions at the top level. -/

export Leancop (LEANCOP_TAC LEANCOP)
export Nanocop (NANOCOP_TAC NANOCOP)

hol_load loadThecops

end HOL
