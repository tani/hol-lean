import Std.Data.TreeMap
import Std.Data.HashMap
import HOL.Kernel.Subst
/-
Theories at run time: a well-formed list of declarations together with lookup
tables, whose contents are proved to agree with the declarations.  The tables are
search trees rather than hash tables, because the hash function of strings does not
reduce in Lean's kernel.  Theories are
persistent values; theorems refer to the theory in which they were proved, and
`Theory.join` finds the larger one of two theories with a common history.
-/
namespace HOL
open Term
open Decls (WT Wf OkDecl)
open Std (TreeMap)

namespace Kernel

/-! ### Suffix tests for declaration lists -/

/-- Equality of declaration lists, with a pointer equality shortcut at every tail. -/
@[instance_reducible] def declsEq (a b : Decls) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
  match a, b with
  | [], [] => isTrue rfl
  | c :: a, d :: b =>
    match Decl.fastEq c d with
    | isFalse h => isFalse (by simp [h])
    | isTrue h => match declsEq a b with
      | isTrue h' => isTrue (by rw [h, h'])
      | isFalse h' => isFalse (by simp [h'])
  | [], _ :: _ | _ :: _, [] => isFalse (by simp)

/-- The earlier states of a theory, for logarithmic access: every node has the
declarations and their number, the previous state, and a jump to an older one
(jump pointers as in Myers' "applicative random-access stack"). -/
inductive History where
  | nil
  | node (decls : Decls) (size : Nat) (prev jump : History)

namespace History

def size : History → Nat
  | nil => 0
  | node _ n _ _ => n

def jump : History → History
  | nil => nil
  | node _ _ _ j => j

/-- Record the state `T`, of the given size, as the successor of `h`. -/
def push (T : Decls) (n : Nat) (h : History) : History :=
  let j := h.jump
  if h.size - j.size = j.size - j.jump.size then node T n h j.jump else node T n h h

/-- All recorded states are earlier states of `T`. -/
def Ok (T : Decls) : History → Prop
  | nil => True
  | node d _ p j => d <:+ T ∧ p.Ok T ∧ j.Ok T

theorem Ok.mono {T T' : Decls} (hT : T <:+ T') : ∀ {h : History}, h.Ok T → h.Ok T'
  | nil, _ => trivial
  | node _ _ _ _, ⟨h1, h2, h3⟩ => ⟨h1.trans hT, h2.mono hT, h3.mono hT⟩

theorem Ok.jump {T : Decls} : ∀ {h : History}, h.Ok T → h.jump.Ok T
  | nil, _ => trivial
  | node _ _ _ _, h => h.2.2

theorem Ok.push {T : Decls} {n : Nat} {h : History} (hh : h.Ok T) : (h.push T n).Ok T := by
  unfold History.push
  simp only
  split
  · exact ⟨List.suffix_refl _, hh, hh.jump.jump⟩
  · exact ⟨List.suffix_refl _, hh, hh⟩

/-- The most recent state with at most `n` declarations. -/
def find (n : Nat) : History → Decls
  | nil => []
  | node d s p j => if s ≤ n then d else if n ≤ j.size then j.find n else p.find n

theorem Ok.find {T : Decls} (n : Nat) : ∀ {h : History}, h.Ok T → h.find n <:+ T
  | nil, _ => List.nil_suffix
  | node _ _ _ _, ⟨h1, h2, h3⟩ => by
    unfold History.find
    split
    · exact h1
    · split
      · exact h3.find n
      · exact h2.find n

end History

/-! ### Lookup tables -/

/-- Insert all entries of a list. -/
def insertAll {β : Type} (m : TreeMap String β) (l : List (String × β)) : TreeMap String β :=
  l.foldl (fun m p => m.insert p.1 p.2) m

theorem insertAll_spec {β : Type} {S : List (String × β)} (l : List (String × β)) :
    ∀ {m : TreeMap String β}, (∀ n b, m[n]? = some b ↔ (n, b) ∈ S) →
    (∀ p ∈ l, p.1 ∉ S.map Prod.fst) → (l.map Prod.fst).Nodup →
    ∀ n b, (insertAll m l)[n]? = some b ↔ (n, b) ∈ l ++ S := by
  induction l generalizing S with
  | nil => intro m hm _ _; simpa [insertAll] using hm
  | cons p l ih =>
    intro m hm hS hl n b
    obtain ⟨c, d⟩ := p
    have hc : c ∉ S.map Prod.fst := hS (c, d) (by simp)
    simp only [List.map_cons, List.nodup_cons] at hl
    -- the table after the insertion of `(c, d)`
    have hm' : ∀ n b, (m.insert c d)[n]? = some b ↔ (n, b) ∈ (c, d) :: S := by
      intro n b
      rw [TreeMap.getElem?_insert]
      simp only [Std.LawfulEqCmp.compare_eq_iff_eq]
      by_cases e : c = n
      · subst e
        have : (c, b) ∉ S := fun h => hc (List.mem_map_of_mem (f := Prod.fst) h)
        simp [this, eq_comm]
      · simp [e, hm, Ne.symm e]
    have := ih hm' (by
      intro q hq
      simp only [List.map_cons, List.mem_cons, not_or]
      refine ⟨fun e => hl.1 (e ▸ List.mem_map_of_mem hq), hS q (by simp [hq])⟩) hl.2 n b
    rw [show insertAll m ((c, d) :: l) = insertAll (m.insert c d) l from rfl, this]
    simp only [List.mem_append, List.mem_cons, List.cons_append]
    exact ⟨by rintro (h | h | h) <;> simp [h], by rintro (h | h | h) <;> simp [h]⟩

end Kernel

open Kernel

/-- A well-formed theory with its lookup tables. -/
structure Theory where
  /-- the declarations, newest first -/
  decls : Decls
  wf : Wf decls
  /-- number of declarations -/
  size : Nat
  size_eq : size = decls.length
  /-- arities of the declared type constructors (`bool` and `fun` are built in) -/
  types : TreeMap String Nat
  types_spec : ∀ n k, types[n]? = some k ↔ (n, k) ∈ decls.tyConsts
  /-- generic types of the constants, including `=` -/
  consts : TreeMap String Ty
  consts_spec : ∀ c σ, consts[c]? = some σ ↔ (c, σ) ∈ decls.tmConsts
  /-- earlier states, to compare theories -/
  history : History
  history_ok : history.Ok decls

namespace Theory

/-- The theory of `fusion.ml` before any declaration. -/
def initial : Theory where
  decls := []
  wf := .nil
  size := 0
  size_eq := rfl
  types := ∅
  types_spec n k := by simp [Decls.tyConsts]
  consts := insertAll ∅ (Decls.tmConsts [])
  consts_spec c σ := by
    have := insertAll_spec (S := []) (Decls.tmConsts []) (m := ∅) (by simp) (by simp)
      (by simp [Decls.tmConsts]) c σ
    simpa using this
  history := .nil
  history_ok := trivial

instance : Inhabited Theory := ⟨initial⟩

theorem tyConsts_none {T : Theory} {n : String} (h : T.types[n]? = none) :
    n ∉ T.decls.tyConsts.map Prod.fst := by
  intro hn
  obtain ⟨⟨m, k⟩, hk, rfl⟩ := List.mem_map.1 hn
  rw [(T.types_spec m k).2 hk] at h
  cases h

theorem tmConsts_none {T : Theory} {c : String} (h : T.consts[c]? = none) :
    c ∉ T.decls.tmConsts.map Prod.fst := by
  intro hn
  obtain ⟨⟨m, k⟩, hk, rfl⟩ := List.mem_map.1 hn
  rw [(T.consts_spec m k).2 hk] at h
  cases h

theorem okDecl_types {T : Decls} {d : Decl} (h : OkDecl T d) :
    (∀ p ∈ d.tyConsts, p.1 ∉ T.tyConsts.map Prod.fst) ∧ (d.tyConsts.map Prod.fst).Nodup := by
  cases d <;> simp only [OkDecl] at h <;>
    simp only [Decl.tyConsts, List.mem_singleton, forall_eq, List.map_cons, List.map_nil,
      List.not_mem_nil, false_implies, implies_true, List.nodup_nil, and_self, List.nodup_cons,
      not_false_eq_true, and_true]
  · exact h.2.2
  · exact h.2.2.1

theorem okDecl_consts {T : Decls} {d : Decl} (h : OkDecl T d) :
    (∀ p ∈ d.tmConsts, p.1 ∉ T.tmConsts.map Prod.fst) ∧ (d.tmConsts.map Prod.fst).Nodup := by
  cases d with
  | newType | newAxiom => simp [Decl.tmConsts]
  | newConst c ty => simpa [Decl.tmConsts] using h.2
  | constDef c r => simpa [Decl.tmConsts] using h.2.1
  | typeDef n abs rep vs P x =>
    obtain ⟨-, -, -, h1, h2, h3, -⟩ := h
    constructor
    · intro p hp
      simp only [Decl.tmConsts, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact h1
      · exact h2
    · simp [Decl.tmConsts, h3]

/-- Add an acceptable declaration. -/
def extend (T : Theory) (d : Decl) (h : OkDecl T.decls d) : Theory where
  decls := d :: T.decls
  wf := .cons T.wf h
  size := T.size + 1
  size_eq := by rw [T.size_eq]; rfl
  types := insertAll T.types d.tyConsts
  types_spec := insertAll_spec _ T.types_spec (okDecl_types h).1 (okDecl_types h).2
  consts := insertAll T.consts d.tmConsts
  consts_spec c σ := by
    rw [insertAll_spec _ T.consts_spec (okDecl_consts h).1 (okDecl_consts h).2 c σ]
    simp [Decls.tmConsts, List.append_assoc]
  history := T.history.push (d :: T.decls) (T.size + 1)
  history_ok := (T.history_ok.mono (List.suffix_cons _ _)).push

/-! ### Comparison of theories -/

/-- Decide whether `a` is an earlier state of `b`.  In the usual case, when the
declarations of `a` are physically a tail of those of `b`, this takes
logarithmic time in the number of declarations; otherwise they are compared. -/
@[instance_reducible] def isSuffix (a b : Theory) : Decidable (a.decls <:+ b.decls) :=
  let d := b.history.find a.size
  match declsEq a.decls d with
  | isTrue h => isTrue (h ▸ b.history_ok.find a.size)
  | isFalse _ => match declsEq a.decls (b.decls.drop (b.size - a.size)) with
    | isTrue h => isTrue (h ▸ List.drop_suffix _ _)
    | isFalse h => isFalse fun hs => h (by
        rw [a.size_eq, b.size_eq]; exact List.suffix_iff_eq_drop.1 hs)

/-- The larger one of two theories, if one extends the other. -/
def join (a b : Theory) :
    Option { c : Theory // a.decls <:+ c.decls ∧ b.decls <:+ c.decls } :=
  if a.size ≤ b.size then match isSuffix a b with
    | isTrue h => some ⟨b, h, List.suffix_refl _⟩
    | isFalse _ => none
  else match isSuffix b a with
    | isTrue h => some ⟨a, List.suffix_refl _, h⟩
    | isFalse _ => none

/-- `join` only fails on theories with different histories. -/
theorem join_isSome {a b : Theory} (h : a.decls <:+ b.decls ∨ b.decls <:+ a.decls) :
    (join a b).isSome := by
  unfold join
  split
  · next hs =>
    split
    · rfl
    · next h' _ =>
      -- the sizes force equality in the remaining case
      rcases h with h | h
      · exact absurd h h'
      · rw [a.size_eq, b.size_eq] at hs
        exact absurd (h.eq_of_length_le hs ▸ List.suffix_refl b.decls) h'
  · next hs =>
    split
    · rfl
    · next h' _ =>
      rcases h with h | h
      · rw [a.size_eq, b.size_eq] at hs
        exact absurd h.length_le hs
      · exact absurd h h'

/-! ### Checking types and terms -/

/-- `get_type_arity` -/
def arity? (T : Theory) (n : String) : Option Nat :=
  if n = "bool" then some 0 else if n = "fun" then some 2 else T.types[n]?

mutual
/-- `Decls.wfTy`, by table lookup. -/
def wfTy (T : Theory) : Ty → Bool
  | .var _ => true
  | .bool => true
  | .fn a b => T.wfTy a && T.wfTy b
  | .app c l => (match T.types[c]? with
    | some k => l.length == k
    | none => false) && T.wfTyList l
def wfTyList (T : Theory) : List Ty → Bool
  | [] => true
  | a :: l => T.wfTy a && T.wfTyList l
end

mutual
theorem wfTy_eq (T : Theory) : ∀ τ : Ty, T.wfTy τ = T.decls.wfTy τ
  | .var _ => rfl
  | .bool => by simp [wfTy, Decls.wfTy]
  | .fn a b => by rw [wfTy, Decls.wfTy, T.wfTy_eq a, T.wfTy_eq b]
  | .app c l => by
    rw [wfTy, Decls.wfTy, T.wfTyList_eq l, Bool.eq_iff_iff]
    have h := T.types_spec c l.length
    cases e : T.types[c]? with
    | none =>
      rw [e] at h
      simp only [reduceCtorEq, false_iff] at h
      simp [h]
    | some k =>
      rw [e, Option.some.injEq] at h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_iff, ← h, eq_comm (a := k)]
theorem wfTyList_eq (T : Theory) : ∀ l : List Ty, T.wfTyList l = T.decls.wfTyList l
  | [] => rfl
  | a :: l => by rw [wfTyList, Decls.wfTyList, T.wfTy_eq a, T.wfTyList_eq l]
end

mutual
/-- The error message of `mk_type` for an ill-formed type. -/
def tyError (T : Theory) : Ty → Option String
  | .var _ => none
  | .bool => none
  | .fn a b => (T.tyError a).orElse fun _ => T.tyError b
  | .app c l => (T.tyErrorList l).orElse fun _ => match T.types[c]? with
    | none => some s!"mk_type: type {c} has not been defined"
    | some k => if l.length = k then none else some s!"mk_type: wrong number of arguments to {c}"
def tyErrorList (T : Theory) : List Ty → Option String
  | [] => none
  | a :: l => (T.tyError a).orElse fun _ => T.tyErrorList l
end

/-- Check that a type is well formed. -/
def checkTy (T : Theory) (τ : Ty) : Except String { _u : Unit // T.decls.wfTy τ = true } :=
  if h : T.wfTy τ = true then .ok ⟨(), T.wfTy_eq τ ▸ h⟩
  else .error ((T.tyError τ).getD "mk_type")

/-- Find a type substitution that makes the type an instance of the generic type of
the constant. -/
def matchConst (T : Theory) (c : String) (ty : Ty) : Except String
    { i : TySubst // ∃ σ, (c, σ) ∈ T.decls.tmConsts ∧ σ.subst i = ty } :=
  match h : T.consts[c]? with
  | none => .error "mk_const: not a constant name"
  | some σ => match Ty.fastEq σ ty with
    | isTrue e => .ok ⟨[], σ, (T.consts_spec c σ).1 h, by rw [Ty.subst_nil, e]⟩
    | isFalse _ => match h' : tyMatch σ ty [] with
      | none => .error s!"mk_const: not an instance of the generic type of {c}"
      | some i => .ok ⟨i, σ, (T.consts_spec c σ).1 h, tyMatch_sound h'⟩

/-- Check that a constant has an instance of its generic type. -/
def checkConst (T : Theory) (c : String) (ty : Ty) :
    Except String { _u : Unit // WT T.decls (.const c ty) } :=
  match T.matchConst c ty with
  | .error e => .error e
  | .ok ⟨i, h⟩ =>
    if hi : i.all (fun p => T.wfTy p.1) = true then .ok ⟨(), by
      obtain ⟨σ, hc, rfl⟩ := h
      exact .const i hc (Decls.wfTy_subst (fun p hp => by
        rw [← T.wfTy_eq]; exact List.all_eq_true.1 hi p hp) (T.wf.tmConst_wfTy hc))⟩
    else .error ((T.tyError ty).getD "mk_type")

/-- Check that a term is well typed, and compute its type.  This walks the term, and
the types in it, as trees; `check` below does the same faster if much is shared. -/
def checkTerm (T : Theory) :
    (t : Term) → Except String { τ : Ty // WT T.decls t ∧ t.typeOf = τ }
  | .var x ty => match T.checkTy ty with
    | .error e => .error e
    | .ok ⟨_, h⟩ => .ok ⟨ty, .var x h, rfl⟩
  | .const c ty => match T.checkConst c ty with
    | .error e => .error e
    | .ok ⟨_, h⟩ => .ok ⟨ty, h, rfl⟩
  | .comb s t => match T.checkTerm s with
    | .error e => .error e
    | .ok ⟨.fn a b, hs⟩ => match T.checkTerm t with
      | .error e => .error e
      | .ok ⟨a', ht⟩ => match Ty.fastEq a a' with
        | isTrue h => .ok ⟨b, .comb hs.1 ht.1 hs.2 (h ▸ ht.2), by rw [typeOf, hs.2]⟩
        | isFalse _ => .error "mk_comb: types do not agree"
    | .ok _ => .error "mk_comb: types do not agree"
  | .abs x ty t => match T.checkTy ty with
    | .error e => .error e
    | .ok ⟨_, h⟩ => match T.checkTerm t with
      | .error e => .error e
      | .ok ⟨b, ht⟩ => .ok ⟨.fn ty b, .abs x h ht.1, by rw [typeOf, ht.2]⟩

/-! ### Checking terms with shared subterms

A term with `n` nodes in memory may be exponentially large as a tree.  The check
below visits every node once: it records which types and terms have been checked
already, by their addresses.  An address is only a hint.  An entry contains the
object itself (which keeps the address from being used again) and the proof that its
check succeeds, and it is used after a comparison of the two objects, which are then
physically equal.

Addresses can be read by the safe core function `withPtrAddr`, if the result is
proved not to depend on them.  The results of the check are determined, being equal to those of
`checkTerm`; the table is not, and is therefore kept in a `Squash`. -/

/-- Types and terms that have been checked. -/
structure Memo (T : Theory) where
  types : Std.HashMap USize { τ : Ty // T.wfTy τ = true } := {}
  terms : Std.HashMap USize { p : Term × Ty // ∃ h, T.checkTerm p.1 = .ok ⟨p.2, h⟩ } := {}

namespace Memo
variable {T : Theory} {α β : Type}

/-- A computation returning a determined value and an undetermined table. -/
abbrev Out (T : Theory) (α : Type) := Squash (Memo T × α)

@[inline] def ret (m : Memo T) (a : α) : Out T α := Squash.mk (m, a)
@[inline] def andThen (x : Out T α) (f : Memo T → α → Out T β) : Out T β :=
  Squash.lift x fun p => f p.1 p.2
@[inline] def run [Subsingleton α] (x : Memo T → Out T α) : α :=
  Squash.lift (x {}) (·.2)

/-- The result of `wfTy`. -/
abbrev TyRes (T : Theory) (τ : Ty) := { b : Bool // b = T.wfTy τ }
/-- The result of `checkTerm`. -/
abbrev TmRes (T : Theory) (t : Term) :=
  { r : Except String { τ : Ty // WT T.decls t ∧ t.typeOf = τ } // r = T.checkTerm t }

instance {α : Type} {a : α} : Subsingleton { b : α // b = a } :=
  ⟨fun x y => Subtype.ext (x.2.trans y.2.symm)⟩

/-- Look up a type, or else check it with `k` and record it. -/
@[inline] def memoTy (τ : Ty) (m : Memo T) (k : Unit → Out T (TyRes T τ)) : Out T (TyRes T τ) :=
  withPtrAddr τ (fun u =>
    let miss (_ : Unit) := andThen (k ()) fun m r =>
      if h : r.1 = true then ret { m with types := m.types.insert u ⟨τ, r.2 ▸ h⟩ } r else ret m r
    match m.types[u]? with
    | some e => match Ty.fastEq e.1 τ with
      | isTrue h => ret m ⟨true, (h ▸ e.2).symm⟩
      | isFalse _ => miss ()
    | none => miss ()) fun _ _ => Subsingleton.elim _ _

/-- Look up a term, or else check it with `k` and record it. -/
@[inline] def memoTm (t : Term) (m : Memo T) (k : Unit → Out T (TmRes T t)) : Out T (TmRes T t) :=
  withPtrAddr t (fun u =>
    let miss (_ : Unit) := andThen (k ()) fun m r => match r with
      | ⟨.ok ⟨τ, h⟩, e⟩ =>
        ret { m with terms := m.terms.insert u ⟨(t, τ), h, e.symm⟩ } ⟨.ok ⟨τ, h⟩, e⟩
      | ⟨.error s, e⟩ => ret m ⟨.error s, e⟩
    match m.terms[u]? with
    | some ⟨(t', τ), e⟩ => match Term.fastEq t' t with
      | isTrue h => ret m ⟨.ok ⟨τ, h ▸ e.1⟩, by
          obtain ⟨w, e⟩ := e
          have h : t' = t := h
          subst h; exact e.symm⟩
      | isFalse _ => miss ()
    | none => miss ()) fun _ _ => Subsingleton.elim _ _

mutual
/-- `wfTy` -/
def wfTy (τ : Ty) (m : Memo T) : Out T (TyRes T τ) :=
  match τ with
  | .var _ => ret m ⟨true, rfl⟩
  | .bool => ret m ⟨true, by rw [Theory.wfTy]⟩
  | .fn a b => memoTy (.fn a b) m fun _ =>
    andThen (wfTy a m) fun m ra =>
      if h : ra.1 = true then andThen (wfTy b m) fun m rb =>
        ret m ⟨rb.1, by rw [Theory.wfTy, ← ra.2, h, Bool.true_and, rb.2]⟩
      else ret m ⟨false, by rw [Theory.wfTy, ← ra.2, Bool.eq_false_iff.2 h, Bool.false_and]⟩
  | .app c l => memoTy (.app c l) m fun _ =>
    andThen (wfTyList l m) fun m r => ret m
      ⟨(match T.types[c]? with
        | some k => l.length == k
        | none => false) && r.1, by rw [Theory.wfTy, r.2]⟩
def wfTyList (l : List Ty) (m : Memo T) : Out T { b : Bool // b = T.wfTyList l } :=
  match l with
  | [] => ret m ⟨true, rfl⟩
  | a :: l => andThen (wfTy a m) fun m ra => andThen (wfTyList l m) fun m rl =>
    ret m ⟨ra.1 && rl.1, by rw [Theory.wfTyList, ra.2, rl.2]⟩
end

/-- Check the types of a type substitution. -/
def wfTySubst (i : TySubst) (m : Memo T) :
    Out T { b : Bool // b = i.all fun p => T.wfTy p.1 } :=
  match i with
  | [] => ret m ⟨true, rfl⟩
  | p :: i => andThen (wfTy p.1 m) fun m r => andThen (wfTySubst i m) fun m r' =>
    ret m ⟨r.1 && r'.1, by rw [List.all_cons, r.2, r'.2]⟩

/-- `checkTerm` -/
def checkTerm (t : Term) (m : Memo T) : Out T (TmRes T t) :=
  match t with
  | .var x ty => andThen (wfTy ty m) fun m r =>
    if h : r.1 = true then ret m ⟨.ok ⟨ty, .var x (T.wfTy_eq ty ▸ r.2 ▸ h), rfl⟩, by
        simp [Theory.checkTerm, checkTy, ← r.2, h]⟩
    else ret m ⟨.error ((T.tyError ty).getD "mk_type"), by
      simp [Theory.checkTerm, checkTy, ← r.2, h]⟩
  | .const c ty => match h : T.matchConst c ty with
    | .error e => ret m ⟨.error e, by simp [Theory.checkTerm, checkConst, h]⟩
    | .ok ⟨i, hi⟩ => andThen (wfTySubst i m) fun m r =>
      if h' : r.1 = true then ret m ⟨.ok ⟨ty, by
          obtain ⟨σ, hc, rfl⟩ := hi
          exact ⟨.const i hc (Decls.wfTy_subst (fun p hp => by
            rw [← T.wfTy_eq]; exact List.all_eq_true.1 (r.2 ▸ h') p hp) (T.wf.tmConst_wfTy hc)),
            rfl⟩⟩, by simp only [Theory.checkTerm, checkConst, h, ← r.2, h', ↓reduceDIte]⟩
      else ret m ⟨.error ((T.tyError ty).getD "mk_type"), by
        simp only [Theory.checkTerm, checkConst, h, ← r.2, h', Bool.false_eq_true, ↓reduceDIte]⟩
  | .comb s t => memoTm (.comb s t) m fun _ => andThen (checkTerm s m) fun m r => match r with
    | ⟨.error e, h⟩ => ret m ⟨.error e, by rw [Theory.checkTerm, ← h]⟩
    | ⟨.ok ⟨.fn a b, hs⟩, h⟩ => andThen (checkTerm t m) fun m r => match r with
      | ⟨.error e, h'⟩ => ret m ⟨.error e, by rw [Theory.checkTerm, ← h]; simp only [← h']⟩
      | ⟨.ok ⟨a', ht⟩, h'⟩ => match e : Ty.fastEq a a' with
        | isTrue he => ret m ⟨.ok ⟨b, .comb hs.1 ht.1 hs.2 (he ▸ ht.2), by rw [typeOf, hs.2]⟩, by
          rw [Theory.checkTerm, ← h]; simp only [← h', e]⟩
        | isFalse _ => ret m ⟨.error "mk_comb: types do not agree", by
          rw [Theory.checkTerm, ← h]; simp only [← h', e]⟩
    | ⟨.ok ⟨.var _, _⟩, h⟩ | ⟨.ok ⟨.bool, _⟩, h⟩ | ⟨.ok ⟨.app _ _, _⟩, h⟩ =>
      ret m ⟨.error "mk_comb: types do not agree", by rw [Theory.checkTerm, ← h]⟩
  | .abs x ty t => memoTm (.abs x ty t) m fun _ => andThen (wfTy ty m) fun m r =>
    if h : r.1 = true then andThen (checkTerm t m) fun m r' => match r' with
      | ⟨.error e, h'⟩ => ret m ⟨.error e, by
          simp only [Theory.checkTerm, checkTy, ← r.2, h, ← h', ↓reduceDIte]⟩
      | ⟨.ok ⟨b, ht⟩, h'⟩ =>
        ret m ⟨.ok ⟨.fn ty b, .abs x (T.wfTy_eq ty ▸ r.2 ▸ h) ht.1, by rw [typeOf, ht.2]⟩, by
          simp only [Theory.checkTerm, checkTy, ← r.2, h, ← h', ↓reduceDIte]⟩
    else ret m ⟨.error ((T.tyError ty).getD "mk_type"), by
      simp only [Theory.checkTerm, checkTy, ← r.2, h, Bool.false_eq_true, ↓reduceDIte]⟩

end Memo

mutual
/-- Subtract the size of a type, as a tree, from `n`; stops when nothing is left. -/
def tyBudget : Ty → Nat → Nat
  | _, 0 => 0
  | .var _, n+1 => n
  | .bool, n+1 => n
  | .fn a b, n+1 => tyBudget b (tyBudget a n)
  | .app _ l, n+1 => tyBudgetList l n
def tyBudgetList : List Ty → Nat → Nat
  | _, 0 => 0
  | [], n+1 => n
  | a :: l, n+1 => tyBudgetList l (tyBudget a n)
end
/-- Subtract the size of a term, as a tree and with its types, from `n`. -/
def budget : Term → Nat → Nat
  | _, 0 => 0
  | .var _ ty, n+1 => tyBudget ty n
  | .const _ ty, n+1 => tyBudget ty n
  | .comb s t, n+1 => budget t (budget s n)
  | .abs _ ty t, n+1 => budget t (tyBudget ty n)

/-- `checkTerm`, for use at run time.  The time is linear in the number of distinct nodes
of the term (and of its types).  The table is only used for terms above a certain size:
without sharing it doubles the time, and small terms can be checked in Lean's kernel
without it.  (Two equal types that are not physically equal are still compared as trees.) -/
def check (T : Theory) (t : Term) : Except String { τ : Ty // WT T.decls t ∧ t.typeOf = τ } :=
  if budget t 500 = 0 then (Memo.run (Memo.checkTerm (T := T) t)).1 else T.checkTerm t

theorem check_eq (T : Theory) (t : Term) : T.check t = T.checkTerm t := by
  unfold check; split
  · exact (Memo.run (Memo.checkTerm (T := T) t)).2
  · rfl

/-- `checkTy`, for use at run time; see `check`. -/
def checkType (T : Theory) (τ : Ty) : Except String { _u : Unit // T.decls.wfTy τ = true } :=
  if tyBudget τ 500 = 0 then
    let r := Memo.run (Memo.wfTy (T := T) τ)
    if h : r.1 = true then .ok ⟨(), by rw [← T.wfTy_eq, ← r.2, h]⟩
    else .error ((T.tyError τ).getD "mk_type")
  else T.checkTy τ

theorem checkType_eq (T : Theory) (τ : Ty) : T.checkType τ = T.checkTy τ := by
  unfold checkType; split
  · have e := (Memo.run (Memo.wfTy (T := T) τ)).2
    simp only [checkTy, ← e]
  · rfl

end Theory
end HOL
