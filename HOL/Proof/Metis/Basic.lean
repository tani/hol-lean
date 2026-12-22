import Std.Data.TreeMap
import Std.Data.TreeSet
/-
Metis: utility functions, finite sets and maps, heaps, random numbers, names.

The files in HOL/Proof/Metis are the module `Metis_prover` of `metis.ml` of HOL Light, which
is described there as follows.

  Metis first-order theorem proving derived rule/tactic for HOL Light.

  The original Metis was written by Joe Hurd, and it has been widely used for first-order
  proofs in HOL4 and Isabelle; see http://www.gilith.com/research/metis/

  This is a port from SML to OCaml and proof-reconstructing integration with HOL Light,
  written by Michael Faerber and Cezary Kaliszyk.

               (c) Copyright, Joe Hurd, 2001
            (c) Copyright, Joe Leslie-Hurd, 2004
  (c) Copyright, Michael Faerber and Cezary Kaliszyk, 2014-2018.

           Distributed under the same license as HOL Light (see LICENSE-HOL-Light).

The search is the same as upstream, inference by inference.  For this
* sets are the balanced trees of OCaml's library, with the same shapes: Metis evaluates a
  clause in a model starting from the root of the tree of its literals, and that determines
  which entries of the model get which random numbers;
* the random numbers are those of OCaml 4 (before version 5) after `Random.init 0`, and
  they are used up at the same places, also for the priorities of the randomly balanced trees
  (`Pmap`), which are otherwise replaced by `Std.TreeMap`;
* the counters for new variables and for clauses continue from one call to the next, as the
  order of the names `_9` and `_10` influences the search.

Functions of upstream that raise `Failure` return an `Option` here, except in the monad `M`
of the search.  The exception `Bug` is an exception of its own in `M`; in pure functions its
places, which cannot be reached, are marked with a comment.
-/
namespace HOL.Metis_prover

/-! ### The monad of the search -/

inductive Exn where
  | Failure (s : String)
  | Bug (s : String)
  deriving Inhabited

/-- A state of OCaml's random number generator. -/
structure Random where
  st : Array Nat
  idx : Nat
  deriving Inhabited

/-- `Random.init 0`: the numbers that OCaml computes from the seed 0 with MD5. -/
def Random.init0 : Random where
  idx := 0
  st := #[76722835, 608589901, 287828993, 653199777, 415478086, 276780944, 879924683,
    193286767, 194136956, 868532265, 766645713, 146956490, 411679456, 660989174, 841755702,
    964073204, 987818324, 125679309, 296244782, 315782320, 745496601, 1061697735, 301172924,
    139479672, 617556590, 683192657, 964541013, 258723360, 691976670, 764790210, 869751738,
    842868106, 770169369, 670336346, 704152778, 619391914, 786011029, 532227105, 596222664,
    981952111, 410891349, 609973738, 129231421, 647787027, 469541631, 895629589, 922666648,
    161370846, 349316557, 201117653, 688607451, 734957351, 99899031, 723685797, 344697119]

/-- `Random.bits` -/
def Random.next (r : Random) : Nat × Random :=
  let idx := (r.idx + 1) % 55
  let cur := r.st[idx]!
  let new := (r.st[(idx + 24) % 55]! + (cur ^^^ ((cur >>> 25) &&& 0x1F))) &&& 0x3FFFFFFF
  (new, { st := r.st.set! idx new, idx })

/-- The references of upstream. -/
structure Ctx (σ : Type) where
  /-- `Useful.generator`, the number of the next new variable -/
  generator : ST.Ref σ Nat
  /-- the next result of `Clause.newId` -/
  clauseId : ST.Ref σ Nat
  random : ST.Ref σ Random

abbrev M (σ : Type) := ReaderT (Ctx σ) (EST Exn σ)

variable {σ α β κ : Type}

def failwith (s : String) : M σ α := throw (.Failure s)
def bug (s : String) : M σ α := throw (.Bug s)
/-- A pure function that may raise `Failure`. -/
@[inline] def liftO (s : String) : Option α → M σ α
  | some x => pure x
  | none => failwith s

/-- `Random.bits` -/
def randomBits : M σ Nat := do (← read).random.modifyGet Random.next
/-- `Random.int` -/
partial def randomInt (n : Nat) : M σ Nat := do
  let r ← randomBits
  let v := r % n
  if r - v > 0x3FFFFFFF - n + 1 then randomInt n else return v
/-- Use up `n` random numbers, as making `n` nodes of a `Pmap` does. -/
def randomPriorities : Nat → M σ Unit
  | 0 => pure ()
  | n + 1 => do discard randomBits; randomPriorities n

/-! ### Lists (`Mlist`) and other functions of `Useful` -/

namespace Mlist

def foldl (f : α × β → β) (a : β) (l : List α) : β := l.foldl (fun acc x => f (x, acc)) a
def foldr (f : α × β → β) (a : β) (l : List α) : β := l.foldr (fun x acc => f (x, acc)) a
@[specialize] def foldlM {m : Type → Type} [Monad m] (f : α × β → m β) (a : β) (l : List α) : m β :=
  l.foldlM (fun acc x => f (x, acc)) a
def first (f : α → Option β) (l : List α) : Option β := l.findSome? f
def enumerate (l : List α) : List (Nat × α) := l.zipIdx.map fun (x, i) => (i, x)
/-- The first `n` elements reversed, and the others. -/
def revDivide (l : List α) (n : Nat) : List α × List α := go [] l n
where
  go (acc : List α) : List α → Nat → List α × List α
    | l, 0 => (acc, l)
    | [], _ => (acc, []) -- `Invalid_argument`
    | h :: t, n + 1 => go (h :: acc) t n
def updateNth (n : Nat) (x : α) (l : List α) : List α := l.set n x
/-- Sort by the values of a function, keeping the order of elements with equal values. -/
def sortMap (f : α → β) (cmp : β → β → Ordering) (l : List α) : List α :=
  match l with
  | [] | [_] => l
  | _ => ((l.map fun x => (f x, x)).mergeSort fun p q => cmp p.1 q.1 != .gt).map (·.2)

end Mlist

namespace Useful

def revCompare (cmp : α → α → Ordering) (x y : α) : Ordering := cmp y x
def lexCompare (cmp : α → α → Ordering) : List α → List α → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys => (cmp x y).then (lexCompare cmp xs ys)
def boolCompare : Bool → Bool → Ordering
  | false, true => .lt
  | true, false => .gt
  | _, _ => .eq
/-- `exp m x y z`: the product (`m`) of `z` and `y` factors `x` -/
partial def exp (m : α × α → α) (x : α) (y : Int) (z : α) : α :=
  if y = 0 then z else exp m (m (x, x)) (y.tdiv 2) (if y.tmod 2 = 0 then z else m (z, x))
/-- `[m; m + 1; ...]` with `len` elements -/
def interval (m len : Nat) : List Nat := List.range' m len
def divides (a b : Int) : Bool := b = 0 || (a ≠ 0 && b.tmod (a.natAbs : Int) = 0)
def stripSuffix (pred : Char → Bool) (s : String) : String :=
  String.ofList (s.toList.reverse.dropWhile pred).reverse

def newInt : M σ Nat := do (← read).generator.modifyGet fun n => (n, n + 1)
def newInts (k : Nat) : M σ (List Nat) := do
  (← read).generator.modifyGet fun n => (interval n k, n + k)

end Useful

/-! ### Finite sets

`Set.Make` of OCaml's library (version 4.14, by Xavier Leroy and others, LGPL 2.1 with linking
exception), with the names of upstream's `Mset.Make`. -/

inductive Mset (α : Type) where
  | Empty
  | Node (l : Mset α) (v : α) (r : Mset α) (h : Nat)
  deriving Inhabited

namespace Mset

def empty : Mset α := Empty

def height : Mset α → Nat
  | Empty => 0
  | Node _ _ _ h => h

def create (l : Mset α) (v : α) (r : Mset α) : Mset α := Node l v r (max l.height r.height + 1)

/-- One step of rebalancing if necessary. -/
def bal (l : Mset α) (v : α) (r : Mset α) : Mset α :=
  if l.height > r.height + 2 then
    match l with
    | Empty => create l v r
    | Node ll lv lr _ =>
      if ll.height ≥ lr.height then create ll lv (create lr v r) else
      match lr with
      | Empty => create l v r
      | Node lrl lrv lrr _ => create (create ll lv lrl) lrv (create lrr v r)
  else if r.height > l.height + 2 then
    match r with
    | Empty => create l v r
    | Node rl rv rr _ =>
      if rr.height ≥ rl.height then create (create l v rl) rv rr else
      match rl with
      | Empty => create l v r
      | Node rll rlv rlr _ => create (create l v rll) rlv (create rlr rv rr)
  else create l v r

def singleton (x : α) : Mset α := Node Empty x Empty 1

def add_min_element (x : α) : Mset α → Mset α
  | Empty => singleton x
  | Node l v r _ => bal (add_min_element x l) v r
def add_max_element (x : α) : Mset α → Mset α
  | Empty => singleton x
  | Node l v r _ => bal l v (add_max_element x r)

def join (l : Mset α) (v : α) (r : Mset α) : Mset α :=
  match l, r with
  | Empty, _ => add_min_element v r
  | _, Empty => add_max_element v l
  | Node ll lv lr lh, Node rl rv rr rh =>
    if lh > rh + 2 then bal ll lv (join lr v (Node rl rv rr rh))
    else if rh > lh + 2 then bal (join (Node ll lv lr lh) v rl) rv rr
    else create (Node ll lv lr lh) v (Node rl rv rr rh)
termination_by sizeOf l + sizeOf r

/-- The smallest element (`pick`). -/
def pick : Mset α → Option α
  | Empty => none
  | Node Empty v _ _ => some v
  | Node l _ _ _ => pick l
def remove_min_elt : Mset α → Mset α
  | Empty => Empty
  | Node Empty _ r _ => r
  | Node l v r _ => bal (remove_min_elt l) v r

def merge (s t : Mset α) : Mset α :=
  match s, pick t with
  | Empty, _ => t
  | _, none => s
  | _, some m => bal s m (remove_min_elt t)
def concat (s t : Mset α) : Mset α :=
  match s, pick t with
  | Empty, _ => t
  | _, none => s
  | _, some m => join s m (remove_min_elt t)

def null : Mset α → Bool
  | Empty => true
  | _ => false
def size : Mset α → Nat
  | Empty => 0
  | Node l _ r _ => l.size + 1 + r.size

/-- From the smallest to the largest element; `foldr` upstream is the same function. -/
@[specialize] def fold (f : α → β → β) : Mset α → β → β
  | Empty, acc => acc
  | Node l v r _, acc => fold f r (f v (fold f l acc))
@[inline] def foldl (f : α × β → β) (a : β) (s : Mset α) : β := s.fold (fun x acc => f (x, acc)) a
@[inline] def foldr (f : α × β → β) (a : β) (s : Mset α) : β := foldl f a s
@[specialize] def foldlM {m : Type → Type} [Monad m] (f : α × β → m β) (a : β) : Mset α → m β
  | Empty => pure a
  | Node l v r _ => do foldlM f (← f (v, ← foldlM f a l)) r
def toList (s : Mset α) : List α := go s []
where
  go : Mset α → List α → List α
    | Empty, acc => acc
    | Node l v r _, acc => go l (v :: go r acc)
/-- The values of `f`, in the reverse order. -/
def transform (f : α → β) (s : Mset α) : List β := s.fold (fun x acc => f x :: acc) []
def count (p : α → Bool) (s : Mset α) : Nat := s.fold (fun x c => if p x then c + 1 else c) 0
@[specialize] def firstl (f : α → Option β) : Mset α → Option β
  | Empty => none
  | Node l v r _ => (firstl f l).orElse fun _ => (f v).orElse fun _ => firstl f r
@[inline] def findl (p : α → Bool) (s : Mset α) : Option α :=
  s.firstl fun x => if p x then some x else none

/-- As in OCaml, first the root and then the subtrees. -/
@[specialize] def «exists» (p : α → Bool) : Mset α → Bool
  | Empty => false
  | Node l v r _ => p v || «exists» p l || «exists» p r
@[specialize] def existsM {m : Type → Type} [Monad m] (p : α → m Bool) : Mset α → m Bool
  | Empty => pure false
  | Node l v r _ => do
    if ← p v then return true
    if ← existsM p l then return true
    existsM p r
def all (p : α → Bool) (s : Mset α) : Bool := !s.exists fun x => !p x

variable [Ord α]

/-- `add s x` -/
def add (s : Mset α) (x : α) : Mset α :=
  match s with
  | Empty => singleton x
  | Node l v r h => match compare x v with
    | .eq => Node l v r h
    | .lt => bal (add l x) v r
    | .gt => bal l v (add r x)
def split (x : α) : Mset α → Mset α × Bool × Mset α
  | Empty => (Empty, false, Empty)
  | Node l v r _ => match compare x v with
    | .eq => (l, true, r)
    | .lt => let (ll, pres, rl) := split x l; (ll, pres, join rl v r)
    | .gt => let (lr, pres, rr) := split x r; (join l v lr, pres, rr)
def member (x : α) : Mset α → Bool
  | Empty => false
  | Node l v r _ => match compare x v with
    | .eq => true
    | .lt => member x l
    | .gt => member x r
def delete (s : Mset α) (x : α) : Mset α :=
  match s with
  | Empty => Empty
  | Node l v r _ => match compare x v with
    | .eq => merge l r
    | .lt => bal (delete l x) v r
    | .gt => bal l v (delete r x)

partial def union (s t : Mset α) : Mset α :=
  match s, t with
  | Empty, t => t
  | s, Empty => s
  | Node l1 v1 r1 h1, Node l2 v2 r2 h2 =>
    if h1 ≥ h2 then
      if h2 = 1 then add s v2 else
      let (l2, _, r2) := split v1 t
      join (union l1 l2) v1 (union r1 r2)
    else
      if h1 = 1 then add t v1 else
      let (l1, _, r1) := split v2 s
      join (union l1 l2) v2 (union r1 r2)
def intersect (s t : Mset α) : Mset α :=
  match s, t with
  | Empty, _ => Empty
  | _, Empty => Empty
  | Node l1 v1 r1 _, t => match split v1 t with
    | (l2, false, r2) => concat (intersect l1 l2) (intersect r1 r2)
    | (l2, true, r2) => join (intersect l1 l2) v1 (intersect r1 r2)
def difference (s t : Mset α) : Mset α :=
  match s, t with
  | Empty, _ => Empty
  | s, Empty => s
  | Node l1 v1 r1 _, t => match split v1 t with
    | (l2, false, r2) => join (difference l1 l2) v1 (difference r1 r2)
    | (l2, true, r2) => concat (difference l1 l2) (difference r1 r2)

/-- What remains of a traversal. -/
private def rest : Mset α → List (α × Mset α) → List (α × Mset α)
  | Empty, e => e
  | Node l v r _, e => rest l ((v, r) :: e)
/-- Lexicographic comparison of the elements in their order. -/
protected partial def compare (s t : Mset α) : Ordering := go (rest s []) (rest t [])
where
  go : List (α × Mset α) → List (α × Mset α) → Ordering
    | [], [] => .eq
    | [], _ => .lt
    | _, [] => .gt
    | (v1, r1) :: e1, (v2, r2) :: e2 => match compare v1 v2 with
      | .eq => go (rest r1 e1) (rest r2 e2)
      | c => c
def equal (s t : Mset α) : Bool := s.compare t == .eq
def subset (s t : Mset α) : Bool := s.all (member · t)

/-- As upstream, the last elements are added first. -/
def fromList (l : List α) : Mset α := l.foldr (fun x s => add s x) Empty
def intersectList : List (Mset α) → Mset α
  | [] => Empty
  | s :: ss => ss.foldr intersect s

end Mset

/-! ### Finite maps

`Map.Make` with the names of upstream's `Mmap.Make`: here sorted lists, for small maps. -/

abbrev Mmap (κ β : Type) := List (κ × β)

namespace Mmap

def newMap : Mmap κ β := []
def null (m : Mmap κ β) : Bool := m.isEmpty
def size (m : Mmap κ β) : Nat := m.length
def toList (m : Mmap κ β) : List (κ × β) := m
/-- From the smallest to the largest key; `foldr` upstream is the same function. -/
@[specialize] def foldl {γ : Type} (f : κ × β × γ → γ) (a : γ) (m : Mmap κ β) : γ :=
  List.foldl (fun s kx => f (kx.1, kx.2, s)) a m
@[inline] def filter (f : κ × β → Bool) (m : Mmap κ β) : Mmap κ β := List.filter f m
@[specialize] def mapPartial {γ : Type} (f : κ × β → Option γ) (m : Mmap κ β) : Mmap κ γ :=
  m.filterMap fun (k, x) => (f (k, x)).map (k, ·)
@[specialize] def transform {γ : Type} (f : β → γ) (m : Mmap κ β) : Mmap κ γ :=
  m.map fun (k, x) => (k, f x)
@[inline] def «exists» (f : κ × β → Bool) (m : Mmap κ β) : Bool := m.any f

variable [Ord κ]

def peek (m : Mmap κ β) (k : κ) : Option β :=
  match m with
  | [] => none
  | (k', x) :: m => match compare k k' with
    | .eq => some x
    | .lt => none
    | .gt => peek m k
def inDomain (k : κ) (m : Mmap κ β) : Bool := (peek m k).isSome
def insert (m : Mmap κ β) (kx : κ × β) : Mmap κ β :=
  match m with
  | [] => [kx]
  | kx' :: m => match compare kx.1 kx'.1 with
    | .eq => kx :: m
    | .lt => kx :: kx' :: m
    | .gt => kx' :: insert m kx
def delete (m : Mmap κ β) (k : κ) : Mmap κ β :=
  match m with
  | [] => []
  | kx' :: m => match compare k kx'.1 with
    | .eq => m
    | .lt => kx' :: m
    | .gt => kx' :: delete m k
/-- As upstream, the last elements are inserted first. -/
def fromList (l : List (κ × β)) : Mmap κ β := l.foldr (fun kx m => insert m kx) []
/-- The function is applied to pairs of elements with the same key. -/
@[specialize] def union (f : (κ × β) × (κ × β) → Option β) (m n : Mmap κ β) : Mmap κ β :=
  match m, n with
  | [], n => n
  | m, [] => m
  | kx :: m, ky :: n => match compare kx.1 ky.1 with
    | .lt => kx :: union f m (ky :: n)
    | .gt => ky :: union f (kx :: m) n
    | .eq => match f (kx, ky) with
      | some z => (kx.1, z) :: union f m n
      | none => union f m n

end Mmap

/-- Integers as keys -/
abbrev Intmap (β : Type) := Std.TreeMap Int β
abbrev Intset := Std.TreeSet Int

/-! ### Leftist heaps, as in Purely Functional Data Structures, by Chris Okasaki -/

inductive HeapNode (α : Type) where
  | Em
  | Tr (rank : Nat) (x : α) (a b : HeapNode α)
  deriving Inhabited

structure Heap (α : Type) where
  cmp : α → α → Ordering
  size : Nat
  node : HeapNode α

namespace Heap
open HeapNode

def rank : HeapNode α → Nat
  | Em => 0
  | Tr r _ _ _ => r
def makeT (x : α) (a b : HeapNode α) : HeapNode α :=
  if rank a ≥ rank b then Tr (rank b + 1) x a b else Tr (rank a + 1) x b a
partial def merge (cmp : α → α → Ordering) (h1 h2 : HeapNode α) : HeapNode α :=
  match h1, h2 with
  | h, Em => h
  | Em, h => h
  | Tr _ x a1 b1, Tr _ y a2 b2 =>
    if cmp x y == .gt then makeT y a2 (merge cmp h1 b2) else makeT x a1 (merge cmp b1 h2)
def newHeap (cmp : α → α → Ordering) : Heap α := ⟨cmp, 0, Em⟩
def add (h : Heap α) (x : α) : Heap α :=
  { h with size := h.size + 1, node := merge h.cmp (Tr 1 x Em Em) h.node }
def null (h : Heap α) : Bool := h.size = 0
def top (h : Heap α) : Option α :=
  match h.node with
  | Em => none
  | Tr _ x _ _ => some x
def remove (h : Heap α) : Option (α × Heap α) :=
  match h.node with
  | Em => none
  | Tr _ x a b => some (x, { h with size := h.size - 1, node := merge h.cmp a b })
partial def toList (h : Heap α) : List α :=
  match h.remove with
  | none => []
  | some (x, h) => x :: h.toList

end Heap

/-! ### Names -/

abbrev Name := String

namespace Name

/-- The order of the bytes, as in OCaml. -/
@[inline] protected def compare (a b : Name) : Ordering :=
  if a == b then .eq else if a < b then .lt else .gt
instance (priority := high) : Ord Name := ⟨Name.compare⟩

def «prefix» : String := "_"
def numName (i : Nat) : Name := «prefix» ++ toString i
def newName : M σ Name := return numName (← Useful.newInt)
def newNames (n : Nat) : M σ (List Name) := return (← Useful.newInts n).map numName

partial def variantPrime (avoid : Name → Bool) (n : Name) : Name :=
  if avoid n then variantPrime avoid (n ++ "'") else n
partial def variantNum (avoid : Name → Bool) (n : Name) : Name :=
  if !avoid n then n else
  let n := Useful.stripSuffix (fun c => c == '\'' || c.isDigit) n
  let rec variant (i : Nat) : Name :=
    let n_i := n ++ toString i
    if avoid n_i then variant (i + 1) else n_i
  variant 0

abbrev Map (β : Type) := Mmap Name β
abbrev Set := Mset Name

end Name

/-! ### Name/arity pairs -/

abbrev NameArity := Name × Nat

namespace NameArity

def nary (i : Nat) (n_i : NameArity) : Bool := n_i.2 = i
def nullary := nary 0
def unary := nary 1
def binary := nary 2
def ternary := nary 3
protected def compare (a b : NameArity) : Ordering :=
  match Name.compare a.1 b.1 with
  | .eq => compare a.2 b.2
  | c => c
instance (priority := high) : Ord NameArity := ⟨NameArity.compare⟩
def equal (a b : NameArity) : Bool := a.2 == b.2 && a.1 == b.1

/-- Small maps, for the nets. -/
abbrev Map (β : Type) := Mmap NameArity β
abbrev Set := Mset NameArity
def Set.allNullary (s : Set) : Bool := s.all nullary

end NameArity

end HOL.Metis_prover
