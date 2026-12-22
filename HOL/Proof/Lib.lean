import HOL.Proof.Monad
import Std.Data.TreeMap
/-
The rest of `lib.ml` of HOL Light (John Harrison; see its LICENSE): the functions that the port of the
core does not need, or for which Lean has its own under another name, for code that is ported later.
Those that are used in the core are in `HOL/Proof/Monad.lean`.

They are in the namespace `HOL.Lib`, since many have the names of functions of Lean: write
`open HOL.Lib in`, or `Lib.applyd`.  Functions that cannot fail are pure; the others are in `HolM`, with
upstream's messages.  In place of the polymorphic `compare` they use the instance of `Ord`.
-/
namespace HOL.Lib
variable {α β γ δ : Type}

/-! ### Combinators -/

@[inline] def curry (f : α × β → γ) (x : α) (y : β) : γ := f (x, y)
@[inline] def uncurry (f : α → β → γ) (p : α × β) : γ := f p.1 p.2
/-- `F_F` -/
@[inline] def F_F (f : α → γ) (g : β → δ) (p : α × β) : γ × δ := (f p.1, g p.2)

/-! ### Lists -/

def map (f : α → β) (l : List α) : List β := l.map f
def mapi (f : Nat → α → β) (l : List α) : List β := l.mapIdx f
def rev (l : List α) : List α := l.reverse
def length (l : List α) : Nat := l.length
def filter (p : α → Bool) (l : List α) : List α := l.filter p
def flat (l : List (List α)) : List α := l.flatten
/-- The elements with the property, and the others -/
def partition (p : α → Bool) (l : List α) : List α × List α := l.partition p
def replicate (x : α) (n : Int) : List α := List.replicate n.toNat x
/-- Upstream `m--n`; two dashes begin a comment in Lean. -/
def range (m n : Int) : List Int := (List.range (n + 1 - m).toNat).map fun i => m + Int.ofNat i
def forall_ (p : α → Bool) (l : List α) : Bool := l.all p
def exists_ (p : α → Bool) (l : List α) : Bool := l.any p
/-- False for lists of different lengths -/
def forall2 (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | x :: l, y :: m => p x y && forall2 p l m
  | _, _ => false
def find_index (p : α → Bool) (l : List α) : Option Nat := l.findIdx? p
def itlist2 (f : α → β → γ → γ) (l : List α) (m : List β) (b : γ) : HolM γ :=
  itlist2M (fun x y z => pure (f x y z)) l m b
def rev_itlist2 (f : α → β → γ → γ) (l : List α) (m : List β) (b : γ) : HolM γ :=
  rev_itlist2M (fun x y z => pure (f x y z)) l m b
def unzip (l : List (α × β)) : List α × List β := l.unzip
def allpairs (f : α → β → γ) (l : List α) (m : List β) : List γ := l.flatMap fun x => m.map (f x)
/-- Run a function on all elements, in their order. -/
def do_list (f : α → HolM Unit) (l : List α) : HolM Unit := l.forM f
/-- Remove duplicates that stand next to each other. -/
def uniq [Ord α] (l : List α) : List α := setify.uniq compare l
/-- Upstream `qmap` keeps the list if nothing changes, to save memory. -/
def qmap (f : α → α) (l : List α) : List α := l.map f
/-- Merge two lists; `ord x y` says that `x` stands before `y`. -/
def merge (ord : α → α → Bool) : List α → List α → List α
  | [], m => m
  | l, [] => l
  | x :: l, y :: m => if ord x y then x :: merge ord l (y :: m) else y :: merge ord (x :: l) m
/-- Merge neighbours again and again, as upstream, which matters for the order of equal elements. -/
partial def mergesort (ord : α → α → Bool) (l : List α) : List α :=
  if l.isEmpty then [] else pairs [] (l.map ([·]))
where
  pairs : List (List α) → List (List α) → List α
    | [s], [] => s
    | l, [] => pairs [] l
    | l, [s] => pairs (s :: l) []
    | l, s :: s' :: ss => pairs (merge ord s s' :: l) ss
def increasing [Ord β] (f : α → β) (x y : α) : Bool := compare (f x) (f y) == .lt
def decreasing [Ord β] (f : α → β) (x y : α) : Bool := compare (f x) (f y) == .gt

/-! ### Sets as lists, for a given equality -/

/-- `mem'` -/
def mem' (eq : α → α → Bool) (x : α) (l : List α) : Bool := l.any (eq x)
/-- `insert'` -/
def insert' (eq : α → α → Bool) (x : α) (l : List α) : List α := if mem' eq x l then l else x :: l
/-- `union'` -/
def union' (eq : α → α → Bool) (l m : List α) : List α := itlist (insert' eq) l m
/-- `unions'` -/
def unions' (eq : α → α → Bool) (l : List (List α)) : List α := itlist (union' eq) l []
/-- `subtract'` -/
def subtract' (eq : α → α → Bool) (l m : List α) : List α := l.filter fun x => !mem' eq x m

/-! ### Strings and numbers -/

def implode (l : List String) : String := String.join l
def explode (s : String) : List String := s.toList.map toString
def gcd (x y : Int) : Int := Int.gcd x y
def gcd_num (x y : Int) : Int := Int.gcd x y
def lcm_num (x y : Int) : Int := Int.lcm x y
def pow2 (n : Int) : Rat := (2 : Rat) ^ n
def pow10 (n : Int) : Rat := (10 : Rat) ^ n
def numdom (r : Rat) : Rat × Rat := (r.num, r.den)
def numerator (r : Rat) : Rat := r.num
def denominator (r : Rat) : Rat := r.den
def string_of_num_nary (b n : Nat) : String := String.ofList (Nat.toDigits b n)
def string_of_num_hex (n : Nat) : String := "0x" ++ string_of_num_nary 16 n

/-! ### Finite partial functions

Upstream's are Patricia trees over hash values.  Here they are search trees, so that `foldl`, `foldr` and
`choose` go through the arguments in ascending order; upstream the order depends on the hash values. -/

/-- `('a,'b)func` -/
abbrev Func (α β : Type) [Ord α] := Std.TreeMap α β

variable [Ord α]

def undefined : Func α β := {}
def is_undefined (f : Func α β) : Bool := f.isEmpty
def mapf (h : β → γ) (f : Func α β) : Func α γ := Std.TreeMap.map (fun _ y => h y) f
def foldl (h : γ → α → β → γ) (a : γ) (f : Func α β) : γ := Std.TreeMap.foldl h a f
def foldr (h : α → β → γ → γ) (f : Func α β) (a : γ) : γ := Std.TreeMap.foldr h a f
def graph (f : Func α β) : List (α × β) := f.toList
def dom (f : Func α β) : List α := f.keys
def ran [Ord β] (f : Func α β) : List β := setify compare f.values
def applyd (f : Func α β) (d : α → HolM β) (x : α) : HolM β :=
  match f[x]? with
  | some y => pure y
  | none => d x
def apply (f : Func α β) (x : α) : HolM β := applyd f (fun _ => failwith "apply") x
def tryapplyd (f : Func α β) (x : α) (d : β) : β := f.getD x d
def defined (f : Func α β) (x : α) : Bool := f.contains x
def undefine (x : α) (f : Func α β) : Func α β := f.erase x
/-- `(x |-> y) f`: change `f` at one argument. -/
def update (x : α) (y : β) (f : Func α β) : Func α β := f.insert x y
scoped infixr:67 " |-> " => update
/-- `x |=> y`: defined at one argument only. -/
def single (x : α) (y : β) : Func α β := update x y undefined
scoped infixr:67 " |=> " => single
/-- The union, with `op` where both are defined, and undefined where the value then satisfies `z`. -/
def combine (op : β → β → β) (z : β → Bool) (f g : Func α β) : Func α β :=
  g.foldl (init := f) fun f x y =>
    match f[x]? with
    | none => f.insert x y
    | some y' => let v := op y' y; if z v then f.erase x else f.insert x v
/-- Some argument with its value -/
def choose (f : Func α β) : HolM (α × β) :=
  getOrFail "choose: completely undefined function" f.minEntry?

end HOL.Lib
