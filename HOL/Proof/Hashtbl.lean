import HOL.Kernel.Order
import Std.Data.HashMap
/-
Hash tables with terms and types as keys, and the order in which OCaml's `Hashtbl`
enumerates such keys.

The rule of `smt.ml` goes through some of its hash tables with `Hashtbl.fold`, so the order in
which it tries instances depends on the hash function of OCaml.  To make the same
search, `KeyOrder` keeps keys in the order of OCaml's tables: `ocamlHash` is the function
`Hashtbl.hash` on the values that represent terms and types in upstream's `fusion.ml`.
For looking keys up, ordinary hash maps with a simpler hash function are used.
-/
namespace HOL

/-! ### A bounded hash function for looking up -/

private def fuelHashTy : Nat → Ty → UInt64
  | 0, _ => 7
  | _, .bool => 11
  | _, .var s => mixHash 13 (hash s)
  | n+1, .fn a b => mixHash (fuelHashTy n a) (mixHash 17 (fuelHashTy n b))
  | n+1, .app c l => match l with
    | [] => hash c
    | a :: _ => mixHash (hash c) (fuelHashTy n a)

private def fuelHashTm : Nat → Term → UInt64
  | 0, _ => 19
  | _, .var x ty => mixHash (hash x) (fuelHashTy 2 ty)
  | _, .const c ty => mixHash 23 (mixHash (hash c) (fuelHashTy 2 ty))
  | n+1, .comb s t => mixHash (fuelHashTm n s) (mixHash 29 (fuelHashTm n t))
  | n+1, .abs x ty b => mixHash (hash x) (mixHash (fuelHashTy 2 ty) (fuelHashTm n b))

/-- Only the top of a term is looked at. -/
instance : Hashable Term := ⟨fuelHashTm 6⟩
instance : Hashable Ty := ⟨fuelHashTy 4⟩

/-- Equality with shortcuts for equal pointers. -/
@[instance_reducible] def fastBEqTerm : BEq Term := ⟨fun a b => @decide _ (Term.fastEq a b)⟩
@[instance_reducible] def fastBEqTy : BEq Ty := ⟨fun a b => @decide _ (Ty.fastEq a b)⟩

abbrev TermMap (α : Type) := @Std.HashMap Term α fastBEqTerm inferInstance
abbrev TyMap (α : Type) := @Std.HashMap Ty α fastBEqTy inferInstance

/-! ### `Hashtbl.hash` -/

namespace OCaml

@[inline] private def rotl (x : UInt32) (r : UInt32) : UInt32 := (x <<< r) ||| (x >>> (32 - r))

/-- `caml_hash_mix_uint32` -/
@[inline] private def mix (h d : UInt32) : UInt32 :=
  let d := rotl (d * 0xcc9e2d51) 15 * 0x1b873593
  rotl (h ^^^ d) 13 * 5 + 0xe6546b64

@[inline] private def finalMix (h : UInt32) : UInt32 :=
  let h := (h ^^^ (h >>> 16)) * 0x85ebca6b
  let h := (h ^^^ (h >>> 13)) * 0xc2b2ae35
  h ^^^ (h >>> 16)

/-- `caml_hash_mix_string` -/
private def mixString (h : UInt32) (s : String) : UInt32 := Id.run do
  let b := s.toUTF8
  let len := b.size
  let byte (i : Nat) : UInt32 := (b.get! i).toUInt32
  let mut h := h
  for k in [0 : len / 4] do
    let i := 4 * k
    h := mix h (byte i ||| (byte (i+1) <<< 8) ||| (byte (i+2) <<< 16) ||| (byte (i+3) <<< 24))
  let i := len / 4 * 4
  let r := len % 4
  if r > 0 then
    let mut w := byte i
    if r > 1 then w := w ||| (byte (i+1) <<< 8)
    if r > 2 then w := w ||| (byte (i+2) <<< 16)
    h := mix h w
  return h ^^^ len.toUInt32

/-- The values that occur in the representation of a term. -/
private inductive Obj where
  | tm (t : Term)
  | ty (t : Ty)
  | tys (l : List Ty)
  | str (s : String)
  deriving Inhabited

/-- The header of a block: its size and its tag. -/
@[inline] private def header (size tag : UInt32) : UInt32 := (size <<< 10) ||| tag

/-- The mixing of one value, and its fields. -/
private def visit (h : UInt32) : Obj → UInt32 × Bool × List Obj
  | .tm (.var x ty) => (mix h (header 2 0), false, [.str x, .ty ty])
  | .tm (.const c ty) => (mix h (header 2 1), false, [.str c, .ty ty])
  | .tm (.comb s t) => (mix h (header 2 2), false, [.tm s, .tm t])
  | .tm (.abs x ty b) => (mix h (header 2 3), false, [.tm (.var x ty), .tm b])
  | .ty (.var v) => (mix h (header 1 0), false, [.str v])
  | .ty .bool => (mix h (header 2 1), false, [.str "bool", .tys []])
  | .ty (.fn a b) => (mix h (header 2 1), false, [.str "fun", .tys [a, b]])
  | .ty (.app c l) => (mix h (header 2 1), false, [.str c, .tys l])
  | .tys [] => (mix h 1, true, [])
  | .tys (a :: l) => (mix h (header 2 0), false, [.ty a, .tys l])
  | .str s => (mixString h s, true, [])

/-- `caml_hash 10 100 0`: breadth first, until 10 meaningful values are found, with at most
100 values in the queue. -/
private def hashObj (o : Obj) : Nat := Id.run do
  let mut queue : Array Obj := #[o]
  let mut h : UInt32 := 0
  let mut num := 10
  for rd in [0 : 100] do
    if num = 0 then break
    let some v := queue[rd]? | break
    let (h', leaf, fields) := visit h v
    h := h'
    if leaf then num := num - 1
    for f in fields do
      if queue.size < 100 then queue := queue.push f
  return (finalMix h &&& 0x3FFFFFFF).toNat

end OCaml

/-- `Hashtbl.hash` on terms and on types -/
class OCamlHash (α : Type) where
  ocamlHash : α → Nat
instance : OCamlHash Term := ⟨fun t => OCaml.hashObj (.tm t)⟩
instance : OCamlHash Ty := ⟨fun t => OCaml.hashObj (.ty t)⟩

/-- The keys of a table that OCaml makes with `Hashtbl.create`, in its buckets. -/
structure KeyOrder (α : Type) where
  buckets : Array (List (Nat × α))
  size : Nat := 0

namespace KeyOrder
variable {α : Type}

/-- `Hashtbl.create n`; the number of buckets is the least power of 2 from 16 on that is `≥ n`. -/
def create (n : Nat) : KeyOrder α where
  buckets := Array.replicate (go 16 n) []
where
  go (k : Nat) : Nat → Nat
    | 0 => k
    | m+1 => if k ≥ n then k else go (2 * k) m

/-- `Hashtbl.add`, for a new key -/
def add [OCamlHash α] (o : KeyOrder α) (a : α) : KeyOrder α :=
  let h := OCamlHash.ocamlHash a
  let n := o.buckets.size
  let buckets := o.buckets.modify (h % n) ((h, a) :: ·)
  let size := o.size + 1
  if size > 2 * n then
    -- `Hashtbl.resize` keeps the order of the elements within the new buckets
    let new := buckets.foldl (init := Array.replicate (2 * n) []) fun new l =>
      l.foldr (fun p new => new.modify (p.1 % (2 * n)) (p :: ·)) new
    { buckets := new, size }
  else { buckets, size }

/-- `Hashtbl.fold f tbl b`, for the keys -/
@[specialize] def fold {β : Type} (o : KeyOrder α) (f : α → β → β) (b : β) : β :=
  o.buckets.foldl (fun b l => l.foldl (fun b (_, a) => f a b) b) b

end KeyOrder
end HOL
