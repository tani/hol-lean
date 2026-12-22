import HOL.Syntax.Basics
/-
Term nets, following `nets.ml` of HOL Light (John Harrison; idea of the net
representation from the HOL88 implementation): a finite-map structure from term
patterns to values, giving a superset of the patterns that match a term.

Matching is performed from the left of a combination, and even in iterated
combinations the head comes first.  A pattern whose head is a variable that can be
instantiated counts as a variable.
-/
namespace HOL

/-- Labels of edges out of a node: `vnet` is a variable that can be instantiated,
`lcnet` a local constant, `cnet` a constant and `lnet` an abstraction; the number
is that of the arguments. -/
inductive TermLabel where
  | vnet
  | lcnet (s : String) (n : Nat)
  | cnet (s : String) (n : Nat)
  | lnet (n : Nat)

/-- Ordering of keys of nets. -/
def netCmp (a b : String × Nat) : Ordering := (compare a.1 b.1).then (compare a.2 b.2)

inductive Net (α : Type) where
  | node (vnet : Option (Net α))
      (cnets : Std.TreeMap.Raw (String × Nat) (Net α) netCmp)
      (lcnets : Std.TreeMap.Raw (String × Nat) (Net α) netCmp)
      (lnets : Std.TreeMap.Raw Nat (Net α) compare)
      (tips : List α)

variable {α : Type}

def empty_net : Net α := .node none {} {} {} []
instance : Inhabited (Net α) := ⟨empty_net⟩

/-- `enter cmp lconsts (tm,elem) net`: insert an element.

The elements stored at one node are kept sorted by `cmp`, and an element that is
`.eq` to a stored one is dropped.  Upstream uses the polymorphic `compare`; where
that fails since the elements contain functions, `cmp` must return `.gt` ("not
smaller"), and the new element is stored after the others. -/
partial def enter (cmp : α → α → Ordering) (lconsts : List Term) (p : Term × α) (net : Net α) :
    Net α := update [p.1] net
where
  label (tm : Term) : TermLabel × List Term :=
    match strip_comb tm with
    | (.const c _, args) => (.cnet c args.length, args)
    | (.abs x ty bod, args) =>
      let bv := .var x ty
      let bod := if mem bv lconsts then
          match variant lconsts bv with
          | .var x' _ => (Kernel.vsubst? [(.var x' ty, (x, ty))] bod).getD bod
          | _ => bod
        else bod
      (.lnet args.length, bod :: args)
    | (.var x ty, args) =>
      if mem (.var x ty) lconsts then (.lcnet x args.length, args) else (.vnet, [])
    | _ => (.vnet, []) -- impossible
  sinsert (x : α) : List α → List α
    | [] => [x]
    | h :: t => match cmp x h with
      | .eq => h :: t
      | .lt => x :: h :: t
      | .gt => h :: sinsert x t
  update : List Term → Net α → Net α
    | [], .node v c lc l tips => .node v c lc l (sinsert p.2 tips)
    | tm :: rtms, .node v c lc l tips =>
      let (lab, ntms) := label tm
      let upd (child : Option (Net α)) := update (ntms ++ rtms) (child.getD empty_net)
      match lab with
      | .vnet => .node (some (upd v)) c lc l tips
      | .cnet s n => .node v (c.insert (s, n) (upd c[(s, n)]?)) lc l tips
      | .lcnet s n => .node v c (lc.insert (s, n) (upd lc[(s, n)]?)) l tips
      | .lnet n => .node v c lc (l.insert n (upd l[n]?)) tips

/-- `lookup tm net`: the elements whose patterns may match the term. -/
partial def lookup (tm : Term) (net : Net α) : List α := follow [tm] net
where
  follow : List Term → Net α → List α
    | [], .node _ _ _ _ tips => tips
    | tm :: rtms, .node v c lc l _ =>
      let (op, args) := strip_comb tm
      let n := args.length
      let (child, ntms) := match op with
        | .const s _ => (c[(s, n)]?, args)
        | .var s _ => (lc[(s, n)]?, args)
        | .abs _ _ b => (l[n]?, b :: args)
        | _ => (none, []) -- impossible
      let coll := match child with
        | none => []
        | some child => follow (ntms ++ rtms) child
      match v with
      | none => coll
      | some v => coll ++ follow rtms v

/-- `merge_nets (net1,net2)`, for nets with the same `cmp`; code from Don Syme's hol-lite. -/
partial def merge_nets (cmp : α → α → Ordering) : Net α × Net α → Net α
  | (.node v₁ c₁ lc₁ l₁ t₁, .node v₂ c₂ lc₂ l₂ t₂) =>
    let v := match v₁, v₂ with
      | some a, some b => some (merge_nets cmp (a, b))
      | some a, none => some a
      | none, b => b
    let m a b := merge_nets cmp (a, b)
    .node v (c₁.mergeWith (fun _ => m) c₂) (lc₁.mergeWith (fun _ => m) lc₂)
      (l₁.mergeWith (fun _ => m) l₂) (set_merge t₁ t₂)
where
  set_merge : List α → List α → List α
    | [], l => l
    | l, [] => l
    | h₁ :: t₁, h₂ :: t₂ => match cmp h₁ h₂ with
      | .eq => h₁ :: set_merge t₁ t₂
      | .lt => h₁ :: set_merge t₁ (h₂ :: t₂)
      | .gt => h₂ :: set_merge (h₁ :: t₁) t₂

end HOL
