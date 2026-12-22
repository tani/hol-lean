/-
A small pretty printing engine that breaks lines like OCaml's `Format` library,
which the printer of HOL Light uses.  Text is a sequence of tokens; boxes contain
break hints.  This is an independent implementation of the documented behaviour
(D. C. Oppen, "Prettyprinting", TOPLAS 1980): instead of a queue whose elements
are updated, first the size of every box and break is computed, and then the
moments at which the queue would have been emptied are replayed.
-/
namespace HOL.Format

inductive Box where
  /-- broken at every hint -/
  | v
  /-- never broken -/
  | h
  /-- broken at every hint, or not at all -/
  | hv
  /-- broken where the next part does not fit -/
  | hov
  /-- like `hov`, but also broken if that reduces the indentation -/
  | box
  deriving DecidableEq, Repr, Inhabited

inductive Tok where
  | text (s : String)
  /-- `pp_print_break`: that many spaces, or a new line with this offset -/
  | brk (spaces : Nat) (offset : Int)
  /-- open a box with additional indentation -/
  | opn (b : Box) (indent : Int)
  | cls
  deriving Repr, Inhabited

/-- The nesting depth from which on text is replaced by a dot. -/
def maxBoxes : Nat := 100

/-- Replace the contents of too deeply nested boxes by an ellipsis. -/
def elide (toks : Array Tok) : Array Tok := Id.run do
  let mut out := #[]
  let mut depth := 1
  for t in toks do
    match t with
    | .opn .. =>
      depth := depth + 1
      if depth < maxBoxes then out := out.push t
      else if depth = maxBoxes then out := out.push (.text ".")
    | .cls =>
      if depth < maxBoxes then out := out.push t
      depth := depth - 1
    | _ => if depth < maxBoxes then out := out.push t
  return out

def Tok.length : Tok → Nat
  | .text s => s.length
  | .brk n _ => n
  | _ => 0

/-- For every box or break: its size, and the token at which that is known.  A box
extends to its end, and a break to the end of the next one of the same box or to
the end of the box. -/
def sizes (toks : Array Tok) : Array (Option (Nat × Nat)) := Id.run do
  let mut out := Array.replicate toks.size none
  -- for each open box its beginning and its last break, as (token, text before it)
  let mut boxes : List (Option (Nat × Nat) × Option (Nat × Nat)) := [(none, none)]
  let mut total := 0
  for i in [0:toks.size] do
    let t := toks[i]!
    let before := total
    total := total + t.length
    match t, boxes with
    | .text _, _ | _, [] => pure ()
    | .opn .., _ => boxes := (some (i, before), none) :: boxes
    | .brk .., (b, k) :: bs =>
      if let some (j, n) := k then out := out.set! j (some (total - n, i))
      boxes := (b, some (i, before)) :: bs
    | .cls, (b, k) :: bs =>
      if let some (j, n) := k then out := out.set! j (some (total - n, i))
      if let some (j, n) := b then out := out.set! j (some (total - n, i))
      boxes := bs
  return out

structure State where
  /-- position on the line, counted from the indentation, even if that is negative -/
  col : Int := 0
  indent : Int := 0
  atStart : Bool := true
  /-- open boxes: how they are broken (`none`: they fit), and the indentation -/
  boxes : List (Option Box × Int) := []
  out : String := ""

def newline (margin : Nat) (s : State) (indent : Int) : State :=
  let i := min ((margin : Int) - 10) indent
  { s with out := (s.out.push '\n').pushn ' ' i.toNat, col := i, indent := i, atStart := true }

/-- Print one token of the given size (`none`: more than a line). -/
def step (margin : Nat) (s : State) (t : Tok) (size : Option Nat) : State :=
  let tooBig := match size with
    | none => true
    | some n => n + s.col > margin
  match t with
  | .text x =>
    if x.isEmpty then s else { s with out := s.out ++ x, col := s.col + x.length, atStart := false }
  | .cls => { s with boxes := s.boxes.drop 1 }
  | .opn b ind =>
    let s := if s.col > (margin : Int) - 10 then
        -- a box cannot be opened that far to the right
        match s.boxes with
        | (some .h, _) :: _ | (none, _) :: _ | [] => s
        | (some _, i) :: _ => if i < s.col then newline margin s i else s
      else s
    let tooBig := match size with
      | none => true
      | some n => n + s.col > margin
    { s with boxes := (if tooBig || b == .v then some b else none, s.col + ind) :: s.boxes }
  | .brk n off =>
    let same : State := { s with out := s.out.pushn ' ' n, col := s.col + n }
    match s.boxes with
    | [] => s
    | (none, _) :: _ | (some .h, _) :: _ => same
    | (some .v, i) :: _ | (some .hv, i) :: _ => newline margin s (i + off)
    | (some .hov, i) :: _ => if tooBig then newline margin s (i + off) else same
    | (some .box, i) :: _ =>
      if s.atStart then same
      else if tooBig then newline margin s (i + off)
      else if s.indent > i + off then newline margin s (i + off)
      else same

/-- Print the tokens with the given right margin. -/
def layout (toks : Array Tok) (margin : Nat := 78) : String := Id.run do
  let toks := elide toks
  let sz := sizes toks
  let mut s : State := { boxes := [(some .hov, 0)] }
  let mut front := 0 -- the first token not yet printed
  let mut left := 0 -- length of the printed tokens
  let mut right := 0 -- length of the tokens read
  for i in [0:toks.size] do
    right := right + toks[i]!.length
    unless toks[i]! matches .text _ do continue
    -- print all that can be printed knowing the tokens up to `i`
    for j in [front:i+1] do
      let t := toks[j]!
      let size := match t with
        | .text _ | .cls => some t.length
        | _ => sz[j]!.bind fun (n, k) => if k ≤ i then some n else none
      if size.isNone && (right - left : Nat) + s.col < margin then break
      s := step margin s t size
      left := left + t.length
      front := j + 1
  for j in [front:toks.size] do
    let t := toks[j]!
    s := step margin s t (match t with
      | .text _ | .cls => some t.length
      | _ => sz[j]!.map Prod.fst)
  return s.out

end HOL.Format
