import HOL.Proof.Fusion
/-
Compares the parser and printer with upstream's; see README.md.
Reads the file written by dump.ml.
-/
open HOL

/-- Undo OCaml's `String.escaped`. -/
def unescape (s : String) : String := String.ofList (go s.toList)
where
  go : List Char → List Char
    | '\\' :: 'n' :: l => '\n' :: go l
    | '\\' :: 't' :: l => '\t' :: go l
    | '\\' :: 'r' :: l => '\r' :: go l
    | '\\' :: 'b' :: l => Char.ofNat 8 :: go l
    | '\\' :: a :: b :: c :: l =>
      if a.isDigit && b.isDigit && c.isDigit then
        Char.ofNat (100 * (a.toNat - 48) + 10 * (b.toNat - 48) + (c.toNat - 48)) :: go l
      else a :: go (b :: c :: l)
    | '\\' :: a :: l => a :: go l
    | a :: l => a :: go l
    | [] => []

inductive Sexp where
  | atom (s : String)
  | list (l : List Sexp)
  deriving Inhabited

partial def Sexp.read (s : String) : Sexp := Id.run do
  let mut stack : List (Array Sexp) := [#[]]
  let mut cur := ""
  for c in s.toList do
    if c == '(' then stack := #[] :: stack
    else if c == ' ' || c == ')' then
      if cur != "" then
        stack := (stack.head!.push (.atom (unescape cur))) :: stack.tail!
        cur := ""
      if c == ')' then
        let l := stack.head!
        stack := stack.tail!
        stack := (stack.head!.push (.list l.toList)) :: stack.tail!
    else cur := cur.push c
  if cur != "" then return .atom (unescape cur)
  return stack.head![0]!

partial def ty : Sexp → Ty
  | .list [.atom "v", .atom v] => .var v
  | .list (.atom "t" :: .atom c :: l) => tyapp c (l.map ty)
  | _ => panic! "ty"
partial def tm : Sexp → Term
  | .list [.atom "v", .atom v, t] => .var v (ty t)
  | .list [.atom "c", .atom v, t] => .const v (ty t)
  | .list [.atom "@", s, t] => .comb (tm s) (tm t)
  | .list [.atom "l", v, t] => match tm v with
    | .var x a => .abs x a (tm t)
    | _ => panic! "tm"
  | _ => panic! "tm"

/-- Number the invented type variables in order of occurrence. -/
partial def normTy : Ty → StateM (List String) Ty
  | .var v => do
    if !v.startsWith "?" then return .var v
    let l ← get
    match l.idxOf? v with
    | some i => return .var s!"?{l.length - i}"
    | none => set (v :: l); return .var s!"?{l.length + 1}"
  | .bool => return .bool
  | .fn a b => return .fn (← normTy a) (← normTy b)
  | .app c l => return .app c (← l.mapM normTy)
def normTm : Term → StateM (List String) Term
  | .var x a => return .var x (← normTy a)
  | .const x a => return .const x (← normTy a)
  | .comb s t => return .comb (← normTm s) (← normTm t)
  | .abs x a t => return .abs x (← normTy a) (← normTm t)
def norm (t : Term) : Term := ((normTm t).run []).1

/-- Remove white space and the numbers of invented type variables. -/
partial def squash (s : String) : String := String.ofList (go s.toList)
where
  go : List Char → List Char
    | '?' :: l => '?' :: go (l.dropWhile Char.isDigit)
    | c :: l => if c.isWhitespace then go l else c :: go l
    | [] => []

def hasInvented (s : String) : Bool := go s.toList
where
  go : List Char → Bool
    | '?' :: d :: l => d.isDigit || go (d :: l)
    | _ :: l => go l
    | [] => false

def samePrint (a b : String) : Bool := a == b || hasInvented a && squash a == squash b

/-- The messages of type errors that upstream fails to print. -/
def knownMessage (up mine : String) : Bool :=
  let p := "typechecking error (initial type assignment):"
  mine.startsWith p && (up == p ++ "mk_comb: types do not agree" || up == p ++ "find") ||
  -- system type variables are numbered differently
  squash up == squash mine ||
  up == "Match_failure" && mine == "let-binding is not an equation"

def main (args : List String) : IO UInt32 := do
  let [file] := args | throw (.userError "usage: Check.lean CASES")
  let mut st : HolState := {}
  let mut n := 0
  let mut bad := 0
  let mut thms : Array (Term × String × List Term) := #[]
  let mut parses : Array (List String) := #[]
  for l in (← IO.FS.lines file) do
    let run (st : HolState) (x : HolM Unit) : IO HolState := match x.exec st with
      | .ok s => pure s
      | .error e => throw (.userError s!"{e}: {l}")
    match l.splitOn "\t" with
    | ["reset"] => st := { reswords := [], infix_list := [] }
    | ["tyconst", c, k] =>
      if c != "bool" && c != "fun" then st ← run st (new_type (unescape c, k.toNat!))
    | ["const", c, t] => if c != "=" then st ← run st (new_constant (unescape c, ty (.read t)))
    | ["infix", s, p, a] => st ← run st (parse_as_infix (unescape s, p.toNat!, a))
    | ["binder", s] => st ← run st (parse_as_binder (unescape s))
    | ["prefix", s] => st ← run st (parse_as_prefix (unescape s))
    | ["reserved", s] => st ← run st (reserve_words [unescape s])
    | ["interface", s, c, t] =>
      st := { st with the_interface := (unescape s, unescape c, ty (.read t)) :: st.the_interface }
    | ["skeleton", s, t] => st ← run st (make_overloadable (unescape s) (ty (.read t)))
    | ["abbrev", s, t] => st ← run st (new_type_abbrev (unescape s, ty (.read t)))
    | ["implicit", s, t] => st ← run st (do
        set_implicit_types ((unescape s, ty (.read t)) :: (← get).the_implicit_types))
    | ["type", s, r, a, b] =>
      n := n + 1
      let ok := match r, (parse_type (unescape s)).eval st with
        | "ok", .ok t => t == ty (.read a) && string_of_type t == unescape b
        | "error", .error e => e == unescape a
        | _, _ => false
      unless ok do
        bad := bad + 1
        IO.println s!"type {s}\n  upstream: {r} {a} {b}\n  here: {repr ((parse_type (unescape s)).eval st)}"
    | ["parse", _, _, _, _] => parses := parses.push (l.splitOn "\t")
    | "thm" :: c :: s :: hs => thms := thms.push (tm (.read c), unescape s, hs.map (tm ∘ .read))
    | _ => throw (.userError s!"bad line {l}")
  let t₀ ← IO.monoMsNow
  let mut chars := 0
  for (c, s, hs) in thms do
    if !hs.isEmpty then continue
    n := n + 1
    let s' := Printer.run st (do
      Printer.opn .h 0; Printer.str "|- "; Printer.print_term 0 c; Printer.cls)
    chars := chars + s'.length
    unless samePrint s s' do
      bad := bad + 1
      if bad < 50 then IO.println s!"print\n{s}\n  here:\n{s'}"
  let t₁ ← IO.monoMsNow
  IO.println s!"printed {thms.size} theorems ({chars} characters) in {t₁ - t₀} ms"
  let mut pchars := 0
  let mut errors := 0
  for p in parses do
    let [_, s, r, a, b] := p | continue
    n := n + 1
    let src := unescape s
    pchars := pchars + src.length
    let res := (do let t ← parse_term src; return (t, ← string_of_term t)).eval st
    if r == "error" then errors := errors + 1
    let ok := match r, res with
      | "ok", .ok (t, s') => norm t == norm (tm (.read a)) && samePrint (unescape b) s'
      | "error", .error e => e == unescape a || knownMessage (unescape a) e
      | _, _ => false
    unless ok do
      bad := bad + 1
      if bad < 100 then
        IO.println s!"parse {s}\n  upstream: {r} {if r == "ok" then "" else a} {unescape b}"
        match res with
        | .ok (t, s') => IO.println s!"  here: ok {s'}{if norm t == norm (tm (.read a)) then "" else " (different term)"}"
        | .error e => IO.println s!"  here: error {e}"
  let t₂ ← IO.monoMsNow
  IO.println s!"parsed (and printed) {parses.size} terms ({pchars} characters, {errors} errors) in {t₂ - t₁} ms"
  IO.println s!"{n} cases, {bad} differences"
  return if bad == 0 then 0 else 1
