open HOL.Cop (M run)

/-- Hide the numbers of invented type variables. -/
def mask (s : String) : String :=
  String.ofList (go s.toList [])
where
  go : List Char → List Char → List Char
    | [], acc => acc.reverse
    | '?' :: l, acc => if (l.headD ' ').isDigit then skip l ('N' :: '?' :: acc) else go l ('?' :: acc)
    | c :: l, acc => go l (c :: acc)
  skip : List Char → List Char → List Char
    | [], acc => acc.reverse
    | c :: l, acc => if c.isDigit then skip l acc else if c == '?' then
        (if (l.headD ' ').isDigit then skip l ('N' :: '?' :: acc) else go l ('?' :: acc)) else go l (c :: acc)

/-- Run the cases one after another, each from the loaded state. -/
def runCops (cases : List (HolM String)) : IO Unit := do
  let st ← IO.ofExcept (loadArith.exec)
  let mut n := 0
  for c in cases do
    let t ← IO.monoMsNow
    let r := match c.eval st with
      | .ok s => "ok: " ++ s
      | .error e => "error: " ++ e
    IO.println s!"{n}\t{esc (mask r)}"
    IO.eprintln s!"TIME {n} {(← IO.monoMsNow) - t}"
    n := n + 1

/-- Instead of a case that took too long upstream -/
def tooLong : HolM String := failwith "timeout"

/-- The messages with `copverb`: their size, a hash, and the text if it is short -/
def traced (x : HolM String) : HolM String := do
  modify fun st => { st with copverb := true, messages := [] }
  let r ← tryCatch x fun e => return "failed: " ++ e
  let s := "\n".intercalate (← get).messages.reverse |> mask
  modify fun st => { st with copverb := false, messages := [] }
  let s := if s.endsWith "\n" then (s.dropEnd 1).toString else s
  let hash := s.foldl (fun h c => (h * 31 + c.toNat) % 2 ^ 28) 7
  return s!"{r} [{s.length} {hash} {if s.length < 3000 then s else ""}]"
def trace (tac : Tactic) (tm : HolM Term) : HolM String := do
  let tm ← tm
  traced do sthm (prove (tm, tac))

/-! ### The parts -/

def sjoin (l : List String) : String := " ".intercalate l
def sints (l : List Int) : String := "[" ++ ",".intercalate (l.map toString) ++ "]"
def strom (n : Nat) (l : List Int) : HolM String := do
  let l1 := Strom.of_list l
  let l2 := Strom.of_list [1, 2, (n : Int)]
  let s (l : Strom Int) : M String := return sints (← l.to_list)
  let r := do
    let rev : M Unit := l1.iter fun (x : Int) => modify fun s => { s with out := #[toString x] ++ s.out }
    rev
    let r ← modifyGet fun s => (s.out, { s with out := #[] })
    let parts ← ([.nil, .cons n l1, .append l1 l2] : List (Strom Int)).mapM s
    let more ← ([l1.map fun (x : Int) => return x * x, l1.mapi fun i (x : Int) => return i * x, .take n l1,
      l1.take_while fun (x : Int) => return x > n, l1.filter fun (x : Int) => return x > n,
      l1.filter_map fun (x : Int) => return if x > n then some (x + 1) else none,
      .concat (l1.map fun (x : Int) => return .of_list [x, (n : Int)]),
      l1.concat_map fun (x : Int) => return if x > n then .of_list [x, -x] else .nil,
      .cache fun _ => return l1, .cut l1 l2,
      .take 3 ((Strom.integers_from n).map fun (i : Nat) => return (i : Int))] : List (Strom Int)).mapM s
    return sjoin (parts ++ ["[" ++ ",".intercalate r.toList ++ "]"] ++ more)
  return (← run r).1
def s0 := strom 0
def s1 := strom 1
def s2 := strom 2

def eqaxs (b : Bool) (tms : List (HolM Term)) : HolM String := do
  return sjoin (← (← Equality.create_eq_axs b (← runAll tms)).mapM fun th => sthm (pure th))

open Ncmatrix in
def ncmat (consts : List (HolM Term)) (tm : HolM Term) : HolM String := do
  let consts ← runAll consts
  let tm ← tm
  let (f, codes) ← (Mapping.fol_of_form [] consts tm).exec
  let c : Cop.Ctx := { st := ← get, codes }
  let m0 ← matrix_of_form f
  let m := index_matrix m0
  let db := Ncdatabase.matrix2db m
  let some h := m.head? | failwith "hd"
  let entry := fun (l, cl) =>
    let (b, r) := Extclause.matBC_of_clause_ext (Extclause.offset_clause_ext 3 cl)
    Print.string_of_lit c l ++ ": " ++ Ncprint.string_of_nclause c b ++ " " ++ Ncprint.string_of_matrix c r ++ " " ++
    sjoin ((Ncdatabase.db_entries db l).map fun e =>
      let ((l, r), _) := Extclause.litext_of_clause_ext e.clext
      s!"({e.clext.1.1} {sints (e.clext.1.2.map Int.ofNat)} {e.ground} {e.vars} {Ncprint.string_of_nclause c l} {
        Ncprint.string_of_nclause c r} {sjoin (e.args.map (Print.string_of_fterm c))})")
  return sjoin [Ncprint.string_of_matrix c m0, Ncprint.string_of_matrix c (matrix_positive m),
    Ncprint.string_of_matrix c (offset_matrix 30 m),
    Ncprint.string_of_iclause_i c h, toString (iclause_offset h), toString (matrix_max_var (-1) m),
    Ncprint.string_of_nclause c (clause_of_matrix m0), sjoin ((Extclause.assert_matrix m).map entry)]

section
variable (c : Cop.Ctx) (off : Nat) (l1 l2 l3 : FolAtom)
def ulist (l : List (Nat × FolTerm)) : String :=
  sjoin (l.map fun (v, t) => s!"{v}:{Print.string_of_fterm c t}")
def ub (x : Substlist.E Bool) : String := match x with
  | .ok b => toString b
  | .error .Unify => "Unify"
  | .error (.Failure m) => m
def unif_list : String :=
  let l := Print.string_of_lit c
  let show_ (x : Substlist.E Substlist.t) := match x with
    | .ok s => sjoin [ulist c (Substlist.to_list s), l (Substlist.inst_lit s l1), l (Substlist.inst_lit s l2),
      toString (Substlist.ground_lit s l1), ub (Substlist.eq_lit s l1 l2), ub (Substlist.eq_lit s l1 l3)]
    | .error .Unify => "Unify"
    | .error (.Failure m) => m
  let e := Substlist.empty 1000
  " | ".intercalate [show_ (Substlist.unify_lit e l1 l2), show_ (Substlist.unify_tms_off off e l1.2 l2.2),
    show_ (do Substlist.unify_tms (← Substlist.unify_tms_off off e l1.2 l2.2) l1.2 l3.2)]
def tm (x : M String) : M String := tryCatch x fun
  | .Unify => return "Unify"
  | .Failure m => return m
open Substarray in
def unif_array : M String := do
  let l := Print.string_of_lit c
  let show_ (x : M Substarray.t) : M String := tm do
    let s ← x
    return sjoin [ulist c (← to_list s), l (← inst_lit s l1), l (← inst_lit s l2),
      toString (← ground_lit s l1), ← tm (return toString (← eq_lit s l1 l2)),
      ← tm (return toString (← eq_lit s l1 l3))]
  return " | ".intercalate [← show_ do unify_lit (← empty 1000) l1 l2,
    ← show_ do unify_tms_off off (← empty 1000) l1.2 l2.2,
    ← show_ do unify_tms (← unify_tms_off off (← empty 1000) l1.2 l2.2) l1.2 l3.2]
end
def unif (l1 l2 l3 : HolM Term) : HolM String := do
  let ls ← runAll [l1, l2, l3]
  let (fs, codes) ← Mapping.MapM.exec (ls.mapM (Mapping.fol_of_literal [] []))
  let [a, b, d] := fs | failwith "unif"
  let c : Cop.Ctx := { st := ← get, codes }
  let x := unif_list c 7 a b d
  let y := (← run (unif_array c 7 a b d)).1
  return if x == y then x else x ++ " ## " ++ y
def lits (l : List (HolM Term)) : HolM String := do
  let l ← runAll l
  let (l, codes) ← Mapping.MapM.exec (l.mapM (Mapping.fol_of_literal [] []))
  return sjoin [Print.string_of_lits { st := ← get, codes } l, toString (Database.clause_max_var l),
    sjoin (l.map fun l => toString (Fol_term.lit_ground l))]
def db (ths : List (HolM Thm)) (lit : HolM Term) : HolM String := do
  let ths ← runAll ths
  let lit ← lit
  let ((db, l), codes) ← Mapping.MapM.exec do
    return (← Database.axioms2db ths, ← Mapping.fol_of_literal [] [] lit)
  let c : Cop.Ctx := { st := ← get, codes }
  return sjoin (← (Database.db_entries db l).mapM fun e => do
    return s!"({sjoin (e.args.map (Print.string_of_fterm c))} ; {Print.string_of_lits c e.rest} ; {e.vars} {
      e.tag.1} {← sthm (pure e.tag.2)})")
def cop (c1 c2 c3 : Bool) (comp : Nat) (il ir sym : Bool) : Cop.Search_opts := ⟨c1, c2, c3, comp, il, ir, sym⟩
def nocut := cop false false false 7 true true true
def old := cop true true true 7 false false false
def cut3 := cop false false true 2 false true true
def cut2 := cop false true false 1 true false false
def dcl (ths : List (HolM Thm)) (p : HolM Thm) : HolM String := do
  let ths ← runAll ths
  sthm (Ncrecon.DISJ_CASES_LIST (← p) ths)
def contradiction (a b : HolM Thm) : HolM String := do sthm (Ncrecon.CONTRADICTION (← a) (← b))

