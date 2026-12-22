/-- The proof as the prover finds it: its size and a hash -/
def mproof (ths : List (HolM Thm)) (tm : HolM Term) : HolM String := do
  let (_, gls, _) ← (← Metis.FOL_PREPARE_TAC ths) ([], ← tm)
  let (asl, _) ← HOL.hd gls
  let (rules, _) ← (Metis_generate.metis_of_clauses (asl.map (·.2))).run {}
  let res ← Metis.run rules
  let s := go res
  let hash := s.foldl (fun h c => (h * 31 + c.toNat) % 2 ^ 28) 7
  return s!"{s.length} {hash} {if s.length < 1500 then s else ""}"
where
  go : Metis_prover.Thm → String
    | th@(.mk _ _ ths) => th.toString ++ "(" ++ ",".intercalate (ths.map go) ++ ")"

/-- Instead of a case that took too long upstream: go on with the counters of upstream. -/
def tooLong (clause_id generator : Nat) : HolM String := do
  modify fun st => { st with metis_clause_id := clause_id, metis_generator := generator }
  failwith "timeout"

/-- Run the cases one after another, and show also the counters of the prover. -/
def runMetis (cases : List (HolM String)) : IO Unit := do
  let mut st ← IO.ofExcept (loadArith.exec)
  let mut n := 0
  for c in cases do
    let t ← IO.monoMsNow
    let (r, st') := match c.run st with
      | .ok s st => ("ok: " ++ s, st)
      | .error e st => ("error: " ++ e, st)
    IO.println s!"{n}\t{esc r} [{st'.metis_clause_id} {st'.metis_generator}]"
    IO.eprintln s!"TIME {n} {(← IO.monoMsNow) - t}"
    st := st'
    n := n + 1

/-! ### `firstorder.ml` -/

def sfol (x : Mapping.MapM String) : HolM String := do
  match ← (x.run).run' {} with
  | .ok s => return s
  | .error e => failwith e
def sjoin (l : List String) : String := " ".intercalate l
partial def sfterm : FolTerm → String
  | .fvar n => s!"v{n}"
  | .fnapp n l => "(" ++ sjoin (toString n :: l.map sfterm) ++ ")"
def sfatom : FolAtom → String
  | (n, l) => "(" ++ sjoin (toString n :: l.map sfterm) ++ ")"
def sfform : FolForm → String
  | .Atom a => sfatom a
  | .Conj p q => s!"(and {sfform p} {sfform q})"
  | .Disj p q => s!"(or {sfform p} {sfform q})"
  | .Forallq n p => s!"(all {n} {sfform p})"
def folform (consts : List (HolM Term)) (tm : HolM Term) : HolM String := do
  let consts ← runAll consts
  let tm ← tm
  sfol do return sfform (← Mapping.fol_of_form [] consts tm)
def folback (consts : List (HolM Term)) (tm : HolM Term) : HolM String := do
  let consts ← runAll consts
  let tm ← tm
  let th ← REFL tm
  sfol do
    let l ← Mapping.fol_of_literal [] consts tm
    let s ← get
    let t : HolM Term := (Mapping.hol_of_literal s (Mapping.hol_of_var [th]) l).run' {}
    liftM (m := Meson.CodeM) (liftM (m := HolM) (do string_of_term (← t)))
def folrules (ths : List (HolM Thm)) : HolM String := do
  let ths ← runAll ths
  sfol do
    let l ← Mapping.fol_of_hol_clauses ths
    let r : HolM String := do
      return sjoin (← l.mapM fun (n, rs) => do
        return s!"{n}: " ++ sjoin (← rs.mapM fun r => do
          return "[" ++ sjoin (r.hyps.map sfatom) ++ " ==> " ++ sfatom r.conc ++
            s!" {r.tag.1} {← string_of_thm r.tag.2}]"))
    liftM (m := Meson.CodeM) (liftM (m := HolM) r)
def sil (l : List Int) : String := "[" ++ ",".intercalate (l.map toString) ++ "]"
def utils (n : Nat) (l : List Int) : HolM String := do
  let s2 := fun (a, b) => sil a ++ sil b
  let s3 := fun (x, p) => toString (x : Int) ++ s2 p
  let t := fun (x : Option String) => x.getD "fail"
  let step := fun (a x : Int) => (a + x, a * x)
  let sm := fun (a, b) => toString (a : Int) ++ sil b
  return sjoin [sjoin ((Utils.List.list_rest l).map s3), t ((Utils.List.nth_rest n l).map s3),
    t ((Utils.List.insert_at n 77 l).map sil), t ((Utils.List.take_drop n l).map s2),
    t ((Utils.List.take n l).map sil),
    t ((Utils.List.findi (fun i (x : Int) => (i : Int) + x > n) l).map fun (a, b) => sil [↑a, b]),
    sil (Utils.List.concat_map (fun x : Int => [x, x + 1]) l), t ((Utils.List.last l).map toString),
    sil (Utils.List.union1 l [1, 2, n]), sil (Utils.List.union2 l [1, 2, n]),
    t ((Utils.List.fold_right1 (· - ·) l).map toString),
    sm (Utils.List.fold_left_map step n l), sm (Utils.List.fold_right_map step n l), sm (Utils.List.fold_map step n l),
    sil (Utils.List.filter_map (fun x : Int => if x > n then some (x * 2) else none) l),
    toString (Utils.List.exists_unique (fun x : Int => x == n) l)]
def u0 := utils 0
def u1 := utils 1
def u2 := utils 2
def u3 := utils 3
def split (n : Nat) : HolM String := do
  modify fun st => { st with metis_split_limit := n }
  return ""
