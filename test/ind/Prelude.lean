def smt (ths : List (HolM Thm)) (tm : HolM Term) : HolM String := sthm (SMT ths tm)
def all_types : HolM String := do
  let l := (← types).map fun (s, n) => s!"{s}/{n}"
  return " ".intercalate (l.mergeSort fun a b => a ≤ b)
def all_constants : HolM String := do
  let l := ((← constants).filter (·.1 != "hashek")).map fun (s, ty) => s!"{s}:{string_of_type ty}"
  return " ".intercalate (l.mergeSort fun a b => a ≤ b)
def define (s : String) : HolM String := do
  let (ith, rth) ← define_type s
  return (← stmt ith) ++ " ## " ++ (← stmt rth)
def parse (s : String) : HolM String := do
  return " ; ".intercalate ((← parse_inductive_type_specification s).map fun (ty, l) =>
    string_of_type ty ++ " = " ++ " | ".intercalate (l.map fun (c, tys) =>
      " ".intercalate (c :: tys.map string_of_type)))
def convs (th : HolM Thm) : HolM String := do
  return " ## ".intercalate (← (← constructors_distinct_convs th).mapM fun (tm, _) => string_of_term tm)
def raw (s : String) : HolM Thm := return (← define_type s).2
def recspace_tydef : HolM (Thm × Thm) := return (← recspace_tydef_1, ← recspace_tydef_2)
def seconds (ms : Nat) : Float := ms.toFloat / 1000
/-- The definitions; the failures are stored in the names of theorems. -/
def define_all : IO HolState := do
  let some file ← IO.getEnv "SPECS" | throw (IO.userError "SPECS is not set")
  let specs := (← IO.FS.lines file).toList
  let mut st ← IO.ofExcept loadIndTypes.exec
  let t0 ← IO.monoMsNow
  let mut i := 0
  for s in specs do
    let t1 ← IO.monoMsNow
    let r := (tryCatch (do
      let (a, b) ← define_type s
      save_thm s!"dt.ind{i}" a
      save_thm s!"dt.rec{i}" b) fun e => do save_thm s!"dt.fail{i}:{e}" (← TRUTH)).exec st
    st ← IO.ofExcept r
    i := i + 1
    IO.eprintln s!"TIME {seconds ((← IO.monoMsNow) - t1)} {s}"
  IO.eprintln s!"TOTAL {seconds ((← IO.monoMsNow) - t0)}"
  return st
def dt_result (s : String) (n : Nat) : HolM String := do
  let pre := s!"dt.fail{n}:"
  match (← get).theorems.toList.find? (fun (m, _) => m.startsWith pre) with
  | some (m, _) => return "failure " ++ (m.drop pre.length).toString
  | none => stmt (thm s!"dt.{s}{n}")
def dt_ind (n : Nat) : HolM String := dt_result "ind" n
def dt_rec (n : Nat) : HolM String := dt_result "rec" n
def DLIST_C : TermConv := fun tm => do
  tryfind (fun (_, c) => c tm) (← constructors_distinct_convs list_RECURSION)
def DNUM_C : TermConv := fun tm => do
  tryfind (fun (_, c) => c tm) (← constructors_distinct_convs num_RECURSION)
def RECTYPE_C : TermConv := fun tm => do REWRITES_CONV (← basic_rectype_net) tm
def DISTINCT_C : TermConv := fun tm => do REWRITES_CONV (← constructors_distinct_net) tm
