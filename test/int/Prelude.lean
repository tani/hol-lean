open RealSyntax
def cert : Positivstellensatz → HolM String
  | .Axiom_eq n => return s!"e{n}"
  | .Axiom_le n => return s!"g{n}"
  | .Axiom_lt n => return s!"s{n}"
  | .Rational_eq x => return s!"={x}"
  | .Rational_le x => return s!">={x}"
  | .Rational_lt x => return s!">{x}"
  | .Square t => return s!"[{← string_of_term t}]^2"
  | .Eqmul t p => return s!"[{← string_of_term t}]{← cert p}"
  | .Sum p q => return s!"({← cert p} + {← cert q})"
  | .Product p q => return s!"({← cert p} * {← cert q})"
def log (s : String) : HolM Unit := modify fun st => { st with messages := s :: st.messages }
/-- `REAL_ARITH`, with the atoms and the refutation of every case -/
def arith (tm : HolM Term) : HolM String := do
  let tm ← tm
  modify fun st => { st with messages := [] }
  let r ← tryCatch (sthm <| GEN_REAL_ARITH (fun tr (eq, le, lt) => do
    log (", ".intercalate (← (eq ++ le ++ lt).mapM fun th => string_of_term (concl th)))
    REAL_LINEAR_PROVER (fun hs p => do log (← cert p); tr hs p) (eq, le, lt)) tm)
    fun s => return "failure " ++ s
  let l := (← get).messages.reverse.filter fun s => !s.startsWith "Warning"
  modify fun st => { st with messages := [] }
  return r ++ " ## " ++ " ## ".intercalate l
def prio (s : String) : HolM String := do
  match s with
  | "num" => prioritize_num
  | "int" => prioritize_int
  | _ => prioritize_real
  return s
def cofs (l : HolM (List Term)) : HolM String := do
  return " ## ".intercalate (← (← l).mapM fun t => string_of_term t)
def real_cofs (tms : List (HolM Term)) (tm : HolM Term) : HolM String := cofs (real_ideal_cofactors tms tm)
def int_cofs (tms : List (HolM Term)) (tm : HolM Term) : HolM String := cofs (int_ideal_cofactors tms tm)
def ideal (tms : List (HolM Term)) : TermConv := fun tm => REAL_IDEAL_CONV tms tm
def intc (t : HolM Term) : HolM String := do
  let t ← t
  return toString (is_intconst t) ++ " " ++ toString (← dest_intconst t)
def mkint (p : Int) : HolM String := tm (mk_intconst p)
def INT_OF_REAL_C (tm : HolM Term) : HolM Thm := INT_OF_REAL_THM (REAL_ARITH tm)
def theories : HolM String := do
  let st ← get
  return toString st.smt_theories.length ++ " " ++ " ".intercalate st.smt_commutative
def compute (c : TermConv) (t : HolM Term) : HolM Thm := do c (← t)
