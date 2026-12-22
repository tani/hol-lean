open RealArith RealSyntax
def trat (t : HolM Term) : HolM String := do return toString (← rat_of_term (← t))
def tint (t : HolM Term) : HolM String := do return toString (← dest_realintconst (← t))
def israt (t : HolM Term) : HolM String := do
  return toString (is_ratconst (← t)) ++ " " ++ toString (is_realintconst (← t))
def ofrat (p q : Int) : HolM String := tm (term_of_rat ((p : Rat) / q))
def ofint (p : Int) : HolM String := tm (mk_realintconst p)
def mkint (p q : Int) : HolM String := tm (mk_realintconst ((p : Rat) / q))
def compute (c : TermConv) (t : HolM Term) : HolM Thm := do c (← t)
/-! Refutations -/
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
def POLY_NEG_C : TermConv := intParms.POLY_NEG_CONV
def POLY_ADD_C : TermConv := intParms.POLY_ADD_CONV
def POLY_MUL_C : TermConv := intParms.POLY_MUL_CONV
def POLY_SUB_C : TermConv := INT_POLY Normalizer.POLYNOMIAL_SUB_CONV
def POLY_POW_C : TermConv := INT_POLY Normalizer.POLYNOMIAL_POW_CONV
def POLY_C : TermConv := intParms.POLY_CONV
def with_prover (prover : Translator → Hyps → HolM Thm) (tm : HolM Term) : HolM Thm :=
  GEN_REAL_ARITH { intParms with prover } tm
def logged (x : HolM String) : HolM String := do
  modify fun st => { st with messages := [] }
  let r ← tryCatch x fun s => return "failure " ++ s
  let l := (← get).messages.reverse.filter fun s => !s.startsWith "Warning"
  modify fun st => { st with messages := [] }
  return r ++ " ## " ++ " ## ".intercalate l
/-- `REAL_ARITH`, with the atoms and the refutation of every case -/
def arith (tm : HolM Term) : HolM String := logged <| sthm <| with_prover (fun tr (eq, le, lt) => do
  log (", ".intercalate (← (eq ++ le ++ lt).mapM fun th => string_of_term (concl th)))
  REAL_LINEAR_PROVER (fun hs p => do log (← cert p); tr hs p) (eq, le, lt)) tm
/-- A given refutation -/
def refute (p : HolM Positivstellensatz) (tm : HolM Term) : HolM String := do
  let p ← p
  logged <| sthm <| with_prover (fun tr hs => tr hs p) tm
abbrev Ref := HolM Positivstellensatz
def sum (p q : Ref) : Ref := return .Sum (← p) (← q)
def prod (p q : Ref) : Ref := return .Product (← p) (← q)
def emul (t : HolM Term) (p : Ref) : Ref := return .Eqmul (← t) (← p)
def sq (t : HolM Term) : Ref := return .Square (← t)
def eq0 (n : Nat) : Ref := return .Axiom_eq n
def ge0 (n : Nat) : Ref := return .Axiom_le n
def gt0 (n : Nat) : Ref := return .Axiom_lt n
def req (n : Nat) : Ref := return .Rational_eq n
def rge (n : Nat) : Ref := return .Rational_le n
def rgt (n : Nat) : Ref := return .Rational_lt n
def rnge (n : Nat) : Ref := return .Rational_le (-n)
def rngt (n : Nat) : Ref := return .Rational_lt (-n)
def hash (t : HolM Term) : HolM String := return toString (Hash.hash (← t))
