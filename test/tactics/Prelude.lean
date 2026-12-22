import HOL.Proof.Tactics
open HOL
namespace TacticCases
open HOL.Interactive
open HOL.Drule (new_definition)

def sthm (x : HolM Thm) : HolM String := do string_of_thm (← x)
def sconv (c : Conv) (x : HolM Term) : HolM String := do string_of_thm (← apply_conv c x)
def l {α : Type} (f : α → HolM String) (x : List α) : HolM String := do
  return "[" ++ "; ".intercalate (← x.mapM f) ++ "]"
def sinst : Instantiation → HolM String
  | (a, b, c) => do
    return (← l (fun (n, t) => return toString n ++ "," ++ (← string_of_term t)) a) ++ " " ++
      (← l (fun p => return (← string_of_term p.1) ++ "/" ++ (← string_of_term p.2) ++ ":" ++
        string_of_type (type_of p.2)) b) ++ " " ++
      (← l (fun p => return string_of_type p.1 ++ "/" ++ string_of_type p.2) c)
def smatch (l : List (HolM Term)) (v c : HolM Term) : HolM String := do
  let v ← v
  let i ← term_match (← runAll l) v (← c)
  return (← sinst i) ++ " " ++ (← string_of_term (← instantiate i v)) ++ " " ++
    (← string_of_thm (← INSTANTIATE i (REFL v)))
def sunify (l : List (HolM Term)) (s t : HolM Term) : HolM String := do
  sinst (← term_unify (← runAll l) (← s) (← t))
def styunify (s t : HolM Term) : HolM String := do sinst (← term_type_unify (← s) (← t) ([], [], []))
def sgoals (x : GoalM Goalstack) : HolM String := do string_of_goalstack (← x.run' [])
def RWC (th : HolM Thm) : Conv := PART_MATCH lhs th
def ASSUME_CONV : TermConv := fun tm => if is_eq tm then ASSUME tm else fail
def ASSUME_C : TermConv := fun tm => ASSUME tm
def BRED : Conv := REDEPTH_CONV BETA_CONV
def REV_CONJ (th : HolM Thm) : HolM Thm := do
  end_itlistM (fun a b => CONJ a b) (← CONJUNCTS th).reverse
def fst (x : HolM (Thm × Thm)) : HolM Thm := return (← x).1
def snd {α : Type} (x : HolM (α × Thm)) : HolM Thm := return (← x).2
def hd (l : List (HolM Thm)) : HolM Thm := do (← HOL.hd l)
def last (l : List (HolM Thm)) : HolM Thm := do (← HOL.last l)
def el (n : Nat) (l : List (HolM Thm)) : HolM Thm := do (← HOL.el n l)
/-- From `itab.ml`. -/
def UNIFY_ACCEPT_TAC (mvs : List (HolM Term)) : Thm_tactic := fun th => do
  let th ← th
  let mvs ← runAll mvs
  return fun (_, w) => do
    let insts ← term_unify mvs (concl th) w
    let th' ← INSTANTIATE insts th
    return (([], insts), [], just0 fun i => INSTANTIATE i th')

/-- Escape like OCaml's `String.escaped`. -/
def esc (s : String) : String :=
  ((s.replace "\\" "\\\\").replace "\n" "\\n").replace "\"" "\\\""

/-- Run the cases one after another, as upstream each in the state left by the others. -/
def runCases (cases : List (HolM String)) : IO Unit := do
  let mut st ← IO.ofExcept (loadBool.exec)
  let mut n := 0
  for c in cases do
    let (r, st') := match c.run st with
      | .ok s st => ("ok: " ++ s, st)
      | .error e st => ("error: " ++ e, st)
    IO.println s!"{n}\t{esc r}"
    st := st'
    n := n + 1

