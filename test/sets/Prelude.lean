open HOL (hd)
def s3t (x : HolM (Thm × Thm × Thm)) : HolM String := do
  let (a, b, c) ← x
  return " ## ".intercalate (← [a, b, c].mapM fun th => stmt th)
def quads (f : Term → HolM (List Term)) (t : HolM Term) : HolM String := do
  return "[" ++ "; ".intercalate (← (← f (← t)).mapM fun t => string_of_term t) ++ "]"
def mks (l : List (HolM Term)) (ty : HolM Ty) : HolM Term := do HOL.mk_setenum (← runAll l, ← ty)
def mk_fset (l : List (HolM Term)) : HolM Term := do HOL.mk_fset (← runAll l)
def isse (t : HolM Term) : HolM String := return toString (is_setenum (← t))
def setr (tm : HolM Term) : HolM String := do
  let tm ← tm
  with_stats (sthm (SET_RULE tm))
def indset (tm : HolM Term) : HolM String := s3t (new_inductive_set tm)
def coindset (tm : HolM Term) : HolM String := s3t (new_coinductive_set tm)
def defs : HolM String := do
  return toString (← definitions).length ++ " " ++ toString (← get).the_inductive_definitions.length
def constr (s : String) : HolM String := return string_of_type (← get_const_type s)
def goal1 (tm : HolM Term) (tac : Tactic) : HolM String :=
  sgoals (do discard <| g tm; discard <| e tac; p)
