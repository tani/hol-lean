/-- Structure of the statement of a theorem, with all types. -/
def stmt (th : HolM Thm) : HolM String := do
  let th ← th
  return " ".intercalate ((hyp th ++ [concl th]).map ptm)
where
  pty : Ty → String
    | .var v => v
    | .bool => "bool"
    | .fn a b => s!"(fun {pty a} {pty b})"
    | .app c l => s!"({" ".intercalate (c :: l.map pty)})"
  ptm : Term → String
    | .var x ty => s!"(v {x} {pty ty})"
    | .const c ty => s!"(c {c} {pty ty})"
    | .comb s t => s!"(@ {ptm s} {ptm t})"
    | .abs x ty t => s!"(l (v {x} {pty ty}) {ptm t})"
def sths (l : List Thm) : HolM String := do
  return " ## ".intercalate (← l.mapM fun th => string_of_thm th)
def s3 (x : HolM (Thm × Thm × Thm)) : HolM String := do
  let (a, b, c) ← x
  sths [a, b, c]
def strong_ind (tm : HolM Term) : HolM Thm := do
  let (a, b, _) ← new_inductive_definition tm
  derive_strong_induction (a, b)
def strong_coind (tm : HolM Term) : HolM Thm := do
  let (_, b, c) ← new_coinductive_definition tm
  derive_strong_coinduction (c, b)
def mkr (b : Bool) (t : HolM Term) : HolM String := do sths (← mk_rewrites b (ASSUME t) [])
def simp1 (l : List (HolM Thm)) : Conv := GEN_SIMPLIFY_CONV DEPTH_SQCONV (basic_ss []) 3 l
def simp2 (l : List (HolM Thm)) : Conv := GEN_SIMPLIFY_CONV REDEPTH_SQCONV (basic_ss []) 3 l
def simp3 (l : List (HolM Thm)) : Conv := GEN_SIMPLIFY_CONV TOP_SWEEP_SQCONV (basic_ss []) 3 l
def simpconv (t : HolM Term) (c : Conv) (l : List (HolM Thm)) : Conv :=
  SIMPLIFY_CONV (ss_of_conv t c empty_ss) l
def simpcong (cs l : List (HolM Thm)) : Conv := SIMPLIFY_CONV (ss_of_congs cs (basic_ss [])) l
def show_congs : HolM String := do sths (← basic_congs)
def show_rewrites : HolM String := do sths (← basic_rewrites)
def decls : HolM String := do
  [("SS", hol!`:A->A`), ("FF", hol!`:A->A`), ("GG", hol!`:A->A`), ("X0", hol!`:A`),
   ("PP", hol!`:A->bool`), ("RR", hol!`:A->A->bool`)].forM new_constant
  return ""
