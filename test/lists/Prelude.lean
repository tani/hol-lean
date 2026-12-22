def all_types : HolM String := do
  let l := (← types).map fun (s, n) => s!"{s}/{n}"
  return " ".intercalate (l.mergeSort fun a b => a ≤ b)
def all_constants : HolM String := do
  let l := (← constants).map fun (s, ty) => s!"{s}:{string_of_type ty}"
  return " ".intercalate (l.mergeSort fun a b => a ≤ b)
def mono : HolM String := do
  return " ## ".intercalate (← (← get).monotonicity_theorems.mapM fun th => stmt th)
def tm (t : HolM Term) : HolM String := do
  let t ← t
  return (← string_of_term t) ++ " # " ++ (← stmt (REFL t))
def ty (t : HolM Ty) : HolM String := return string_of_type (← t)
def chr (n : Nat) : HolM String := tm (mk_char (Char.ofNat n))
def code (t : HolM Term) : HolM String := return toString (← dest_char (← t)).toNat
def str (s : String) : HolM String := tm (mk_string s)
def dstr (t : HolM Term) : HolM String := do dest_string (← t)
def trip (s : String) : HolM String := do dest_string (← mk_string s)
def quoted (s : String) : HolM String := tm (parse_term s)
def range (a b : Nat) : HolM (List Term) := (List.range (b + 1 - a)).mapM fun i => mk_numeral (a + i)
def long (f : HolM Term → HolM Thm) (n : Nat) : HolM String := do sthm (f (mk_flist (← range 1 n)))
def LEN (l : HolM Term) : HolM Thm := do LENGTH_CONV (← list_mk_icomb "LENGTH" [← l])
def REV (l : HolM Term) : HolM Thm := do REVERSE_CONV (← list_mk_icomb "REVERSE" [← l])
def ELN (n : Nat) (l : HolM Term) : HolM Thm := do
  EL_CONV (← list_mk_icomb "EL" [← mk_numeral n, ← l])
def SEQ (t : HolM Term) (n : Nat) : HolM Thm := do
  LIST_OF_SEQ_CONV (← list_mk_icomb "list_of_seq" [← t, ← mk_numeral n])
def streq (s1 s2 : String) : HolM String := do
  sthm (apply_conv STRING_EQ_CONV (mk_eq (← mk_string s1, ← mk_string s2)))
def by_conv (c : Conv) (t : HolM Term) : HolM Thm := apply_conv c t
def raw (s : String) : HolM Thm := return (← define_type s).2
def mkl (l : List (HolM Term)) (ty : HolM Ty) : HolM Term := do mk_list (← runAll l, ← ty)
def mkfl (l : List (HolM Term)) : HolM Term := do mk_flist (← runAll l)
