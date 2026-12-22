/-- Add the numbers of basis elements and critical pairs that are reported. -/
def with_counts (x : HolM String) : HolM String := do
  modify fun st => { st with messages := [], verbose := true }
  let r ← tryCatch x fun s => return "failure " ++ s
  let l := (← get).messages.reverse.filterMap fun s =>
    let ws := s.splitOn " "
    if ws.contains "critical" then
      some (",".intercalate (ws.filter fun w => (w.toList.headD 'a').isDigit))
    else none
  modify fun st => { st with messages := [], verbose := false }
  return r ++ " [" ++ " ".intercalate l ++ "]"
def ring (tm : HolM Term) : HolM String := with_counts (sthm (NUM_RING tm))
def smt (ths : List (HolM Thm)) (tm : HolM Term) : HolM String := sthm (SMT ths tm)
def tms (l : HolM (List Term)) : HolM String := do
  return " ## ".intercalate (← (← l).mapM fun t => string_of_term t)
def NUM_IDEAL (l : List (HolM Term)) (tm : HolM Term) : HolM (List Term) := do
  ideal_cofactors (← NUM_RING.parms) l tm
/-- One of the six conversions, with another order of variables -/
def normalizer (f : TermConv × TermConv × TermConv × TermConv × TermConv × TermConv → TermConv) : Conv := do
  let sth := prove
   (hol!`(!x y z. x + (y + z) = (x + y) + z) /\ (!x y. x + y = y + x) /\ (!x. 0 + x = x) /\
     (!x y z. x * (y * z) = (x * y) * z) /\ (!x y. x * y = y * x) /\ (!x. 1 * x = x) /\
     (!x. 0 * x = 0) /\ (!x y z. x * (y + z) = x * y + x * z) /\ (!x. x EXP 0 = 1) /\
     (!x n. x EXP (SUC n) = x * x EXP n)`,
    REWRITE_TAC [EXP, MULT_CLAUSES, ADD_CLAUSES, LEFT_ADD_DISTRIB] THEN
    REWRITE_TAC [ADD_AC, MULT_AC])
  f <$> SEMIRING_NORMALIZERS_CONV sth TRUTH
    (is_numeral, NUM_ADD_CONV, NUM_MULT_CONV, NUM_EXP_CONV) (fun s t => compare_term t s == .lt)
def NEG_C : Conv := normalizer (·.1)
def ADD_C : Conv := normalizer (·.2.1)
def SUB_C : Conv := normalizer (·.2.2.1)
def MUL_C : Conv := normalizer (·.2.2.2.1)
def POW_C : Conv := normalizer (·.2.2.2.2.1)
def POLY_C : Conv := normalizer (·.2.2.2.2.2)
/-! The field with two elements, to test the parts for rings and fields -/
def bool_defs : HolM Unit := do
  save_thm "XR" (← HOL.new_definition hol!`XR p q <=> ~(p <=> q)`)
  save_thm "XNEG" (← HOL.new_definition hol!`XNEG p <=> (p:bool)`)
  save_thm "XINV" (← HOL.new_definition hol!`XINV p <=> (p:bool)`)
  save_thm "XMUL" (← HOL.new_definition hol!`XMUL p q <=> p /\ q`)
  save_thm "XPOW" (← new_recursive_definition num_RECURSION
    hol!`(XPOW p 0 <=> T) /\ (!n. XPOW p (SUC n) <=> XMUL p (XPOW p n))`)
  save_thm "XSUB" (← HOL.new_definition hol!`XSUB p q <=> XR p q`)
  save_thm "XDIV" (← HOL.new_definition hol!`XDIV p q <=> XMUL p (XINV q)`)
  save_thm "bsth" (← prove
   (hol!`(!x y z. XR x (XR y z) = XR (XR x y) z) /\ (!x y. XR x y = XR y x) /\ (!x. XR F x = x) /\
     (!x y z. XMUL x (XMUL y z) = XMUL (XMUL x y) z) /\ (!x y. XMUL x y = XMUL y x) /\
     (!x. XMUL T x = x) /\ (!x. XMUL F x = F) /\
     (!x y z. XMUL x (XR y z) = XR (XMUL x y) (XMUL x z)) /\ (!x. XPOW x 0 = T) /\
     (!x n. XPOW x (SUC n) = XMUL x (XPOW x n))`,
    REWRITE_TAC [thm "XR", thm "XMUL", thm "XPOW"] THEN REPEAT STRIP_TAC THEN
    CONV_TAC (pure (fun tm => TAUT tm))))
  save_thm "brth" (← prove
   (hol!`(!x. XNEG x = XMUL T x) /\ (!x y. XSUB x y = XR x (XMUL T y))`,
    REWRITE_TAC [thm "XR", thm "XMUL", thm "XNEG", thm "XSUB"]))
  save_thm "bint" (← prove
    (hol!`(!x. XMUL F x = F) /\ (!x y z. (XR x y = XR x z) <=> (y = z)) /\
      (!w x y z. (XR (XMUL w y) (XMUL x z) = XR (XMUL w z) (XMUL x y)) <=>
                 (w = x) \/ (y = z))`,
     REWRITE_TAC [thm "XR", thm "XMUL"] THEN REPEAT GEN_TAC THEN
     CONV_TAC (pure (fun tm => TAUT tm))))
  save_thm "brab" (← prove (hol!`!x y. ~(x = y) <=> ?z. XMUL (XSUB x y) z = T`,
    REWRITE_TAC [thm "XR", thm "XMUL", thm "XSUB"] THEN MESON_TAC []))
def BOOL_CONV : TermConv := fun tm => do
  (← REWRITE_CONV (["XR", "XNEG", "XINV", "XMUL", "XPOW", "XSUB", "XDIV"].map thm)) tm
def BOOL_POW_CONV : TermConv := fun tm => do
  (← RAND_CONV (TOP_DEPTH_CONV num_CONV) THENC REWRITE_CONV [thm "XMUL", thm "XPOW"]) tm
def bnormalizer (f : TermConv × TermConv × TermConv × TermConv × TermConv × TermConv → TermConv) : Conv := do
  f <$> SEMIRING_NORMALIZERS_CONV (thm "bsth") (thm "brth")
    ((fun | .const "T" _ | .const "F" _ => true | _ => false), BOOL_CONV, BOOL_CONV, BOOL_POW_CONV)
    (fun s t => compare_term s t == .lt)
def BNEG_C : Conv := bnormalizer (·.1)
def BADD_C : Conv := bnormalizer (·.2.1)
def BSUB_C : Conv := bnormalizer (·.2.2.1)
def BMUL_C : Conv := bnormalizer (·.2.2.2.1)
def BPOW_C : Conv := bnormalizer (·.2.2.2.2.1)
def BPOLY_C : Conv := bnormalizer (·.2.2.2.2.2)
def bparms : HolM RingParms := do
  let op (s : String) : HolM Term := mk_const (s, [])
  let nrm ← BPOLY_C
  return {
    ring_dest_const := fun | .const "T" _ => return 1 | .const "F" _ => return 0 | _ => failwith "bdest"
    ring_mk_const := fun x => do
      if x.den != 1 then failwith "bmk" else if x.num % 2 = 0 then hol!`F` else hol!`T`
    RING_EQ_CONV := fun tm => do (← REWRITE_CONV []) tm
    ring_neg_tm := ← op "XNEG", ring_add_tm := ← op "XR", ring_sub_tm := ← op "XSUB"
    ring_inv_tm := ← op "XINV", ring_mul_tm := ← op "XMUL", ring_div_tm := ← op "XDIV"
    ring_pow_tm := ← op "XPOW"
    RING_INTEGRAL := ← thm "bint", RABINOWITSCH_THM := ← thm "brab", RING_NORMALIZE_CONV := nrm }
def bring (tm : HolM Term) : HolM String := do with_counts (sthm (RING (← bparms) tm))
def BOOL_IDEAL (l : List (HolM Term)) (tm : HolM Term) : HolM (List Term) := do
  ideal_cofactors (← bparms) l tm
