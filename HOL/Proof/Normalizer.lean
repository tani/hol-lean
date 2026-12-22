import HOL.Proof.Calc_num
/-
Relatively efficient HOL conversions for canonical polynomial form: `normalizer.ml` of HOL
Light (John Harrison, copyright 1998-2007; see its LICENSE).

The conversions make the same steps as upstream's, on `WTerm`s.
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq

hol_thm SEMIRING_NORMALIZERS_CONV.SEMIRING_PTHS := prove
   (hol!`(!x:A y z. add x (add y z) = add (add x y) z) /\
     (!x y. add x y = add y x) /\
     (!x. add r0 x = x) /\
     (!x y z. mul x (mul y z) = mul (mul x y) z) /\
     (!x y. mul x y = mul y x) /\
     (!x. mul r1 x = x) /\
     (!x. mul r0 x = r0) /\
     (!x y z. mul x (add y z) = add (mul x y) (mul x z)) /\
     (!x. pwr x 0 = r1) /\
     (!x n. pwr x (SUC n) = mul x (pwr x n))
     ==> (mul r1 x = x) /\
         (add (mul a m) (mul b m) = mul (add a b) m) /\
         (add (mul a m) m = mul (add a r1) m) /\
         (add m (mul a m) = mul (add a r1) m) /\
         (add m m = mul (add r1 r1) m) /\
         (mul r0 m = r0) /\
         (add r0 a = a) /\
         (add a r0 = a) /\
         (mul a b = mul b a) /\
         (mul (add a b) c = add (mul a c) (mul b c)) /\
         (mul r0 a = r0) /\
         (mul a r0 = r0) /\
         (mul r1 a = a) /\
         (mul a r1 = a) /\
         (mul (mul lx ly) (mul rx ry) = mul (mul lx rx) (mul ly ry)) /\
         (mul (mul lx ly) (mul rx ry) = mul lx (mul ly (mul rx ry))) /\
         (mul (mul lx ly) (mul rx ry) = mul rx (mul (mul lx ly) ry)) /\
         (mul (mul lx ly) rx = mul (mul lx rx) ly) /\
         (mul (mul lx ly) rx = mul lx (mul ly rx)) /\
         (mul lx rx = mul rx lx) /\
         (mul lx (mul rx ry) = mul (mul lx rx) ry) /\
         (mul lx (mul rx ry) = mul rx (mul lx ry)) /\
         (add (add a b) (add c d) = add (add a c) (add b d)) /\
         (add (add a b) c = add a (add b c)) /\
         (add a (add c d) = add c (add a d)) /\
         (add (add a b) c = add (add a c) b) /\
         (add a c = add c a) /\
         (add a (add c d) = add (add a c) d) /\
         (mul (pwr x p) (pwr x q) = pwr x (p + q)) /\
         (mul x (pwr x q) = pwr x (SUC q)) /\
         (mul (pwr x q) x = pwr x (SUC q)) /\
         (mul x x = pwr x 2) /\
         (pwr (mul x y) q = mul (pwr x q) (pwr y q)) /\
         (pwr (pwr x p) q = pwr x (p * q)) /\
         (pwr x 0 = r1) /\
         (pwr x 1 = x) /\
         (mul x (add y z) = add (mul x y) (mul x z)) /\
         (pwr x (SUC q) = mul x (pwr x q))`,
    STRIP_TAC THEN
    SUBGOAL_THEN
     hol!`(!m:A n. add m n = add n m) /\
      (!m n p. add (add m n) p = add m (add n p)) /\
      (!m n p. add m (add n p) = add n (add m p)) /\
      (!x. add x r0 = x) /\
      (!m n. mul m n = mul n m) /\
      (!m n p. mul (mul m n) p = mul m (mul n p)) /\
      (!m n p. mul m (mul n p) = mul n (mul m p)) /\
      (!m n p. mul (add m n) p = add (mul m p) (mul n p)) /\
      (!x. mul x r1 = x) /\
      (!x. mul x r0 = r0)`
    (fun th => MP_TAC th) THENL
     [ASM_MESON_TAC [],
      MAP_EVERY (fun t => UNDISCH_THEN t (fun _ => ALL_TAC))
       [hol!`!x:A y z. add x (add y z) = add (add x y) z`,
        hol!`!x:A y. add x y :A = add y x`,
        hol!`!x:A y z. mul x (mul y z) = mul (mul x y) z`,
        hol!`!x:A y. mul x y :A = mul y x`] THEN
      STRIP_TAC] THEN
    ASM_REWRITE_TAC [apply_conv num_CONV hol!`2`, apply_conv num_CONV hol!`1`] THEN
    SUBGOAL_THEN hol!`!m n:num x:A. pwr x (m + n) :A = mul (pwr x m) (pwr x n)`
    ASSUME_TAC THENL
     [GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC [ADD_CLAUSES], ALL_TAC] THEN
    SUBGOAL_THEN hol!`!x:A y:A n:num. pwr (mul x y) n = mul (pwr x n) (pwr y n)`
    ASSUME_TAC THENL
     [GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC [],
      ALL_TAC] THEN
    SUBGOAL_THEN hol!`!x:A m:num n. pwr (pwr x m) n = pwr x (m * n)`
     (fun th => ASM_SMT_TAC [th]) THEN
    GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC [MULT_CLAUSES])

/-- What the conversions need to know about a semiring: a test for constants, conversions for
the sum, the product and the power of constants, and the order of variables. -/
structure SemiringOps where
  is_semiring_constant : Term → Bool
  SEMIRING_ADD_CONV : TermConv
  SEMIRING_MUL_CONV : TermConv
  SEMIRING_POW_CONV : TermConv
  variable_order : Term → Term → Bool

namespace Normalizer
open NUM (num randc WConv wrand wland wbinop2)

/-- The theorems `pthm_01`, ..., `pthm_38` and, for a ring, `nthm_1` and `nthm_2`. -/
def thms (sth rth : HolM Thm) : HolM (Array Thm) := do
  let pthms ← CONJUNCTS (MATCH_MP SEMIRING_NORMALIZERS_CONV.SEMIRING_PTHS sth)
  unless pthms.length = 38 do failwith "SEMIRING_NORMALIZERS_CONV"
  let rth ← rth
  if concl rth matches .const "T" _ then return pthms.toArray else
  let ty := type_of (← rand (concl (← hd pthms)))
  let x_tm : HolM Term := return .var "x" ty
  let y_tm : HolM Term := return .var "y" ty
  return (pthms ++ [← SPEC x_tm (CONJUNCT1 rth), ← SPECL [x_tm, y_tm] (CONJUNCT2 rth)]).toArray

structure Env (T : Theory) extends SemiringOps where
  ths : Array Thm
  add_tm : WTerm T
  mul_tm : WTerm T
  pow_tm : WTerm T
  zero_tm : WTerm T
  one_tm : WTerm T
  /-- subtraction and negation, if there are any -/
  sub_tm : Option (WTerm T)
  neg_tm : Option (WTerm T)
  a_tm : String × Ty
  b_tm : String × Ty
  c_tm : String × Ty
  d_tm : String × Ty
  lx_tm : String × Ty
  ly_tm : String × Ty
  m_tm : String × Ty
  rx_tm : String × Ty
  ry_tm : String × Ty
  x_tm : String × Ty
  y_tm : String × Ty
  z_tm : String × Ty

def p_tm := NUM.p_tm
def q_tm := ("q", num)

def mkEnv (T : Theory) (ops : SemiringOps) (ths : Array Thm) : HolM (Env T) := do
  let c (i : Nat) := WTerm.concl T ths[i - 1]!
  let ty := (← (← c 1).rand).tm.typeOf
  let ring := ths.size = 40
  return { ops with
    ths
    add_tm := ← (← (← (← c 7).lhand).rator).rator
    mul_tm := ← (← (← (← c 13).lhand).rator).rator
    pow_tm := ← (← (← (← c 32).rand).rator).rator
    zero_tm := ← (← c 6).rand
    one_tm := ← (← (← c 14).lhand).rand
    sub_tm := ← if ring then some <$> do (← (← (← c 40).lhand).rator).rator else pure none
    neg_tm := ← if ring then some <$> do (← (← c 39).lhand).rator else pure none
    a_tm := ("a", ty), b_tm := ("b", ty), c_tm := ("c", ty), d_tm := ("d", ty)
    lx_tm := ("lx", ty), ly_tm := ("ly", ty), m_tm := ("m", ty), rx_tm := ("rx", ty)
    ry_tm := ("ry", ty), x_tm := ("x", ty), y_tm := ("y", ty), z_tm := ("z", ty) }

section
variable {T : Theory} (E : Env T)

@[inline] def Env.pthm (i : Nat) : Thm := E.ths[i - 1]!
@[inline] def Env.isConst (t : WTerm T) : Bool := E.is_semiring_constant t.tm

/-- `dest_binop` -/
@[inline] def dest? (op t : WTerm T) : Option (WTerm T × WTerm T) :=
  match t with
  | ⟨.comb (.comb o l) r, h⟩ =>
    if o == op.tm then some (⟨l, h.of_comb.1.of_comb.2.1⟩, ⟨r, h.of_comb.2.1⟩) else none
  | _ => none
def dest_binop (op t : WTerm T) : HolM (WTerm T × WTerm T) :=
  match dest? op t with
  | some p => return p
  | none => failwith "dest_binop"
def is_add (t : WTerm T) : Bool := (dest? E.add_tm t).isSome
def is_mul (t : WTerm T) : Bool := (dest? E.mul_tm t).isSome
def dest_pow? (t : WTerm T) : Option (WTerm T × WTerm T) :=
  (dest? E.pow_tm t).filter fun (_, r) => is_numeral r.tm

/-- From `|- s = t` and `|- t = u`, for which the conversion is called, `|- s = u` -/
@[inline] def thenc (th : Thm) (c : WConv T) : HolM Thm := do TRANS th (c (← randc th))

/-! Where upstream catches failures here, it is because the term has another form; then
another case is taken.  The conversions for the constants must not fail on constants. -/

/-- Conversion for `x^n * x^m`, with either `x^n = x` and/or `x^m = x` possible.
Also deals with `const * const`, but both terms must involve powers of
the same variable, or both be constants, or behaviour may be incorrect. -/
def POWVAR_MUL_CONV (tm : WTerm T) : HolM Thm := do
  let (l, r) ← dest_binop E.mul_tm tm
  if E.isConst l && E.isConst r then E.SEMIRING_MUL_CONV tm.tm else
  match dest_pow? E l, dest_pow? E r with
  | some (lx, ln), some (_, rn) =>
    thenc (T := T) (← WTerm.INST [(lx, E.x_tm), (ln, p_tm), (rn, q_tm)] (E.pthm 29))
      (wrand fun t => NUM_ADD_CONV t.tm)
  | some (lx, ln), none =>
    thenc (T := T) (← WTerm.INST [(lx, E.x_tm), (ln, q_tm)] (E.pthm 31))
      (wrand fun t => NUM_SUC_CONV t.tm)
  | none, some (rx, rn) =>
    thenc (T := T) (← WTerm.INST [(rx, E.x_tm), (rn, q_tm)] (E.pthm 30))
      (wrand fun t => NUM_SUC_CONV t.tm)
  | none, none => WTerm.INST [(l, E.x_tm)] (E.pthm 32)

/-- Remove `1 * m` from a monomial, and just leave `m`. -/
def MONOMIAL_DEONE (th : Thm) : HolM Thm := do
  match dest? E.mul_tm (← randc (T := T) th) with
  | some (l, r) =>
    if l.tm == E.one_tm.tm then TRANS th (WTerm.INST [(r, E.x_tm)] (E.pthm 1)) else return th
  | none => return th

partial def MONOMIAL_POW (tm bod ntm : WTerm T) : HolM Thm := do
  let .comb lop' _ := bod.tm | return tm.REFL
  if E.isConst bod then E.SEMIRING_POW_CONV tm.tm else
  let .comb op _ := lop' | return tm.REFL
  let (l, r) ← bod.args2
  if op == E.pow_tm.tm && is_numeral r.tm then
    thenc (T := T) (← WTerm.INST [(l, E.x_tm), (r, p_tm), (ntm, q_tm)] (E.pthm 34))
      (wrand fun t => NUM_MULT_CONV t.tm)
  else if op == E.mul_tm.tm then
    thenc (T := T) (← WTerm.INST [(l, E.x_tm), (r, E.y_tm), (ntm, q_tm)] (E.pthm 33))
      (wbinop2 (fun y => MONOMIAL_POW y l ntm) (fun z => MONOMIAL_POW z r ntm))
  else return tm.REFL

/-- Conversion for `(monomial)^n`, where `n` is a numeral. -/
def MONOMIAL_POW_CONV (tm : WTerm T) : HolM Thm := do
  let (lop, r) ← tm.destComb
  let (op, l) ← lop.destComb
  if op.tm != E.pow_tm.tm || !is_numeral r.tm then failwith "MONOMIAL_POW_CONV" else
  let n ← dest_numeral r.tm
  if n = 0 then WTerm.INST [(l, E.x_tm)] (E.pthm 35)
  else if n = 1 then WTerm.INST [(l, E.x_tm)] (E.pthm 36)
  else MONOMIAL_DEONE E (← MONOMIAL_POW E tm l r)

/-- The variable of a power; 1 for constants -/
def powvar (tm : WTerm T) : WTerm T :=
  if E.isConst tm then E.one_tm else
  match dest_pow? E tm with
  | some (l, _) => l
  | none => tm

def vorder (x y : WTerm T) : Ordering :=
  if x.tm == y.tm then .eq
  else if x.tm == E.one_tm.tm then .lt
  else if y.tm == E.one_tm.tm then .gt
  else if E.variable_order x.tm y.tm then .lt else .gt

partial def MONOMIAL_MUL (tm : WTerm T) : HolM Thm := do
  let (l, r) ← tm.args2
  match dest? E.mul_tm l, dest? E.mul_tm r with
  | some (lx, ly), some (rx, ry) =>
    let θ := [(lx, E.lx_tm), (ly, E.ly_tm), (rx, E.rx_tm), (ry, E.ry_tm)]
    match vorder E (powvar E lx) (powvar E rx) with
    | .eq =>
      let th3 ← thenc (← WTerm.INST θ (E.pthm 15)) (wland (POWVAR_MUL_CONV E))
      thenc th3 (wrand MONOMIAL_MUL)
    | .lt => thenc (← WTerm.INST θ (E.pthm 16)) (wrand MONOMIAL_MUL)
    | .gt => thenc (← WTerm.INST θ (E.pthm 17)) (wrand MONOMIAL_MUL)
  | some (lx, ly), none =>
    let θ := [(lx, E.lx_tm), (ly, E.ly_tm), (r, E.rx_tm)]
    match vorder E (powvar E lx) (powvar E r) with
    | .eq => thenc (← WTerm.INST θ (E.pthm 18)) (wland (POWVAR_MUL_CONV E))
    | .lt => thenc (← WTerm.INST θ (E.pthm 19)) (wrand MONOMIAL_MUL)
    | .gt => WTerm.INST [(l, E.lx_tm), (r, E.rx_tm)] (E.pthm 20)
  | none, some (rx, ry) =>
    let θ := [(l, E.lx_tm), (rx, E.rx_tm), (ry, E.ry_tm)]
    match vorder E (powvar E l) (powvar E rx) with
    | .eq => thenc (← WTerm.INST θ (E.pthm 21)) (wland (POWVAR_MUL_CONV E))
    | .gt => thenc (← WTerm.INST θ (E.pthm 22)) (wrand MONOMIAL_MUL)
    | .lt => return tm.REFL
  | none, none =>
    match vorder E (powvar E l) (powvar E r) with
    | .eq => POWVAR_MUL_CONV E tm
    | .gt => WTerm.INST [(l, E.lx_tm), (r, E.rx_tm)] (E.pthm 20)
    | .lt => return tm.REFL

/-- Multiplication of canonical monomials. -/
def MONOMIAL_MUL_CONV (tm : WTerm T) : HolM Thm := do
  let _ ← dest_binop E.mul_tm tm
  MONOMIAL_DEONE E (← MONOMIAL_MUL E tm)

/-- Multiplication by monomial of a polynomial. -/
partial def POLYNOMIAL_MONOMIAL_MUL_CONV (tm : WTerm T) : HolM Thm := do
  let (l, r) ← dest_binop E.mul_tm tm
  match dest? E.add_tm r with
  | some (y, z) =>
    thenc (T := T) (← WTerm.INST [(l, E.x_tm), (y, E.y_tm), (z, E.z_tm)] (E.pthm 37))
      (wbinop2 (MONOMIAL_MUL_CONV E) POLYNOMIAL_MONOMIAL_MUL_CONV)
  | none => MONOMIAL_MUL_CONV E tm

/-- Addition of two monomials identical except for constant multiples. -/
def MONOMIAL_ADD_CONV (tm : WTerm T) : HolM Thm := do
  let (l, r) ← dest_binop E.add_tm tm
  if E.isConst l && E.isConst r then E.SEMIRING_ADD_CONV tm.tm else
  let split (t : WTerm T) := (dest? E.mul_tm t).filter fun (c, _) => E.isConst c
  let th1 ← match split l, split r with
    | some (a, _), some (b, m) => WTerm.INST [(a, E.a_tm), (b, E.b_tm), (m, E.m_tm)] (E.pthm 2)
    | some (a, _), none => WTerm.INST [(a, E.a_tm), (r, E.m_tm)] (E.pthm 3)
    | none, some (a, _) => WTerm.INST [(a, E.a_tm), (l, E.m_tm)] (E.pthm 4)
    | none, none => WTerm.INST [(r, E.m_tm)] (E.pthm 5)
  let th3 ← thenc (T := T) th1 (wland fun t => E.SEMIRING_ADD_CONV t.tm)
  let (c, m) ← (← randc (T := T) th3).args2
  if c.tm == E.zero_tm.tm then TRANS th3 (WTerm.INST [(m, E.m_tm)] (E.pthm 6))
  else MONOMIAL_DEONE E th3

/-! Ordering on monomials. -/

/-- The degree of a monomial, and its variables with their exponents -/
def degrees (tm : WTerm T) : HolM (Nat × List (Term × Nat)) := do
  let rec factors (t : Term) (acc : List Term) : List Term :=
    match t with
    | .comb (.comb o l) r => if o == E.mul_tm.tm then factors l (factors r acc) else t :: acc
    | _ => t :: acc
  let ptms := factors tm.tm []
  let ptms := match ptms with
    | p :: ps => if E.is_semiring_constant p then ps else ptms
    | [] => []
  let dest_varpow (t : Term) : HolM (Term × Nat) :=
    match t with
    | .comb (.comb o x) n =>
      if o == E.pow_tm.tm && is_numeral n then return (x, ← dest_numeral n) else other t
    | _ => other t
  let vdegs ← ptms.mapM dest_varpow
  return (vdegs.foldl (fun n p => n + p.2) 0, vdegs)
where other (t : Term) : HolM (Term × Nat) := return (t, if E.is_semiring_constant t then 0 else 1)

def lexorder : List (Term × Nat) → List (Term × Nat) → Ordering
  | [], [] => .eq
  | _, [] => .lt
  | [], _ => .gt
  | (x1, n1) :: vs1, (x2, n2) :: vs2 =>
    if E.variable_order x1 x2 then .gt
    else if E.variable_order x2 x1 then .lt
    else if n1 < n2 then .lt
    else if n2 < n1 then .gt
    else lexorder vs1 vs2

def morder (tm1 tm2 : WTerm T) : HolM Ordering := do
  let (deg1, vdegs1) ← degrees E tm1
  let (deg2, vdegs2) ← degrees E tm2
  return if deg1 < deg2 then .lt else if deg1 > deg2 then .gt else lexorder E vdegs1 vdegs2

def DEZERO_RULE (th : Thm) : HolM Thm := do
  match dest? E.add_tm (← randc (T := T) th) with
  | none => return th
  | some (l, r) =>
    if l.tm == E.zero_tm.tm then TRANS th (WTerm.INST [(r, E.a_tm)] (E.pthm 7))
    else if r.tm == E.zero_tm.tm then TRANS th (WTerm.INST [(l, E.a_tm)] (E.pthm 8))
    else return th

/-- Addition of two polynomials. -/
partial def POLYNOMIAL_ADD_CONV (tm : WTerm T) : HolM Thm := do
  let (l, r) ← dest_binop E.add_tm tm
  if l.tm == E.zero_tm.tm then WTerm.INST [(r, E.a_tm)] (E.pthm 7) else
  if r.tm == E.zero_tm.tm then WTerm.INST [(l, E.a_tm)] (E.pthm 8) else
  let rest (th1 : Thm) : HolM Thm := do
    DEZERO_RULE E (← thenc th1 (wrand POLYNOMIAL_ADD_CONV))
  let first (th1 : Thm) : HolM Thm := do
    DEZERO_RULE E (← thenc th1 (wland (MONOMIAL_ADD_CONV E)))
  match dest? E.add_tm l, dest? E.add_tm r with
  | some (a, b), some (c, d) =>
    match ← morder E a c with
    | .eq =>
      let th1 ← WTerm.INST [(a, E.a_tm), (b, E.b_tm), (c, E.c_tm), (d, E.d_tm)] (E.pthm 23)
      DEZERO_RULE E (← thenc th1 (wbinop2 (MONOMIAL_ADD_CONV E) POLYNOMIAL_ADD_CONV))
    | .gt => rest (← WTerm.INST [(a, E.a_tm), (b, E.b_tm), (r, E.c_tm)] (E.pthm 24))
    | .lt => rest (← WTerm.INST [(l, E.a_tm), (c, E.c_tm), (d, E.d_tm)] (E.pthm 25))
  | some (a, b), none =>
    match ← morder E a r with
    | .eq => first (← WTerm.INST [(a, E.a_tm), (b, E.b_tm), (r, E.c_tm)] (E.pthm 26))
    | .gt => rest (← WTerm.INST [(a, E.a_tm), (b, E.b_tm), (r, E.c_tm)] (E.pthm 24))
    | .lt => DEZERO_RULE E (← WTerm.INST [(l, E.a_tm), (r, E.c_tm)] (E.pthm 27))
  | none, some (c, d) =>
    match ← morder E l c with
    | .eq => first (← WTerm.INST [(l, E.a_tm), (c, E.c_tm), (d, E.d_tm)] (E.pthm 28))
    | .gt => return tm.REFL
    | .lt => rest (← WTerm.INST [(l, E.a_tm), (c, E.c_tm), (d, E.d_tm)] (E.pthm 25))
  | none, none =>
    match ← morder E l r with
    | .eq => MONOMIAL_ADD_CONV E tm
    | .gt => DEZERO_RULE E tm.REFL
    | .lt => DEZERO_RULE E (← WTerm.INST [(l, E.a_tm), (r, E.c_tm)] (E.pthm 27))

partial def PMUL (tm : WTerm T) : HolM Thm := do
  let (l, r) ← dest_binop E.mul_tm tm
  match dest? E.add_tm l with
  | none => POLYNOMIAL_MONOMIAL_MUL_CONV E tm
  | some (a, b) =>
    if !is_add E r then
      thenc (← WTerm.INST [(l, E.a_tm), (r, E.b_tm)] (E.pthm 9)) (POLYNOMIAL_MONOMIAL_MUL_CONV E)
    else
      let th1 ← WTerm.INST [(a, E.a_tm), (b, E.b_tm), (r, E.c_tm)] (E.pthm 10)
      let th3 ← thenc th1 (wbinop2 (POLYNOMIAL_MONOMIAL_MUL_CONV E) PMUL)
      thenc th3 (POLYNOMIAL_ADD_CONV E)

/-- Whether the polynomial `l` has more monomials than `r` -/
partial def longer (l r : WTerm T) : Bool :=
  match dest? E.add_tm l, dest? E.add_tm r with
  | none, _ => false
  | some _, none => true
  | some (_, l), some (_, r) => longer l r

/-- Multiplication of two polynomials.  A multiple of the right-hand one is
added up for each monomial of the left-hand one, which is quicker with
the polynomial of fewer monomials on the left, so they are put that way. -/
def POLYNOMIAL_MUL_CONV (tm : WTerm T) : HolM Thm := do
  let (l, r) ← dest_binop E.mul_tm tm
  if l.tm == E.zero_tm.tm then WTerm.INST [(r, E.a_tm)] (E.pthm 11)
  else if r.tm == E.zero_tm.tm then WTerm.INST [(l, E.a_tm)] (E.pthm 12)
  else if l.tm == E.one_tm.tm then WTerm.INST [(r, E.a_tm)] (E.pthm 13)
  else if r.tm == E.one_tm.tm then WTerm.INST [(l, E.a_tm)] (E.pthm 14)
  else if longer E l r then
    thenc (← WTerm.INST [(l, E.a_tm), (r, E.b_tm)] (E.pthm 9)) (PMUL E)
  else PMUL E tm

partial def PPOW (tm : WTerm T) : HolM Thm := do
  let some (l, n) := dest? E.pow_tm tm | failwith "dest_binop"
  unless is_numeral n.tm do failwith "dest_pow"
  let k ← dest_numeral n.tm
  if k = 0 then WTerm.INST [(l, E.x_tm)] (E.pthm 35)
  else if k = 1 then WTerm.INST [(l, E.x_tm)] (E.pthm 36) else
  let th1 ← num_CONV n.tm
  let th2 ← WTerm.INST [(l, E.x_tm), (← (← randc th1).rand, q_tm)] (E.pthm 38)
  let th3 ← thenc (T := T) th2 (wrand PPOW)
  let th4 ← TRANS (← (← tm.rator).AP_TERM th1) th3
  thenc th4 (POLYNOMIAL_MUL_CONV E)

/-- Power of polynomial (optimized for the monomial and trivial cases). -/
def POLYNOMIAL_POW_CONV (tm : WTerm T) : HolM Thm := do
  if is_add E (← tm.lhand) then PPOW E tm else MONOMIAL_POW_CONV E tm

/-- Negation. -/
def POLYNOMIAL_NEG_CONV (tm : WTerm T) : HolM Thm := do
  let (l, r) ← tm.destComb
  if some l.tm != E.neg_tm.map (·.tm) then failwith "POLYNOMIAL_NEG_CONV" else
  thenc (← WTerm.INST [(r, E.x_tm)] (E.pthm 39)) (POLYNOMIAL_MONOMIAL_MUL_CONV E)

/-- Subtraction. -/
def POLYNOMIAL_SUB_CONV (tm : WTerm T) : HolM Thm := do
  -- this is how upstream fails without a subtraction
  let some sub_tm := E.sub_tm | failwith "rand: Not a combination"
  let (l, r) ← dest_binop sub_tm tm
  let th1 ← WTerm.INST [(l, E.x_tm), (r, E.y_tm)] (E.pthm 40)
  thenc (← thenc th1 (wrand (POLYNOMIAL_MONOMIAL_MUL_CONV E))) (POLYNOMIAL_ADD_CONV E)

/-- Conversion from HOL term. -/
partial def POLYNOMIAL_CONV (tm : WTerm T) : HolM Thm := do
  let .comb lop' r' := tm.tm | return tm.REFL
  if E.isConst tm then return tm.REFL else
  if some lop' == E.neg_tm.map (·.tm) then
    thenc (T := T) (← wrand POLYNOMIAL_CONV tm) (POLYNOMIAL_NEG_CONV E)
  else
  let .comb op _ := lop' | return tm.REFL
  if op == E.pow_tm.tm && is_numeral r' then
    thenc (T := T) (← wland POLYNOMIAL_CONV tm) (POLYNOMIAL_POW_CONV E)
  else
    let isSub := some op == E.sub_tm.map (·.tm)
    if op == E.add_tm.tm || op == E.mul_tm.tm || isSub then
      let th1 ← wbinop2 POLYNOMIAL_CONV POLYNOMIAL_CONV tm
      thenc (T := T) th1 (if op == E.add_tm.tm then POLYNOMIAL_ADD_CONV E
        else if op == E.mul_tm.tm then POLYNOMIAL_MUL_CONV E
        else POLYNOMIAL_SUB_CONV E)
    else return tm.REFL

end

/-- Make a conversion for terms from one for the terms of a theory. -/
def lift (ths : Array Thm) (ops : SemiringOps)
    (c : {T : Theory} → Env T → WTerm T → HolM Thm) : TermConv := fun tm => do
  let T := (← get).theory
  c (← mkEnv T ops ths) (← WTerm.check T tm)

/-- The six conversions, for theorems made by `thms`.  A conversion that is used often
should get them from a table; see `NUM_NORMALIZE_CONV`. -/
def convs (ths : Array Thm) (ops : SemiringOps) :
    TermConv × TermConv × TermConv × TermConv × TermConv × TermConv :=
  let conv (c : {T : Theory} → Env T → WTerm T → HolM Thm) : TermConv := lift ths ops c
  (conv POLYNOMIAL_NEG_CONV, conv POLYNOMIAL_ADD_CONV, conv POLYNOMIAL_SUB_CONV,
   conv POLYNOMIAL_MUL_CONV, conv POLYNOMIAL_POW_CONV, conv POLYNOMIAL_CONV)

end Normalizer

/-- `SEMIRING_NORMALIZERS_CONV sth rth (is_semiring_constant, SEMIRING_ADD_CONV,
SEMIRING_MUL_CONV, SEMIRING_POW_CONV) variable_order` gives `POLYNOMIAL_NEG_CONV`,
`POLYNOMIAL_ADD_CONV`, `POLYNOMIAL_SUB_CONV`, `POLYNOMIAL_MUL_CONV`, `POLYNOMIAL_POW_CONV` and
`POLYNOMIAL_CONV`. -/
def SEMIRING_NORMALIZERS_CONV (sth rth : HolM Thm)
    (ops : (Term → Bool) × TermConv × TermConv × TermConv) (variable_order : Term → Term → Bool) :
    HolM (TermConv × TermConv × TermConv × TermConv × TermConv × TermConv) := do
  let (is_semiring_constant, SEMIRING_ADD_CONV, SEMIRING_MUL_CONV, SEMIRING_POW_CONV) := ops
  return Normalizer.convs (← Normalizer.thms sth rth)
    { is_semiring_constant, SEMIRING_ADD_CONV, SEMIRING_MUL_CONV, SEMIRING_POW_CONV
      variable_order }

/-! ### Instantiate it to the natural numbers. -/

hol_step do
  let sth := prove
   (hol!`(!x y z. x + (y + z) = (x + y) + z) /\
     (!x y. x + y = y + x) /\
     (!x. 0 + x = x) /\
     (!x y z. x * (y * z) = (x * y) * z) /\
     (!x y. x * y = y * x) /\
     (!x. 1 * x = x) /\
     (!x. 0 * x = 0) /\
     (!x y z. x * (y + z) = x * y + x * z) /\
     (!x. x EXP 0 = 1) /\
     (!x n. x EXP (SUC n) = x * x EXP n)`,
    REWRITE_TAC [EXP, MULT_CLAUSES, ADD_CLAUSES, LEFT_ADD_DISTRIB] THEN
    REWRITE_TAC [ADD_AC, MULT_AC])
  save_table "NUM_NORMALIZE_CONV" (← Normalizer.thms sth TRUTH)

def NUM_NORMALIZE_CONV : TermConv := fun tm => do
  Normalizer.lift (← thm_table "NUM_NORMALIZE_CONV")
    { is_semiring_constant := is_numeral
      SEMIRING_ADD_CONV := NUM_ADD_CONV
      SEMIRING_MUL_CONV := NUM_MULT_CONV
      SEMIRING_POW_CONV := NUM_EXP_CONV
      variable_order := fun s t => compare_term s t == .lt } Normalizer.POLYNOMIAL_CONV tm

hol_load loadNormalizer

end HOL
