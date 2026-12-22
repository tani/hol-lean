import HOL.Proof.Normalizer
/-
Generic Grobner basis algorithm: `grobner.ml` of HOL Light (John Harrison, copyright
1998-2007; see its LICENSE).

Whatever the instantiation, it basically solves the universal theory of
the complex numbers, or equivalently something like the theory of all
commutative cancellation semirings with no nilpotent elements and having
characteristic zero.  We could do "all rings" by a more elaborate integer
version of Grobner bases, but I don't have any useful applications.

Upstream always reports its progress; here `remark` does, so only if `verbose` is set.
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq

namespace Grobner

/-- A monomial is the list of its total degree and then the exponents of the variables,
so that the ordering need not add them up. -/
abbrev Monomial := List Nat
abbrev Poly := List (Rat × Monomial)

/-- Type for recording history, i.e. how a polynomial was obtained.  The
polynomials put in a basis are numbered: `step n h` is number `n`, with
history `h`, so that what is worked out from a history can be kept for
each of them and used wherever it occurs. -/
inductive History where
  /-- an initial polynomial; `none` is upstream's `Start(-1)` -/
  | start (m : Option Nat)
  | mmul (cm : Rat × Monomial) (h : History)
  | add (h₁ h₂ : History)
  | step (n : Nat) (h : History)
  deriving Inhabited

abbrev PolyH := Poly × History

/-! ### Monomial ordering -/

/-- `l₁ < l₂`, lexicographically -/
def lexLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: l₁, b :: l₂ => a < b || (a == b && lexLt l₁ l₂)

def morder_lt : Monomial → Monomial → Bool
  | n1 :: m1, n2 :: m2 => n1 < n2 || (n1 == n2 && lexLt m2 m1)
  | _, _ => false

/-- The monomial with all exponents zero -/
def mconst {α : Type} (vars : List α) : Monomial := 0 :: vars.map fun _ => 0

/-! ### Arithmetic on canonical polynomials -/

def grob_neg (l : Poly) : Poly := l.map fun (c, m) => (-c, m)

def grob_add : Poly → Poly → Poly
  | [], l2 => l2
  | l1, [] => l1
  | (c1, m1) :: o1, (c2, m2) :: o2 =>
    if m1 == m2 then
      let c := c1 + c2
      let rest := grob_add o1 o2
      if c == 0 then rest else (c, m1) :: rest
    else if morder_lt m2 m1 then (c1, m1) :: grob_add o1 ((c2, m2) :: o2)
    else (c2, m2) :: grob_add ((c1, m1) :: o1) o2

def grob_sub (l1 l2 : Poly) : Poly := grob_add l1 (grob_neg l2)

def grob_mmul : Rat × Monomial → Rat × Monomial → Rat × Monomial
  | (c1, m1), (c2, m2) => (c1 * c2, List.zipWith (· + ·) m1 m2)

def grob_cmul (cm : Rat × Monomial) (pol : Poly) : Poly := pol.map (grob_mmul cm)

def grob_mul : Poly → Poly → Poly
  | [], _ => []
  | h1 :: t1, l2 => grob_add (grob_cmul h1 l2) (grob_mul t1 l2)

def grob_inv : Poly → HolM Poly
  | [(c, vs)] => if !vs.all (· == 0) then failwith "grob_inv: non-constant divisor polynomial"
    else if c == 0 then failwith "grob_inv: division by zero" else return [(1 / c, vs)]
  | _ => failwith "grob_inv: non-constant divisor polynomial"

def grob_div (l1 : Poly) : Poly → HolM Poly
  | [(c, l)] => if !l.all (· == 0) then failwith "grob_div: non-constant divisor polynomial"
    else if c == 0 then failwith "grob_div: division by zero" else return grob_cmul (1 / c, l) l1
  | _ => failwith "grob_div: non-constant divisor polynomial"

def grob_pow {α : Type} (vars : List α) (l : Poly) : Nat → Poly
  | 0 => [(1, mconst vars)]
  | n+1 => grob_mul l (grob_pow vars l n)

/-- Monomial division operation, for a monomial that divides the first one -/
def mdiv : Rat × Monomial → Rat × Monomial → Rat × Monomial
  | (c1, m1), (c2, m2) => (c1 / c2, List.zipWith (· - ·) m1 m2)

/-- Lowest common multiple of two monomials -/
def mlcm (m1 m2 : Monomial) : Monomial :=
  let m := List.zipWith max m1.tail m2.tail
  m.sum :: m

/-- Test if one monomial divides another. -/
def mdivides : Monomial → Monomial → Bool
  | x1 :: o1, x2 :: o2 => x1 ≤ x2 && mdivides o1 o2
  | _, _ => true

/-- The head monomial -/
def headm : Poly → Monomial
  | (_, m) :: _ => m
  | [] => []

/-- Reduce monomial `cm` by the first polynomial in a basis whose head
monomial divides it, returning replacement for `cm`. -/
def reduceb (cm : Rat × Monomial) : List PolyH → Option PolyH
  | [] => none
  | ([], _) :: basis => reduceb cm basis
  | (h :: pol, hpol) :: basis =>
    if mdivides h.2 cm.2 then
      let (c, m) := mdiv cm h
      some (grob_cmul (-c, m) pol, .mmul (-c, m) hpol)
    else reduceb cm basis

/-- Reduction of a polynomial (always picking largest monomial possible). -/
partial def reduce (basis : List PolyH) : PolyH → PolyH
  | ([], hist) => ([], hist)
  | (cm :: ptl, hist) =>
    match reduceb cm basis with
    | some (q, hnew) => reduce basis (grob_add q ptl, .add hnew hist)
    | none =>
      let (q, hist') := reduce basis (ptl, hist)
      (cm :: q, hist')

/-- Check for orthogonality w.r.t. LCM. -/
def orthogonal (l : Monomial) (p1 p2 : Poly) : Bool :=
  l == List.zipWith (· + ·) (headm p1) (headm p2)

/-- Compute S-polynomial of two polynomials, for the LCM of the head monomials. -/
def spoly (m : Monomial) : PolyH → PolyH → PolyH
  | ([], h), _ => ([], h)
  | _, ([], h) => ([], h)
  | (cm1 :: ptl1, his1), (cm2 :: ptl2, his2) =>
    (grob_sub (grob_cmul (mdiv (1, m) cm1) ptl1) (grob_cmul (mdiv (1, m) cm2) ptl2),
     .add (.mmul (mdiv (1, m) cm1) his1) (.mmul (mdiv (-1, m) cm2) his2))

/-- Make a polynomial monic. -/
def monic : PolyH → PolyH
  | ([], hist) => ([], hist)
  | ((c', m') :: pol, hist) =>
    (((c', m') :: pol).map fun (c, m) => (c / c', m), .mmul (1 / c', m'.map fun _ => 0) hist)

/-! `merge` and `mergesort` of `lib.ml`, which is not stable -/

def merge {α : Type} (ord : α → α → Bool) : List α → List α → List α
  | [], l2 => l2
  | l1, [] => l1
  | h1 :: t1, h2 :: t2 =>
    if ord h1 h2 then h1 :: merge ord t1 (h2 :: t2) else h2 :: merge ord (h1 :: t1) t2

partial def mergesort {α : Type} (ord : α → α → Bool) (l : List α) : List α :=
  if l.isEmpty then [] else mergepairs [] (l.map fun x => [x])
where
  mergepairs : List (List α) → List (List α) → List α
    | [s], [] => s
    | l, [] => mergepairs [] l
    | l, [s1] => mergepairs (s1 :: l) []
    | l, s1 :: s2 :: ss => mergepairs (merge ord s1 s2 :: l) ss

/-- A critical pair, with the LCM of the head monomials.  The most popular heuristic is to
order critical pairs by LCM monomial. -/
abbrev Pair := Monomial × PolyH × PolyH

def forder (p1 p2 : Pair) : Bool := morder_lt p1.1 p2.1

/-- Test for hitting constant polynomial. -/
def constant_poly : Poly → Bool
  | [(_, m)] => m.all (· == 0)
  | _ => false

/-- Add a polynomial to a basis and its critical pairs to the list of the
others, in the way of Gebauer and Moeller.  A new pair is left out if
the LCM of another new pair divides its LCM (they are taken in order,
so it is enough to look at those kept so far, and of several with the
same LCM just one is kept), and then so are those with orthogonal head
monomials.  An old pair is left out if the new head monomial divides its
LCM, unless that is also the LCM of the new polynomial with one of its
two.  The polynomials whose head monomials the new one divides leave the
basis: reduction would never use them again anyway, since it takes the
first polynomial that will do. -/
def update : List PolyH × List Pair → PolyH → List PolyH × List Pair
  | (basis, pairs), ph =>
    let p := ph.1
    let m := headm p
    let (orth, rest) := (basis.map fun q => ((mlcm (headm q.1) m, q, ph) : Pair)).partition
      fun (l, q, _) => orthogonal l q.1 p
    let cps := (mergesort forder rest).foldl (init := orth) fun cps cp =>
      if cps.any fun (l', _) => mdivides l' cp.1 then cps else cp :: cps
    let newcps := (cps.take (cps.length - orth.length)).reverse
    let oldcps := pairs.filter fun (l, q1, q2) =>
      !mdivides m l || mlcm (headm q1.1) m == l || mlcm (headm q2.1) m == l
    (ph :: basis.filter fun (q, _) => !mdivides m (headm q), merge forder oldcps newcps)

/-- Grobner basis algorithm; `n` is the number for the next new polynomial. -/
partial def grobner_basis (n : Nat) (basis : List PolyH) (pairs : List Pair) :
    HolM (List PolyH) := do
  if (← get).verbose then
    remark s!"{basis.length} basis elements and {pairs.length} critical pairs"
  match pairs with
  | [] => return basis
  | (l, p1, p2) :: opairs =>
    let (sp, hist) := monic (reduce basis (spoly l p1 p2))
    if sp.isEmpty then grobner_basis n basis opairs else
    let sph := (sp, .step n hist)
    if constant_poly sp then return sph :: basis
    else
      let (basis, pairs) := update (basis, opairs) sph
      grobner_basis (n + 1) basis pairs

/-- Interreduce initial polynomials. -/
def grobner_interreduce (rpols : List PolyH) : List PolyH → List PolyH
  | [] => rpols.reverse.map monic
  | p :: ps =>
    let p' := reduce (rpols ++ ps) p
    if p'.1.isEmpty then grobner_interreduce rpols ps
    else grobner_interreduce (p' :: rpols) ps

/-- Overall function.  The initial polynomials keep their order in the basis
(the last one is added to it first). -/
def grobner (pols : List Poly) : HolM (List PolyH) := do
  let npols := pols.zipIdx.map fun (p, n) => (p, History.start (some n))
  let phists := npols.filter fun (p, _) => !p.isEmpty
  let bas0 := grobner_interreduce [] (phists.map monic)
  let bas := bas0.zipIdx.map fun ((p, h), k) => (p, History.step k h)
  let (basis, pairs) := bas.foldr (fun p b => update b p) ([], [])
  grobner_basis bas.length basis pairs

/-- Get proof of contradiction from Grobner basis. -/
def grobner_refute (pols : List Poly) : HolM History := do
  return (← find (fun (p, _) => constant_poly p) (← grobner pols)).2

/-- Polynomials to multiply the initial ones with, by their numbers -/
abbrev Cert := List (Nat × Poly)

/-- Turn proof into a certificate as sum of multipliers.  Those for each
numbered polynomial are worked out once, however often it is used. -/
def resolve_proof {α : Type} (vars : List α) (prf : History) : Cert :=
  (resolve prf).run' {}
where
  resolve : History → StateM (Std.TreeMap Nat Cert) Cert
    | .start none => return []
    | .start (some m) => return [(m, [(1, mconst vars)])]
    | .step k lin => do
      if let some lis := (← get)[k]? then return lis
      let lis ← resolve lin
      modify (·.insert k lis)
      return lis
    | .mmul pol lin => return (← resolve lin).map fun (n, p) => (n, grob_cmul pol p)
    | .add lin1 lin2 => do
      let lis1 ← resolve lin1
      let lis2 ← resolve lin2
      let dom := setify compare (union (lis1.map (·.1)) (lis2.map (·.1)))
      return dom.map fun n => (n, grob_add ((lis1.lookup n).getD []) ((lis2.lookup n).getD []))

/-- Run the procedure and produce Weak Nullstellensatz certificate. -/
def grobner_weak {α : Type} (vars : List α) (pols : List Poly) : HolM (Nat × Cert) := do
  let cert := resolve_proof vars (← grobner_refute pols)
  let l := cert.foldl (fun l (_, p) => p.foldl (fun l (c, _) => l.lcm c.den) l) 1
  return (l, cert.map fun (i, p) => (i, p.map fun (d, m) => ((l : Rat) * d, m)))

/-- Prove polynomial is in ideal generated by others, using Grobner basis. -/
def grobner_ideal {α : Type} (vars : List α) (pols : List Poly) (pol : Poly) : HolM Cert := do
  let (pol', h) := reduce (← grobner pols) (grob_neg pol, .start none)
  if !pol'.isEmpty then failwith "grobner_ideal: not in the ideal" else
  return resolve_proof vars h

/-- Produce Strong Nullstellensatz certificate for a power of `pol`. -/
def grobner_strong (vars : List Term) (pols : List Poly) (pol : Poly) :
    HolM (Nat × Nat × Cert) := do
  if pol.isEmpty then return (1, 1, []) else
  let vars' := (.const "T" .bool) :: vars
  let grob_z : Poly := [(1, 1 :: 1 :: vars.map fun _ => 0)]
  let grob_1 : Poly := [(1, mconst vars')]
  let augment (p : Poly) : Poly := p.map fun (c, m) => (c, m.headD 0 :: 0 :: m.tail)
  let allpols := grob_sub (grob_mul grob_z (augment pol)) grob_1 :: pols.map augment
  let (l, cert) ← grobner_weak vars' allpols
  let d := cert.foldl (fun d (_, p) => p.foldl (fun d (_, m) => max d (m.tail.headD 0)) d) 0
  let transform_monomial : Rat × Monomial → Poly := fun (c, m) =>
    let k := m.tail.headD 0
    grob_cmul (c, (m.headD 0 - k) :: m.tail.tail) (grob_pow vars pol (d - k))
  let transform_polynomial (q : Poly) : Poly :=
    itlist (fun cm p => grob_add (transform_monomial cm) p) q []
  let cert' := (cert.filter fun (k, _) => k != 0).map fun (c, q) =>
    (c - 1, transform_polynomial q)
  return (d, l, cert')

/-- The steps up to the next numbered polynomials, with their multipliers -/
def linearize (cm : Rat × Monomial) (prf : History) (acc : List ((Rat × Monomial) × History)) :
    List ((Rat × Monomial) × History) :=
  match prf with
  | .add p1 p2 => linearize cm p2 (linearize cm p1 acc)
  | .mmul cm' p => linearize (grob_mmul cm cm') p acc
  | _ => (cm, prf) :: acc

/-- `l₁ > l₂` for the monomials: the order of the normalizers -/
def cert_order (a b : Rat × Monomial) : Bool := lexLt b.2 a.2

end Grobner

/-! ### Overall parametrized universal procedure for (semi)rings.
We return an IDEAL_CONV and the actual ring prover. -/

/-- The parameters of `RING_AND_IDEAL_CONV`, in the order of upstream's tuple.  A missing
operation is a variable of type `:bool`, which is never the operator of a term. -/
structure RingParms where
  ring_dest_const : Term → HolM Rat
  ring_mk_const : Rat → HolM Term
  RING_EQ_CONV : TermConv
  ring_neg_tm : Term
  ring_add_tm : Term
  ring_sub_tm : Term
  ring_inv_tm : Term
  ring_mul_tm : Term
  ring_div_tm : Term
  ring_pow_tm : Term
  RING_INTEGRAL : Thm
  RABINOWITSCH_THM : Thm
  RING_NORMALIZE_CONV : TermConv

hol_thm RING_AND_IDEAL_CONV.pth_step := prove
   (hol!`!(add:A->A->A) (mul:A->A->A) (n0:A).
          (!x. mul n0 x = n0) /\
          (!x y z. (add x y = add x z) <=> (y = z)) /\
          (!w x y z. (add (mul w y) (mul x z) = add (mul w z) (mul x y)) <=>
                     (w = x) \/ (y = z))
          ==> (!a b c d. ~(a = b) /\ ~(c = d) <=>
                         ~(add (mul a c) (mul b d) =
                           add (mul a d) (mul b c))) /\
              (!n a b c d. ~(n = n0)
                           ==> (a = b) /\ ~(c = d)
                               ==> ~(add a (mul n c) = add b (mul n d)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC [GSYM DE_MORGAN_THM] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM (MP_TAC ∘ SPECL [hol!`n0:A`, hol!`n:A`, hol!`d:A`, hol!`c:A`]) THEN
    ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM] THEN ASM_SIMP_TAC [])
hol_thm RING_AND_IDEAL_CONV.final := TAUT hol!`(p ==> F) ==> (~q = p) ==> q`

hol_step freeze_net "RING_AND_IDEAL_CONV.INITIAL_CONV"
       [AND_FORALL_THM,
        LEFT_AND_FORALL_THM,
        RIGHT_AND_FORALL_THM,
        LEFT_OR_FORALL_THM,
        RIGHT_OR_FORALL_THM,
        OR_EXISTS_THM,
        LEFT_OR_EXISTS_THM,
        RIGHT_OR_EXISTS_THM,
        LEFT_AND_EXISTS_THM,
        RIGHT_AND_EXISTS_THM]

partial def refute_disj (rfn : Term → HolM Thm) (tm : Term) : HolM Thm :=
  match tm with
  | .comb (.comb (.const "\\/" _) l) r =>
    DISJ_CASES (ASSUME tm) (refute_disj rfn l) (refute_disj rfn r)
  | _ => rfn tm

namespace Grobner
section
variable (R : RingParms)

def dest_un (op tm : Term) (s : String) : HolM Term := do
  let (l, r) ← dest_comb tm
  if l == op then return r else failwith s
def ring_dest_neg (t : Term) : HolM Term := dest_un R.ring_neg_tm t "ring_dest_neg"
def ring_dest_inv (t : Term) : HolM Term := dest_un R.ring_inv_tm t "ring_dest_inv"

partial def grobvars (tm : Term) (acc : List Term) : HolM (List Term) := do
  if ← can (R.ring_dest_const tm) then return acc
  if ← can (ring_dest_neg R tm) then return ← grobvars (← rand tm) acc
  if is_binop R.ring_pow_tm tm then
    if is_numeral (← rand tm) then return ← grobvars (← lhand tm) acc
  if is_binop R.ring_add_tm tm || is_binop R.ring_sub_tm tm || is_binop R.ring_mul_tm tm then
    return ← grobvars (← lhand tm) (← grobvars (← rand tm) acc)
  if ← can (ring_dest_inv R tm) then
    let gvs ← grobvars (← rand tm) []
    return if gvs.isEmpty then acc else tm :: acc
  if is_binop R.ring_div_tm tm then
    let lvs ← grobvars (← lhand tm) acc
    let gvs ← grobvars (← rand tm) []
    return if gvs.isEmpty then lvs else tm :: acc
  return tm :: acc

partial def grobify_term (vars : List Term) (tm : Term) : HolM Poly := do
  if vars.contains tm then return [(1, 1 :: vars.map fun i => if i == tm then 1 else 0)]
  let alts : List (HolM Poly) := [
    do let x ← R.ring_dest_const tm
       return if x == 0 then [] else [(x, mconst vars)],
    do return grob_neg (← grobify_term vars (← ring_dest_neg R tm)),
    do grob_inv (← grobify_term vars (← ring_dest_inv R tm)),
    do let (l, r) ← dest_binop R.ring_add_tm tm
       return grob_add (← grobify_term vars l) (← grobify_term vars r),
    do let (l, r) ← dest_binop R.ring_sub_tm tm
       return grob_sub (← grobify_term vars l) (← grobify_term vars r),
    do let (l, r) ← dest_binop R.ring_mul_tm tm
       return grob_mul (← grobify_term vars l) (← grobify_term vars r),
    do let (l, r) ← dest_binop R.ring_div_tm tm
       grob_div (← grobify_term vars l) (← grobify_term vars r),
    do let (l, r) ← dest_binop R.ring_pow_tm tm
       return grob_pow vars (← grobify_term vars l) (← dest_small_numeral r)]
  for alt in alts do
    if let some p ← attempt? alt then return p
  failwith "grobify_term: unknown or invalid term"

def grobify_equation (vars : List Term) (tm : Term) : HolM Poly := do
  let (l, r) ← dest_eq tm
  return grob_sub (← grobify_term R vars l) (← grobify_term R vars r)

/-- The variables in OCaml's order, which is that of the normalizers -/
def sort_vars (rawvars : List Term) : List Term := setify compare_term rawvars

def grobify_equations (cjs : List Term) : HolM (List Term × List Poly) := do
  let rawvars ← itlistM (fun eq a => do grobvars R (← lhand eq) (← grobvars R (← rand eq) a)) cjs []
  let vars := sort_vars rawvars
  return (vars, ← cjs.mapM (grobify_equation R vars))

def holify_polynomial (vars : List Term) (p : Poly) : HolM Term := do
  if p.isEmpty then R.ring_mk_const 0 else
  let holify_varpow : Term × Nat → HolM Term := fun (v, n) => do
    if n = 1 then return v else mk_binop R.ring_pow_tm v (← mk_small_numeral n)
  let holify_monomial : Rat × Monomial → HolM Term := fun (c, m) => do
    let xps ← ((vars.zip m.tail).filter (·.2 != 0)).mapM holify_varpow
    end_itlistM (mk_binop R.ring_mul_tm) ((← R.ring_mk_const c) :: xps)
  end_itlistM (mk_binop R.ring_add_tm) (← p.mapM holify_monomial)

def MK_ADD (th1 th2 : HolM Thm) : HolM Thm := MK_COMB (AP_TERM R.ring_add_tm th1, th2)

/-- Sum of equations, as a balanced tree so that normalizing it adds up
polynomials of similar sizes. -/
partial def MK_SUM (ths : List Thm) : HolM Thm :=
  match ths with
  | [] => do REFL (← R.ring_mk_const 0)
  | [th] => return th
  | _ => do
    let (ths1, ths2) ← chop_list (ths.length / 2) ths
    MK_ADD R (MK_SUM ths1) (MK_SUM ths2)

/-- The theorems already proved by `execute_proof` -/
structure Proved where
  /-- for the equations -/
  init : Std.TreeMap Nat Thm := {}
  /-- for the numbered polynomials -/
  steps : Std.TreeMap Nat (Nat × Thm) := {}

/-- HOL proof along a derivation.  Each numbered polynomial is proved zero
once, by normalizing the sum of the monomial multiples of earlier
ones that its history gives.  The multipliers are made integers, so
what is proved zero is the polynomial times the number kept with the
theorem.  An equation is normalized only if the derivation uses it. -/
partial def execute_proof (vars : List Term) (eths : List Thm) (prf : History) : HolM Thm := do
  let (x, th1) ← SPEC_VAR (CONJUNCT1 (CONJUNCT2 R.RING_INTEGRAL))
  let (_, th2) ← SPEC_VAR th1
  let (z, th3) ← SPEC_VAR th2
  let sub_eq ← SYM (INST [(mk_comb (R.ring_neg_tm, z), x)] th3)
  let NORMALIZE_RULE (th : HolM Thm) : HolM Thm :=
    CONV_RULE (BINOP_CONV (pure R.RING_NORMALIZE_CONV)) th
  remark "Generating HOL version of proof"
  -- If `step` is set, `prf` is a sum of multiples, even if it is one polynomial only.
  let rec run_proof (step : Bool) (prf : History) : StateT Proved HolM (Nat × Thm) := do
    match (if step then none else some prf) with
    | some (.start none) => failwith "el"
    | some (.start (some m)) =>
      if let some th := (← get).init[m]? then return (1, th)
      let th ← NORMALIZE_RULE (GEN_REWRITE_RULE I [sub_eq] (el m eths))
      modify fun s => { s with init := s.init.insert m th }
      return (1, th)
    | some (.step k p) =>
      if let some dth := (← get).steps[k]? then return dth
      let dth ← run_proof true p
      modify fun s => { s with steps := s.steps.insert k dth }
      return dth
    | _ =>
      let lin ← (linearize (1, mconst vars) prf []).mapM fun ((c, m), p) => do
        let (d, th) ← run_proof false p
        return ((c / d, m), th)
      let d := lin.foldl (fun d ((c, _), _) => d.lcm c.den) 1
      let ths ← lin.mapM fun ((c, m), th) => do
        AP_TERM (mk_comb (R.ring_mul_tm, ← holify_polynomial R vars [(c * (d : Rat), m)])) th
      return (d, ← NORMALIZE_RULE (MK_SUM R ths))
  let ((_, th), _) ← (run_proof false prf).run {}
  CONV_RULE (pure R.RING_EQ_CONV) th

/-- `|- ~(n = 0)` for constants -/
def PROVE_NZ (n : Rat) : HolM Thm := do
  EQF_ELIM (R.RING_EQ_CONV (← mk_eq (← R.ring_mk_const n, ← R.ring_mk_const 0)))

def REFUTE (pth_idom pth_ine not_eq_01 : Thm) (tm : Term) : HolM Thm := do
  if tm matches .const "F" _ then ASSUME tm else
  let NORMALIZE_RAND (th : HolM Thm) : HolM Thm :=
    CONV_RULE (RAND_CONV (BINOP_CONV (pure R.RING_NORMALIZE_CONV))) th
  let IDOM_RULE (th : HolM Thm) : HolM Thm := CONV_RULE (REWR_CONV pth_idom) th
  let (nths0, eths0) := (← CONJUNCTS (ASSUME tm)).partition fun th => is_neg (concl th)
  let nths := nths0.filter fun th => match concl th with
    | .comb _ t => is_eq t
    | _ => false
  let eths := eths0.filter fun th => is_eq (concl th)
  let idoms : HolM Thm := end_itlistM (fun th1 th2 => IDOM_RULE (CONJ th1 th2)) nths
  if eths.isEmpty then
    let th1 ← idoms
    let th2 ← NORMALIZE_RAND th1
    let (l, _) ← dest_eq (← rand (concl th2))
    EQ_MP (EQF_INTRO th2) (REFL l)
  else if nths.isEmpty && !is_var R.ring_neg_tm then
    let (vars, pols) ← grobify_equations R (eths.map concl)
    execute_proof R vars eths (← grobner_refute pols)
  else
  let (vars, l, cert, noteqth) ← do
    if nths.isEmpty then
      let (vars, pols) ← grobify_equations R (eths.map concl)
      let (l, cert) ← grobner_weak vars pols
      pure (vars, l, cert, not_eq_01)
    else
      let nth ← idoms
      let (vars, pols) ← grobify_equations R ((← rand (concl nth)) :: eths.map concl)
      let (deg, l, cert) ← grobner_strong vars pols.tail (pols.headD [])
      let th1 ← NORMALIZE_RAND nth
      let th2 ← funpowM deg (fun th => IDOM_RULE (CONJ th1 th)) not_eq_01
      pure (vars, l, cert, th2)
  remark "Translating certificate to HOL inferences"
  -- The monomials of the cofactors are put in the order that the
  -- normalizers use (by degree and then lexicographically), so that
  -- these have little to do with them.
  let cert := cert.map fun (i, p) => (i, mergesort cert_order p)
  let cert_pos := cert.map fun (i, p) => (i, p.filter fun (c, _) => c > 0)
  let cert_neg := cert.map fun (i, p) =>
    (i, (p.filter fun (c, _) => c < 0).map fun (c, m) => (-c, m))
  let herts (cert : Cert) : HolM (List (Nat × Term)) :=
    cert.mapM fun (i, p) => return (i, ← holify_polynomial R vars p)
  let herts_pos ← herts cert_pos
  let herts_neg ← herts cert_neg
  let thm_fn (pols : List (Nat × Term)) : HolM Thm := do
    MK_SUM R (← pols.mapM fun (i, p) => AP_TERM (mk_comb (R.ring_mul_tm, p)) (el i eths))
  let th1 ← thm_fn herts_pos
  let th2 ← thm_fn herts_neg
  let th3 ← CONJ (MK_ADD R (SYM th1) th2) noteqth
  let th4 ← NORMALIZE_RAND (MATCH_MP (MATCH_MP pth_ine (PROVE_NZ R (l : Rat))) th3)
  let (l, _) ← dest_eq (← rand (concl th4))
  EQ_MP (EQF_INTRO th4) (REFL l)

end
end Grobner

open Grobner in
/-- The ring prover and the function finding cofactors in an ideal, as in upstream. -/
def RING_AND_IDEAL_CONV [BasicConvs] (R : RingParms) :
    HolM ((Term → HolM Thm) × (List Term → Term → HolM (List Term))) := do
  let rabinowitsch := is_iff (strip_forall (concl R.RABINOWITSCH_THM)).2
  let INITIAL_CONV ←
    TOP_DEPTH_CONV BETA_CONV THENC
    PRESIMP_CONV THENC
    CONDS_ELIM_CONV THENC
    NNF_CONV THENC
    (if rabinowitsch then GEN_REWRITE_CONV ONCE_DEPTH_CONV [R.RABINOWITSCH_THM] else ALL_CONV) THENC
    FROZEN_REWRITE_CONV "RING_AND_IDEAL_CONV.INITIAL_CONV" REDEPTH_CONV
  let (pth_idom, pth_ine) ← CONJ_PAIR (MATCH_MP RING_AND_IDEAL_CONV.pth_step R.RING_INTEGRAL)
  let not_eq_01 ← PROVE_NZ R 1
  let RING (tm : Term) : HolM Thm := do
    let th1 ← INITIAL_CONV (← mk_neg tm)
    let (evs, bod) := strip_exists (← rand (concl th1))
    if is_forall bod then failwith "RING: non-universal formula" else
    let th1a ← WEAK_DNF_CONV bod
    let boda ← rand (concl th1a)
    let th2a ← refute_disj (REFUTE R pth_idom pth_ine not_eq_01) boda
    let th2b ← TRANS th1a (EQF_INTRO (NOT_INTRO (DISCH boda th2a)))
    let th2 ← UNDISCH (NOT_ELIM (EQF_ELIM th2b))
    let (finbod, th3) ← itlistM (fun ev (etm', th') => do
      let etm ← mk_exists (ev, etm')
      return (etm, ← CHOOSE (ev, ASSUME etm) th')) evs (bod, th2)
    MATCH_MP (MATCH_MP RING_AND_IDEAL_CONV.final (DISCH finbod th3)) th1
  let ideal (tms : List Term) (tm : Term) : HolM (List Term) := do
    let rawvars ← itlistM (grobvars R) (tm :: tms) []
    let vars := sort_vars rawvars
    let pols ← tms.mapM (grobify_term R vars)
    let pol ← grobify_term R vars tm
    let cert ← grobner_ideal vars pols pol
    (List.range pols.length).mapM fun n => holify_polynomial R vars ((cert.lookup n).getD [])
  return (RING, ideal)

/-! ### Separate out the cases. -/

def RING [BasicConvs] (parms : RingParms) (tm : HolM Term) : HolM Thm := do
  let tm ← tm
  (← RING_AND_IDEAL_CONV parms).1 tm

def ideal_cofactors [BasicConvs] (parms : RingParms) (tms : List (HolM Term)) (tm : HolM Term) :
    HolM (List Term) := do
  let tms ← runAll tms
  let tm ← tm
  (← RING_AND_IDEAL_CONV parms).2 tms tm

/-! ### Simplify a natural number assertion to eliminate conditionals, DIV, MOD,
PRE, cutoff subtraction, EVEN and ODD.  Try to do it in a way that makes
new quantifiers universal.  At the moment we don't split "<=>" which would
make this quantifier selection work there too; better to do NNF first if
you care.  This also applies to EVEN and ODD.  The variables abstracted
over here do not occur in the term, free or bound, so nothing is captured
or renamed, and they disappear again in the beta-reductions. -/

hol_thm NUM_SIMPLIFY_CONV.PRE_ELIM_THM'' := CONV_RULE (RAND_CONV NNF_CONV) PRE_ELIM_THM
hol_thm NUM_SIMPLIFY_CONV.SUB_ELIM_THM'' := CONV_RULE (RAND_CONV NNF_CONV) SUB_ELIM_THM
hol_thm NUM_SIMPLIFY_CONV.DIVMOD_ELIM_THM'' := CONV_RULE (RAND_CONV NNF_CONV) DIVMOD_ELIM_THM
hol_thm NUM_SIMPLIFY_CONV.pth_evenodd := prove
   (hol!`(EVEN(x) <=> (!y. ~(x = SUC(2 * y)))) /\
     (ODD(x) <=> (!y. ~(x = 2 * y))) /\
     (~EVEN(x) <=> (!y. ~(x = 2 * y))) /\
     (~ODD(x) <=> (!y. ~(x = SUC(2 * y))))`,
    REWRITE_TAC [GSYM NOT_EXISTS_THM, GSYM EVEN_EXISTS, GSYM ODD_EXISTS] THEN
    REWRITE_TAC [NOT_EVEN, NOT_ODD])
hol_step freeze_net "NUM_SIMPLIFY_CONV" [NUM_SIMPLIFY_CONV.pth_evenodd]

namespace NUM_SIMPLIFY_CONV

def contains_quantifier (tm : Term) : Bool :=
  (find_term? (fun t => is_forall t || is_exists t || is_uexists t) tm).isSome

/-- The name of the operator, if the term has the form `op x` or `op x y` -/
def opname : Term → String
  | .comb (.const s _) _ => if s == "PRE" then s else ""
  | .comb (.comb (.const s _) _) _ => if s == "-" || s == "DIV" || s == "MOD" then s else ""
  | _ => ""

partial def NUM_MULTIPLY_CONV (pos : Bool) (tm : Term) : HolM Thm := do
  let nnf := NUM_MULTIPLY_CONV pos
  if is_forall tm || is_exists tm || is_uexists tm then (← BINDER_CONV (pure nnf)) tm
  else if is_imp tm && contains_quantifier tm then
    (← COMB2_CONV (RAND_CONV (pure (NUM_MULTIPLY_CONV !pos))) (pure nnf)) tm
  else if (is_conj tm || is_disj tm || is_iff tm) && contains_quantifier tm then
    (← BINOP_CONV (pure nnf)) tm
  else if is_neg tm && !pos && contains_quantifier tm then
    (← RAND_CONV (pure (NUM_MULTIPLY_CONV !pos))) tm
  else
  let P_tm : HolM Term := return .var "P" (.fn NUM.num .bool)
  let Q_tm : HolM Term := return .var "P" (.fn NUM.num (.fn NUM.num .bool))
  let nvar (s : String) : HolM Term := return .var s NUM.num
  let BETA2_CONV := RATOR_CONV BETA_CONV THENC BETA_CONV
  let free (s : String → Bool) := find_term? (fun t => s (opname t) && free_in t tm) tm
  if let some t := free (· == "PRE") then
    let v := mk_genvar (genvar_index [tm], NUM.num)
    let p ← mk_abs (v, ← subst [(v, t)] tm)
    let th0 := if pos then NUM_SIMPLIFY_CONV.PRE_ELIM_THM'' else PRE_ELIM_THM'
    let th1 ← INST [(p, P_tm), (rand t, nvar "n")] th0
    let th2 ← CONV_RULE (COMB2_CONV (RAND_CONV BETA_CONV) (BINDER_CONV (RAND_CONV BETA_CONV))) th1
    CONV_RULE (RAND_CONV (pure nnf)) th2
  else if let some t := free (· == "-") then
    let v := mk_genvar (genvar_index [tm], NUM.num)
    let p ← mk_abs (v, ← subst [(v, t)] tm)
    let th0 := if pos then NUM_SIMPLIFY_CONV.SUB_ELIM_THM'' else SUB_ELIM_THM'
    let th1 ← INST [(p, P_tm), (lhand t, nvar "a"), (rand t, nvar "b")] th0
    let th2 ← CONV_RULE (COMB2_CONV (RAND_CONV BETA_CONV) (BINDER_CONV (RAND_CONV BETA_CONV))) th1
    CONV_RULE (RAND_CONV (pure nnf)) th2
  else if let some t := free fun s => s == "DIV" || s == "MOD" then
    let x ← lhand t
    let y ← rand t
    let dtm ← mk_binop (← mk_const ("DIV", [])) x y
    let mtm ← mk_binop (← mk_const ("MOD", [])) x y
    let n := genvar_index [tm]
    let vd := mk_genvar (n, NUM.num)
    let vm := mk_genvar (n + 1, NUM.num)
    let p ← list_mk_abs ([vd, vm], ← subst [(vd, dtm), (vm, mtm)] tm)
    let th0 := if pos then NUM_SIMPLIFY_CONV.DIVMOD_ELIM_THM'' else DIVMOD_ELIM_THM'
    let th1 ← INST [(p, Q_tm), (x, nvar "m"), (y, nvar "n")] th0
    let th2 ← CONV_RULE (COMB2_CONV (RAND_CONV BETA2_CONV)
      (BINDER_CONV (BINDER_CONV (RAND_CONV BETA2_CONV)))) th1
    CONV_RULE (RAND_CONV (pure nnf)) th2
  else REFL tm

end NUM_SIMPLIFY_CONV

def NUM_SIMPLIFY_CONV : TermConv := fun tm => do
  (← NUM_REDUCE_CONV THENC
  CONDS_CELIM_CONV THENC
  NNF_CONV THENC
  NUM_SIMPLIFY_CONV.NUM_MULTIPLY_CONV true THENC
  NUM_REDUCE_CONV THENC
  FROZEN_REWRITE_CONV "NUM_SIMPLIFY_CONV" ONCE_DEPTH_CONV) tm

/-! ### Natural number version of ring procedure with this normalization. -/

hol_thm NUM_RING.NUM_INTEGRAL_LEMMA := prove
   (hol!`(w = x + d) /\ (y = z + e)
     ==> ((w * y + x * z = w * z + x * y) <=> (w = x) \/ (y = z))`,
    DISCH_THEN (fun th => REWRITE_TAC [th]) THEN
    REWRITE_TAC [LEFT_ADD_DISTRIB, RIGHT_ADD_DISTRIB, GSYM ADD_ASSOC] THEN
    ONCE_REWRITE_TAC [apply_conv (AC ADD_AC)
     hol!`a + b + c + d + e = a + c + e + b + d`] THEN
    REWRITE_TAC [EQ_ADD_LCANCEL, EQ_ADD_LCANCEL_0, MULT_EQ_0])
hol_thm NUM_RING.NUM_INTEGRAL := prove
   (hol!`(!x. 0 * x = 0) /\
     (!x y z. (x + y = x + z) <=> (y = z)) /\
     (!w x y z. (w * y + x * z = w * z + x * y) <=> (w = x) \/ (y = z))`,
    REWRITE_TAC [MULT_CLAUSES, EQ_ADD_LCANCEL] THEN
    REPEAT GEN_TAC THEN
    DISJ_CASES_TAC (SPECL [hol!`w:num`, hol!`x:num`] LE_CASES) THEN
    DISJ_CASES_TAC (SPECL [hol!`y:num`, hol!`z:num`] LE_CASES) THEN
    REPEAT (FIRST_X_ASSUM
     (CHOOSE_THEN SUBST1_TAC ∘ REWRITE_RULE [LE_EXISTS])) THEN
    ASM_MESON_TAC [NUM_RING.NUM_INTEGRAL_LEMMA, ADD_SYM, MULT_SYM])
hol_step freeze_net "NUM_RING.initconv" [ADD1]

/-- The natural numbers as an instance for `RING` and `ideal_cofactors` -/
def NUM_RING.parms : HolM RingParms := do
  let nop_tm : Term := .var "nop" .bool
  let op (s : String) : HolM Term := mk_const (s, [])
  return {
    ring_dest_const := fun tm => return (← dest_numeral tm : Nat)
    -- As upstream's `mk_numeral`, this rounds down.  Only `ideal_cofactors` may ask for the
    -- numeral of a fraction.
    ring_mk_const := fun x => do
      if x < 0 then failwith "mk_numeral: negative argument"
      else mk_numeral x.floor.toNat
    RING_EQ_CONV := NUM_EQ_CONV
    ring_neg_tm := nop_tm
    ring_add_tm := ← op "+"
    ring_sub_tm := nop_tm
    ring_inv_tm := nop_tm
    ring_mul_tm := ← op "*"
    ring_div_tm := nop_tm
    ring_pow_tm := ← op "EXP"
    RING_INTEGRAL := ← NUM_RING.NUM_INTEGRAL
    RABINOWITSCH_THM := ← TRUTH
    RING_NORMALIZE_CONV := NUM_NORMALIZE_CONV }

def NUM_RING [BasicConvs] (tm : HolM Term) : HolM Thm := do
  let th ← (← NUM_SIMPLIFY_CONV THENC FROZEN_REWRITE_CONV "NUM_RING.initconv" DEPTH_CONV) (← tm)
  let tm' ← rand (concl th)
  if tm' matches .const "T" _ then return th
  else EQ_MP (SYM th) (RING (← NUM_RING.parms) tm')

hol_load loadGrobnerMl

/-- Load everything up to `grobner.ml`. -/
def loadGrobner : HolM Unit := do
  loadArith
  loadWf
  loadCalcNum
  loadNormalizer
  loadGrobnerMl

end HOL
