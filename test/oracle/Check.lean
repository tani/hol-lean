/-
Differential test of `HOL/Spec/Syntax.lean` against the OCaml kernel.
Reads the cases written by `gen.ml` (see README.md) and compares every upstream
result with the one of the Lean definition.
-/
import HOL.Spec.Syntax
open HOL Term

/-! ### S-expressions -/

inductive SExp where
  | atom (s : String)
  | list (l : List SExp)

/-- Shift-reduce parser; the stack holds the reversed open lists. -/
def SExp.parse (s : String) : Except String SExp := do
  let s := (s.replace "(" " ( ").replace ")" " ) "
  let mut stack : List (List SExp) := [[]]
  for tok in s.splitOn " " do
    match tok, stack with
    | "", _ => pure ()
    | "(", _ => stack := [] :: stack
    | ")", l :: m :: st => stack := (.list l.reverse :: m) :: st
    | tok, l :: st => if tok = ")" then throw "unbalanced" else stack := (.atom tok :: l) :: st
    | _, [] => throw "unbalanced"
  match stack with
  | [[e]] => return e
  | _ => throw "unbalanced"

/-- Recursion on nested s-expressions is bounded by fuel. -/
def toTy : Nat → SExp → Except String Ty
  | n+1, .list [.atom "fn", a, b] => return .fn (← toTy n a) (← toTy n b)
  | _+1, .list [.atom "v", .atom v] => return .var v
  | _+1, .atom "bool" => return .bool
  | n+1, .list (.atom "app" :: .atom c :: l) => return .app c (← l.mapM (toTy n))
  | _, _ => throw "bad type"

def toTm : Nat → SExp → Except String Term
  | n+1, .list [.atom "var", .atom x, ty] => return .var x (← toTy n ty)
  | n+1, .list [.atom "const", .atom c, ty] => return .const c (← toTy n ty)
  | n+1, .list [.atom "comb", s, t] => return .comb (← toTm n s) (← toTm n t)
  | n+1, .list [.atom "abs", .atom x, ty, t] => return .abs x (← toTy n ty) (← toTm n t)
  | _, _ => throw "bad term"

def fuel := 1000
def ty (s : String) : Except String Ty := do toTy fuel (← SExp.parse s)
def tm (s : String) : Except String Term := do toTm fuel (← SExp.parse s)
def items (f : SExp → Except String α) (s : String) : Except String (List α) := do
  match ← SExp.parse s with
  | .list l => l.mapM f
  | _ => throw "bad list"
def tyVar (e : SExp) : Except String String := do
  match ← toTy fuel e with
  | .var v => return v
  | _ => throw "not a type variable"
def tmVar (e : SExp) : Except String (String × Ty) := do
  match ← toTm fuel e with
  | .var x ty => return (x, ty)
  | _ => throw "not a variable"
def pair {α β : Type} (f : SExp → Except String α) (g : SExp → Except String β) :
    SExp → Except String (α × β)
  | .list [a, b] => return (← f a, ← g b)
  | _ => throw "bad pair"
def toBool : String → Except String Bool
  | "true" => return true
  | "false" => return false
  | _ => throw "bad boolean"

/-! ### Decision procedure for `Alpha`, proved correct -/

def alphaVarB : List ((String × Ty) × (String × Ty)) → String × Ty → String × Ty → Bool
  | [], v, w => v = w
  | (v', w') :: env, v, w =>
    if v = v' then w = w' else if w = w' then false else alphaVarB env v w

def alphaB : List ((String × Ty) × (String × Ty)) → Term → Term → Bool
  | env, .var x a, .var y b => alphaVarB env (x, a) (y, b)
  | _, .const c a, .const d b => c = d ∧ a = b
  | env, .comb s t, .comb s' t' => alphaB env s s' && alphaB env t t'
  | env, .abs x a s, .abs y b t => a = b && alphaB (((x, a), (y, b)) :: env) s t
  | _, _, _ => false

theorem alphaVarB_iff {env v w} : alphaVarB env v w = true ↔ AlphaVar env v w := by
  induction env with
  | nil =>
    simp only [alphaVarB, decide_eq_true_eq]
    exact ⟨fun h => h ▸ .nil v, fun h => by cases h; rfl⟩
  | cons p env ih =>
    obtain ⟨v', w'⟩ := p
    unfold alphaVarB
    constructor
    · intro h
      split at h
      · next e => simp only [decide_eq_true_eq] at h; subst e h; exact .hit _ _ _
      · next e =>
        split at h
        · cases h
        · next e' => exact .skip e e' (ih.1 h)
    · intro h
      cases h with
      | hit => simp
      | skip e e' h => simp [e, e', ih.2 h]

theorem alphaB_iff {s t env} : alphaB env s t = true ↔ AlphaEnv env s t := by
  induction s generalizing t env with
  | var x a =>
    cases t with
    | var y b => exact alphaVarB_iff.trans ⟨.var, fun h => by cases h; assumption⟩
    | _ => exact ⟨fun h => by simp [alphaB] at h, fun h => by cases h⟩
  | const c a =>
    cases t with
    | const d b =>
      simp only [alphaB, decide_eq_true_eq]
      exact ⟨fun ⟨h, h'⟩ => h ▸ h' ▸ .const c a, fun h => by cases h; exact ⟨rfl, rfl⟩⟩
    | _ => exact ⟨fun h => by simp [alphaB] at h, fun h => by cases h⟩
  | comb s s' ih ih' =>
    cases t with
    | comb t t' =>
      simp only [alphaB, Bool.and_eq_true, ih, ih']
      exact ⟨fun ⟨h, h'⟩ => .comb h h', fun h => by cases h; constructor <;> assumption⟩
    | _ => exact ⟨fun h => by simp [alphaB] at h, fun h => by cases h⟩
  | abs x a s ih =>
    cases t with
    | abs y b t =>
      simp only [alphaB, Bool.and_eq_true, decide_eq_true_eq, ih]
      exact ⟨fun ⟨h, h'⟩ => by subst h; exact .abs h',
        fun h => by cases h; exact ⟨rfl, by assumption⟩⟩
    | _ => exact ⟨fun h => by simp [alphaB] at h, fun h => by cases h⟩

instance (s t : Term) : Decidable (Alpha s t) := decidable_of_iff _ alphaB_iff

/-! ### Upstream's behaviour on fully shared inputs -/

/-- `vsubst` with upstream's shortcut `if s' == s then tm` read as structural
equality, which is what it amounts to when all equal subterms are shared. -/
def vsubstShared (i : TmSubst) : Term → Term
  | .var x ty => Term.lookup i x ty
  | .const c ty => .const c ty
  | .comb s t => .comb (vsubstShared i s) (vsubstShared i t)
  | .abs x ty s =>
    let i' := i.filter (fun p => decide (p.2 ≠ (x, ty)))
    if i'.isEmpty then .abs x ty s else
    let s' := vsubstShared i' s
    if s' = s then .abs x ty s else
    if i'.any (fun p => freeIn (x, ty) p.1 && freeIn p.2 s) then
      let x' := variant s' x ty
      .abs x' ty (vsubstShared ((.var x' ty, (x, ty)) :: i') s)
    else .abs x ty s'

/-! ### The comparison -/

/-- Number of binders whose name differs, i.e. of renamings that took place. -/
def renamings : Term → Term → Nat
  | .comb s t, .comb s' t' => renamings s s' + renamings t t'
  | .abs x _ s, .abs y _ t => (if x = y then 0 else 1) + renamings s t
  | _, _ => 0

def sameSet [DecidableEq α] (l m : List α) : Bool :=
  l.all (m.contains ·) && m.all (l.contains ·)

/-- Outcome of a case: the failed comparisons and the counters to increase. -/
structure Outcome where
  failures : List String := []
  counts   : List String := []

def check (name : String) (ok : Bool) : List String := if ok then [] else [name]

def runCase (line : String) : Except String Outcome := do
  match line.splitOn "\t" with
  | ["tysubst", i, t, r, r'] =>
    let u := (← ty t).subst (← items (pair (toTy fuel) tyVar) i)
    return { failures := check "unshared" (u = (← ty r)) ++ check "shared" (u = (← ty r')) }
  | ["typeof", t, r] => return { failures := check "result" ((← tm t).typeOf = (← ty r)) }
  | ["frees", t, r] =>
    return { failures := check "set" (sameSet (← tm t).frees (← items tmVar r)) }
  | ["tyvars", t, r] =>
    return { failures := check "set" (sameSet (← tm t).tyvars (← items tyVar r)) }
  | ["vfree_in", v, t, r] =>
    return { failures := check "result" (freeIn (← tmVar (← SExp.parse v)) (← tm t) = (← toBool r)) }
  | ["variant1", v, t, r] =>
    let (x, a) ← tmVar (← SExp.parse v)
    return { failures := check "result" (.var (variant (← tm t) x a) a = (← tm r)) }
  | ["variant", v, l, r] =>
    -- As used in `inst`: `variant` over a list of variables.
    let (x, a) ← tmVar (← SExp.parse v)
    let l ← items tmVar l
    return { failures := check "result" (.var (instAux.freshFor l a x) a = (← tm r)) }
  | ["mk_eq", s, t, r] => return { failures := check "result" (mkEq (← tm s) (← tm t) = (← tm r)) }
  | ["vsubst", i, t, r, r'] =>
    let i ← items (pair (toTm fuel) tmVar) i
    let t ← tm t; let r ← tm r; let r' ← tm r'
    let u := vsubst i t
    let distinct := decide (i.map (·.2)).Nodup
    return {
      failures := check "unshared" (u = r) ++ check "alpha" (decide (Alpha u r')) ++
        check "shared, distinct keys" (!distinct || u = r') ++
        check "shared, vsubstShared" (vsubstShared i t = r')
      counts := (if renamings t u > 0 then ["vsubst: with renaming"] else []) ++
        (if renamings t u > 1 then ["vsubst: several renamings"] else []) ++
        (if r ≠ r' then ["vsubst: upstream result depends on sharing"] else []) }
  | ["inst", i, t, r, r'] =>
    let i ← items (pair (toTy fuel) tyVar) i
    let t ← tm t
    let u := inst i t
    let k := match u with | .ok u => renamings t u | .clash .. => 0
    return {
      failures := check "unshared" (u = .ok (← tm r)) ++ check "shared" (u = .ok (← tm r'))
      counts := (if k > 0 then ["inst: with renaming"] else []) ++
        (if k > 1 then ["inst: several renamings"] else []) }
  | ["alpha", s, t, r, r'] =>
    let s ← tm s; let t ← tm t
    let u := decide (Alpha s t)
    return {
      failures := check "unshared" (u = (← toBool r)) ++ check "shared" (u = (← toBool r'))
      counts := if s = t then [] else
        [if u then "alpha: equivalent, not equal" else "alpha: not equivalent"] }
  | _ => throw "unknown case"

def bump (k : String) : List (String × Nat) → List (String × Nat)
  | [] => [(k, 1)]
  | (k', n) :: l => if k = k' then (k, n + 1) :: l else (k', n) :: bump k l

/-- The test is void if these situations do not occur. -/
def required : List String :=
  ["vsubst: several renamings", "inst: several renamings", "alpha: equivalent, not equal",
   "alpha: not equivalent", "vsubst: upstream result depends on sharing"]

def main (args : List String) : IO UInt32 := do
  let [file] := args | do IO.eprintln "usage: Check.lean CASES"; return 2
  let mut counts : List (String × Nat) := []
  let mut bad := 0
  for line in ← IO.FS.lines file do
    counts := bump ((line.splitOn "\t").headD "") counts
    let fs ← match runCase line with
      | .ok o => do counts := o.counts.foldl (fun c k => bump k c) counts; pure o.failures
      | .error e => pure [e]
    unless fs.isEmpty do
      bad := bad + 1
      if bad ≤ 20 then
        IO.println s!"MISMATCH ({", ".intercalate fs})\n  {line.replace "\t" "\n  "}"
  for (k, n) in counts do IO.println s!"{n}\t{k}"
  let missing := required.filter (fun k => !(counts.any (·.1 = k)))
  unless missing.isEmpty do IO.println s!"NOT EXERCISED: {missing}"
  IO.println s!"{bad} mismatches"
  return if bad = 0 && missing.isEmpty then 0 else 1
