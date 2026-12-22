import HOL.Meta.Typing
/-
The total orders on types and terms of `fusion.ml` (`compare`, `orda`), and the
operations on hypothesis lists that are built on them.

Pointer equality is only used through the safe core function `withPtrEq`, whose
callers must prove that the shortcut does not change the result.  With it, shared
subterms are skipped where upstream tests with `==`; two terms that are equal but
not shared are compared as trees, as upstream.
-/
namespace HOL

/-! ### Equality of types, with a pointer equality shortcut -/

mutual
/-- Decidable equality of types; returns at once on physically equal subterms. -/
@[instance_reducible] def Ty.fastEq (a b : Ty) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
  match a, b with
  | .var v, .var w => if h : v = w then isTrue (h ▸ rfl) else isFalse (by simp [h])
  | .bool, .bool => isTrue rfl
  | .fn a b, .fn a' b' => match Ty.fastEq a a' with
    | isFalse h => isFalse (by simp [h])
    | isTrue h => match Ty.fastEq b b' with
      | isFalse h' => isFalse (by simp [h'])
      | isTrue h' => isTrue (h ▸ h' ▸ rfl)
  | .app c l, .app d m => if h : c = d then match Ty.fastEqList l m with
      | isFalse h' => isFalse (by simp [h'])
      | isTrue h' => isTrue (h ▸ h' ▸ rfl)
    else isFalse (by simp [h])
  | .var _, .bool | .var _, .fn _ _ | .var _, .app _ _
  | .bool, .var _ | .bool, .fn _ _ | .bool, .app _ _
  | .fn _ _, .var _ | .fn _ _, .bool | .fn _ _, .app _ _
  | .app _ _, .var _ | .app _ _, .bool | .app _ _, .fn _ _ => isFalse (by simp)
@[instance_reducible] def Ty.fastEqList : (a b : List Ty) → Decidable (a = b)
  | [], [] => isTrue rfl
  | a :: l, b :: m => match Ty.fastEq a b with
    | isFalse h => isFalse (by simp [h])
    | isTrue h => match Ty.fastEqList l m with
      | isFalse h' => isFalse (by simp [h'])
      | isTrue h' => isTrue (h ▸ h' ▸ rfl)
  | [], _ :: _ | _ :: _, [] => isFalse (by simp)
end

/-- Compare two values, given the result `x` that a comparison should have.  If the
values are physically equal this is `.eq` at once; otherwise `k` is run, and only
once, since thunks keep their value.  `withPtrEq` is an argument for the reason given
at `withPtrEqDecEq`. -/
@[inline] def withPtrEqOrd {α : Type}
    (withPtrEq : (a b : α) → (k : Unit → Bool) → (h : a = b → k () = true) → Bool)
    (hw : ∀ a b k h, withPtrEq a b k h = k ())
    (a b : α) {x : Ordering} (hx : a = b → x = .eq) (k : Thunk { o : Ordering // o = x }) :
    { o : Ordering // o = x } :=
  if h : withPtrEq a b (fun _ => k.get.1.isEq) (fun e => by
      rw [k.get.2, hx e]; rfl) = true
  then ⟨.eq, by rw [hw, k.get.2, Ordering.isEq_iff_eq_eq] at h; exact h.symm⟩
  else k.get

-- Within the kernel files all comparisons of types use the shortcut.
attribute [local instance 10000] Ty.fastEq

/-! ### The order on types -/

mutual
/-- `compare` on types.  `bool` and `fn` are ordered as `Tyapp "bool" []` and
`Tyapp "fun" [a, b]`, as upstream; the cases comparing them with a type
application of the same name only arise for ill-formed types. -/
def Ty.cmp : Ty → Ty → Ordering
  | .var v, .var w => compare v w
  | .var _, _ => .lt
  | _, .var _ => .gt
  | .bool, .bool => .eq
  | .bool, .fn _ _ => .lt
  | .fn _ _, .bool => .gt
  | .fn a b, .fn c d => match Ty.cmp a c with
    | .eq => Ty.cmp b d
    | o => o
  | .bool, .app d _ => (compare "bool" d).then .lt
  | .app c _, .bool => (compare c "bool").then .gt
  | .fn _ _, .app d _ => (compare "fun" d).then .lt
  | .app c _, .fn _ _ => (compare c "fun").then .gt
  | .app c l, .app d m => match compare c d with
    | .eq => Ty.cmpList l m
    | o => o
def Ty.cmpList : List Ty → List Ty → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: l, b :: m => match Ty.cmp a b with
    | .eq => Ty.cmpList l m
    | o => o
end

mutual
theorem Ty.cmp_eq : ∀ a b : Ty, Ty.cmp a b = .eq ↔ a = b
  | .var v, .var w => by simp [Ty.cmp]
  | .bool, .bool => by simp [Ty.cmp]
  | .fn a b, .fn c d => by
    have h1 := Ty.cmp_eq a c
    have h2 := Ty.cmp_eq b d
    unfold Ty.cmp; split <;> simp_all
  | .app c l, .app d m => by
    have h1 : compare c d = .eq ↔ c = d := Std.LawfulEqOrd.compare_eq_iff_eq
    have h2 := Ty.cmpList_eq l m
    unfold Ty.cmp; split <;> simp_all
  | .var _, .bool | .var _, .fn _ _ | .var _, .app _ _
  | .bool, .var _ | .bool, .fn _ _ | .bool, .app _ _
  | .fn _ _, .var _ | .fn _ _, .bool | .fn _ _, .app _ _
  | .app _ _, .var _ | .app _ _, .bool | .app _ _, .fn _ _ => by
    simp [Ty.cmp, Ordering.then_eq_eq]
theorem Ty.cmpList_eq : ∀ a b : List Ty, Ty.cmpList a b = .eq ↔ a = b
  | [], [] => by simp [Ty.cmpList]
  | [], _ :: _ | _ :: _, [] => by simp [Ty.cmpList]
  | a :: l, b :: m => by
    have h1 := Ty.cmp_eq a b
    have h2 := Ty.cmpList_eq l m
    unfold Ty.cmpList; split <;> simp_all
end

mutual
/-- `Ty.cmp`, with a pointer equality shortcut. -/
def Ty.cmpPtr (a b : Ty) : { o : Ordering // o = Ty.cmp a b } :=
  withPtrEqOrd withPtrEq (fun _ _ _ _ => rfl) a b (Ty.cmp_eq _ _).2 <| Thunk.mk fun _ =>
  match a, b with
  | .fn a b, .fn c d => match Ty.cmpPtr a c with
    | ⟨.eq, h⟩ => ⟨(Ty.cmpPtr b d).1, by rw [(Ty.cmpPtr b d).2, Ty.cmp, ← h]⟩
    | ⟨.lt, h⟩ => ⟨.lt, by rw [Ty.cmp, ← h]⟩
    | ⟨.gt, h⟩ => ⟨.gt, by rw [Ty.cmp, ← h]⟩
  | .app c l, .app d m => match h : compare c d with
    | .eq => ⟨(Ty.cmpPtrList l m).1, by rw [(Ty.cmpPtrList l m).2, Ty.cmp, h]⟩
    | .lt => ⟨.lt, by rw [Ty.cmp, h]⟩
    | .gt => ⟨.gt, by rw [Ty.cmp, h]⟩
  | a, b => ⟨Ty.cmp a b, rfl⟩
def Ty.cmpPtrList : (l m : List Ty) → { o : Ordering // o = Ty.cmpList l m }
  | a :: l, b :: m => match Ty.cmpPtr a b with
    | ⟨.eq, h⟩ => ⟨(Ty.cmpPtrList l m).1, by rw [(Ty.cmpPtrList l m).2, Ty.cmpList, ← h]⟩
    | ⟨.lt, h⟩ => ⟨.lt, by rw [Ty.cmpList, ← h]⟩
    | ⟨.gt, h⟩ => ⟨.gt, by rw [Ty.cmpList, ← h]⟩
  | l, m => ⟨Ty.cmpList l m, rfl⟩
end

/-! ### Equality of terms and declarations, with a pointer equality shortcut -/

/-- Decidable equality of terms; returns at once on physically equal subterms. -/
@[instance_reducible] def Term.fastEq (a b : Term) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
  match a, b with
  | .var x a, .var y b | .const x a, .const y b =>
    if h : x = y then match Ty.fastEq a b with
      | isTrue h' => isTrue (h ▸ h' ▸ rfl)
      | isFalse h' => isFalse (by simp [h'])
    else isFalse (by simp [h])
  | .comb s t, .comb s' t' => match Term.fastEq s s' with
    | isFalse h => isFalse (by simp [h])
    | isTrue h => match Term.fastEq t t' with
      | isFalse h' => isFalse (by simp [h'])
      | isTrue h' => isTrue (h ▸ h' ▸ rfl)
  | .abs x a t, .abs y b t' =>
    if h : x = y then match Ty.fastEq a b with
      | isFalse h' => isFalse (by simp [h'])
      | isTrue h' => match Term.fastEq t t' with
        | isFalse h'' => isFalse (by simp [h''])
        | isTrue h'' => isTrue (h ▸ h' ▸ h'' ▸ rfl)
    else isFalse (by simp [h])
  | .var _ _, .const _ _ | .var _ _, .comb _ _ | .var _ _, .abs _ _ _
  | .const _ _, .var _ _ | .const _ _, .comb _ _ | .const _ _, .abs _ _ _
  | .comb _ _, .var _ _ | .comb _ _, .const _ _ | .comb _ _, .abs _ _ _
  | .abs _ _ _, .var _ _ | .abs _ _ _, .const _ _ | .abs _ _ _, .comb _ _ => isFalse (by simp)

/-- `Term.fastEq` on lists, with the shortcut at every tail. -/
@[instance_reducible] def Term.fastEqList (l m : List Term) : Decidable (l = m) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) l m fun _ =>
  match l, m with
  | [], [] => isTrue rfl
  | a :: l, b :: m => match Term.fastEq a b with
    | isFalse h => isFalse (by simp [h])
    | isTrue h => match Term.fastEqList l m with
      | isFalse h' => isFalse (by simp [h'])
      | isTrue h' => isTrue (h ▸ h' ▸ rfl)
  | [], _ :: _ | _ :: _, [] => isFalse (by simp)

/-- Decidable equality of declarations, with the shortcut. -/
@[instance_reducible] def Decl.fastEq (c d : Decl) : Decidable (c = d) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) c d fun _ =>
  match c, d with
  | .newConst n a, .newConst m b => if h : n = m then match Ty.fastEq a b with
      | isTrue h' => isTrue (h ▸ h' ▸ rfl)
      | isFalse h' => isFalse (by simp [h'])
    else isFalse (by simp [h])
  | .newAxiom s, .newAxiom t => match Term.fastEq s t with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (by simp [h])
  | .constDef n s, .constDef m t => if h : n = m then match Term.fastEq s t with
      | isTrue h' => isTrue (h ▸ h' ▸ rfl)
      | isFalse h' => isFalse (by simp [h'])
    else isFalse (by simp [h])
  | .typeDef n a r vs P x, .typeDef n' a' r' vs' P' x' =>
    if h : n = n' ∧ a = a' ∧ r = r' ∧ vs = vs' then
      match Term.fastEq P P', Term.fastEq x x' with
      | isTrue h1, isTrue h2 => isTrue (by simp [h, h1, h2])
      | isFalse h1, _ => isFalse (by simp [h1])
      | _, isFalse h2 => isFalse (by simp [h2])
    else isFalse (by simp only [Decl.typeDef.injEq]; exact fun e => h ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1⟩)
  | c, d => instDecidableEqDecl c d

namespace Kernel
open Term

/-- Variables, as pairs of a name and a type. -/
abbrev Var := String × Ty
/-- Environment of `orda`: pairs of corresponding binders, innermost first. -/
abbrev Env := List (Var × Var)

def cmpVar (v w : Var) : Ordering :=
  match compare v.1 w.1 with
  | .eq => Ty.cmp v.2 w.2
  | o => o

theorem cmpVar_eq (v w : Var) : cmpVar v w = .eq ↔ v = w := by
  have h1 : compare v.1 w.1 = .eq ↔ v.1 = w.1 := Std.LawfulEqOrd.compare_eq_iff_eq
  have h2 := Ty.cmp_eq v.2 w.2
  unfold cmpVar; split <;> simp_all [Prod.ext_iff]

/-- `ordav` -/
def ordav : Env → Var → Var → Ordering
  | [], v, w => cmpVar v w
  | (a, b) :: env, v, w =>
    if v = a then if w = b then .eq else .lt
    else if w = b then .gt else ordav env v w

/-- `orda`, transcribed literally except for the pointer equality test.  The
kernel runs `alphaorder` below, which is proved equal to it. -/
def ordaSpec : Env → Term → Term → Ordering
  | env, .var x a, .var y b => ordav env (x, a) (y, b)
  | _, .const x a, .const y b => cmpVar (x, a) (y, b)
  | env, .comb s t, .comb s' t' => match ordaSpec env s s' with
    | .eq => ordaSpec env t t'
    | o => o
  | env, .abs x a t, .abs y b t' => match Ty.cmp a b with
    | .eq => ordaSpec (((x, a), (y, b)) :: env) t t'
    | o => o
  | _, .const _ _, _ => .lt
  | _, _, .const _ _ => .gt
  | _, .var _ _, _ => .lt
  | _, _, .var _ _ => .gt
  | _, .comb _ _, _ => .lt
  | _, _, .comb _ _ => .gt

theorem ordav_eq : ∀ (env : Env) (v w : Var), ordav env v w = .eq ↔ AlphaVar env v w
  | [], v, w => by
    rw [ordav, cmpVar_eq]
    exact ⟨fun h => h ▸ .nil _, fun h => by cases h; rfl⟩
  | (a, b) :: env, v, w => by
    have ih := ordav_eq env v w
    unfold ordav
    split
    · next h =>
      subst h
      split
      · next h => subst h; simp [AlphaVar.hit]
      · next h =>
        simp only [reduceCtorEq, false_iff]
        intro H; cases H <;> contradiction
    · next h =>
      split
      · next h' =>
        simp only [reduceCtorEq, false_iff]
        intro H; cases H <;> contradiction
      · next h' =>
        rw [ih]
        refine ⟨.skip h h', fun H => ?_⟩
        cases H
        · contradiction
        · assumption

theorem ordaSpec_eq (env : Env) (s t : Term) : ordaSpec env s t = .eq ↔ AlphaEnv env s t := by
  induction s generalizing env t with
  | var x a =>
    cases t
    case var y b =>
      rw [ordaSpec, ordav_eq]
      exact ⟨.var, fun h => by cases h; assumption⟩
    all_goals
      simp only [ordaSpec, reduceCtorEq, false_iff]
      intro h; cases h
  | const x a =>
    cases t
    case const y b =>
      rw [ordaSpec, cmpVar_eq]
      constructor
      · intro h; cases h; exact .const _ _
      · intro h; cases h; rfl
    all_goals
      simp only [ordaSpec, reduceCtorEq, false_iff]
      intro h; cases h
  | comb f x ihf ihx =>
    cases t
    case comb g y =>
      have h1 := ihf env g
      have h2 := ihx env y
      unfold ordaSpec
      split
      · next h =>
        rw [h2]
        exact ⟨.comb (h1.1 h), fun h => by cases h; assumption⟩
      · next h =>
        constructor
        · intro h'; contradiction
        · intro h'; cases h' with | comb a b => exact absurd (h1.2 a) h
    all_goals
      simp only [ordaSpec, reduceCtorEq, false_iff]
      intro h; cases h
  | abs x a s ih =>
    cases t
    case abs y b t =>
      unfold ordaSpec
      split
      · next h =>
        rw [Ty.cmp_eq] at h; subst h
        rw [ih]
        exact ⟨.abs, fun h => by cases h; assumption⟩
      · next h =>
        constructor
        · intro h'; contradiction
        · intro h'; cases h'; exact absurd ((Ty.cmp_eq _ _).2 rfl) h
    all_goals
      simp only [ordaSpec, reduceCtorEq, false_iff]
      intro h; cases h

/-! ### α-equivalence -/

/-- The environment only relates identical binders. -/
def Env.Refl (env : Env) : Prop := ∀ p ∈ env, p.1 = p.2

theorem alphaVar_refl : ∀ {env : Env}, env.Refl → ∀ v, AlphaVar env v v
  | [], _, v => .nil v
  | (a, b) :: env, h, v => by
    have hab : a = b := h (a, b) (by simp)
    subst hab
    by_cases hv : v = a
    · subst hv; exact .hit _ _ _
    · exact .skip hv hv (alphaVar_refl (fun p hp => h p (by simp [hp])) v)

theorem alphaEnv_refl {env : Env} (h : env.Refl) (t : Term) : AlphaEnv env t t := by
  induction t generalizing env with
  | var x a => exact .var (alphaVar_refl h _)
  | const x a => exact .const _ _
  | comb s t ihs iht => exact .comb (ihs h) (iht h)
  | abs x a t ih =>
    refine .abs (ih fun p hp => ?_)
    cases hp with
    | head => rfl
    | tail _ hp => exact h p hp

theorem alphaVar_symm {env : Env} {v w : Var} (h : AlphaVar env v w) :
    AlphaVar (env.map Prod.swap) w v := by
  induction h with
  | nil v => exact .nil v
  | hit v w env => exact .hit _ _ _
  | skip h1 h2 _ ih => exact .skip h2 h1 ih

theorem alphaEnv_symm {env : Env} {s t : Term} (h : AlphaEnv env s t) :
    AlphaEnv (env.map Prod.swap) t s := by
  induction h with
  | var h => exact .var (alphaVar_symm h)
  | const c ty => exact .const _ _
  | comb _ _ ih1 ih2 => exact .comb ih1 ih2
  | abs _ ih => exact .abs ih

theorem alpha_symm {s t : Term} (h : Alpha s t) : Alpha t s := alphaEnv_symm h

/-- Composition of environments, given as a list of triples of binders. -/
theorem alphaVar_trans : ∀ {env : List (Var × Var × Var)} {u v w : Var},
    AlphaVar (env.map fun p => (p.1, p.2.1)) u v →
    AlphaVar (env.map fun p => (p.2.1, p.2.2)) v w →
    AlphaVar (env.map fun p => (p.1, p.2.2)) u w
  | [], _, _, _, h1, h2 => by cases h1; exact h2
  | (a, b, c) :: env, _, _, _, h1, h2 => by
    cases h1 with
    | hit => cases h2 with
      | hit => exact .hit _ _ _
      | skip h => contradiction
    | skip h h' h1 => cases h2 with
      | hit => contradiction
      | skip _ h'' h2 => exact .skip h h'' (alphaVar_trans h1 h2)

theorem alphaEnv_trans {env : List (Var × Var × Var)} {s t u : Term}
    (h1 : AlphaEnv (env.map fun p => (p.1, p.2.1)) s t)
    (h2 : AlphaEnv (env.map fun p => (p.2.1, p.2.2)) t u) :
    AlphaEnv (env.map fun p => (p.1, p.2.2)) s u := by
  induction s generalizing env t u with
  | var x a => cases h1; cases h2; exact .var (alphaVar_trans ‹_› ‹_›)
  | const x a => cases h1; cases h2; exact .const _ _
  | comb f x ihf ihx => cases h1; cases h2; exact .comb (ihf ‹_› ‹_›) (ihx ‹_› ‹_›)
  | abs x a s ih =>
    cases h1 with
    | @abs _ _ y _ _ t h1 => cases h2 with
      | @abs _ _ z _ _ u h2 => exact .abs (ih (env := ((x, a), (y, a), (z, a)) :: env) h1 h2)

theorem alpha_trans {s t u : Term} (h1 : Alpha s t) (h2 : Alpha t u) : Alpha s u :=
  alphaEnv_trans (env := []) h1 h2

/-- α-equivalence of variables in an environment. -/
def aconvVar (env : Env) (v w : Var) : { b : Bool // b = true ↔ AlphaVar env v w } :=
  match env with
  | [] => ⟨decide (v = w), by
      rw [decide_eq_true_iff]
      exact ⟨fun h => h ▸ .nil _, fun h => by cases h; rfl⟩⟩
  | (a, b) :: env =>
    if h : v = a then ⟨decide (w = b), by
      rw [decide_eq_true_iff]
      subst h
      exact ⟨fun h => h ▸ .hit _ _ _, fun h => by cases h <;> first | rfl | contradiction⟩⟩
    else if h' : w = b then ⟨false, by
      simp only [Bool.false_eq_true, false_iff]
      intro H; cases H <;> contradiction⟩
    else
      let r := aconvVar env v w
      ⟨r.1, r.2.trans ⟨.skip h h', fun H => by
        cases H
        · contradiction
        · assumption⟩⟩

/-- Decide α-equivalence.  As in `orda`, physically equal terms are recognised
at once as long as the environment (tracked by `r`) relates identical binders. -/
def aconvEnv (env : Env) (r : Bool) (hr : r = true → env.Refl) :
    (s t : Term) → { b : Bool // b = true ↔ AlphaEnv env s t }
  | s, t =>
    -- The actual comparison, delayed.
    let k : Unit → { b : Bool // b = true ↔ AlphaEnv env s t } := fun _ =>
      match s, t with
      | .var x a, .var y b =>
        let c := aconvVar env (x, a) (y, b)
        ⟨c.1, c.2.trans ⟨.var, fun h => by cases h; assumption⟩⟩
      | .const x a, .const y b => ⟨decide (x = y) && decide (a = b), by
          simp only [Bool.and_eq_true, decide_eq_true_iff]
          exact ⟨fun ⟨h, h'⟩ => h ▸ h' ▸ .const _ _, fun h => by cases h; exact ⟨rfl, rfl⟩⟩⟩
      | .comb f x, .comb g y =>
        let c := aconvEnv env r hr f g
        if hc : c.1 = true then
          let d := aconvEnv env r hr x y
          ⟨d.1, d.2.trans ⟨.comb (c.2.1 hc), fun h => by cases h; assumption⟩⟩
        else ⟨false, by
          simp only [Bool.false_eq_true, false_iff]
          intro h; cases h with | comb h1 _ => exact hc (c.2.2 h1)⟩
      | .abs x a s, .abs y b t =>
        if h : a = b then
          let c := aconvEnv (((x, a), (y, b)) :: env) (r && decide (x = y)) (by
            simp only [Bool.and_eq_true, decide_eq_true_iff]
            intro ⟨h1, h2⟩ p hp
            cases hp with
            | head => simp [h, h2]
            | tail _ hp => exact hr h1 p hp) s t
          ⟨c.1, c.2.trans ⟨fun H => by subst h; exact .abs H, fun H => by cases H; assumption⟩⟩
        else ⟨false, by
          simp only [Bool.false_eq_true, false_iff]
          intro H; cases H; exact h rfl⟩
      | .var _ _, .const _ _ | .var _ _, .comb _ _ | .var _ _, .abs _ _ _
      | .const _ _, .var _ _ | .const _ _, .comb _ _ | .const _ _, .abs _ _ _
      | .comb _ _, .var _ _ | .comb _ _, .const _ _ | .comb _ _, .abs _ _ _
      | .abs _ _ _, .var _ _ | .abs _ _ _, .const _ _ | .abs _ _ _, .comb _ _ =>
        ⟨false, by simp only [Bool.false_eq_true, false_iff]; intro h; cases h⟩
    if h : r = true then
      ⟨withPtrEq s t (fun _ => (k ()).1) (fun e => (k ()).2.2 (e ▸ alphaEnv_refl (hr h) s)),
        (k ()).2⟩
    else k ()

/-- `aconv`: test for α-equivalence. -/
def aconv (s t : Term) : Bool :=
  (aconvEnv [] true (fun _ _ h => nomatch h) s t).1

theorem aconv_iff {s t : Term} : aconv s t = true ↔ Alpha s t :=
  (aconvEnv [] true (fun _ _ h => nomatch h) s t).2

/-- `cmpVar`, with a pointer equality shortcut on types. -/
def cmpVarPtr (v w : Var) : { o : Ordering // o = cmpVar v w } :=
  match h : compare v.1 w.1 with
  | .eq => ⟨(Ty.cmpPtr v.2 w.2).1, by rw [(Ty.cmpPtr v.2 w.2).2, cmpVar, h]⟩
  | .lt => ⟨.lt, by rw [cmpVar, h]⟩
  | .gt => ⟨.gt, by rw [cmpVar, h]⟩

/-- `ordav`, with a pointer equality shortcut on types. -/
def ordavPtr : (env : Env) → (v w : Var) → { o : Ordering // o = ordav env v w }
  | [], v, w => cmpVarPtr v w
  | (a, b) :: env, v, w =>
    if h : v = a then if h' : w = b then ⟨.eq, by simp [ordav, h, h']⟩
      else ⟨.lt, by simp [ordav, h, h']⟩
    else if h' : w = b then ⟨.gt, by simp [ordav, h, h']⟩
    else ⟨(ordavPtr env v w).1, by simp [ordav, h, h', (ordavPtr env v w).2]⟩

/-- `orda`, in one pass over the two terms.  Physically equal subterms are skipped as
long as the environment (tracked by `r`) relates identical binders. -/
def ordaPtr (env : Env) (r : Bool) (hr : r = true → env.Refl) (s t : Term) :
    { o : Ordering // o = ordaSpec env s t } :=
  -- The actual comparison, delayed.
  let k : Thunk { o : Ordering // o = ordaSpec env s t } := Thunk.mk fun _ =>
    match s, t with
    | .var x a, .var y b => ⟨(ordavPtr env (x, a) (y, b)).1, (ordavPtr env (x, a) (y, b)).2⟩
    | .const x a, .const y b => ⟨(cmpVarPtr (x, a) (y, b)).1, (cmpVarPtr (x, a) (y, b)).2⟩
    | .comb s t, .comb s' t' => match ordaPtr env r hr s s' with
      | ⟨.eq, h⟩ => ⟨(ordaPtr env r hr t t').1, by rw [(ordaPtr env r hr t t').2, ordaSpec, ← h]⟩
      | ⟨.lt, h⟩ => ⟨.lt, by rw [ordaSpec, ← h]⟩
      | ⟨.gt, h⟩ => ⟨.gt, by rw [ordaSpec, ← h]⟩
    | .abs x a t, .abs y b t' => match Ty.cmpPtr a b with
      | ⟨.eq, h⟩ =>
        let c := ordaPtr (((x, a), (y, b)) :: env) (r && decide (x = y)) (by
          simp only [Bool.and_eq_true, decide_eq_true_iff]
          intro ⟨h1, h2⟩ p hp
          cases hp with
          | head => simp [(Ty.cmp_eq a b).1 h.symm, h2]
          | tail _ hp => exact hr h1 p hp) t t'
        ⟨c.1, by rw [c.2, ordaSpec, ← h]⟩
      | ⟨.lt, h⟩ => ⟨.lt, by rw [ordaSpec, ← h]⟩
      | ⟨.gt, h⟩ => ⟨.gt, by rw [ordaSpec, ← h]⟩
    | .var _ _, .const _ _ | .comb _ _, .var _ _ | .comb _ _, .const _ _
    | .abs _ _ _, .var _ _ | .abs _ _ _, .const _ _ | .abs _ _ _, .comb _ _ => ⟨.gt, by
      simp only [ordaSpec]⟩
    | .const _ _, .var _ _ | .var _ _, .comb _ _ | .var _ _, .abs _ _ _
    | .const _ _, .comb _ _ | .const _ _, .abs _ _ _ | .comb _ _, .abs _ _ _ => ⟨.lt, by simp only [ordaSpec]⟩
  if h : r = true then
    withPtrEqOrd withPtrEq (fun _ _ _ _ => rfl) s t
      (fun e => (ordaSpec_eq _ _ _).2 (e ▸ alphaEnv_refl (hr h) s)) k
  else k.get

/-- `alphaorder`: the total order on terms modulo α-equivalence. -/
def alphaorder (s t : Term) : Ordering := (ordaPtr [] true (fun _ _ h => nomatch h) s t).1

/-- `alphaorder` is upstream's `orda []`. -/
theorem alphaorder_eq_spec (s t : Term) : alphaorder s t = ordaSpec [] s t :=
  (ordaPtr [] true _ s t).2

theorem alphaorder_eq {s t : Term} : alphaorder s t = .eq ↔ Alpha s t := by
  rw [alphaorder_eq_spec]; exact ordaSpec_eq ..

theorem alpha_of_alphaorder {s t : Term} (h : alphaorder s t = .eq) : Alpha s t :=
  alphaorder_eq.1 h

/-! ### Hypothesis lists -/

/-- The part of `term_union (h₁ :: t₁)` recursing on the second list;
`f` is `term_union t₁`. -/
def unionStep (h₁ : Term) (t₁ : List Term) (f : List Term → List Term) : List Term → List Term
  | [] => h₁ :: t₁
  | h₂ :: t₂ => match alphaorder h₁ h₂ with
    | .eq => h₁ :: f t₂
    | .lt => h₁ :: f (h₂ :: t₂)
    | .gt => h₂ :: unionStep h₁ t₁ f t₂

/-- `term_union`: merge of two lists sorted by `alphaorder`. -/
def termUnion : List Term → List Term → List Term
  | [], l₂ => l₂
  | h₁ :: t₁, l₂ => unionStep h₁ t₁ (termUnion t₁) l₂

/-- `term_remove` -/
def termRemove (t : Term) : List Term → List Term
  | [] => []
  | s :: ss => match alphaorder t s with
    | .gt => s :: termRemove t ss
    | .eq => ss
    | .lt => s :: ss

/-- Every element of `Γ` has an α-variant in `Δ`: the premise of `Derives.weaken`. -/
def Covers (Γ Δ : List Term) : Prop := ∀ h ∈ Γ, ∃ h' ∈ Δ, Alpha h h'

theorem Covers.of_subset {Γ Δ : List Term} (h : ∀ x ∈ Γ, x ∈ Δ) : Covers Γ Δ :=
  fun x hx => ⟨x, h x hx, .refl x⟩

theorem mem_termUnion : ∀ {l₁ l₂ : List Term} {x : Term},
    x ∈ termUnion l₁ l₂ → x ∈ l₁ ∨ x ∈ l₂
  | [], _, _, h => .inr h
  | h₁ :: t₁, l₂, x, h => by
    rw [termUnion] at h
    induction l₂ with
    | nil => exact .inl h
    | cons h₂ t₂ ih =>
      rw [unionStep] at h
      split at h
      · cases h with
        | head => simp
        | tail _ h => rcases mem_termUnion h with h | h <;> simp [h]
      · cases h with
        | head => simp
        | tail _ h => rcases mem_termUnion h with h | h <;> simp_all
      · cases h with
        | head => simp
        | tail _ h => rcases ih h with h | h <;> simp [h]

theorem termUnion_covers : ∀ (l₁ l₂ : List Term), Covers (l₁ ++ l₂) (termUnion l₁ l₂)
  | [], _ => .of_subset fun _ h => h
  | h₁ :: t₁, l₂ => by
    rw [termUnion]
    induction l₂ with
    | nil => exact .of_subset fun x h => by simpa [unionStep] using h
    | cons h₂ t₂ ih =>
      intro x hx
      have hx : x = h₁ ∨ x ∈ t₁ ∨ x = h₂ ∨ x ∈ t₂ := by simpa using hx
      rw [unionStep]
      split
      · next h =>
        have hc := termUnion_covers t₁ t₂ x
        rcases hx with rfl | hx | rfl | hx
        · exact ⟨x, by simp, .refl x⟩
        · have ⟨y, hy, ha⟩ := hc (by simp [hx]); exact ⟨y, by simp [hy], ha⟩
        · exact ⟨h₁, by simp, alpha_symm (alpha_of_alphaorder h)⟩
        · have ⟨y, hy, ha⟩ := hc (by simp [hx]); exact ⟨y, by simp [hy], ha⟩
      · have hc := termUnion_covers t₁ (h₂ :: t₂) x
        rcases hx with rfl | hx
        · exact ⟨x, by simp, .refl x⟩
        · have ⟨y, hy, ha⟩ := hc (by simpa using hx)
          exact ⟨y, by simp [hy], ha⟩
      · by_cases hx' : x = h₂
        · subst hx'; exact ⟨x, by simp, .refl x⟩
        · have ⟨y, hy, ha⟩ := ih x (by simpa [hx'] using hx)
          exact ⟨y, by simp [hy], ha⟩

theorem mem_termRemove {t : Term} {l : List Term} {x : Term} (h : x ∈ termRemove t l) :
    x ∈ l := by
  induction l with
  | nil => exact h
  | cons s ss ih =>
    rw [termRemove] at h
    split at h
    · cases h with
      | head => simp
      | tail _ h => simp [ih h]
    · simp [h]
    · exact h

/-- What `termRemove t` takes away is α-equivalent to `t`. -/
theorem termRemove_covers (t : Term) (l : List Term) : Covers l (t :: termRemove t l) := by
  induction l with
  | nil => intro x hx; cases hx
  | cons s ss ih =>
    intro x hx
    rw [termRemove]
    split
    · cases hx with
      | head => exact ⟨s, by simp, .refl s⟩
      | tail _ hx =>
        have ⟨y, hy, ha⟩ := ih x hx
        refine ⟨y, ?_, ha⟩
        simp only [List.mem_cons] at hy ⊢
        rcases hy with h | h <;> simp [h]
    · next h =>
      cases hx with
      | head => exact ⟨t, by simp, alpha_symm (alpha_of_alphaorder h)⟩
      | tail _ hx => exact ⟨x, List.mem_cons_of_mem _ hx, .refl x⟩
    · exact ⟨x, by simp [hx], .refl x⟩

/-- Result of an operation that keeps physical sharing: the argument itself, a
new value, or upstream's exception `Clash` (only raised by `inst`). -/
inductive Upd (α : Type) where
  | same
  | new (a : α)
  | clash (x : String) (ty : Ty)

/-- The updated value of `a`, unless there was a clash. -/
def Upd.get? {α : Type} (a : α) : Upd α → Option α
  | .same => some a
  | .new b => some b
  | .clash _ _ => none

/-- `term_image`.  Upstream tests with pointer equality whether `f` changed
anything; here `f` says so itself. -/
def termImage (f : Term → Upd Term) : List Term → Upd (List Term)
  | [] => .same
  | h :: t => match f h, termImage f t with
    | .clash x ty, _ => .clash x ty
    | _, .clash x ty => .clash x ty
    | .same, .same => .same
    | .same, .new t' => .new (termUnion [h] t')
    | .new h', .same => .new (termUnion [h'] t)
    | .new h', .new t' => .new (termUnion [h'] t')

/-- One step of `termImage`, up to the choice between a list and an equivalent union. -/
theorem termImage_cons {f : Term → Upd Term} {h : Term} {t l : List Term}
    (e : (termImage f (h :: t)).get? (h :: t) = some l) :
    ∃ h' t', (f h).get? h = some h' ∧ (termImage f t).get? t = some t' ∧
      (l = h' :: t' ∨ l = termUnion [h'] t') := by
  rw [termImage] at e
  cases hf : f h <;> cases ht : termImage f t <;> simp_all [Upd.get?]

/-- The hypotheses of `termImage f l` are images, and every image is covered. -/
theorem termImage_spec {f : Term → Upd Term} {l l' : List Term}
    (e : (termImage f l).get? l = some l') :
    (∀ x ∈ l, ∃ y, (f x).get? x = some y ∧ ∃ z ∈ l', Alpha y z) ∧
    (∀ y ∈ l', ∃ x ∈ l, (f x).get? x = some y) := by
  induction l generalizing l' with
  | nil =>
    simp only [termImage, Upd.get?, Option.some.injEq] at e
    subst e; simp
  | cons h t ih =>
    obtain ⟨h', t', e1, e2, e3⟩ := termImage_cons e
    obtain ⟨ih1, ih2⟩ := ih e2
    have hcov : Covers (h' :: t') l' := by
      rcases e3 with rfl | rfl
      · exact .of_subset fun _ h => h
      · exact termUnion_covers [h'] t'
    have hmem : ∀ y ∈ l', y = h' ∨ y ∈ t' := by
      intro y hy
      rcases e3 with rfl | rfl
      · simpa using hy
      · simpa using mem_termUnion hy
    constructor
    · intro x hx
      cases hx with
      | head => exact ⟨h', e1, hcov h' (by simp)⟩
      | tail _ hx =>
        have ⟨y, hy, z, hz, ha⟩ := ih1 x hx
        -- `z ∈ t'` survives the insertion of `h'`, up to an α-variant
        have ⟨x', hx', ex'⟩ := ih2 z hz
        have ⟨w, hw, hzw⟩ := hcov z (by simp [hz])
        exact ⟨y, hy, w, hw, alpha_trans ha hzw⟩
    · intro y hy
      rcases hmem y hy with rfl | hy
      · exact ⟨h, by simp, e1⟩
      · have ⟨x, hx, ex⟩ := ih2 y hy
        exact ⟨x, by simp [hx], ex⟩

end Kernel
end HOL
