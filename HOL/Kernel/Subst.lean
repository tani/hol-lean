import HOL.Kernel.Order
import HOL.Meta.Inst
/-
Substitution functions that keep the sharing of unchanged subterms, like those of
`fusion.ml`, with proofs that they compute the functions of `HOL.Spec.Syntax`;
and matching of types.
-/
namespace HOL
open Term

namespace Kernel

/-- Equality of variables, with the pointer equality shortcut on types.  As a
Boolean function it does not interfere with the `Decidable` instances occurring
in the specification. -/
def varEq (v w : Var) : Bool := decide (v.1 = w.1) && @decide _ (Ty.fastEq v.2 w.2)

theorem varEq_iff {v w : Var} : varEq v w = true ↔ v = w := by
  simp [varEq, Prod.ext_iff]
theorem varEq_eq (v w : Var) : varEq v w = decide (v = w) := by
  rw [Bool.eq_iff_iff, varEq_iff, decide_eq_true_iff]
theorem not_varEq_eq (v w : Var) : (!varEq v w) = decide (v ≠ w) := by
  rw [varEq_eq, ← decide_not]

/-! ### Types -/

/-- The type assigned to a type variable, if there is one. -/
def tyFind (i : TySubst) (v : String) : Option Ty :=
  match i with
  | [] => none
  | (t, w) :: i => if w = v then some t else tyFind i v

theorem tyFind_eq (i : TySubst) (v : String) : Ty.lookup i v = (tyFind i v).getD (.var v) := by
  induction i with
  | nil => rfl
  | cons p i ih => unfold Ty.lookup tyFind; split <;> simp_all

theorem tyFind_mem {i : TySubst} {v t} (h : tyFind i v = some t) : (t, v) ∈ i := by
  induction i with
  | nil => cases h
  | cons p i ih =>
    obtain ⟨u, w⟩ := p
    unfold tyFind at h
    split at h
    · simp_all
    · simp [ih h]

mutual
/-- `type_subst`; `none` if the type does not change. -/
def tySubst? (i : TySubst) : Ty → Option Ty
  | .var v => tyFind i v
  | .bool => none
  | .fn a b => match tySubst? i a, tySubst? i b with
    | none, none => none
    | a', b' => some (.fn (a'.getD a) (b'.getD b))
  | .app c l => (tySubstList? i l).map (.app c)
def tySubstList? (i : TySubst) : List Ty → Option (List Ty)
  | [] => none
  | a :: l => match tySubst? i a, tySubstList? i l with
    | none, none => none
    | a', l' => some (a'.getD a :: l'.getD l)
end

mutual
theorem tySubst?_eq (i : TySubst) : ∀ τ : Ty, (tySubst? i τ).getD τ = τ.subst i
  | .var v => (tyFind_eq i v).symm
  | .bool => rfl
  | .fn a b => by
    have h1 := tySubst?_eq i a
    have h2 := tySubst?_eq i b
    unfold tySubst? Ty.subst
    rw [← h1, ← h2]
    cases tySubst? i a <;> cases tySubst? i b <;> rfl
  | .app c l => by
    have h := tySubstList?_eq i l
    unfold tySubst? Ty.subst
    rw [← h]; cases tySubstList? i l <;> rfl
theorem tySubstList?_eq (i : TySubst) : ∀ l : List Ty, (tySubstList? i l).getD l = Ty.substList i l
  | [] => rfl
  | a :: l => by
    have h1 := tySubst?_eq i a
    have h2 := tySubstList?_eq i l
    unfold tySubstList? Ty.substList
    rw [← h1, ← h2]
    cases tySubst? i a <;> cases tySubstList? i l <;> rfl
end

/-- `type_subst`, with sharing. -/
def tySubst (i : TySubst) (τ : Ty) : Ty := (tySubst? i τ).getD τ
theorem tySubst_eq (i : TySubst) (τ : Ty) : tySubst i τ = τ.subst i := tySubst?_eq i τ

mutual
/-- One-way matching: extend `i` so that it maps the pattern to the given type. -/
def tyMatch : Ty → Ty → TySubst → Option TySubst
  | .var v, t, i => match tyFind i v with
    | none => some ((t, v) :: i)
    | some u => if @decide _ (Ty.fastEq u t) then some i else none
  | .bool, .bool, i => some i
  | .fn a b, .fn c d, i => (tyMatch a c i).bind (tyMatch b d)
  | .app c l, .app d m, i => if c = d then tyMatchList l m i else none
  | _, _, _ => none
def tyMatchList : List Ty → List Ty → TySubst → Option TySubst
  | [], [], i => some i
  | a :: l, b :: m, i => (tyMatch a b i).bind (tyMatchList l m)
  | _, _, _ => none
end

/-- `j` extends `i`. -/
def TyExt (i j : TySubst) : Prop := ∀ v t, tyFind i v = some t → tyFind j v = some t

mutual
theorem tyMatch_spec : ∀ (σ τ : Ty) (i j : TySubst), tyMatch σ τ i = some j →
    TyExt i j ∧ ∀ k, TyExt j k → σ.subst k = τ
  | .var v, t, i, j, h => by
    unfold tyMatch at h
    split at h
    · next hv =>
      cases h
      constructor
      · intro w u hw
        have : v ≠ w := by intro e; subst e; simp [hv] at hw
        simp [tyFind, this, hw]
      · intro k hk
        rw [Ty.subst, tyFind_eq, hk v t (by simp [tyFind])]; rfl
    · next u hv =>
      split at h
      · next e =>
        cases h
        have e := @of_decide_eq_true _ (_) e
        subst e
        refine ⟨fun _ _ h => h, fun k hk => ?_⟩
        rw [Ty.subst, tyFind_eq, hk v _ hv]; rfl
      · cases h
  | .bool, .bool, i, j, h => by
    simp only [tyMatch, Option.some.injEq] at h; subst h
    exact ⟨fun _ _ h => h, fun _ _ => by simp [Ty.subst]⟩
  | .fn a b, .fn c d, i, j, h => by
    simp only [tyMatch, Option.bind_eq_some_iff] at h
    obtain ⟨l, h1, h2⟩ := h
    have ⟨e1, s1⟩ := tyMatch_spec a c i l h1
    have ⟨e2, s2⟩ := tyMatch_spec b d l j h2
    refine ⟨fun v t h => e2 v t (e1 v t h), fun k hk => ?_⟩
    rw [Ty.subst, s1 k (fun v t h => hk v t (e2 v t h)), s2 k hk]
  | .app c l, .app d m, i, j, h => by
    unfold tyMatch at h
    split at h
    · next e =>
      subst e
      have ⟨e1, s1⟩ := tyMatchList_spec l m i j h
      exact ⟨e1, fun k hk => by rw [Ty.subst, s1 k hk]⟩
    · cases h
  | .bool, .var _, _, _, h | .bool, .fn _ _, _, _, h | .bool, .app _ _, _, _, h
  | .fn _ _, .var _, _, _, h | .fn _ _, .bool, _, _, h | .fn _ _, .app _ _, _, _, h
  | .app _ _, .var _, _, _, h | .app _ _, .bool, _, _, h | .app _ _, .fn _ _, _, _, h => by
    simp [tyMatch] at h
theorem tyMatchList_spec : ∀ (l m : List Ty) (i j : TySubst), tyMatchList l m i = some j →
    TyExt i j ∧ ∀ k, TyExt j k → Ty.substList k l = m
  | [], [], i, j, h => by
    simp only [tyMatchList, Option.some.injEq] at h; subst h
    exact ⟨fun _ _ h => h, fun _ _ => rfl⟩
  | a :: l, b :: m, i, j, h => by
    simp only [tyMatchList, Option.bind_eq_some_iff] at h
    obtain ⟨n, h1, h2⟩ := h
    have ⟨e1, s1⟩ := tyMatch_spec a b i n h1
    have ⟨e2, s2⟩ := tyMatchList_spec l m n j h2
    refine ⟨fun v t h => e2 v t (e1 v t h), fun k hk => ?_⟩
    rw [Ty.substList, s1 k (fun v t h => hk v t (e2 v t h)), s2 k hk]
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp [tyMatchList] at h
end

/-- A successful match proves that the type is an instance of the pattern. -/
theorem tyMatch_sound {σ τ : Ty} {i : TySubst} (h : tyMatch σ τ [] = some i) :
    σ.subst i = τ := (tyMatch_spec σ τ [] i h).2 i fun _ _ h => h

/-! ### Free variables -/

/-- `vfree_in` -/
def vfreeIn (v : Var) : Term → Bool
  | .var x ty => varEq (x, ty) v
  | .const _ _ => false
  | .comb s t => vfreeIn v s || vfreeIn v t
  | .abs x ty t => !varEq (x, ty) v && vfreeIn v t

theorem vfreeIn_eq (v : Var) (t : Term) : vfreeIn v t = freeIn v t := by
  induction t <;> simp_all [vfreeIn, freeIn, varEq_eq]

/-- `freesin` -/
def freesin (acc : List Var) : Term → Bool
  | .var x ty => acc.any (varEq (x, ty))
  | .const _ _ => true
  | .comb s t => freesin acc s && freesin acc t
  | .abs x ty t => freesin ((x, ty) :: acc) t

theorem freesin_spec {acc : List Var} {t : Term} (h : freesin acc t = true) (v : Var)
    (hv : freeIn v t = true) : v ∈ acc := by
  induction t generalizing acc with
  | var x ty =>
    simp only [freeIn, freesin, decide_eq_true_iff, List.any_eq_true, varEq_iff] at h hv
    obtain ⟨w, hw, rfl⟩ := h
    exact hv ▸ hw
  | const => simp [freeIn] at hv
  | comb s t ihs iht =>
    simp only [freeIn, freesin, Bool.and_eq_true, Bool.or_eq_true] at h hv
    exact hv.elim (ihs h.1) (iht h.2)
  | abs x ty t ih =>
    simp only [freeIn, freesin, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      at h hv
    cases ih h hv.2 with
    | head => exact absurd rfl hv.1
    | tail _ h => exact h

theorem closed_of_freesin {t : Term} (h : freesin [] t = true) (v : Var) :
    freeIn v t = false := by
  cases hv : freeIn v t
  · rfl
  · cases freesin_spec h v hv

/-- `frees`, without repetitions and in the order of upstream. -/
def freesU : Term → List Var
  | .var x ty => [(x, ty)]
  | .const _ _ => []
  | .comb s t => (freesU s).foldr (fun v l => if v ∈ l then l else v :: l) (freesU t)
  | .abs x ty t => (freesU t).filter fun v => decide (v ≠ (x, ty))

/-! ### Type variables -/

mutual
/-- `τ.vars.foldr f acc`, without building the list. -/
def foldrVars {β : Type} (f : String → β → β) : Ty → β → β
  | .var v, acc => f v acc
  | .bool, acc => acc
  | .fn a b, acc => foldrVars f a (foldrVars f b acc)
  | .app _ l, acc => foldrVarsList f l acc
def foldrVarsList {β : Type} (f : String → β → β) : List Ty → β → β
  | [], acc => acc
  | a :: l, acc => foldrVars f a (foldrVarsList f l acc)
end

mutual
theorem foldrVars_eq {β : Type} (f : String → β → β) :
    ∀ (τ : Ty) (acc : β), foldrVars f τ acc = τ.vars.foldr f acc
  | .var _, _ => rfl
  | .bool, _ => rfl
  | .fn a b, acc => by
    rw [foldrVars, Ty.vars, List.foldr_append, foldrVars_eq f a, foldrVars_eq f b]
  | .app _ l, acc => by rw [foldrVars, Ty.vars, foldrVarsList_eq f l]
theorem foldrVarsList_eq {β : Type} (f : String → β → β) :
    ∀ (l : List Ty) (acc : β), foldrVarsList f l acc = (Ty.varsList l).foldr f acc
  | [], _ => rfl
  | a :: l, acc => by
    rw [foldrVarsList, Ty.varsList, List.foldr_append, foldrVars_eq f a, foldrVarsList_eq f l]
end

/-- `t.tyvars.foldr f acc`, without building the list: `Term.tyvars` appends lists, which
takes quadratic time on applications to many arguments. -/
def foldrTyvars {β : Type} (f : String → β → β) : Term → β → β
  | .var _ ty, acc => foldrVars f ty acc
  | .const _ ty, acc => foldrVars f ty acc
  | .comb s t, acc => foldrTyvars f s (foldrTyvars f t acc)
  | .abs _ ty t, acc => foldrVars f ty (foldrTyvars f t acc)

theorem foldrTyvars_eq {β : Type} (f : String → β → β) (t : Term) (acc : β) :
    foldrTyvars f t acc = t.tyvars.foldr f acc := by
  induction t generalizing acc <;> simp_all [foldrTyvars, Term.tyvars, foldrVars_eq]

/-! ### Term substitution -/

/-- The term assigned to a variable, if there is one. -/
def tmFind (θ : TmSubst) (v : Var) : Option Term :=
  match θ with
  | [] => none
  | (t, w) :: θ => if varEq w v then some t else tmFind θ v

theorem tmFind_eq (θ : TmSubst) (x ty) :
    Term.lookup θ x ty = (tmFind θ (x, ty)).getD (.var x ty) := by
  induction θ with
  | nil => rfl
  | cons p θ ih => unfold Term.lookup tmFind; split <;> simp_all [varEq_iff]

/-- `vsubst`; `none` if no variable of the substitution is free in the term. -/
def vsubst? (θ : TmSubst) : Term → Option Term
  | .var x ty => tmFind θ (x, ty)
  | .const _ _ => none
  | .comb s t => match vsubst? θ s, vsubst? θ t with
    | none, none => none
    | s', t' => some (.comb (s'.getD s) (t'.getD t))
  | .abs x ty s =>
    let θ' := θ.filter fun p => !varEq p.2 (x, ty)
    match θ' with
    | [] => none
    | _ :: _ => match vsubst? θ' s with
      | none => none
      | some s' =>
        if θ'.any fun p => vfreeIn (x, ty) p.1 && vfreeIn p.2 s then
          let x' := variant s' x ty
          some (.abs x' ty ((vsubst? ((.var x' ty, (x, ty)) :: θ') s).getD s))
        else some (.abs x ty s')

theorem tmFind_none {θ : TmSubst} {v : Var} (h : tmFind θ v = none) : ∀ p ∈ θ, p.2 ≠ v := by
  induction θ with
  | nil => simp
  | cons p θ ih =>
    unfold tmFind at h
    split at h
    · cases h
    · intro q hq
      cases hq with
      | head => next h' => exact fun e => h' (varEq_iff.2 e)
      | tail _ hq => exact ih h q hq

theorem vsubst?_none {θ : TmSubst} {t : Term} (h : vsubst? θ t = none) :
    ∀ p ∈ θ, freeIn p.2 t = false := by
  induction t generalizing θ with
  | var x ty =>
    intro p hp
    simp only [freeIn, decide_eq_false_iff_not]
    exact fun e => tmFind_none h p hp e.symm
  | const => intros; rfl
  | comb s t ihs iht =>
    unfold vsubst? at h
    split at h
    · next h1 h2 =>
      intro p hp
      simp [freeIn, ihs h1 p hp, iht h2 p hp]
    · cases h
  | abs x ty s ih =>
    intro p hp
    by_cases e : p.2 = (x, ty)
    · simp [freeIn, e]
    · have hp' : p ∈ θ.filter fun p => !varEq p.2 (x, ty) := by 
        rw [List.mem_filter]; exact ⟨hp, by rw [not_varEq_eq]; exact decide_eq_true e⟩
      unfold vsubst? at h
      simp only at h
      split at h
      · next h' => rw [h'] at hp'; cases hp'
      · split at h
        · next h' => rw [freeIn, ih h' p hp', Bool.and_false]
        · split at h <;> cases h

theorem vsubst?_eq (θ : TmSubst) (t : Term) : (vsubst? θ t).getD t = vsubst θ t := by
  induction t generalizing θ with
  | var x ty => rw [vsubst, tmFind_eq]; rfl
  | const => rfl
  | comb s t ihs iht =>
    have h1 := ihs θ
    have h2 := iht θ
    unfold vsubst? vsubst
    rw [← h1, ← h2]
    cases vsubst? θ s <;> cases vsubst? θ t <;> rfl
  | abs x ty s ih =>
    unfold vsubst? vsubst
    simp only [not_varEq_eq]
    generalize θ.filter (fun p => decide (p.2 ≠ (x, ty))) = θ'
    cases θ' with
    | nil => rfl
    | cons q θ' =>
      have e := ih (q :: θ')
      simp only
      cases h' : vsubst? (q :: θ') s with
      | none =>
        have hn := vsubst?_none h'
        rw [h'] at e
        rw [ite_eq_right, ← e]
        · rfl
        · simp only [List.any_eq_true, Bool.and_eq_true, not_exists, not_and]
          intro p hp _
          simp [hn p hp]
      | some s' =>
        rw [h'] at e
        have e : s' = _ := e
        simp only [vfreeIn_eq, ih, ← e]
        split <;> rfl

/-! ### Type instantiation -/

/-- The result as a value of the specification. -/
def Upd.toInst (t : Term) : Upd Term → InstResult
  | .same => .ok t
  | .new t' => .ok t'
  | .clash x ty => .clash x ty

/-- `rev_assocd tm' env tm = tm` -/
def envOk (env : InstEnv) (v' v : Var) : Bool :=
  match env with
  | [] => true
  | (o, n) :: env => if varEq n v' then varEq o v else envOk env v' v

theorem envOk_eq (env : InstEnv) (v' v : Var) : envOk env v' v = true ↔ env.lookup v' v = v := by
  induction env with
  | nil => simp [envOk, InstEnv.lookup]
  | cons p env ih => unfold envOk InstEnv.lookup; split <;> simp_all [varEq_iff]

/-- `inst` on a nonempty substitution, with fuel as in the specification. -/
def instU (i : TySubst) : Nat → InstEnv → Term → Upd Term
  | 0, _, _ => .clash "" .bool
  | _+1, env, .var x ty => match tySubst? i ty with
    | none => if envOk env (x, ty) (x, ty) then .same else .clash x ty
    | some ty' => if envOk env (x, ty') (x, ty) then .new (.var x ty') else .clash x ty'
  | _+1, _, .const c ty => match tySubst? i ty with
    | none => .same
    | some ty' => .new (.const c ty')
  | n+1, env, .comb f x => match instU i n env f with
    | .clash a b => .clash a b
    | .same => match instU i n env x with
      | .clash a b => .clash a b
      | .same => .same
      | .new x' => .new (.comb f x')
    | .new f' => match instU i n env x with
      | .clash a b => .clash a b
      | .same => .new (.comb f' x)
      | .new x' => .new (.comb f' x')
  | n+1, env, .abs y ty t =>
    let u := tySubst? i ty
    let ty' := u.getD ty
    match instU i n (((y, ty), (y, ty')) :: env) t with
    | .same => if u.isNone then .same else .new (.abs y ty' t)
    | .new t' => .new (.abs y ty' t')
    | .clash w wty =>
      if !varEq (w, wty) (y, ty') then .clash w wty else
      let z := instAux.freshFor (t.frees.map fun v => (v.1, v.2.subst i)) ty' y
      let t₁ := renameFree (y, ty) z t
      match instU i n (((z, ty), (z, ty')) :: env) t₁ with
      | .same => .new (.abs z ty' t₁)
      | .new t' => .new (.abs z ty' t')
      | .clash a b => .clash a b

theorem instU_eq (i : TySubst) (n : Nat) (env : InstEnv) (t : Term) :
    (instU i n env t).toInst t = instAux i n env t := by
  induction n generalizing env t with
  | zero => rfl
  | succ n ih =>
    cases t with
    | var x ty =>
      have h := tySubst?_eq i ty
      unfold instU instAux
      rw [← h]
      cases tySubst? i ty <;> simp only [← envOk_eq, Option.getD_none, Option.getD_some] <;>
        split <;> rfl
    | const c ty =>
      have h := tySubst?_eq i ty
      unfold instU instAux
      rw [← h]
      cases tySubst? i ty <;> rfl
    | comb f x =>
      have h1 := ih env f
      have h2 := ih env x
      unfold instU instAux
      rw [← h1, ← h2]
      cases instU i n env f <;> cases instU i n env x <;> rfl
    | abs y ty t =>
      have h := tySubst?_eq i ty
      unfold instU instAux
      simp only [h, ← ih, not_varEq_eq, decide_eq_true_eq]
      cases h1 : instU i n (((y, ty), (y, ty.subst i)) :: env) t with
      | same =>
        rw [← h]
        cases tySubst? i ty <;> rfl
      | new t' => rfl
      | clash w wty =>
        simp only [Upd.toInst]
        by_cases hw : (w, wty) ≠ (y, ty.subst i)
        · simp only [ite_eq_left hw]
        · simp only [ite_eq_right hw]
          generalize instU i n _ (renameFree (y, ty) _ t) = r
          cases r <;> rfl

/-- `inst` -/
def inst (i : TySubst) (t : Term) : Upd Term :=
  match i with
  | [] => .same
  | _ => instU i t.size [] t

theorem inst_get? {i : TySubst} {t t' : Term} (h : (inst i t).get? t = some t') :
    Term.inst i t = .ok t' := by
  unfold inst at h
  unfold Term.inst
  split
  · simpa [Upd.get?] using h
  · next hi =>
    split at h
    · exact absurd rfl hi
    · rw [← instU_eq]
      cases e : instU i t.size [] t <;> rw [e] at h <;> simp_all [Upd.get?, Upd.toInst]

/-- `inst` never signals a clash: they are all resolved at the binder causing them. -/
theorem inst_total (i : TySubst) (t : Term) : (inst i t).get? t ≠ none := by
  obtain ⟨t', h⟩ := Term.inst_total i t
  unfold inst
  unfold Term.inst at h
  split
  · simp [Upd.get?]
  · next hi =>
    split at h
    · exact absurd rfl hi
    · rw [← instU_eq] at h
      cases e : instU i t.size [] t <;> rw [e] at h <;> simp_all [Upd.get?, Upd.toInst]

/-- The updated value, if there was no clash. -/
def Upd.val {α : Type} (a : α) (u : Upd α) (h : u.get? a ≠ none) : { b : α // u.get? a = some b } :=
  match u with
  | .same => ⟨a, rfl⟩
  | .new b => ⟨b, rfl⟩
  | .clash _ _ => absurd rfl h

theorem termImage_total {f : Term → Upd Term} {l : List Term}
    (h : ∀ x ∈ l, (f x).get? x ≠ none) : (termImage f l).get? l ≠ none := by
  induction l with
  | nil => simp [termImage, Upd.get?]
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih fun x hx => h x (by simp [hx])
    rw [termImage]
    cases hf : f a <;> cases ht : termImage f l <;> simp_all [Upd.get?]

end Kernel
end HOL
