import HOL.Export.Validation

/- Partial correctness at the checked interface. The semantic judgment here
   consumes Lean expressions; it does not take an HOL sequent as an argument.
   Constants and user types are interpreted relative to the selected vocabulary.
   Lean's kernel supplies the conversion from the raw to the public proposition. -/
namespace HOL.Export.Statement
open Lean

/-- Satisfaction of an expression after binding its type parameters. -/
inductive Satisfies (v : Vocabulary) (M : Interp) (δ : TyVal) :
    Scope → Val M.ty δ → Expr → Prop where
  | atom {Γ ρ e P} : Reads v M δ Γ ρ .bool e P → P → Satisfies v M δ Γ ρ e
  | imp {Γ ρ e b P} : Reads v M δ Γ ρ .bool e P →
      (P → Satisfies v M δ (.hyp :: Γ) ρ b) →
      Satisfies v M δ Γ ρ (.forallE `h e b .default)
  | all {Γ ρ x a A i b} : ty v Γ a = some (A,i) →
      (∀ y, Satisfies v M δ (.term x a :: Γ) (ρ.update x a y) b) →
      Satisfies v M δ Γ ρ (.forallE (.mkSimple x) A b .default)

/-- A type parameter is followed by its Nonempty witness. The term environment
    is chosen only after the last type parameter has been interpreted. -/
inductive Universally (v : Vocabulary) (M : Interp) : Scope → TyVal → Expr → Prop where
  | body {Γ δ e} : (∀ ρ, Satisfies v M δ Γ ρ e) → Universally v M Γ δ e
  | param {Γ δ x b} :
      (∀ A : HolType, Universally v M (.inst x :: .type x :: Γ)
        (fun y => if y = x then A else δ y) b) →
      Universally v M Γ δ (.forallE (.mkSimple x) (.sort 1)
        (.forallE instName (.app (.const ``Nonempty [1]) (.bvar 0)) b .instImplicit) .implicit)

variable {v : Vocabulary} {M : Interp} {δ : TyVal} {ρ : Val M.ty δ}
  {Γ : Scope} {e : Expr} {P : Prop}

theorem Chain.satisfies (h : Chain v M δ ρ Γ e P) (hp : P) : Satisfies v M δ Γ ρ e := by
  induction h with
  | last r => exact .atom r hp
  | step r _ ih => exact .imp r (fun h => ih (hp h))

theorem Telescope.satisfies {hs : List HOL.Term} {p : HOL.Term} {xs}
    (h : Telescope v hs p xs Γ e) (valid : Valid M hs p)
    (δ : TyVal) (ρ : Val M.ty δ) : Satisfies v M δ Γ ρ e := by
  induction h generalizing ρ with
  | body h => exact (h M δ ρ).satisfies (valid δ ρ)
  | bind ht _ ih => exact .all ht (fun _ => ih _)

theorem bindTypes_satisfies (xs : List String) (Γ : Scope)
    (h : ∀ δ ρ, Satisfies v M δ
      (xs.foldl (fun ctx x => .inst x :: .type x :: ctx) Γ) ρ e)
    (δ : TyVal) : Universally v M Γ δ (bindTypes xs e) := by
  induction xs generalizing Γ δ with
  | nil => exact .body (h δ)
  | cons x xs ih => exact .param (fun _ => ih _ h _)

theorem Represents.satisfies {maps : Maps} {th : Thm} (h : Represents maps th e)
    (hM : Model th.thy.decls M) (δ : TyVal) :
    Universally ⟨th.thy, maps⟩ M [] δ e := by
  obtain ⟨body, rfl, tel⟩ := h
  exact bindTypes_satisfies _ [] (tel.satisfies (th.sound' hM)) δ

/-- Successful validation ties a public kernel theorem to an interpretation
    of the original sequent, in every model of its theory. The raw expression
    is fixed before a model, a type valuation or a term valuation is chosen. -/
theorem export_correct {env : Environment} {maps : Maps} {th : Thm} {n : Name} {s : Expr}
    (ok : validate env maps th n = some s) :
    HasTheorem env n s ∧ ∃ raw,
      Represents maps th raw ∧
      HasTheorem env (n ++ `raw) raw ∧
      HasTheorem env (n ++ `correspondence) (mkApp3 (.const ``Eq [1]) (.sort 0) raw s) ∧
      ∀ M, Model th.thy.decls M → ∀ δ, Universally ⟨th.thy, maps⟩ M [] δ raw := by
  obtain ⟨raw, h, r, b, p⟩ := validate_correct ok
  exact ⟨p, raw, h, r, b, fun _ hM => h.satisfies hM⟩

theorem standard_export {env : Environment} {maps : Maps} {th : Thm} {n : Name} {s : Expr}
    (std : th.thy.decls.standard = true) (ok : validate env maps th n = some s) :
    ∃ M, Model th.thy.decls M ∧ ∃ raw,
      HasTheorem env (n ++ `correspondence) (mkApp3 (.const ``Eq [1]) (.sort 0) raw s) ∧
      ∀ δ, Universally ⟨th.thy, maps⟩ M [] δ raw := by
  obtain ⟨M, hM⟩ := standard_has_model th.thy.wf std
  obtain ⟨_, raw, _, _, he, h⟩ := export_correct ok
  exact ⟨M, hM, raw, he, h M hM⟩


/- Reading a type includes its inhabitance witness, with separate indices for
    the carrier and its Nonempty instance. -/
mutual
inductive TypeReading (v : Vocabulary) (Γ : Scope) : Ty → Pair → Prop where
  | prop : TypeReading v Γ .bool (.sort 0, .const ``ne_prop [])
  | param {x i j} : Γ[i]? = some (Slot.type x) → Γ[j]? = some (Slot.inst x) →
      TypeReading v Γ (.var x) (.bvar i, .bvar j)
  | arrow {a b A B i j} : TypeReading v Γ a (A, i) → TypeReading v Γ b (B, j) →
      TypeReading v Γ (.fn a b)
        (.forallE `a A (B.liftLooseBVars 0 1) .default, mkApp3 (.const ``ne_fun []) A B j)
  | mapped {c m ts ps} : v.maps.types[c]? = some m → TypeReadings v Γ ts ps →
      TypeReading v Γ (.app c ts)
        (applyTemplate m.type (args ps), applyTemplate m.inst (args ps))
inductive TypeReadings (v : Vocabulary) (Γ : Scope) : List Ty → List Pair → Prop where
  | nil : TypeReadings v Γ [] []
  | cons {a t as ts} : TypeReading v Γ a t → TypeReadings v Γ as ts →
      TypeReadings v Γ (a :: as) (t :: ts)
end

mutual
theorem ty_correct (v : Vocabulary) (Γ : Scope) :
    ∀ (a : Ty) {p}, ty v Γ a = some p → TypeReading v Γ a p
  | .bool, _, h => by cases h; exact .prop
  | .var x, _, h => by
    simp only [ty, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨i, hi, j, hj, e⟩ := h
    cases e
    exact .param (lookup_spec hi).1 (lookup_spec hj).1
  | .fn a b, _, h => by
    simp only [ty, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨A,i⟩, ha, ⟨B,j⟩, hb, e⟩ := h
    cases e
    exact .arrow (ty_correct v Γ a ha) (ty_correct v Γ b hb)
  | .app c ts, _, h => by
    simp only [ty, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨m, hm, ps, hp, e⟩ := h
    cases e
    exact .mapped hm (tys_correct v Γ ts hp)
theorem tys_correct (v : Vocabulary) (Γ : Scope) :
    ∀ (ts : List Ty) {ps}, tys v Γ ts = some ps → TypeReadings v Γ ts ps
  | [], _, h => by cases h; exact .nil
  | a :: ts, _, h => by
    simp only [tys, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨p, hp, ps, hs, e⟩ := h
    cases e
    exact .cons (ty_correct v Γ a hp) (tys_correct v Γ ts hs)
end

/-- Non-logical symbols are instantiated at the unique declared scheme.
    The evidence ties the occurrence to its theory, independently of replay. -/
theorem constant_correct {c : String} {a : Ty} {e : Expr} (ne : c ≠ "=")
    (h : constant v Γ c a = some e) :
    ∃ σ i m ps, (c, σ) ∈ v.theory.decls.tmConsts ∧ σ.subst i = a ∧
      v.maps.consts[c]? = some m ∧
      TypeReadings v Γ ((sortedVars σ).map (Ty.lookup i)) ps ∧
      e = applyTemplate m.value (args ps) := by
  simp only [constant, ne, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨m, hm, σ, hσ, ⟨i, hi⟩, _, ps, hp, he⟩ := h
  have mem := (v.theory.consts_spec c σ).mp hσ
  obtain ⟨τ, ht, heq⟩ := hi
  have eq := v.theory.wf.tmConst_unique mem ht
  subst τ
  exact ⟨σ, i, m, ps, mem, heq, hm, tys_correct _ _ _ hp, (Option.some.inj he).symm⟩

/-- Built-in equality is always native Lean equality, even if the table contains
    a conflicting registration. -/
theorem equality_correct {a : Ty} {e : Expr}
    (h : constant v Γ "=" (.fn a (.fn a .bool)) = some e) :
    ∃ A i, TypeReading v Γ a (A, i) ∧ e = .app (.const ``Eq [1]) A := by
  simp only [constant, ↓reduceIte, guard, pure, Option.bind_eq_bind, Option.bind_some,
    Option.bind_eq_some_iff] at h
  obtain ⟨⟨A,i⟩, ht, he⟩ := h
  exact ⟨A, i, ty_correct v Γ a ht, (Option.some.inj he).symm⟩

/-- The frontend calls exportCertified on a stored reference. Changing the
    proof object has no effect on the statement checked by the validator. -/
theorem validate_store (env : Environment) (maps : Maps) (th : Thm) (key : String) (n : Name) :
    validate env maps (th.store key) n = validate env maps th n := rfl

/-- The success type returned on the hol_export path gives this result directly
    for the original theorem, including all of its hypotheses. -/
theorem hol_export_correct {th : Thm} {key : String} {n : Name}
    (r : Receipt (th.store key) n) :
    HasTheorem r.env n r.target ∧ ∃ raw,
      Represents r.maps th raw ∧ HasTheorem r.env (n ++ `raw) raw ∧
      HasTheorem r.env (n ++ `correspondence)
        (mkApp3 (.const ``Eq [1]) (.sort 0) raw r.target) ∧
      ∀ M, Model th.thy.decls M → ∀ δ, Universally ⟨th.thy, r.maps⟩ M [] δ raw :=
  export_correct (th := th) (by rw [← validate_store _ _ th key]; exact r.accepted)

/-- The Boolean test used when checking an imported library. Its conclusion
    is about the input environment, with no existential choice of a snapshot
    or registration table. -/
theorem recheck_correct {env : Environment} {th : Thm} {n : Name}
    (h : (validated env th n).isSome = true) :
    ∃ s, HasTheorem env n s ∧ ∃ raw,
      Represents (mapExt.getState env) th raw ∧ HasTheorem env (n ++ `raw) raw ∧
      HasTheorem env (n ++ `correspondence)
        (mkApp3 (.const ``Eq [1]) (.sort 0) raw s) ∧
      ∀ M, Model th.thy.decls M → ∀ δ,
        Universally ⟨th.thy, mapExt.getState env⟩ M [] δ raw := by
  unfold validated at h
  split at h
  · exact ⟨_, export_correct (by assumption)⟩
  · contradiction

end HOL.Export.Statement
