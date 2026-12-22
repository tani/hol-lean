import HOL.Kernel.Thm
/-
Export of HOL theorems by reflection: Lean's kernel runs the HOL kernel on the
construction of the theorem, and the soundness theorem turns the result into a
statement about the model.  This is a second route to native theorems, independent
of the translation of proof objects, and practical for small proofs only.

    theorem and_comm : ∀ p q : Prop, p ∧ q → q ∧ p := by
      obtain ⟨M, hM, h⟩ := reflect (e := andComm) (φ := goal) (T := decls) (by decide +kernel)
      hol_eval [goal] h using hM
      exact h
-/
namespace HOL.Export
open Term Kernel

/-- The computation yields the theorem `⊢ φ` of the theory with declarations `T`, and
the theory is an extension of HOL Light by definitions. -/
def yields (e : Except String Thm) (φ : Term) (T : Decls) : Bool :=
  match e with
  | .ok th => decide (th.hyps = []) && decide (th.concl = φ) && decide (th.thy.decls = T) && T.standard
  | .error _ => false

/-- If the kernel computes the theorem `⊢ φ`, then `φ` holds in a model of the theory. -/
theorem reflect {e : Except String Thm} {φ : Term} {T : Decls} (h : yields e φ T = true) :
    ∃ M, Model T M ∧ ∀ (δ : TyVal) (ρ : Val M.ty δ), φ.Holds M δ ρ := by
  cases e with
  | error => cases h
  | ok th =>
    simp only [yields, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := h
    obtain ⟨M, hM, hv⟩ := th.sound (h₃ ▸ h₄)
    rw [h₁, h₂] at hv
    exact ⟨M, h₃ ▸ hM, fun δ ρ => hv δ ρ (by simp)⟩

/-- The definitions of the logical constants. -/
def logicDefs : List Decl :=
  [Std.defT, Std.defAnd, Std.defImp, Std.defAll, Std.defEx, Std.defOr, Std.defF, Std.defNot]

/-- The logical constants have their usual meaning in every model. -/
structure LogicVals (M : Interp) : Prop where
  eq : ∀ (a : Ty) (δ : TyVal), M.const "=" (.fn a (.fn a .bool)) δ = fun x y => x = y
  T : ∀ δ, M.const "T" .bool δ = True
  and : ∀ δ, M.const "/\\" Std.bin δ = fun p q => p ∧ q
  imp : ∀ δ, M.const "==>" Std.bin δ = fun p q => p → q
  all : ∀ a δ, M.const "!" (.fn (.fn a .bool) .bool) δ = fun P => ∀ x, P x
  ex : ∀ a δ, M.const "?" (.fn (.fn a .bool) .bool) δ = fun P => ∃ x, P x
  or : ∀ δ, M.const "\\/" Std.bin δ = fun p q => p ∨ q
  F : ∀ δ, M.const "F" .bool δ = False
  not : ∀ δ, M.const "~" (.fn .bool .bool) δ = fun p => ¬ p

open HOL.Std in
theorem val_or {T : Decls} {M : Interp} (hM : Model T M) (hT : defT ∈ T) (hA : defAnd ∈ T)
    (hI : defImp ∈ T) (hall : defAll ∈ T) (h : defOr ∈ T) (δ) :
    M.const "\\/" bin δ = fun p q => p ∨ q := by
  refine (hM.const_def h (σ := bin) rfl δ).trans ?_
  funext p q
  simp [Term.eval_comb_at, Term.eval_abs_at, Term.eval_var_self, Term.eval_const_self,
    Val.update_same, Val.update_other, hM.val_imp hT hA hI, hM.val_all hT hall]
  exact ⟨fun h => h _ .inl .inr, fun h r hp hq => h.elim hp hq⟩

theorem logicVals {T : Decls} {M : Interp} (hM : Model T M)
    (h : logicDefs.all (fun d => decide (d ∈ T)) = true) : LogicVals M := by
  simp only [logicDefs, List.all_cons, List.all_nil, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hT, hA, hI, hall, hE, hO, hF, hN, -⟩ := h
  exact ⟨hM.eq, hM.val_T hT, hM.val_and hT hA, hM.val_imp hT hA hI, hM.val_all hT hall,
    hM.val_ex hT hA hI hall hE, val_or hM hT hA hI hall hO, hM.val_F hT hall hF,
    hM.val_not hT hA hI hall hF hN⟩

/-- `hol_eval [c, …] h using hM` unfolds the definitions `c`, … and evaluates `h : ∀ δ ρ, φ.Holds M δ ρ`, where `hM : Model T M`
and `φ` is a closed formula built from the constants of `bool.ml`.  The type variable
`A` is still interpreted by `(δ "A").carrier`. -/
macro "hol_eval " "[" ds:Lean.Parser.Tactic.simpLemma,* "] " h:ident " using " hM:ident : tactic =>
  `(tactic| (
  have vals := logicVals $hM (by decide +kernel)
  dsimp only [$ds,*] at $h:ident
  simp only [Term.Holds, Term.eval_comb_at, Term.eval_abs_at, Term.eval_var_self,
    Term.eval_const_self, Term.eval_mkEq_at _ vals.eq, vals.T, vals.and, vals.imp, vals.all,
    vals.ex, vals.or, vals.F, vals.not, Val.update_same, Val.update_other, ne_eq, Prod.mk.injEq,
    String.reduceEq, reduceCtorEq, not_false_eq_true, false_and, and_false, and_true] at $h:ident
  clear vals))

end HOL.Export
