import HOL.Kernel.Thm
/-
Certified terms: terms with their type and the proof that they are well typed in a
theory.  They are to `Term` what upstream's abstract type `term` is to its raw
constructors.  Building a term from certified parts checks only the new node, and
the rules below check nothing, so that code working on large terms can avoid the
repeated checks of `REFL`, `ASSUME`, `BETA` and `INST`.
-/
namespace HOL
open Term
open Decls (WT OkSubst)

/-- A term that is well typed in the theory `T`. -/
structure CTerm (T : Theory) where
  tm : Term
  ty : Ty
  wt : WT T.decls tm ∧ tm.typeOf = ty

namespace CTerm
variable {T : Theory}

/-- Check a term. -/
def check (T : Theory) (t : Term) : Except String (CTerm T) :=
  match T.check t with
  | .error e => .error e
  | .ok ⟨ty, h⟩ => .ok ⟨t, ty, h⟩

/-- `mk_var` -/
def var (T : Theory) (x : String) (ty : Ty) : Except String (CTerm T) :=
  match T.checkType ty with
  | .error e => .error e
  | .ok ⟨_, h⟩ => .ok ⟨.var x ty, ty, .var x h, rfl⟩

/-- `mk_const`, given the type rather than an instantiation. -/
def const (T : Theory) (c : String) (ty : Ty) : Except String (CTerm T) :=
  match T.checkConst c ty with
  | .error e => .error e
  | .ok ⟨_, h⟩ => .ok ⟨.const c ty, ty, h, rfl⟩

/-- `mk_comb` -/
def comb (s t : CTerm T) : Except String (CTerm T) :=
  match h : s.ty with
  | .fn a b => match Ty.fastEq a t.ty with
    | isTrue e => .ok ⟨.comb s.tm t.tm, b,
        .comb s.wt.1 t.wt.1 (s.wt.2.trans h) (t.wt.2.trans e.symm), by
          rw [typeOf, s.wt.2.trans h]⟩
    | isFalse _ => .error "mk_comb: types do not agree"
  | _ => .error "mk_comb: types do not agree"

/-- `mk_abs`, for the variable `(x, ty)`. -/
def abs (x : String) (ty : Ty) (t : CTerm T) : Except String (CTerm T) :=
  match T.checkType ty with
  | .error e => .error e
  | .ok ⟨_, h⟩ => .ok ⟨.abs x ty t.tm, .fn ty t.ty, .abs x h t.wt.1, by rw [typeOf, t.wt.2]⟩

/-- `dest_comb` -/
def destComb (t : CTerm T) : Except String (CTerm T × CTerm T) :=
  match t with
  | ⟨.comb s u, _, h⟩ =>
    have ⟨h1, h2, _⟩ := h.1.of_comb
    .ok (⟨s, s.typeOf, h1, rfl⟩, ⟨u, u.typeOf, h2, rfl⟩)
  | _ => .error "dest_comb: not a combination"

/-- `dest_abs` -/
def destAbs (t : CTerm T) : Except String ((String × Ty) × CTerm T) :=
  match t with
  | ⟨.abs x ty u, _, h⟩ => .ok ((x, ty), ⟨u, u.typeOf, h.1.of_abs.2, rfl⟩)
  | _ => .error "dest_abs: not an abstraction"

/-- The conclusion of a theorem is well typed. -/
def ofConcl (th : Thm) : CTerm th.thy := ⟨th.concl, .bool, th.concl_wt⟩

/-- The hypotheses of a theorem are well typed. -/
def ofHyps (th : Thm) : List (CTerm th.thy) :=
  th.hyps.attach.map fun ⟨h, hh⟩ => ⟨h, .bool, th.hyps_wt h hh⟩

/-- Move a term to a larger theory. -/
def liftTo (t : CTerm T) (T' : Theory) (h : T.decls <:+ T'.decls) : CTerm T' :=
  ⟨t.tm, t.ty, t.wt.1.mono h, t.wt.2⟩

/-- `REFL`, without a check. -/
def REFL (t : CTerm T) : Thm := .refl T t.tm t.ty t.wt

/-- `ASSUME`; checks only that the type is `bool`. -/
def ASSUME (t : CTerm T) : Except String Thm :=
  match t with
  | ⟨tm, .bool, h⟩ => .ok (.assume T tm h)
  | _ => .error "ASSUME: not a proposition"

/-- `BETA`; checks only that the term is a trivial redex. -/
def BETA (t : CTerm T) : Except String Thm :=
  match t with
  | ⟨.comb (.abs x ty bod) (.var y ty'), _, h⟩ =>
    if Kernel.varEq (y, ty') (x, ty) = true then
      have h' := h.1.of_comb.1.of_abs
      .ok (.beta T x ty bod bod.typeOf h'.1 ⟨h'.2, rfl⟩)
    else .error "BETA: not a trivial beta-redex"
  | _ => .error "BETA: not a trivial beta-redex"

/-- Compare the types of a substitution. -/
def okSubst : (θ : List (CTerm T × (String × Ty))) →
    Except String { _u : Unit // OkSubst T.decls (θ.map fun p => (p.1.tm, p.2)) }
  | [] => .ok ⟨(), by simp [OkSubst]⟩
  | (t, (x, ty)) :: θ => match Ty.fastEq t.ty ty with
    | isFalse _ => .error "vsubst: Bad substitution list"
    | isTrue e => match okSubst θ with
      | .error e => .error e
      | .ok ⟨_, h⟩ => .ok ⟨(), by
          intro p hp
          simp only [List.map_cons, List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact ⟨t.wt.1, t.wt.2.trans e⟩
          · exact h p hp⟩

/-- `INST`, for a theorem of the theory `T` or of an earlier one; compares only the types. -/
def INST (θ : List (CTerm T × (String × Ty))) (th : Thm) : Except String Thm :=
  match th.thy.isSuffix T with
  | isFalse _ => .error "INST_IN: the given theory does not extend the theory of the theorem"
  | isTrue h => match okSubst θ with
    | .error e => .error e
    | .ok ⟨_, h'⟩ => .ok ((th.liftTo T h).inst _ h')

end CTerm
end HOL
