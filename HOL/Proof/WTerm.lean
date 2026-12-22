import HOL.Kernel.CTerm
/-
Rules for programs that compute with large terms, such as the conversions for numerals
(`Calc_num.lean`) and polynomials (`Normalizer.lean`).

Upstream's terms are well typed by construction, so `INST` only compares the types of the
terms that are put in.  Here `INST`, `REFL` and `ASSUME` have to check raw terms, node by
node.  A program that takes a term apart and instantiates a theorem at every step would so
take time quadratic in the size of the term.  Therefore such programs work with terms that
carry the proof that they are well typed, `WTerm`: a part of such a term, or of a theorem,
needs no check.  (`CTerm` also keeps the type, which then has to be computed for each part.)
-/
namespace HOL
open Decls (WT OkSubst)

/-- A term that is well typed in the theory `T`. -/
structure WTerm (T : Theory) where
  tm : Term
  wt : WT T.decls tm

instance : Inhabited Thm := ⟨.refl .initial (.var "x" .bool) .bool ⟨.var "x" rfl, rfl⟩⟩

namespace WTerm
variable {T : Theory}

/-- Check a term. -/
def check (T : Theory) (t : Term) : Except String (WTerm T) :=
  match T.check t with
  | .error e => .error e
  | .ok ⟨_, h⟩ => .ok ⟨t, h.1⟩

def ofCTerm (t : CTerm T) : WTerm T := ⟨t.tm, t.wt.1⟩
def toCTerm (t : WTerm T) : CTerm T := ⟨t.tm, t.tm.typeOf, t.wt, rfl⟩

/-- `mk_comb` -/
def comb (s t : WTerm T) : Except String (WTerm T) := ofCTerm <$> s.toCTerm.comb t.toCTerm

/-- `dest_comb` -/
@[inline] def destComb (t : WTerm T) : Except String (WTerm T × WTerm T) :=
  match t with
  | ⟨.comb s u, h⟩ => .ok (⟨s, h.of_comb.1⟩, ⟨u, h.of_comb.2.1⟩)
  | _ => .error "dest_comb: not a combination"

@[inline] def rand (t : WTerm T) : Except String (WTerm T) :=
  match t with
  | ⟨.comb _ u, h⟩ => .ok ⟨u, h.of_comb.2.1⟩
  | _ => .error "rand: Not a combination"

@[inline] def rator (t : WTerm T) : Except String (WTerm T) :=
  match t with
  | ⟨.comb s _, h⟩ => .ok ⟨s, h.of_comb.1⟩
  | _ => .error "rator: Not a combination"

/-- `lhand` -/
@[inline] def lhand (t : WTerm T) : Except String (WTerm T) :=
  match t with
  | ⟨.comb (.comb _ u) _, h⟩ => .ok ⟨u, h.of_comb.1.of_comb.2.1⟩
  | ⟨.comb .., _⟩ => .error "rand: Not a combination"
  | _ => .error "rator: Not a combination"

/-- For `f x y`, the terms `x` and `y`. -/
@[inline] def args2 (t : WTerm T) : Except String (WTerm T × WTerm T) :=
  match t with
  | ⟨.comb (.comb _ u) v, h⟩ => .ok (⟨u, h.of_comb.1.of_comb.2.1⟩, ⟨v, h.of_comb.2.1⟩)
  | _ => .error "dest_binary"

variable (T) in
/-- The conclusion of a theorem of the theory `T` or an earlier one. -/
@[inline] def concl (th : Thm) : Except String (WTerm T) :=
  match th.thy.isSuffix T with
  | isTrue h => .ok ⟨th.concl, th.concl_wt.1.mono h⟩
  | isFalse _ => .error "WTerm.concl: theorem of a different theory"

/-- `REFL`, without a check -/
def REFL (t : WTerm T) : Thm := t.toCTerm.REFL
/-- `AP_TERM` -/
def AP_TERM (t : WTerm T) (th : Thm) : Except String Thm :=
  match Kernel.MK_COMB t.REFL th with
  | .ok th => .ok th
  | .error _ => .error "AP_TERM"
/-- `AP_THM` -/
def AP_THM (th : Thm) (t : WTerm T) : Except String Thm :=
  match Kernel.MK_COMB th t.REFL with
  | .ok th => .ok th
  | .error _ => .error "AP_THM"

/-- Compare the types of a substitution. -/
def okSubst : (θ : List (WTerm T × (String × Ty))) →
    Except String { _u : Unit // OkSubst T.decls (θ.map fun p => (p.1.tm, p.2)) }
  | [] => .ok ⟨(), by simp [OkSubst]⟩
  | (t, (x, ty)) :: θ => match Ty.fastEq t.tm.typeOf ty with
    | isFalse _ => .error "vsubst: Bad substitution list"
    | isTrue e => match okSubst θ with
      | .error e => .error e
      | .ok ⟨_, h⟩ => .ok ⟨(), by
          intro p hp
          simp only [List.map_cons, List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact ⟨t.wt, e⟩
          · exact h p hp⟩

/-- `INST`, for a theorem of the theory `T` or of an earlier one; compares only the types. -/
def INST (θ : List (WTerm T × (String × Ty))) (th : Thm) : Except String Thm :=
  match th.thy.isSuffix T with
  | isFalse _ => .error "INST_IN: the given theory does not extend the theory of the theorem"
  | isTrue h => match okSubst θ with
    | .error e => .error e
    | .ok ⟨_, h'⟩ => .ok ((th.liftTo T h).inst _ h')

end WTerm
end HOL
