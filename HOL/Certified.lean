import HOL.Embedding
import HOL.Kernel.CTerm

namespace HOL.Embedding
open Code

def encode {T : Theory} (t : CTerm T) : Code T.decls t.ty :=
  (compile t.tm t.wt.1).reindex t.wt.2

def decode {T : Theory} {a : Ty} (p : Code T.decls a) : CTerm T :=
  ⟨p.erase, a, p.typed⟩

theorem erase_encode {T : Theory} (t : CTerm T) : (encode t).erase = t.tm :=
  (erase_reindex _ _).trans (erase_compile _ _)

theorem roundtrip {T : Theory} (t : CTerm T) : decode (encode t) = t := by
  cases t with
  | mk tm ty wt =>
    have h := erase_encode (T := T) ⟨tm, ty, wt⟩
    simp only [decode]
    congr 1

theorem inverse {T : Theory} {a : Ty} (p : Code T.decls a) :
    encode (decode (T := T) p) = p :=
  eq_of_heq (erase_heq _ _ (erase_encode _))

def conclusion (th : Thm) : Code th.thy.decls .bool := encode (CTerm.ofConcl th)

theorem conclusion_sound (th : Thm) {M : Interp} (hM : Model th.thy.decls M) :
    Entails M th.hyps (conclusion th) := by
  apply (entails_iff _ M th.hyps_wt).2
  have e : (conclusion th).erase = th.concl := erase_encode (CTerm.ofConcl th)
  rw [e]
  exact th.sound' hM

/-- A closed HOL theorem yields a Lean proof of the compositional interpretation. -/
theorem closed (th : Thm) (h : th.hyps = []) {M : Interp} (hM : Model th.thy.decls M)
    (δ : TyVal) (ρ : Val M.ty δ) : (conclusion th).denote M δ ρ :=
  conclusion_sound th hM δ ρ (by simp [h])

end HOL.Embedding
