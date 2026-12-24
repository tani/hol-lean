import HOL.ExportHistory
import HOL.Export.Clean

/- Check the final, imported dictionary, not just the entries used during replay.
   Definition proofs may prove the raw compiled equation or its native form;
   the conversion proof is checked by the kernel as well. -/
namespace HOL.Export
open Lean Statement

structure Dictionary (E : Environment) (T : Theory) : Prop where
  covered : Covers ⟨T, mapExt.getState E⟩
  certified : ∀ {p c φ} (e : Equation T p c φ), CertifiedEquation E e

private def checkEquation (E : Environment) {T : Theory} {p c φ}
    (e : Equation T p c φ) : MetaM (Except String (PLift (CertifiedEquation E e))) := do
  let maps := mapExt.getState E
  match h : maps.consts[c]? with
  | none => return .error s!"no counterpart for {c}"
  | some m =>
    match hp : m.proof? with
    | none => return .error s!"no definition proof for {c}"
    | some proof =>
      match hs : compile maps e.theoremOf with
      | none => return .error s!"cannot compile definition of {c}"
      | some s =>
        match hk : Lean.Kernel.check E {} proof with
        | .error _ => return .error s!"ill-typed definition proof for {c}"
        | .ok actual =>
          let accept (s' eqProof : Expr) : MetaM (Except String (PLift (CertifiedEquation E e))) := do
            let expected := mkApp3 (.const ``Eq [1]) (.sort 0) s s'
            match hke : Lean.Kernel.check E {} eqProof with
            | .error _ => return .error s!"ill-typed conversion proof for {c}"
            | .ok eqType =>
              match hte : Lean.Kernel.isDefEq E {} eqType expected with
              | .ok true =>
                match hs' : Lean.Kernel.isDefEq E {} actual s' with
                | .ok true =>
                  let adapted := mkApp4 (.const ``Eq.mpr [0]) s s' eqProof proof
                  match hka : Lean.Kernel.check E {} adapted with
                  | .error _ => return .error s!"conversion proof failed for {c}"
                  | .ok actual' =>
                    match hfa : Lean.Kernel.isDefEq E {} actual' s with
                    | .ok true =>
                      return .ok ⟨⟨m, proof, s, actual, s', eqProof, eqType, adapted, actual',
                        h, hp, hs, hk, hke, hte, hs', rfl, hka, hfa⟩⟩
                    | _ => return .error s!"converted proof has wrong type for {c}"
                | _ => return .error s!"wrong definition proof for {c}"
              | _ => return .error s!"wrong conversion type for {c}"
          match Lean.Kernel.isDefEq E {} actual s with
          | .ok true =>
            return ← accept s (mkApp2 (.const ``Eq.refl [1]) (.sort 0) s)
          | _ =>
            try
              let (s', eqProof) ← clean s
              -- Validate the branch inside `accept`, not merely the expression
              -- returned by the simplifier.
              let result ← accept s' eqProof
              return result
            catch ex =>
              return .error s!"cannot clean definition {c}: {← ex.toMessageData.toString}"

private def ForDecl (E : Environment) (T : Theory) (d : Decl) (mem : d ∈ T.decls) : Prop :=
  match d, mem with
  | .constDef .., h => CertifiedEquation E (.constant h)
  | .typeDef .., h => CertifiedEquation E (.absRep h) ∧ CertifiedEquation E (.repAbs h)
  | _, _ => True

private def checkDecl (E : Environment) (T : Theory) (d : Decl) (mem : d ∈ T.decls) :
    MetaM (Except String (PLift (ForDecl E T d mem))) :=
  match d, mem with
  | .constDef .., h => checkEquation E (.constant h)
  | .typeDef .., h => do
    match ← checkEquation E (.absRep h) with
    | .error e => return .error e
    | .ok a =>
      match ← checkEquation E (.repAbs h) with
      | .error e => return .error e
      | .ok b => return .ok ⟨a.down, b.down⟩
  | .newType .., _ | .newAxiom .., _ | .newConst .., _ => return .ok ⟨trivial⟩

/-- Check every declaration, reporting all failures rather than stopping at
    the first one. The proof is only built when every declaration succeeds. -/
def checkEach {m : Type → Type} [Monad m] {α : Type} (xs : List α)
    {P : ∀ x, x ∈ xs → Prop}
    (f : ∀ x h, m (Except String (PLift (P x h)))) :
    m (Except (List String) (PLift (∀ x h, P x h))) :=
  match xs with
  | [] => pure (.ok ⟨by simp⟩)
  | x :: xs =>
    f x (.head _) >>= fun ra =>
    match ra with
    | .error e =>
      checkEach xs (P := fun y h => P y (.tail _ h))
        (fun y h => f y (.tail _ h)) >>= fun rb =>
      pure <| match rb with
        | .ok _ => .error [e]
        | .error es => .error (e :: es)
    | .ok a =>
      checkEach xs (P := fun y h => P y (.tail _ h))
        (fun y h => f y (.tail _ h)) >>= fun rb =>
      pure <| match rb with
        | .ok b => .ok ⟨by
            intro y h
            rcases List.mem_cons.mp h with rfl | m
            · exact a.down
            · exact b.down y m⟩
        | .error es => .error es

def checkDictionary (E : Environment) (T : Theory) :
    MetaM (Except String (PLift (Dictionary E T))) := do
  let maps := mapExt.getState E
  if ht : T.decls.tyConsts.all (fun x => maps.types[x.1]?.isSome) then
    if hc : T.decls.tmConsts.all (fun x => x.1 == "=" || maps.consts[x.1]?.isSome) then
      match ← checkEach T.decls (P := ForDecl E T) (checkDecl E T) with
      | .error es => return .error ("dictionary failures:\n" ++ String.intercalate "\n" es)
      | .ok h =>
        return .ok ⟨by
          constructor
          · constructor
            · intro c k mem
              exact Option.isSome_iff_exists.mp (List.all_eq_true.mp ht (c,k) mem)
            · intro c σ ne mem
              have hit := List.all_eq_true.mp hc (c,σ) mem
              apply Option.isSome_iff_exists.mp
              simpa [ne, maps] using hit
          · intro p c φ e
            cases e with
            | constant mem => exact h.down _ mem
            | absRep mem => exact (show _ ∧ _ from h.down _ mem).1
            | repAbs mem => exact (show _ ∧ _ from h.down _ mem).2⟩
    else return .error "incomplete constant dictionary"
  else return .error "incomplete type dictionary"

end HOL.Export
