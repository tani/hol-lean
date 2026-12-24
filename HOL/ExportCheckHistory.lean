import HOL.ExportHistory

namespace HOL.Export
open HOL.Kernel HOL.Term Schedule

/-- A checked sequent together with its source history. -/
structure Checked (T : Theory) (store : Store) (p : Prf) where
  hyps : List Term
  concl : Term
  history : History T store p hyps concl

private def premise (done : Array ((p : Prf) × Checked T store p))
    (indices : List Nat) (pos : Nat) (p : Prf) : Except String (Checked T store p) := do
  let some i := indices[pos]? | throw "missing premise"
  let some ⟨q, h⟩ := done[i]? | throw "invalid premise index"
  match withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) q p (fun _ => inferInstance) with
  | isTrue e => return e ▸ h
  | isFalse _ => throw "incorrect premise"

private def checkTySubst (T : Theory) (i : TySubst) : Except String { _u : Unit // T.decls.OkTySubst i } := do
  if h : i.all (fun p => T.wfTy p.1) = true then
    return ⟨(), fun p hp => by rw [← T.wfTy_eq]; exact List.all_eq_true.mp h p hp⟩
  else throw "invalid type substitution"

private def checkSubst (T : Theory) (θ : TmSubst) : Except String { _u : Unit // T.decls.OkSubst θ } := do
  let rec go : (xs : TmSubst) → Except String { _u : Unit // T.decls.OkSubst xs }
    | [] => .ok ⟨(), by simp [Decls.OkSubst]⟩
    | p :: ps => do
      let ⟨_, hp⟩ ← T.check p.1
      if ht : p.1.typeOf = p.2.2 then
        let ⟨_, hs⟩ ← go ps
        return ⟨(), by
          intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact ⟨hp.1, ht⟩
          · exact hs q hq⟩
      else throw "invalid term substitution"
  go θ

private def equation (T : Theory) (p : Prf) : Except String (Checked T store p) := do
  for d in T.decls.attach do
    match h : d.val, hp : p with
    | .constDef c rhs, .definition n =>
      if e : c = n then
        return ⟨[], mkEq (.const c rhs.typeOf) rhs, by
          cases e
          exact hp.symm ▸ .equation (.constant (h ▸ d.property))⟩
    | .typeDef n a b vs P x, .typeDefAbsRep m =>
      if e : n = m then
        return ⟨[], (Decl.typeDefAxioms n a b vs P)[0]'Nat.zero_lt_two, by
          cases e
          exact hp.symm ▸ .equation (.absRep (h ▸ d.property))⟩
    | .typeDef n a b vs P x, .typeDefRepAbs m =>
      if e : n = m then
        return ⟨[], (Decl.typeDefAxioms n a b vs P)[1]'Nat.one_lt_two, by
          cases e
          exact hp.symm ▸ .equation (.repAbs (h ▸ d.property))⟩
    | _, _ => pure ()
  throw "definition not found"

private def checkNode (T : Theory) (store : Store)
    (done : Array ((p : Prf) × Checked T store p)) (node : Node) : Except String (Checked T store node.prf) := do
  match p : node.prf with
  | .refl t =>
    let ⟨_, ht⟩ ← T.check t
    return p ▸ ⟨[], mkEq t t, .refl ht.1⟩
  | .assume t =>
    let ⟨_, ht⟩ ← T.check t
    if h : t.typeOf = .bool then return p ▸ ⟨[t], t, .assume ht.1 h⟩
    else throw "ASSUME"
  | .beta (.comb (.abs x ty t) (.var y ty')) =>
    if h : (y,ty') = (x,ty) then
      let ⟨_, hty⟩ ← T.checkType ty
      let ⟨_, ht⟩ ← T.check t
      return p ▸ ⟨[], mkEq (.comb (.abs x ty t) (.var x ty)) t, by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact .beta hty ht.1⟩
    else throw "BETA"
  | .beta _ => throw "BETA"
  | .trans a b =>
    let ha ← premise done node.premises 0 a
    let hb ← premise done node.premises 1 b
    match ha, hb with
    | ⟨Γ, .comb (.comb (.const "=" ty) s) t, h₁⟩,
      ⟨Δ, .comb (.comb (.const "=" ty') t') u, h₂⟩ =>
      if h : aconv t t' = true then
        return p ▸ ⟨termUnion Γ Δ, .comb (.comb (.const "=" ty) s) u, .trans h₁ h₂ (aconv_iff.mp h)⟩
      else throw "TRANS"
    | _, _ => throw "TRANS"
  | .mkComb a b =>
    let ha ← premise done node.premises 0 a
    let hb ← premise done node.premises 1 b
    match ha, hb with
    | ⟨Γ, .comb (.comb (.const "=" (.fn (.fn α β) γ)) f) g, h₁⟩,
      ⟨Δ, .comb (.comb (.const "=" (.fn α' δ)) x) y, h₂⟩ =>
      if h : α = α' then
        return p ▸ ⟨termUnion Γ Δ, .comb (.comb (eqConst β) (.comb f x)) (.comb g y), .mkComb h₁ (h ▸ h₂)⟩
      else throw "MK_COMB"
    | _, _ => throw "MK_COMB"
  | .abs x ty a =>
    let ⟨_, hty⟩ ← T.checkType ty
    let ha ← premise done node.premises 0 a
    match ha with
    | ⟨Γ, .comb (.comb (.const "=" (.fn α β)) l) r, h₁⟩ =>
      if h : Γ.any (vfreeIn (x,ty)) = false then
        return p ▸ ⟨Γ, .comb (.comb (eqConst (.fn ty α)) (.abs x ty l)) (.abs x ty r), .abs hty h₁ h⟩
      else throw "ABS"
    | _ => throw "ABS"
  | .eqMp a b =>
    let ha ← premise done node.premises 0 a
    let hb ← premise done node.premises 1 b
    match ha with
    | ⟨Γ, .comb (.comb (.const "=" ty) l) r, h₁⟩ =>
      if h : aconv l hb.concl = true then
        return p ▸ ⟨termUnion Γ hb.hyps, r, .eqMp h₁ hb.history (aconv_iff.mp h)⟩
      else throw "EQ_MP"
    | _ => throw "EQ_MP"
  | .deductAntisym a b =>
    let ha ← premise done node.premises 0 a
    let hb ← premise done node.premises 1 b
    return p ▸ ⟨termUnion (termRemove hb.concl ha.hyps) (termRemove ha.concl hb.hyps),
      .comb (.comb (eqConst .bool) ha.concl) hb.concl, .deduct ha.history hb.history⟩
  | .instType i a =>
    let ⟨_, hi⟩ ← checkTySubst T i
    let ha ← premise done node.premises 0 a
    match hg : (termImage (HOL.Kernel.inst i) ha.hyps).get? ha.hyps,
          hc : (HOL.Kernel.inst i ha.concl).get? ha.concl with
    | some Γ, some c => return p ▸ ⟨Γ, c, .instType hi ha.history hg hc⟩
    | _, _ => throw "INST_TYPE"
  | .inst θ a =>
    let ⟨_, hi⟩ ← checkSubst T θ
    let ha ← premise done node.premises 0 a
    match hg : (termImage (substU θ) ha.hyps).get? ha.hyps with
    | some Γ => return p ▸ ⟨Γ, (vsubst? θ ha.concl).getD ha.concl, .inst hi ha.history hg⟩
    | none => throw "INST"
  | .ax t =>
    if h : Decl.newAxiom t ∈ T.decls then return p ▸ ⟨[], t, .ax h⟩
    else throw "axiom not found"
  | .definition _ | .typeDefAbsRep _ | .typeDefRepAbs _ => equation T node.prf
  | .stored n =>
    match h : store n with
    | some th => return p ▸ ⟨th.hyps, th.concl, .stored h⟩
    | none => throw "stored theorem not found"

/-- Replay the proof DAG, checking each distinct node only once. -/
def checkHistory (T : Theory) (store : Store) (p : Prf) : Except String (Checked T store p) := do
  let nodes := linearize p
  let done ← nodes.foldlM (init := #[]) fun done node => do
    let h ← checkNode T store done node
    pure (done.push ⟨node.prf, h⟩)
  premise done [nodes.size - 1] 0 p

/-- Check that replay reproduces the exact theorem sequent. -/
def checkStored (T : Theory) (store : Store) (th : Thm) : Except String (PLift (History T store th.prf th.hyps th.concl)) := do
  let h ← checkHistory T store th.prf
  if e : h.hyps = th.hyps ∧ h.concl = th.concl then
    return ⟨e.1 ▸ e.2 ▸ h.history⟩
  else throw "history sequent mismatch"

end HOL.Export
