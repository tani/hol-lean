import HOL.Export.Total

namespace HOL.Tests.TotalExport
open Lean HOL.Export HOL.Export.Statement

private def mustFail (needle : String) (act : MetaM Unit) : MetaM Unit := do
  let err ← try
    act
    pure none
  catch ex => pure (some ex)
  let some ex := err | throwError "expected failure containing {needle}"
  let msg ← ex.toMessageData.toString
  unless msg.contains needle do throwError "unexpected failure {msg}"

-- Neither the false axiom nor a missing dependency may leave declarations behind.
run_meta do
  let noStore := fun _ : String => (none : Option Thm)
  let r := Thm.refl Theory.initial (.var "x" .bool) .bool ⟨.var _ rfl,rfl⟩
  let n := `HOL.Tests.TotalExport.recovered
  mustFail "unknown axiom" (exportThm Counterexample.universal noStore n)
  mustFail "no theorem is stored" (exportThm (r.store "missing") noStore n)
  let cyclic := fun k : String => some (r.store (if k == "a" then "b" else "a"))
  mustFail "depends on itself" (exportThm (r.store "a") cyclic n)
  for decl in [n,n ++ `raw,n ++ `correspondence] do
    if (← getEnv).contains decl then throwError "leaked {decl}"
  -- Replay with the original proof succeeds using the very same name.
  let result ← exportCertified r noStore n
  let _ := result.correct
  unless (validated (← getEnv) r n).isSome do throwError "recheck failed"

-- Arbitrary user callbacks can return a fresh reference at every lookup.
-- No cycle detector based on previously seen names can stop this example.
run_meta do
  let r := Thm.refl Theory.initial (.var "x" .bool) .bool ⟨.var _ rfl,rfl⟩
  let chain := fun k : String => some (r.store (k ++ "x"))
  let run := fun act => runTrans Theory.initial chain (fun _ => none) `limits act
  mustFail "traversal limit" (run (Replay.trStored 5 "x"))
  mustFail "recursion limit" (run (discard <| Replay.trPrf 0 r.prf))

-- Equal hashes are insufficient, including for stored references.
run_meta do
  let p := Prf.stored "left"
  let q := Prf.stored "right"
  let idx : Index := (∅ : Index).insert 7 [(p,3), (q,5)]
  unless indexOf? idx (.mk 7 p []) == some 3 &&
         indexOf? idx (.mk 7 q []) == some 5 &&
         indexOf? idx (.mk 7 (.stored "missing") []) == none do
    throwError "graph collision"

-- A non-normalizing presentation function is stopped by the finite bound.
run_meta do
  let a := mkConst ``True
  let b := mkConst ``False
  let flip := fun e : Expr => if e == a then b else a
  unless unfoldRounds flip 4 a == a && unfoldRounds flip 5 a == b do
    throwError "presentation budget"


private theorem bool_template {T : Theory} {maps : Maps} {c : String}
    (hc : (c, Ty.bool) ∈ T.decls.tmConsts) (ne : c ≠ "=")
    {m : HOL.Export.ConstMap} (hm : maps.consts[c]? = some m) :
    constant ⟨T,maps⟩ [] c .bool = some (applyTemplate m.value #[]) := by
  obtain ⟨i,hi⟩ := matchConst_complete (T := T) hc []
  change (T.matchConst c .bool).toOption = some i at hi
  simp [constant, ne, hm, (T.consts_spec _ _).mpr hc, hi, sortedVars, Ty.vars, tys, args]
  rfl

/-- Even for a standard theory, total symbol coverage does not imply that
    every possible registration is a faithful interpretation. Give F exactly
    the template of T. No interpretation of the resulting Lean expression as
    a single proposition realizes both readings. -/
theorem collapsed_boolean {T : Theory} {maps : Maps}
    (cov : Covers ⟨T,maps⟩) (std : T.decls.standard = true)
    (ht : Std.defT ∈ T.decls) (hall : Std.defAll ∈ T.decls) (hf : Std.defF ∈ T.decls) :
    ∃ (bad : Maps) (M : Interp) (e : Lean.Expr), Covers ⟨T,bad⟩ ∧ Model T.decls M ∧
      constant ⟨T,bad⟩ [] "T" .bool = some e ∧
      constant ⟨T,bad⟩ [] "F" .bool = some e ∧
      ∀ δ, M.const "T" .bool δ ≠ M.const "F" .bool δ := by
  have t : ("T",Ty.bool) ∈ T.decls.tmConsts :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,ht,.head _⟩)
  have f : ("F",Ty.bool) ∈ T.decls.tmConsts :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,hf,.head _⟩)
  obtain ⟨m,hm⟩ := cov.consts "T" _ (by decide) t
  change maps.consts["T"]? = some m at hm
  let bad := { maps with consts := maps.consts.insert "F" m }
  have hb : Covers ⟨T,bad⟩ := by
    refine ⟨cov.types, ?_⟩
    intro c σ ne mem
    by_cases he : c = "F"
    · subst c; exact ⟨m, by simp [bad]⟩
    obtain ⟨m',hm'⟩ := cov.consts c σ ne mem
    exact ⟨m',by simpa [bad, _root_.Std.HashMap.getElem?_insert, Ne.symm he] using hm'⟩
  obtain ⟨M,hM⟩ := standard_has_model T.wf std
  refine ⟨bad,M,applyTemplate m.value #[],hb,hM,
    bool_template t (by decide) (by simp [bad, _root_.Std.HashMap.getElem?_insert, hm]),
    bool_template f (by decide) (by simp [bad]), ?_⟩
  intro δ
  rw [hM.val_T ht δ,hM.val_F ht hall hf δ]
  simp


end HOL.Tests.TotalExport

/-- info: 'HOL.Tests.TotalExport.collapsed_boolean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Tests.TotalExport.collapsed_boolean
