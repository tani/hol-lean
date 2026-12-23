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

-- A user can choose the former name of the axiom audit's scratch theorem.
run_meta withoutModifyingEnv do
  let r := Thm.refl Theory.initial (.var "x" .bool) .bool ⟨.var _ rfl,rfl⟩
  let store := fun k : String => if k == "testname" then some r else none
  exportThm (r.store "testname") store `HOL.Export._allTheorems
  unless (validated (← getEnv) r `HOL.Export._allTheorems).isSome do
    throwError "audit name collided with the exported theorem"

-- A phantom parameter must still be quantified. Also distinguish two
-- HOL variables with the same name whose source types erase to Nat.
run_meta withoutModifyingEnv do
  let .ok T := HOL.Kernel.newType .initial "phantom" 1 | throwError "invalid theory"
  let ph := fun a => Ty.app "phantom" [a]
  let x := fun a => Term.var "x" (ph a)
  let .ok base := HOL.Kernel.REFL T (x (.var "A")) | throwError "invalid term"
  unless T.decls.standard do throwError "nonstandard"
  mapType "phantom" (.lam `A (.sort 1)
    (.lam `i (.app (.const ``Nonempty [1]) (.bvar 0)) (.const ``Nat []) .instImplicit) .default)
  let store := fun s : String => if s == "leaf" then some base else none
  let preview ← nativeStatement base
  let r ← exportCertified (base.store "leaf") store `HOL.Tests.TotalExport.phantom
  unless preview == r.target do throwError "preview disagrees with export"
  unless r.target.isForall && r.target.bindingDomain! == .sort 1 do
    throwError "lost phantom parameter"
  let .ok sub := HOL.Kernel.INST_TYPE [(.bool,"A")] base | throwError "type substitution"
  let .ok eq := HOL.Kernel.REFL T (x (.fn .bool .bool)) | throwError "second term"
  let .ok both := HOL.Kernel.DEDUCT_ANTISYM_RULE sub eq | throwError "two variables"
  let .ok new := HOL.Kernel.INST [(.var "y" (ph .bool),"x",ph .bool)] both
    | throwError "term substitution"
  let _ ← exportCertified both store `HOL.Tests.TotalExport.distinct
  let _ ← exportCertified new store `HOL.Tests.TotalExport.onlyOne

-- A propositionally equal implementation of the HOL quantifier.
-- The defining equations check, but eta needs a corresponding axiom proof.
def altAll (A : Type) [Nonempty A] (P : A → Prop) : Prop := (∀ x, P x) ∧ True
theorem altAll_eq (A : Type) [Nonempty A] : altAll A = @All A := by
  funext P
  exact propext ⟨And.left,fun h => ⟨h,trivial⟩⟩
theorem altAll_def (A : Type) [Nonempty A] : altAll A = fun P => P = fun _ => True :=
  (altAll_eq A).trans (all_def A)
theorem alt_eta (A : Type) [Nonempty A] (B : Type) [Nonempty B] :
    altAll (A → B) (fun t => (fun x => t x) = t) := by
  rw [altAll_eq]
  exact eta_ax A B

run_meta withoutModifyingEnv do
  mapConst "!" (mkConst ``altAll) (some (mkConst ``altAll_def))
  let defn (T : Theory) (d : Decl) : MetaM Theory := do
    let .constDef c rhs := d | throwError "expected definition"
    let .ok (T,th) := HOL.Kernel.newBasicDefinition T (Term.mkEq (.var c rhs.typeOf) rhs)
      | throwError "definition"
    let some s := Statement.compile (← getMaps) th | throwError "compile equation"
    let some reg := (← getMaps).consts[c]? | throwError "unregistered"
    let some p := reg.proof? | throwError "missing proof"
    let .ok t := Lean.Kernel.check (← getEnv) {} p | throwError "kernel"
    unless Lean.Kernel.isDefEqGuarded (← getEnv) {} t s do throwError "certificate of {c} : {t} vs {s}"
    return T
  let T ← defn .initial HOL.Std.defT
  let T ← defn T HOL.Std.defAll
  let .ok (T,th) := HOL.Kernel.newAxiom T HOL.Std.etaAx | throwError "eta"
  unless T.decls.standard do throwError "not standard"
  let store := fun k : String => if k == "eta" then some th else none
  let n := `HOL.Tests.TotalExport.eta
  let some e := Statement.compile (← getMaps) th | throwError "no compilation"
  unless (← getMaps).axs.size ≥ 3 do throwError "expected the standard registrations"
  mustFail "unknown axiom" (exportThm (th.store "eta") store n)
  mapAxiom (mkConst ``alt_eta)
  unless Statement.compile (← getMaps) th == some e do throwError "statement changed"
  exportThm (th.store "eta") store n
  unless (Statement.validated (← getEnv) th n).isSome do throwError "not registered"

-- A legitimate definition from the kernel, one stored theorem, and the
-- standard Lean interpretation. The definition proof is a separate input.
run_meta do
  let .constDef c rhs := Std.defT | throwError "expected defT"
  let .ok (T,th) := HOL.Kernel.newBasicDefinition .initial
    (Term.mkEq (.var c rhs.typeOf) rhs) | throwError "invalid definition"
  unless T.decls.standard && (storedNames (linearize th.prf)).isEmpty do
    throwError "expected standard theory and a leaf"
  let store := fun k : String => if k == "truth_def" then some th else none
  let n := `HOL.Tests.TotalExport.truthDef
  let ref := th.store "truth_def"
  withoutModifyingEnv do
    mapConst "T" (mkConst ``True)
    let some before := compile (← getMaps) th | throwError "missing statement"
    mustFail "no proof of it was registered" (exportThm ref store n)
    mapConst "T" (mkConst ``True) (some (mkConst ``T_def))
    unless compile (← getMaps) th == some before do throwError "statement changed"
    let receipt ← exportCertified ref store n
    let _ := hol_export_correct (th := th) (key := "truth_def") receipt

-- The proof field can disagree with the certified sequent even with no
-- user declarations or stored references. The mismatch must be rejected.
run_meta do
  let r := Thm.refl Theory.initial (.var "x" .bool) .bool ⟨.var _ rfl,rfl⟩
  let q := Thm.assume Theory.initial (.var "q" .bool) ⟨.var _ rfl,rfl⟩
  let wrong := { r with prf := q.prf }
  mustFail "proof object proves" (exportThm wrong (fun _ => none) `HOL.Tests.TotalExport.mismatch)

-- Two stale entries force two restarts. Both branches reuse the same leaf.
run_meta do
  let leaf := Thm.refl Theory.initial (.var "x" .bool) .bool ⟨.var _ rfl,rfl⟩
  let .ok left := HOL.Kernel.TRANS (leaf.store "leaf") leaf | throwError "left"
  let .ok right := HOL.Kernel.TRANS leaf (leaf.store "leaf") | throwError "right"
  let .ok root := HOL.Kernel.TRANS (left.store "left") (right.store "right") | throwError "root"
  let store : String → Option Thm
    | "root" => some root
    | "left" => some left
    | "right" => some right
    | "leaf" => some leaf
    | _ => none
  withoutModifyingEnv do
    addEntry (.exported "root" ``True.intro)
    addEntry (.exported "leaf" `HOL.Tests.TotalExport.absent)
    let r ← exportCertified (root.store "root") store `HOL.Tests.TotalExport.diamond
    let _ := hol_export_correct (th := root) (key := "root") r
    for key in ["leaf","left","right","root"] do
      let some name := (← getMaps).exported[key]? | throwError "skipped {key}"
      unless name != ``True.intro && (← getEnv).contains name do throwError "stale {key}"

-- A chain longer than the former replayDepth parameter.
set_option maxHeartbeats 0 in
run_meta do
  let load : Schedule.Load := fun n => do
    let i ← n.toNat?
    if i = 0 then return #[]
    return #[{ prf := .stored (toString (i-1)), premises := [] }]
  let some (.ok order) := Schedule.plan load ["100001"] | throwError "schedule failed"
  unless order.length == 100002 && order.head?.map Prod.fst == some "0" do
    throwError "missing dependency"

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
  unless present flip [`a,`b,`c] a == a && present flip [`a,`b,`c,`d] a == b do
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
