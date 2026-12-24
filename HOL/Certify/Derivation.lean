import HOL.Certify.Rules
import HOL.Export.Export
/-
Proofs in Lean that a theorem of HOL is derivable.

A value of type `Thm` is the result of running compiled code.  `certify` turns its proof object
into a proof of `Derives`, which the kernel of Lean checks: every step, every side condition, and
that the theory is well formed.  Nothing here is trusted; a mistake in this file, in the compiled
code or in a proof object makes the kernel reject the result.

The theory of the first `k` declarations is a constant for each `k`.  A theorem is derived in the
smallest one that has the constants and types its proof mentions, and used in larger ones by
monotonicity.  So the witness of a type definition is derived before the theory that contains
the type is shown to be well formed.
-/
namespace HOL.Certify
open Lean Meta
open HOL.Export HOL.Kernel
open _root_.Std (HashMap)

deriving instance Hashable for HOL.Ty
deriving instance Hashable for HOL.Term
deriving instance Hashable for HOL.Decl

/-- The constants made so far for theories, their well-formedness and stored theorems, by a key
that contains a hash of what the constant is about.  The kernel checks each use, so a collision
can only cause a failure. -/
initialize certExt : SimplePersistentEnvExtension (String × Name) (HashMap String Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (k, n) => m.insert k n
    addImportedFn := fun ess => ess.foldl (fun m es => es.foldl (fun m (k, n) => m.insert k n) m) {}
  }

/-- The number of lemmas made in this module, for their names. -/
initialize counterExt : EnvExtension Nat ← registerEnvExtension (pure 0)

/-! ### The theory -/

structure Context where
  stored : String → Option Thm
  /-- oldest first -/
  decls : Array Decl
  /-- a hash of the first `k` declarations -/
  hashes : Array UInt64
  /-- the numbers of the declarations of type constructors and of constants -/
  types : HashMap String Nat
  consts : HashMap String (Nat × HOL.Ty)

def mkContext (T : Theory) (stored : String → Option Thm) : Context := Id.run do
  let decls := T.decls.toArray.reverse
  let mut hashes := #[7]
  let mut types := {}
  let mut consts := {}
  for d in decls, k in [0:decls.size] do
    hashes := hashes.push (mixHash hashes[k]! (hash d))
    for (c, _) in d.tyConsts do types := types.insert c k
    for (c, σ) in d.tmConsts do consts := consts.insert c (k, σ)
  return { stored, decls, hashes, types, consts }

structure State where
  tys : HashMap HOL.Ty Expr := {}
  tms : HashMap HOL.Term Expr := {}
  /-- proofs that a type or term is well formed in the theory of the first `k` declarations -/
  wfTys : HashMap (Nat × HOL.Ty) Expr := {}
  wts : HashMap (Nat × HOL.Term) Expr := {}
  /-- lemmas that are not kept for later commands -/
  lemmas : HashMap String Expr := {}
  /-- derivations of stored theorems, and the number of declarations they need -/
  thms : HashMap String (Nat × Expr) := {}
  /-- the stored theorems whose derivations are being made -/
  pending : List String := []

abbrev CertM := ReaderT Context <| StateRefT State MetaM

/-! ### Expressions -/

private def tyE : Expr := .const ``HOL.Ty []
private def tmE : Expr := .const ``HOL.Term []
private def strE : Expr := .const ``String []
private def boolE : Expr := .const ``Bool []
private def trueE : Expr := .const ``Bool.true []
private def declE : Expr := .const ``Decl []
private def tmsE : Expr := .app (.const ``List [0]) tmE
private def varE : Expr := mkApp2 (.const ``Prod [0, 0]) strE tyE

private def listE (α : Expr) (l : List Expr) : Expr :=
  l.foldr (mkApp3 (.const ``List.cons [0]) α) (.app (.const ``List.nil [0]) α)
private def pairE (α β a b : Expr) : Expr := mkApp4 (.const ``Prod.mk [0, 0]) α β a b
private def rflE (α a : Expr) : Expr := mkApp2 (.const ``Eq.refl [1]) α a
private def eqE (α a b : Expr) : Expr := mkApp3 (.const ``Eq [1]) α a b
private def someE (α a : Expr) : Expr := mkApp2 (.const ``Option.some [0]) α a
private def optE (α : Expr) : Expr := .app (.const ``Option [0]) α
/-- the proof of `b = true` by evaluation -/
private def evalE : Expr := rflE boolE trueE

partial def quoteTy (a : HOL.Ty) : CertM Expr := do
  if let some e := (← get).tys[a]? then return e
  let e ← match a with
    | .var v => pure <| .app (.const ``Ty.var []) (toExpr v)
    | .bool => pure <| .const ``Ty.bool []
    | .fn a b => return ← save (mkApp2 (.const ``Ty.fn []) (← quoteTy a) (← quoteTy b))
    | .app c l => do
      pure <| mkApp2 (.const ``Ty.app []) (toExpr c) (listE tyE (← l.mapM quoteTy))
  save e
where
  save (e : Expr) : CertM Expr := do
    modify fun s => { s with tys := s.tys.insert a e }
    return e

partial def quoteTm (t : HOL.Term) : CertM Expr := do
  if let some e := (← get).tms[t]? then return e
  let e ← match t with
    | .var x a => return mkApp2 (.const ``Term.var []) (toExpr x) (← quoteTy a)
    | .const c a => return mkApp2 (.const ``Term.const []) (toExpr c) (← quoteTy a)
    | .comb s t => do pure <| mkApp2 (.const ``Term.comb []) (← quoteTm s) (← quoteTm t)
    | .abs x a t => do
      pure <| mkApp3 (.const ``Term.abs []) (toExpr x) (← quoteTy a) (← quoteTm t)
  modify fun s => { s with tms := s.tms.insert t e }
  return e

def quoteTms (l : List HOL.Term) : CertM Expr := return listE tmE (← l.mapM quoteTm)

def quoteTySubst (i : TySubst) : CertM Expr :=
  return listE (mkApp2 (.const ``Prod [0, 0]) tyE strE)
    (← i.mapM fun (a, v) => return pairE tyE strE (← quoteTy a) (toExpr v))

def quoteSubst (θ : TmSubst) : CertM Expr :=
  return listE (mkApp2 (.const ``Prod [0, 0]) tmE varE) (← θ.mapM fun (t, (x, a)) =>
    return pairE tmE varE (← quoteTm t) (pairE strE tyE (toExpr x) (← quoteTy a)))

def quoteDecl : Decl → CertM Expr
  | .newType n k => return mkApp2 (.const ``Decl.newType []) (toExpr n) (toExpr k)
  | .newConst c a => return mkApp2 (.const ``Decl.newConst []) (toExpr c) (← quoteTy a)
  | .newAxiom φ => return .app (.const ``Decl.newAxiom []) (← quoteTm φ)
  | .constDef c r => return mkApp2 (.const ``Decl.constDef []) (toExpr c) (← quoteTm r)
  | .typeDef n a b vs P x =>
    return mkAppN (.const ``Decl.typeDef [])
      #[toExpr n, toExpr a, toExpr b, toExpr vs, ← quoteTm P, ← quoteTm x]

/-! ### Declarations in Lean -/

/-- Add a declaration, waiting for the kernel. -/
private def declare (d : Declaration) : MetaM Unit :=
  withOptions (Elab.async.set · false) <| addDecl d

/-- The names are private, so modules that certify the same theorem can be imported together. -/
private def auxName (kind : Name) : MetaM Name := do
  let env ← getEnv
  let n := counterExt.getState env
  modifyEnv (counterExt.setState · (n + 1))
  return mkPrivateName env (.num (`HOL.Certified ++ kind) n)

private def addLemma (kind : Name) (type value : Expr) : CertM Expr := do
  let name ← auxName kind
  let (type, value) := ShareCommon.shareCommon' (type, value)
  declare <| .thmDecl { name, levelParams := [], type, value }
  return .const name []

/-- A lemma used several times in this command. -/
private def cached (key : String) (make : CertM Expr) : CertM Expr := do
  if let some e := (← get).lemmas[key]? then return e
  let e ← make
  modify fun s => { s with lemmas := s.lemmas.insert key e }
  return e

/-- A constant that later commands use too. -/
private def kept (key : String) (make : CertM Expr) : CertM Expr := do
  if let some n := (certExt.getState (← getEnv))[key]? then return .const n []
  let e ← make
  modifyEnv (certExt.addEntry · (key, e.constName!))
  return e

/-- A proof of a decidable proposition by evaluation. -/
private def decideE (p : Expr) : MetaM Expr := do
  return mkApp3 (.const ``of_decide_eq_true []) p
    (← synthInstance (.app (.const ``Decidable []) p)) evalE

/-- The theory of the first `k` declarations. -/
def theoryE (k : Nat) : CertM Expr := do
  let some h := (← read).hashes[k]? | throwError "hol certify: there are only {(← read).decls.size} declarations"
  kept s!"theory {k} {h}" do
    let value ← match k with
      | 0 => pure <| listE declE []
      | k + 1 => do
        pure <| mkApp3 (.const ``List.cons [0]) declE (← quoteDecl (← read).decls[k]!) (← theoryE k)
    let name ← auxName `theory
    declare <| .defnDecl {
      name, levelParams := [], type := .const ``Decls [], value, hints := .abbrev, safety := .safe }
    return .const name []

/-- The theory of the first `j` declarations is a part of that of the first `k`. -/
private def suffixE (j k : Nat) : CertM Expr := cached s!"suffix {j} {k}" do
  let (T, T') := (← theoryE j, ← theoryE k)
  addLemma `suffix (mkApp3 (.const ``List.IsSuffix [0]) declE T T')
    (mkApp3 (.const ``List.drop_suffix [0]) declE (mkRawNatLit (k - j)) T')

/-- From a proof about the first `j` declarations one about the first `k`, by `thm`, whose
arguments are the theories, the inclusion, `args` and the proof. -/
private def lift (thm : Name) (j k : Nat) (args : Array Expr) (e : Expr) : CertM Expr := do
  if j == k then return e
  if j > k then throwError "hol certify: a declaration is used before it is made"
  return .app (mkAppN (.const thm []) (#[← theoryE j, ← theoryE k, ← suffixE j k] ++ args)) e

/-! ### Well-formed types and terms -/

private def memE (α a l : Expr) : MetaM Expr := mkAppM ``Membership.mem #[l, a] >>= fun e => do
  unless ← isDefEq (← inferType a) α do throwError "hol certify: internal error"
  return e

/-- `(c, n) ∈ tyConsts` for the first `k` declarations -/
private def tyConstE (k : Nat) (c : String) (n : Nat) : CertM Expr := do
  let some j := (← read).types[c]? | throwError "hol certify: undeclared type {c}"
  let α := mkApp2 (.const ``Prod [0, 0]) strE (.const ``Nat [])
  let p := pairE strE (.const ``Nat []) (toExpr c) (toExpr n)
  let e ← cached s!"type {c} {n}" do
    let d ← quoteDecl (← read).decls[j]!
    addLemma `type (← memE α p (.app (.const ``Decls.tyConsts []) (← theoryE (j + 1))))
      (mkApp4 (.const ``tyConst_mem []) (← theoryE j) d p
        (← decideE (← memE α p (.app (.const ``Decl.tyConsts []) d))))
  lift ``HOL.Decls.tyConsts_mono (j + 1) k #[p] e

mutual
/-- `wfTy a = true` for the first `k` declarations -/
partial def wfTyE (k : Nat) (a : HOL.Ty) : CertM Expr := do
  if let some e := (← get).wfTys[(k, a)]? then return e
  let T ← theoryE k
  let e ← match a with
    | .var _ | .bool => pure evalE
    | .fn a b => do
      pure <| mkApp5 (.const ``wfTy_fn' []) T (← quoteTy a) (← quoteTy b) (← wfTyE k a) (← wfTyE k b)
    | .app c l => do
      let n := toExpr l.length
      let e := mkAppN (.const ``wfTy_app []) #[T, toExpr c, listE tyE (← l.mapM quoteTy), n,
        rflE (.const ``Nat []) n, ← tyConstE k c l.length, ← wfTysE k l]
      pure e
  modify fun s => { s with wfTys := s.wfTys.insert (k, a) e }
  return e
partial def wfTysE (k : Nat) : List HOL.Ty → CertM Expr
  | [] => return .app (.const ``wfTyList_nil []) (← theoryE k)
  | a :: l => do
    return mkApp5 (.const ``wfTyList_cons []) (← theoryE k) (← quoteTy a)
      (listE tyE (← l.mapM quoteTy)) (← wfTyE k a) (← wfTysE k l)
end

/-- `(c, σ) ∈ tmConsts`, where `σ` is the generic type of `c` -/
private def tmConstE (k : Nat) (c : String) : CertM (HOL.Ty × Expr) := do
  if c == "=" then
    return (.fn (.var "A") (.fn (.var "A") .bool), .app (.const ``eq_mem []) (← theoryE k))
  let some (j, σ) := (← read).consts[c]? | throwError "hol certify: undeclared constant {c}"
  let p := pairE strE tyE (toExpr c) (← quoteTy σ)
  let e ← cached s!"const {c}" do
    let d ← quoteDecl (← read).decls[j]!
    addLemma `const (← memE varE p (.app (.const ``Decls.tmConsts []) (← theoryE (j + 1))))
      (mkApp4 (.const ``tmConst_mem []) (← theoryE j) d p
        (← decideE (← memE varE p (.app (.const ``Decl.tmConsts []) d))))
  return (σ, ← lift ``HOL.Decls.tmConsts_mono (j + 1) k #[p] e)

/-- `WT t` for the first `k` declarations -/
partial def wtE (k : Nat) (t : HOL.Term) : CertM Expr := do
  if let some e := (← get).wts[(k, t)]? then return e
  let T ← theoryE k
  let e ← match t with
    | .var x a => do
      pure <| mkApp4 (.const ``Decls.WT.var []) T (toExpr x) (← quoteTy a) (← wfTyE k a)
    | .const c a => do
      let (σ, h) ← tmConstE k c
      let some i := tyMatch σ a [] | throwError "hol certify: the constant {c} has a wrong type"
      let a' ← quoteTy a
      pure <| mkAppN (.const ``wt_const [])
        #[T, toExpr c, ← quoteTy σ, a', ← quoteTySubst i, h, rflE tyE a', ← wfTyE k a]
    | .comb s u => do
      let .fn a b := s.typeOf | throwError "hol certify: ill-typed application"
      let a' ← quoteTy a
      pure <| mkAppN (.const ``Decls.WT.comb []) #[T, ← quoteTm s, ← quoteTm u, a', ← quoteTy b,
        ← wtE k s, ← wtE k u, rflE tyE (← quoteTy s.typeOf), rflE tyE a']
    | .abs x a u => do
      pure <| mkAppN (.const ``Decls.WT.abs [])
        #[T, toExpr x, ← quoteTy a, ← quoteTm u, ← wfTyE k a, ← wtE k u]
  modify fun s => { s with wts := s.wts.insert (k, t) e }
  return e

/-! ### The number of declarations a proof needs -/

private partial def tyLevel (ctx : Context) : HOL.Ty → Nat
  | .var _ | .bool => 0
  | .fn a b => max (tyLevel ctx a) (tyLevel ctx b)
  | .app c l => l.foldl (fun n a => max n (tyLevel ctx a)) ((ctx.types[c]?.map (· + 1)).getD 0)

private partial def tmLevel (ctx : Context) : HOL.Term → Nat
  | .var _ a => tyLevel ctx a
  | .const c a => max ((ctx.consts[c]?.map (·.1 + 1)).getD 0) (tyLevel ctx a)
  | .comb s t => max (tmLevel ctx s) (tmLevel ctx t)
  | .abs _ a t => max (tyLevel ctx a) (tmLevel ctx t)

/-- The number of the declaration that a proof object without premises refers to. -/
private def declIndex (ctx : Context) (p : Prf) : Option Nat :=
  match p with
  | .ax φ => ctx.decls.findIdx? (· == .newAxiom φ)
  | .definition c => ctx.consts[c]?.map (·.1)
  | .typeDefAbsRep n | .typeDefRepAbs n => ctx.types[n]?
  | _ => none

private def prfLevel (ctx : Context) (p : Prf) : Nat :=
  match p with
  | .refl t | .beta t | .assume t => tmLevel ctx t
  | .abs _ a _ => tyLevel ctx a
  | .instType i _ => i.foldl (fun n (a, _) => max n (tyLevel ctx a)) 0
  | .inst θ _ => θ.foldl (fun n (t, _) => max n (tmLevel ctx t)) 0
  | p => ((declIndex ctx p).map (· + 1)).getD 0

/-! ### Derivations -/

/-- A sequent with its derivation.  `depth` bounds the nesting of the expression. -/
private structure Step where
  hyps : List HOL.Term
  concl : HOL.Term
  proof : Expr
  depth : Nat
  deriving Inhabited

/-- Deeper derivations are divided into lemmas, as the kernel is recursive. -/
private def maxDepth : Nat := 256

private def derivesE (T : Expr) (hyps : List HOL.Term) (concl : HOL.Term) : CertM Expr :=
  return mkApp3 (.const ``Decls.Derives []) T (← quoteTms hyps) (← quoteTm concl)

private def alphaE (s t : HOL.Term) : CertM Expr := do
  if s == t then return .app (.const ``HOL.Term.Alpha.refl []) (← quoteTm s)
  return mkApp3 (.const ``alpha []) (← quoteTm s) (← quoteTm t) evalE

private def destEq : HOL.Term → CertM (HOL.Ty × HOL.Term × HOL.Term)
  | .comb (.comb (.const "=" a) l) r => return (a, l, r)
  | _ => throwError "hol certify: an equation was expected"

/-- One step in the theory `T` of the first `k` declarations, which `wf` shows to be well formed.
The sequents are computed as in the kernel of HOL. -/
private def step (k : Nat) (T wf : Expr) (thm : String → CertM (Nat × Expr)) (prems : List Step) :
    Prf → CertM (List HOL.Term × HOL.Term × Expr)
  | .refl t => do
    let a ← quoteTy t.typeOf
    return ([], HOL.Term.mkEq t t,
      mkApp5 (.const ``refl []) T (← quoteTm t) a (← wtE k t) (rflE tyE a))
  | .assume t =>
    return ([t], t, mkApp4 (.const ``assume []) T (← quoteTm t) (← wtE k t)
      (rflE tyE (.const ``Ty.bool [])))
  | .beta (.comb (.abs x a t) v) => do
    let b ← quoteTy t.typeOf
    return ([], HOL.Term.mkEq (.comb (.abs x a t) v) t, mkAppN (.const ``beta [])
      #[T, toExpr x, ← quoteTy a, b, ← quoteTm t, ← wfTyE k a, ← wtE k t, rflE tyE b])
  | .trans .. => do
    let [p, q] := prems | throwError "hol certify: missing premise"
    let (a, s, t) ← destEq p.concl
    let (b, t', u) ← destEq q.concl
    let hyps := termUnion p.hyps q.hyps
    let Θ ← quoteTms hyps
    return (hyps, .comb (.comb (.const "=" a) s) u, mkAppN (.const ``trans [])
      #[T, ← quoteTms p.hyps, ← quoteTms q.hyps, Θ, wf, ← quoteTy a, ← quoteTy b, ← quoteTm s,
        ← quoteTm t, ← quoteTm t', ← quoteTm u, p.proof, q.proof, ← alphaE t t', rflE tmsE Θ])
  | .mkComb .. => do
    let [p, q] := prems | throwError "hol certify: missing premise"
    let (.fn (.fn a b) c, f, g) ← destEq p.concl | throwError "hol certify: MK_COMB"
    let (.fn _ d, x, y) ← destEq q.concl | throwError "hol certify: MK_COMB"
    let hyps := termUnion p.hyps q.hyps
    let Θ ← quoteTms hyps
    return (hyps, .comb (.comb (HOL.Term.eqConst b) (.comb f x)) (.comb g y), mkAppN (.const ``mkComb [])
      #[T, ← quoteTms p.hyps, ← quoteTms q.hyps, Θ, wf, ← quoteTy a, ← quoteTy b, ← quoteTy c,
        ← quoteTy d, ← quoteTm f, ← quoteTm g, ← quoteTm x, ← quoteTm y, p.proof, q.proof,
        rflE tmsE Θ])
  | .abs x ty _ => do
    let [p] := prems | throwError "hol certify: missing premise"
    let (.fn a c, l, r) ← destEq p.concl | throwError "hol certify: ABS"
    return (p.hyps, .comb (.comb (HOL.Term.eqConst (.fn ty a)) (.abs x ty l)) (.abs x ty r),
      mkAppN (.const ``abs []) #[T, ← quoteTms p.hyps, wf, toExpr x, ← quoteTy ty, ← quoteTy a,
        ← quoteTy c, ← quoteTm l, ← quoteTm r, ← wfTyE k ty, p.proof,
        rflE boolE (.const ``Bool.false [])])
  | .eqMp .. => do
    let [p, q] := prems | throwError "hol certify: missing premise"
    let (a, l, r) ← destEq p.concl
    let hyps := termUnion p.hyps q.hyps
    let Θ ← quoteTms hyps
    return (hyps, r, mkAppN (.const ``eqMp [])
      #[T, ← quoteTms p.hyps, ← quoteTms q.hyps, Θ, wf, ← quoteTy a, ← quoteTm l, ← quoteTm r,
        ← quoteTm q.concl, p.proof, q.proof, ← alphaE l q.concl, rflE tmsE Θ])
  | .deductAntisym .. => do
    let [p, q] := prems | throwError "hol certify: missing premise"
    let hyps := termUnion (termRemove q.concl p.hyps) (termRemove p.concl q.hyps)
    let Θ ← quoteTms hyps
    return (hyps, .comb (.comb (HOL.Term.eqConst .bool) p.concl) q.concl, mkAppN (.const ``deduct [])
      #[T, ← quoteTms p.hyps, ← quoteTms q.hyps, Θ, wf, ← quoteTm p.concl, ← quoteTm q.concl,
        p.proof, q.proof, rflE tmsE Θ])
  | .instType i _ => do
    let [p] := prems | throwError "hol certify: missing premise"
    let some hyps := (termImage (HOL.Kernel.inst i) p.hyps).get? p.hyps
      | throwError "hol certify: INST_TYPE"
    let some r := (HOL.Kernel.inst i p.concl).get? p.concl | throwError "hol certify: INST_TYPE"
    let (_, ok) ← i.foldrM (init := (([] : TySubst), .app (.const ``okTySubst_nil []) T))
      fun (a, v) (i, e) => do
        return ((a, v) :: i, mkAppN (.const ``okTySubst_cons [])
          #[T, ← quoteTy a, toExpr v, ← quoteTySubst i, ← wfTyE k a, e])
    let (Δ, r') := (← quoteTms hyps, ← quoteTm r)
    return (hyps, r, mkAppN (.const ``instType [])
      #[T, ← quoteTms p.hyps, Δ, wf, ← quoteTySubst i, ← quoteTm p.concl, r', ok, p.proof,
        rflE (optE tmsE) (someE tmsE Δ), rflE (optE tmE) (someE tmE r')])
  | .inst θ _ => do
    let [p] := prems | throwError "hol certify: missing premise"
    let some hyps := (termImage (substU θ) p.hyps).get? p.hyps | throwError "hol certify: INST"
    let r := (vsubst? θ p.concl).getD p.concl
    let (_, ok) ← θ.foldrM (init := (([] : TmSubst), .app (.const ``okSubst_nil []) T))
      fun (t, (x, a)) (θ, e) => do
        let a' ← quoteTy a
        return ((t, (x, a)) :: θ, mkAppN (.const ``okSubst_cons [])
          #[T, ← quoteTm t, toExpr x, a', ← quoteSubst θ, ← wtE k t, rflE tyE a', e])
    let (Δ, r') := (← quoteTms hyps, ← quoteTm r)
    return (hyps, r, mkAppN (.const ``inst [])
      #[T, ← quoteTms p.hyps, Δ, wf, ← quoteSubst θ, ← quoteTm p.concl, r', ok, p.proof,
        rflE (optE tmsE) (someE tmsE Δ), rflE tmE r'])
  | .stored n => do
    let some th := (← read).stored n | throwError "hol certify: there is no theorem {n}"
    let (j, e) ← thm n
    return (th.hyps, th.concl,
      ← lift ``Decls.Derives.mono j k #[← quoteTms th.hyps, ← quoteTm th.concl] e)
  | p => do
    let ctx ← read
    let some j := declIndex ctx p | throwError "hol certify: unknown axiom or definition"
    let d := ctx.decls[j]!
    let (φ, thm, args) ← match p, d.axioms with
      | .typeDefRepAbs _, ψ :: φ :: l => pure (φ, ``axiom₁, #[← quoteTm φ, ← quoteTm ψ, ← quoteTms l])
      | _, φ :: l => pure (φ, ``axiom₀, #[← quoteTm φ, ← quoteTms l])
      | _, _ => throwError "hol certify: unknown axiom or definition"
    let e := mkAppN (.const thm []) (#[← theoryE j, ← quoteDecl d] ++ args ++
      #[rflE tmsE (← quoteTms d.axioms)])
    return ([], φ, ← lift ``Decls.Derives.mono (j + 1) k #[← quoteTms [], ← quoteTm φ] e)

mutual
/-- `Wf` of the first `k` declarations.  A type definition needs a derivation of `⊢ P x` from
the declarations before it: `new_basic_type_definition` has stored this theorem. -/
partial def wfE (k : Nat) : CertM Expr := do
  -- in this order, the recursion below is not deep
  for i in [0:k] do discard <| wfOne i
  wfOne k

private partial def wfOne (k : Nat) : CertM Expr := do
  kept s!"wf {k} {(← read).hashes[k]!}" do
    let value ← match k with
      | 0 => pure (.const ``Decls.Wf.nil [])
      | k + 1 => do
        let T ← theoryE k
        let wf ← wfOne k
        let fresh (sel : Name) (β : Expr) (c : String) : CertM Expr := do
          let l := mkApp4 (.const ``List.map [0, 0]) (mkApp2 (.const ``Prod [0, 0]) strE β) strE
            (mkApp2 (.const ``Prod.fst [0, 0]) strE β) (.app (.const sel []) T)
          decideE (mkNot (← mkAppM ``Membership.mem #[l, toExpr c]))
        let freshTy := fresh ``Decls.tyConsts (.const ``Nat [])
        let freshTm := fresh ``Decls.tmConsts tyE
        let ne (a b : String) : CertM Expr := do decideE (← mkAppM ``Ne #[toExpr a, toExpr b])
        match (← read).decls[k]! with
        | .newType n a =>
          pure <| mkAppN (.const ``wf_newType [])
            #[T, toExpr n, toExpr a, wf, ← ne n "bool", ← ne n "fun", ← freshTy n]
        | .newConst c a =>
          pure <| mkAppN (.const ``wf_newConst [])
            #[T, toExpr c, ← quoteTy a, wf, ← wfTyE k a, ← freshTm c]
        | .newAxiom φ =>
          pure <| mkAppN (.const ``wf_newAxiom [])
            #[T, ← quoteTm φ, wf, ← wtE k φ, rflE tyE (.const ``Ty.bool [])]
        | .constDef c r =>
          pure <| mkAppN (.const ``wf_constDef [])
            #[T, toExpr c, ← quoteTm r, wf, ← wtE k r, ← freshTm c, evalE, evalE]
        | .typeDef n a b vs P x => do
          let name := tyWitnessName n
          let some th := (← read).stored name
            | throwError "hol certify: the theorem from which the type {n} was defined is not stored"
          let (j, e) ← thmE name
          let d ← lift ``Decls.Derives.mono j k #[← quoteTms th.hyps, ← quoteTm th.concl] e
          pure <| mkAppN (.const ``wf_typeDef [])
            #[T, toExpr n, toExpr a, toExpr b, toExpr vs, ← quoteTm P, ← quoteTm x, wf,
              ← ne n "bool", ← ne n "fun", ← freshTy n, ← freshTm a, ← freshTm b, ← ne a b, evalE,
              ← decideE (← mkAppM ``List.Nodup #[toExpr vs]), evalE, d]
    addLemma `wf (.app (.const ``Decls.Wf []) (← theoryE k)) value

/-- The number of declarations that the stored theorem `name` needs, and a derivation of it. -/
partial def thmE (name : String) : CertM (Nat × Expr) := do
  if let some r := (← get).thms[name]? then return r
  let ctx ← read
  let some th := ctx.stored name | throwError "hol certify: there is no theorem {name}"
  let pending := (← get).pending
  if pending.contains name then throwError "hol certify: the proof of {name} uses {name}"
  modify fun s => { s with pending := name :: pending }
  let nodes := linearize th.prf
  let mut k := th.hyps.foldl (fun k t => max k (tmLevel ctx t)) (tmLevel ctx th.concl)
  for n in nodes do
    k := max k (prfLevel ctx n.prf)
    if let .stored m := n.prf then k := max k (← thmE m).1
  let level := k
  let e ← kept s!"theorem {name} {level} {ctx.hashes[level]!} {hash (th.hyps, th.concl)}" do
    let T ← theoryE level
    let wf ← wfE level
    let mut steps : Array Step := #[]
    for n in nodes do
      let prems := n.premises.map (steps[·]!)
      let (hyps, concl, proof) ← step level T wf thmE prems n.prf
      let depth := prems.foldl (fun d p => max d p.depth) 0 + 1
      if depth < maxDepth then
        steps := steps.push { hyps, concl, proof, depth }
      else
        let proof ← addLemma `step (← derivesE T hyps concl) proof
        steps := steps.push { hyps, concl, proof, depth := 0 }
    let some last := steps.back? | throwError "hol certify: empty proof"
    -- the statement is that of the theorem, not the one computed from the proof
    addLemma `derivation (← derivesE T th.hyps th.concl) last.proof
  modify fun s => { s with thms := s.thms.insert name (level, e), pending }
  return (level, e)
end

/-- Run `go` without limits.  After a failure nothing is left behind. -/
private def run (T : Theory) (stored : String → Option Thm) (go : CertM Unit) : MetaM Unit :=
  withOptions (fun o => maxRecDepth.set (maxHeartbeats.set o 0) 100000) <|
  withTheReader Core.Context (fun c => { c with maxHeartbeats := 0, maxRecDepth := 100000 }) do
    let env ← getEnv
    try (go.run (mkContext T stored)).run' {} catch e => setEnv env; throw e

/-- Declare `declName.theory` and `declName.theory_wf` for the first `k` declarations. -/
private def declareTheory (k : Nat) (declName : Name) : CertM Unit := do
  let theory := declName ++ `theory
  declare <| .defnDecl {
    name := theory, levelParams := [], type := .const ``Decls [], value := ← theoryE k,
    hints := .abbrev, safety := .safe }
  setReducibleAttribute theory
  declare <| .thmDecl {
    name := declName ++ `theory_wf, levelParams := []
    type := .app (.const ``Decls.Wf []) (.const theory []), value := ← wfE k }

/-- Declare, for the theorem `name` of HOL,

* `declName.theory`, the smallest theory in which its proof makes sense,
* `declName.theory_wf : Wf declName.theory`, and
* `declName.derivation : Derives declName.theory hyps concl`. -/
def certify (T : Theory) (stored : String → Option Thm) (name : String) (declName : Name) :
    MetaM Unit := run T stored do
  let some th := stored name | throwError "hol certify: there is no theorem {name}"
  let (k, e) ← thmE name
  declareTheory k declName
  declare <| .thmDecl {
    name := declName ++ `derivation, levelParams := []
    type := ← derivesE (.const (declName ++ `theory) []) th.hyps th.concl, value := e }
  checkAxioms [declName ++ `theory_wf, declName ++ `derivation]

/-- Declare `declName.theory`, all declarations of `T`, and `declName.theory_wf`. -/
def certifyTheory (T : Theory) (stored : String → Option Thm) (declName : Name) : MetaM Unit :=
  run T stored do
    declareTheory (← read).decls.size declName
    checkAxioms [declName ++ `theory_wf]

end HOL.Certify
