import HOL.Proof.Quot
/-
Implicational conversions, implicational rewriting and target rewriting: `impconv.ml` of
HOL Light, by Vincent Aravantinos.

  (c) Copyright, Vincent Aravantinos, 2012-2013
                 Analysis and Design of Dependable Systems
                 fortiss GmbH, Munich, Germany

      Formerly:  Hardware Verification Group,
                 Concordia University

          Contact: <vincent.aravantinos@fortiss.org>

           Distributed under the same license as HOL Light (see LICENSE-HOL-Light).

Upstream everything except the tactics `IMP_REWRITE_TAC`, `TARGET_REWRITE_TAC`,
`HINT_EXISTS_TAC`, `SEQ_IMP_REWRITE_TAC` and `CASE_REWRITE_TAC` is local to one phrase; here
it is in the namespace `HOL.Impconv`.  The functions of this namespace take theorems as
values, not as computations.  As everywhere, theorems proved once for all are in the state.

The exception `Unchanged` of upstream passes through the handlers of `Failure`.
Implicational conversions are therefore computations in `IM`, where it is a second kind of
result.
-/
namespace HOL
attribute [local instance 10000] Ty.fastEq Term.fastEq

/-! ### Theorems that upstream proves when the file is loaded -/

hol_thm Impconv.IMP_REFL.lem := TAUT hol!`A ==> A`
hol_step freeze_net "Impconv.IMP_CONJ" [IMP_CONJ] (rep := true)
hol_thm Impconv.IMPLY_AND_RDISTRIB := TAUT hol!`(x ==> y /\ z) <=> (x==>y) /\(x==>z)`
hol_step freeze_net "Impconv.IMPLY_AND" [GSYM AND_FORALL_THM, IMP_IMP,
  RIGHT_IMP_FORALL_THM, Impconv.IMPLY_AND_RDISTRIB, GSYM CONJ_ASSOC] (rep := true)
hol_thm Impconv.GMATCH_MP.swap := TAUT hol!`(p==>q==>r) <=> (q==>p==>r)`
hol_thm Impconv.MKIMP_IFF.lem :=
  TAUT hol!`((A ==> B) ==> (C ==> D)) /\ ((B ==> A) ==> (D ==> C)) ==> (A <=> B)
      ==> (C <=> D)`
hol_thm Impconv.MKIMP_CONTRA_IFF.lem :=
  TAUT hol!`((A ==> B) ==> C) /\ ((B ==> A) ==> D) ==> (A <=> B) ==> C /\ D`
hol_thm Impconv.MKIMPL_CONTRA_IFF.lem :=
  TAUT hol!`((A ==> B) ==> C) ==> (A <=> B) ==> C /\ (B ==> A)`
hol_thm Impconv.MKIMPR_CONTRA_IFF.lem :=
  TAUT hol!`((B ==> A) ==> D) ==> (A <=> B) ==> (A ==> B) /\ D`
hol_thm Impconv.MKIMP_CO_IFF.lem :=
  TAUT hol!`(C ==> A ==> B) /\ (D ==> B ==> A) ==> C /\ D ==> (A <=> B)`
hol_thm Impconv.MKIMPL_CO_IFF.lem :=
  TAUT hol!`(C ==> A ==> B) ==> C /\ (B ==> A) ==> (A <=> B)`
hol_thm Impconv.MKIMPR_CO_IFF.lem :=
  TAUT hol!`(D ==> B ==> A) ==> (A ==> B) /\ D ==> (A <=> B)`
hol_thm Impconv.MKIMPL_CONJ.lem := REWRITE_RULE [] (INST [(hol!`C:bool`, hol!`D:bool`)] MONO_AND)
hol_thm Impconv.MKIMPL_DISJ.lem := REWRITE_RULE [] (INST [(hol!`C:bool`, hol!`D:bool`)] MONO_OR)
hol_thm Impconv.MKIMPL_IMP.lem := REWRITE_RULE [] (INST [(hol!`C:bool`, hol!`D:bool`)] MONO_IMP)
hol_thm Impconv.MKIMPR_CONJ.lem := REWRITE_RULE [] (INST [(hol!`A:bool`, hol!`B:bool`)] MONO_AND)
hol_thm Impconv.MKIMPR_DISJ.lem := REWRITE_RULE [] (INST [(hol!`A:bool`, hol!`B:bool`)] MONO_OR)
hol_thm Impconv.MKIMPR_IMP.lem := REWRITE_RULE [] (INST [(hol!`A:bool`, hol!`B:bool`)] MONO_IMP)
hol_thm Impconv.MKIMP_IMP_CONTRA_CTXT.lem :=
  TAUT hol!`(B==>A) /\ (A==>B==>C==>D) ==> (A==>C) ==> (B==>D)`
hol_thm Impconv.MKIMP_IMP_CO_CTXT.lem :=
  TAUT hol!`(A==>B) /\ (A==>B==>D==>C) ==> (B==>D) ==> (A==>C)`
hol_thm Impconv.MKIMPR_IMP_CTXT.lem := TAUT hol!`(A==>C==>D) ==> (A==>C) ==> (A==>D)`
hol_thm Impconv.MKIMP_CONJ_CONTRA_CTXT.lem :=
  TAUT hol!`(C==>A==>B) /\ (A==>B==>C==>D) ==> (A/\C==>B/\D)`
hol_thm Impconv.MKIMPL_CONJ_CONTRA_CTXT.lem := TAUT hol!`(C==>A==>B) ==> (A/\C==>B/\C)`
hol_thm Impconv.MKIMPR_CONJ_CONTRA_CTXT.lem := TAUT hol!`(A==>C==>D) ==> (A/\C==>A/\D)`
hol_thm Impconv.MKIMP_CONJ_CO_CTXT.lem :=
  TAUT hol!`(B==>A) /\ (B==>D==>C) ==> (B/\D==>A/\C)`
hol_thm Impconv.MKIMPL_CONJ_CO_CTXT.lem := TAUT hol!`(B==>A) ==> (B/\C==>A/\C)`
hol_thm Impconv.MKIMPL_CONJ_CO2_CTXT.lem := TAUT hol!`(C==>B==>A) ==> (B/\C==>A/\C)`
hol_thm Impconv.IMP_SYM := TAUT hol!`A==>B==>C <=> B==>A==>C`
hol_thm Impconv.IMP_EXIST := GSYM LEFT_IMP_EXISTS_THM
hol_thm Impconv.MP_LEM1 := TAUT hol!`(~P ==> Q = R) ==> (Q <=> (~P ==> R) /\ (P ==> Q))`
hol_thm Impconv.MP_LEM2 := TAUT hol!`(P ==> Q = R) ==> (Q <=> (P ==> R) /\ (~P ==> Q))`

hol_load loadImpconv

namespace Impconv

/-! ### Auxiliary functions -/

/-- Same as `UNDISCH` but also returns the undischarged term. -/
def UNDISCH_TERM (th : Thm) : HolM (Term × Thm) := do
  let (p, _) ← dest_imp (concl th)
  return (p, ← UNDISCH th)

/-- Same as `UNDISCH_ALL` but also returns the undischarged terms. -/
partial def UNDISCH_TERMS (th : Thm) : HolM (List Term × Thm) := do
  match ← attempt? (UNDISCH_TERM th) with
  | none => return ([], th)
  | some (t, th') =>
    let (ts, th'') ← UNDISCH_TERMS th'
    return (t :: ts, th'')

/-- Applies the function `f` to the conclusion of an implicational theorem. -/
def MAP_CONCLUSION (f : Thm → HolM Thm) (th : Thm) : HolM Thm := do
  let (p, th) ← UNDISCH_TERM th
  DISCH p (f th)

def strip_conj : Term → List Term := conjuncts

/-- For a list `[f1;...;fk]`, returns the first `fi x` that succeeds. -/
def tryfind_fun {α β : Type} : List (α → HolM β) → α → HolM β
  | [], _ => failwith "tryfind_fun"
  | f :: fs', x => tryCatch (f x) fun _ => tryfind_fun fs' x

/-- Same as `mapfilter` but also provides the rank of the iteration as an argument to `f`. -/
def mapfilteri {α β : Type} (f : Nat → α → HolM β) (l : List α) : HolM (List β) :=
  mapfilter (fun (a, i) => f i a) l.zipIdx

def try_list {α β : Type} (f : α → HolM (List β)) (x : α) : HolM (List β) :=
  tryCatch (f x) fun _ => return []

/-- Computations that may raise `Unchanged`, i.e. `.error ()`, besides `Failure`. -/
abbrev IM := ExceptT Unit HolM

/-- `raise Unchanged` -/
def raise_unchanged {α : Type} : IM α := throwThe Unit ()
/-- `try x with Failure s -> h s` -/
@[inline] def catchFailure {α : Type} (x : IM α) (h : String → IM α) : IM α :=
  ExceptT.mk (tryCatch x.run fun s => (h s).run)
/-- `try x with Failure _ -> y` -/
@[inline] def orFail {α : Type} (x y : IM α) : IM α := catchFailure x fun _ => y
/-- `try x with Unchanged -> y` -/
@[inline] def orUnchanged {α : Type} (x y : IM α) : IM α := tryCatchThe Unit x fun _ => y

instance {α : Type} : Inhabited (IM α) := ⟨raise_unchanged⟩

def fail_if_unchanged {α : Type} (x : IM α) : HolM α := do
  match ← x.run with
  | .ok a => return a
  | .error _ => failwith "Unchanged"

/-! A few constants. -/
def A_ : Term := .var "A" .bool
def B_ : Term := .var "B" .bool
def C_ : Term := .var "C" .bool
def D_ : Term := .var "D" .bool
def T_ : Term := .const "T" .bool

/-- For a term `t`, builds `t ==> t`. -/
def IMP_REFL (t : Term) : HolM Thm := INST [(t, A_)] IMP_REFL.lem

/-- Conversion version of `variant`: given variables `[v1;...;vk]` to avoid and a term `t`,
returns `|- t = t'` where `t'` is the same as `t` without any use of the variables
`[v1;...;vk]`. -/
def VARIANT_CONV (av : List Term) (t : Term) : HolM Thm := do
  let vs := variables t
  let mapping := (vs.zip (variants av vs)).filter fun (x, y) => x != y
  let conv : TermConv := fun u => do (← ALPHA_CONV (assoc (← bndvar u) mapping)) u
  apply_conv (DEPTH_CONV conv) t

/-- Rule version of `VARIANT_CONV` -/
def VARIANT_RULE (av : List Term) (th : HolM Thm) : HolM Thm := do
  let th ← th
  EQ_MP (VARIANT_CONV av (concl th)) th

/-- Discharges the first hypothesis of a theorem. -/
def DISCH_HD (th : Thm) : HolM Thm := do DISCH (← hd (hyp th)) th

/-- Rule version of `REWR_CONV` -/
def REWR_RULE (eq th : HolM Thm) : HolM Thm := CONV_RULE (REWR_CONV eq) th

/-- Given a list `[A1;...;Ak]` and a theorem `th`, returns `|- A1 /\ ... /\ Ak ==> th`. -/
def DISCH_IMP_IMP (l : List Term) (th : Thm) : HolM Thm := do
  match l.reverse with
  | [] => return th
  | t :: ts => rev_itlistM (fun t th => REWR_RULE IMP_IMP (DISCH t th)) ts (← DISCH t th)

/-- Given a term `A /\ B` and a theorem `th`, returns `|- A ==> B ==> th`. -/
partial def DISCH_CONJ (t : Term) (th : Thm) : HolM Thm :=
  tryCatch (do
    let (t1, t2) ← dest_conj t
    REWR_RULE IMP_IMP (DISCH_CONJ t1 (← DISCH_CONJ t2 th)))
  fun _ => DISCH t th

/-- Specializes all the universally quantified variables of a theorem, and returns both the
theorem and the list of variables. -/
partial def SPEC_VARS (th : Thm) : HolM (List Term × Thm) := do
  if is_forall (concl th) then spec_vars (thm_frees th) th else return ([], th)
where
  spec_vars (fvs : List Term) (th : Thm) : HolM (List Term × Thm) := do
    let tm := concl th
    if !is_forall tm then return ([], th) else
    let (v, bod) ← dest_forall tm
    let v' := variant fvs v
    let (vs, th') ← spec_vars (if vfree_in v bod then v' :: fvs else fvs) (← SPEC v' th)
    return (v' :: vs, th')

/-- Applies the function `f` to the body of a universally quantified theorem. -/
def MAP_FORALL_BODY (f : Thm → HolM Thm) (th : Thm) : HolM Thm := do
  let (vs, th) ← SPEC_VARS th
  GENL vs (f th)

/-- Given a theorem of the form `!xyz. P ==> !uvw. C` and a function `f`, returns
`!xyz. P ==> !uvw. f C`. -/
def GEN_MAP_CONCLUSION (f : Thm → HolM Thm) : Thm → HolM Thm :=
  MAP_FORALL_BODY (MAP_CONCLUSION (MAP_FORALL_BODY f))

/-- Turn a theorem of the form `x ==> y /\ z` into `(x==>y) /\ (x==>z)`.  Also deals with
universal quantifications if necessary (e.g., `x ==> !v. y /\ z` will be turned into
`(x ==> !v. y) /\ (x ==> !v. z)`). -/
def IMPLY_AND (th : HolM Thm) : HolM Thm :=
  CONV_RULE (FROZEN_REWRITE_CONV "Impconv.IMPLY_AND" TOP_DEPTH_CONV) th

/-- Returns the two operands of a binary combination.  Contrary to `dest_binary`, does not
check what is the operator. -/
def dest_binary_blind : Term → HolM (Term × Term)
  | .comb (.comb _ l) r => return (l, r)
  | _ => failwith "dest_binary_blind"

def spec_all (tm : Term) : Term := (strip_forall tm).2

/-- OCaml's polymorphic `compare` on theorems. -/
def compare_thm (th1 th2 : Thm) : Ordering :=
  (list (hyp th1) (hyp th2)).then (compare_term (concl th1) (concl th2))
where
  list : List Term → List Term → Ordering
    | [], [] => .eq
    | [], _ => .lt
    | _, [] => .gt
    | a :: l, b :: m => (compare_term a b).then (list l m)
def thm_lt (th1 th2 : Thm) : Bool := compare_thm th1 th2 == .lt

/-- `GMATCH_MP (U1 |- !x1...xn. H1 /\ ... /\ Hk ==> C) (U2 |- P)`
is `(U1 u U2 |- !y1...ym. G1' /\ ... /\ Gl' ==> C')` where:
* `P` matches some `Hi`
* `C'` is the result of applying the matching substitution to `C`
* `Gj'` is the result of applying the matching substitution to `Hj`
* `G1',...,Gl'` is the list corresponding to `H1,...,Hk` but without `Hi`
* `y1...ym` are the variables among `x1,...,xn` that are not instantiated -/
def GMATCH_MP (th1 : Thm) : HolM (Thm → HolM (List Thm)) := do
  let (vs, th1') ← SPEC_VARS th1
  let (hs, th1'') ← UNDISCH_TERMS
    (← CONV_RULE (FROZEN_REWRITE_CONV "Impconv.IMP_CONJ" TOP_DEPTH_CONV) th1')
  return fun th2 => do
    let f (h : Term) (hs : List Term) : HolM Thm := do
      let th1''' ← DISCH h th1''
      let th1'''' ← tryCatch (REWR_RULE GMATCH_MP.swap (DISCH_IMP_IMP hs th1''')) fun _ =>
        return th1'''
      MATCH_MP (GENL vs th1'''') th2
    let rec loop (acc : List Term) : List Term → HolM (List Thm)
      | [] => return []
      | h :: hs => do
        let r ← attempt? (f h (acc ++ hs))
        return r.toList ++ (← loop (h :: acc) hs)
    loop [] hs

/-- All results of `GMATCH_MP`, as an ordered list. -/
def GMATCH_MPS (ths1 ths2 : List Thm) : HolM (List Thm) := do
  if ths2.isEmpty then return [] else
  let mut acc := []
  for th1 in ths1 do
    let f ← GMATCH_MP th1
    for th2 in ths2 do
      acc := itlist insert (← f th2) acc
  return acc
where
  insert (y : Thm) : List Thm → List Thm
    | [] => [y]
    | x :: xs => match compare_thm x y with
      | .eq => x :: xs
      | .lt => x :: insert y xs
      | .gt => y :: x :: xs

partial def MP_CLOSURE (ths1 ths2 : List Thm) : HolM (List Thm) :=
  self (ths1.filter fun th => is_imp (spec_all (concl th)))
where
  self (ths1 : List Thm) : HolM (List Thm) := do
    if ths1.isEmpty then return [] else
    let ths1'' ← GMATCH_MPS ths1 ths2
    return (← self ths1'') ++ ths1''

/-! ### Sets of terms, implemented as ordered lists -/

namespace Tset

def of_list (l : List Term) : List Term := l.mergeSort fun x y => compare_term x y != .gt
/-- The term `T` is left out. -/
def insert (ts : List Term) (t : Term) : List Term := if t == T_ then ts else self ts
where
  self : List Term → List Term
    | [] => [t]
    | x :: xs => match compare_term x t with
      | .lt => x :: self xs
      | .eq => x :: xs
      | .gt => t :: x :: xs
def remove (ts : List Term) (t : Term) : List Term :=
  match ts with
  | [] => []
  | x :: xs => match compare_term x t with
    | .lt => x :: remove xs t
    | .eq => xs
    | .gt => x :: xs
def strip_conj (t : Term) : List Term := self [] t
where
  self (acc : List Term) (t : Term) : List Term :=
    match t with
    | .comb (.comb (.const "/\\" _) t1) t2 => self (self acc t1) t2
    | _ => insert acc t
def union : List Term → List Term → List Term
  | [], l2 => l2
  | l1, [] => l1
  | h1 :: t1, h2 :: t2 => match compare_term h1 h2 with
    | .lt => h1 :: union t1 (h2 :: t2)
    | .eq => h1 :: union t1 t2
    | .gt => h2 :: union (h1 :: t1) t2
def mem (x : Term) : List Term → Bool
  | [] => false
  | x' :: xs => match compare_term x' x with
    | .eq => true
    | .lt => mem x xs
    | .gt => false
def subtract (l1 l2 : List Term) : List Term := l1.filter fun x => !mem x l2
def flat_revmap {α : Type} (f : α → List Term) (l : List α) : List Term :=
  l.foldl (fun acc x => union (f x) acc) []
/-- The free variables added to a set.  As upstream, the bound variable of an abstraction is
removed even if it was in the set before. -/
def freesAcc (acc : List Term) : Term → List Term
  | t@(.var ..) => insert acc t
  | .const .. => acc
  | .abs x ty b => remove (freesAcc acc b) (.var x ty)
  | .comb u v => freesAcc (freesAcc acc u) v
def freesl (ts : List Term) : List Term := itlist (fun t acc => freesAcc acc t) ts []
def frees (t : Term) : List Term := freesAcc [] t

end Tset

/-! ### First-order matching of terms

Same note as in `Drule.lean`: in the event of spillover patterns, this may return false
results; but there's usually an implicit check outside that the match worked anyway.

Upstream annotates the subterms of the term with their types before; this only avoids
computing them repeatedly. -/

def fo_term_match (lcs : List Term) (p t : Term) : HolM (TmInst × TyInst) := do
  let (tenv, tyenv) ← self [] ([], []) p t
  return (tenv.reverse.map fun (t, v) => (t, inst tyenv v), tyenv)
where
  self (bnds : TmInst) (env : TmInst × TyInst) (p t : Term) : HolM (TmInst × TyInst) := do
    let (tenv, tyenv) := env
    match p, t with
    | .comb p1 p2, .comb t1 t2 => self bnds (← self bnds env p1 t1) p2 t2
    | .abs x ty p, .abs x' ty' t =>
      let tyenv' ← type_match ty ty' tyenv
      self ((.var x' ty', .var x ty) :: bnds) (tenv, tyenv') p t
    | .const n ty, .const n' ty' =>
      if n != n' then failwith "fo_term_match" else
      return (tenv, ← type_match ty ty' tyenv)
    | .var n ty, t =>
      let v : Term := .var n ty
      if (rev_assoc? v bnds).any (· == t) then return env
      else if mem v lcs then
        if t == v then return env else failwith "fo_term_match"
      else
        let tyenv' ← type_match ty (type_of t) tyenv
        match rev_assoc? v tenv with
        | some t' => if t == t' then return (tenv, tyenv') else failwith "fo_term_match"
        | none => return ((t, v) :: tenv, tyenv')
    | _, _ => failwith "fo_term_match"

def GEN_PART_MATCH_ALL (partfn : Term → HolM Term) (th : Thm) : HolM TermConv := do
  let sth ← SPEC_ALL th
  let bod := concl sth
  let pbod ← partfn bod
  let lcs := intersect (HOL.frees (concl th)) (HOL.freesl (hyp th))
  let fvs := HOL.subtract (HOL.subtract (HOL.frees bod) (HOL.frees pbod)) lcs
  return fun tm => do
    let bvms := match_bvs tm pbod []
    let abod ← deep_alpha bvms bod
    let ath ← EQ_MP (ALPHA bod abod) sth
    let (insts, tyinsts) ← fo_term_match lcs (← partfn abod) tm
    let eth ← INSTANTIATE_ALL ([], insts, tyinsts) (GENL fvs ath)
    let fth : Thm ← itlistM (fun _ th => return (← SPEC_VAR th).2) fvs eth
    let tm' ← partfn (concl fth)
    if tm' == tm then return fth else
    withFailure "PART_MATCH: Sanity check failure" do SUBS [ALPHA tm' tm] fth

/-! ### Term nets for first-order matching

These nets contain functions, so they are not stored in the state. -/

namespace Fo_nets

inductive term_label where
  | Vnet (n : Nat)
  | Lcnet (s : String) (n : Nat)
  | Cnet (s : String) (n : Nat)
  | Lnet (n : Nat)
  deriving BEq

inductive FoNet (α : Type) where
  | Netnode (edges : List (term_label × FoNet α)) (tips : List α)

variable {α : Type}

def empty_net : FoNet α := .Netnode [] []
instance : Inhabited (FoNet α) := ⟨empty_net⟩

def label_to_store (lcs : List Term) (t : Term) : HolM (term_label × List Term) := do
  let (op, args) := strip_comb t
  let nargs := args.length
  match op with
  | .const n _ => return (.Cnet n nargs, args)
  | .abs x ty b =>
    let v : Term := .var x ty
    let b' ← if HOL.mem v lcs then vsubst [(variant lcs v, v)] b else pure b
    return (.Lnet nargs, b' :: args)
  | .var n _ => return (if HOL.mem op lcs then .Lcnet n nargs else .Vnet nargs, args)
  | .comb .. => failwith "label_to_store" -- impossible

partial def net_update (lcs : List Term) (elem : α) : FoNet α → List Term → HolM (FoNet α)
  | .Netnode edges tips, [] => return .Netnode edges (elem :: tips)
  | .Netnode edges tips, t :: rts => do
    let (label, nts) ← label_to_store lcs t
    let child := (edges.lookup label).getD empty_net
    let others := edges.eraseP (·.1 == label)
    let new_child ← net_update lcs elem child (nts ++ rts)
    return .Netnode ((label, new_child) :: others) tips

def enter (lcs : List Term) : Term × α → FoNet α → HolM (FoNet α)
  | (t, elem), net => net_update lcs elem net [t]

partial def follow : FoNet α → List Term → List α
  | .Netnode _ tips, [] => tips
  | .Netnode edges _, t :: rts =>
    let (op, args) := strip_comb t
    let nargs := args.length
    let (label, nts) : term_label × List Term := match op with
      | .const n _ => (.Cnet n nargs, args)
      | .abs _ _ b => (.Lnet nargs, b :: args)
      | .var n _ => (.Lcnet n nargs, args)
      | .comb .. => (.Lnet nargs, args) -- impossible
    let collection := match edges.lookup label with
      | some net => follow net (nts ++ rts)
      | none => []
    -- a variable of a pattern with `k` arguments takes the last `k` ones of the term
    let follows := (List.range (nts.length + 1)).flatMap fun i =>
      match edges.lookup (.Vnet (nts.length - i)) with
      | some net => follow net (nts.drop i ++ rts)
      | none => []
    collection ++ follows

def lookup (t : Term) (net : FoNet α) : List α := follow net [t]

/-- The elements with the property `p`, and all others, in the reverse order of upstream's
traversal. -/
partial def filter (p : α → Bool) (net : FoNet α) : FoNet α × List α :=
  (go net).run []
where
  go : FoNet α → StateM (List α) (FoNet α)
    | .Netnode edges tips => do
      -- OCaml evaluates the arguments of a constructor from right to left
      for x in tips do if p x then modify (x :: ·)
      let edges' ← edges.mapM fun (l, n) => return (l, ← go n)
      return .Netnode edges' (tips.filter p)

end Fo_nets

/-- Whether the result of an implicational conversion implies the term (`Co`), or is implied
by it (`Contra`). -/
inductive Variance where
  | Co
  | Contra

def Variance.neg : Variance → Variance
  | .Co => .Contra
  | .Contra => .Co

/-! ### Implicational rules

i.e., rules to build propositions based on implications rather than equivalence. -/

def MKIMP_common (lem : HolM Thm) (th1 th2 : Thm) : HolM Thm := do
  let (a, b) ← dest_imp (concl th1)
  let (c, d) ← dest_imp (concl th2)
  MP (INST [(a, A_), (b, B_), (c, C_), (d, D_)] lem) (CONJ th1 th2)

/-- Given two theorems `A ==> B` and `C ==> D`, returns `A /\ C ==> B /\ D`. -/
def MKIMP_CONJ : Thm → Thm → HolM Thm := MKIMP_common MONO_AND
/-- Given two theorems `A ==> B` and `C ==> D`, returns `A \/ C ==> B \/ D`. -/
def MKIMP_DISJ : Thm → Thm → HolM Thm := MKIMP_common MONO_OR

def MKIMP_IFF (th1 th2 : Thm) : HolM Thm := do
  let (ab, cd) ← dest_imp (concl th1)
  let (a, b) ← dest_imp ab
  let (c, d) ← dest_imp cd
  MP (INST [(a, A_), (b, B_), (c, C_), (d, D_)] MKIMP_IFF.lem) (CONJ th1 th2)

/-- `(A ==> B) ==> C1` and `(B ==> A) ==> C2` give `(A <=> B) ==> (C1 /\ C2)`. -/
def MKIMP_CONTRA_IFF (th1 th2 : Thm) : HolM Thm := do
  let (ab, c) ← dest_imp (concl th1)
  let (_, d) ← dest_imp (concl th2)
  let (a, b) ← dest_imp ab
  MP (INST [(a, A_), (b, B_), (c, C_), (d, D_)] MKIMP_CONTRA_IFF.lem) (CONJ th1 th2)

def MKIMPL_CONTRA_IFF (th : Thm) : HolM Thm := do
  let (ab, c) ← dest_imp (concl th)
  let (a, b) ← dest_imp ab
  MP (INST [(a, A_), (b, B_), (c, C_)] MKIMPL_CONTRA_IFF.lem) th

def MKIMPR_CONTRA_IFF (th : Thm) : HolM Thm := do
  let (ba, d) ← dest_imp (concl th)
  let (b, a) ← dest_imp ba
  MP (INST [(a, A_), (b, B_), (d, D_)] MKIMPR_CONTRA_IFF.lem) th

def MKIMP_CO_IFF (th1 th2 : Thm) : HolM Thm := do
  let (c, ab) ← dest_imp (concl th1)
  let (d, _) ← dest_imp (concl th2)
  let (a, b) ← dest_imp ab
  MP (INST [(a, A_), (b, B_), (c, C_), (d, D_)] MKIMP_CO_IFF.lem) (CONJ th1 th2)

def MKIMPL_CO_IFF (th : Thm) : HolM Thm := do
  let (c, ab) ← dest_imp (concl th)
  let (a, b) ← dest_imp ab
  MP (INST [(a, A_), (b, B_), (c, C_)] MKIMPL_CO_IFF.lem) th

def MKIMPR_CO_IFF (th : Thm) : HolM Thm := do
  let (d, ba) ← dest_imp (concl th)
  let (b, a) ← dest_imp ba
  MP (INST [(a, A_), (b, B_), (d, D_)] MKIMPR_CO_IFF.lem) th

/-- Given two theorems `A ==> B` and `C ==> D`, returns `(B ==> C) ==> (A ==> D)`. -/
def MKIMP_IMP (th1 th2 : Thm) : HolM Thm := do
  let (b, a) ← dest_imp (concl th1)
  let (c, d) ← dest_imp (concl th2)
  MP (INST [(a, A_), (b, B_), (c, C_), (d, D_)] MONO_IMP) (CONJ th1 th2)

def MKIMPL_common (lem : HolM Thm) (th : Thm) (t : Term) : HolM Thm := do
  let (a, b) ← dest_imp (concl th)
  MP (INST [(a, A_), (b, B_), (t, C_)] lem) th

/-- Given a theorem `A ==> B` and a term `C`, returns `A /\ C ==> B /\ C`. -/
def MKIMPL_CONJ : Thm → Term → HolM Thm := MKIMPL_common MKIMPL_CONJ.lem
/-- Given a theorem `A ==> B` and a term `C`, returns `A \/ C ==> B \/ C`. -/
def MKIMPL_DISJ : Thm → Term → HolM Thm := MKIMPL_common MKIMPL_DISJ.lem
/-- Given a theorem `A ==> B` and a term `C`, returns `(B ==> C) ==> (A ==> C)`. -/
def MKIMPL_IMP (th : Thm) (t : Term) : HolM Thm := do
  let (b, a) ← dest_imp (concl th)
  MP (INST [(a, A_), (b, B_), (t, C_)] MKIMPL_IMP.lem) th

def MKIMPR_common (lem : HolM Thm) (t : Term) (th : Thm) : HolM Thm := do
  let (c, d) ← dest_imp (concl th)
  MP (INST [(c, C_), (d, D_), (t, A_)] lem) th

/-- Given a term `A` and a theorem `B ==> C`, returns `A /\ B ==> A /\ C`. -/
def MKIMPR_CONJ : Term → Thm → HolM Thm := MKIMPR_common MKIMPR_CONJ.lem
/-- Given a term `A` and a theorem `B ==> C`, returns `A \/ B ==> A \/ C`. -/
def MKIMPR_DISJ : Term → Thm → HolM Thm := MKIMPR_common MKIMPR_DISJ.lem
/-- Given a term `A` and a theorem `B ==> C`, returns `(A ==> B) ==> (A ==> C)`. -/
def MKIMPR_IMP : Term → Thm → HolM Thm := MKIMPR_common MKIMPR_IMP.lem

/-- Given a theorem `A ==> B`, returns `~B ==> ~A`. -/
def MKIMP_NOT (th : Thm) : HolM Thm := do
  let (b, a) ← dest_imp (concl th)
  MP (INST [(a, A_), (b, B_)] MONO_NOT) th

def MKIMP_QUANT (lem : HolM Thm) (x : Term) (th : Thm) : HolM Thm := do
  let x_ty := type_of x
  let (p, q) ← dest_imp (concl th)
  let p' ← mk_abs (x, p)
  let q' ← mk_abs (x, q)
  let P := mk_var ("P", mk_fun_ty x_ty bool_ty)
  let Q := mk_var ("Q", mk_fun_ty x_ty bool_ty)
  let lem ← INST [(p', P), (q', Q)] (INST_TYPE [(x_ty, aty)] lem)
  let c := ONCE_DEPTH_CONV (ALPHA_CONV x) THENC ONCE_DEPTH_CONV BETA_CONV
  MP (CONV_RULE c lem) (GEN x th)

/-- Given a variable `x` and a theorem `A ==> B`, returns `(!x. A) ==> (!x. B)`. -/
def MKIMP_FORALL : Term → Thm → HolM Thm := MKIMP_QUANT MONO_FORALL
/-- Given a variable `x` and a theorem `A ==> B`, returns `(?x. A) ==> (?x. B)`. -/
def MKIMP_EXISTS : Term → Thm → HolM Thm := MKIMP_QUANT MONO_EXISTS

/-- Given two theorems `B ==> A` and `A ==> B ==> C ==> D`, returns `(A ==> C) ==> (B ==> D)`,
i.e., similar to `MKIMP_IMP` but allows to remove the context `B` since it is a consequence
of `A`. -/
def MKIMP_IMP_CONTRA_CTXT (th1 th2 : Thm) : HolM Thm := do
  let (a, bcd) ← dest_imp (concl th2)
  let (b, cd) ← dest_imp bcd
  let (c, d) ← dest_imp cd
  MP (INST [(a, A_), (b, B_), (c, C_), (d, D_)] MKIMP_IMP_CONTRA_CTXT.lem) (CONJ th1 th2)

def MKIMP_IMP_CO_CTXT (th1 th2 : Thm) : HolM Thm := do
  let (a, bdc) ← dest_imp (concl th2)
  let (b, dc) ← dest_imp bdc
  let (d, c) ← dest_imp dc
  MP (INST [(a, A_), (b, B_), (c, C_), (d, D_)] MKIMP_IMP_CO_CTXT.lem) (CONJ th1 th2)

/-- Given a theorem `B ==> C ==> D`, returns `(B ==> C) ==> (B ==> D)`. -/
def MKIMPR_IMP_CTXT (th : Thm) : HolM Thm := do
  let (a, cd) ← dest_imp (concl th)
  let (c, d) ← dest_imp cd
  MP (INST [(c, C_), (d, D_), (a, A_)] MKIMPR_IMP_CTXT.lem) th

/-- Given two theorems `C ==> A ==> B` and `A ==> B ==> C ==> D`, returns
`(A /\ C) ==> (B /\ D)`, i.e., similar to `MKIMP_CONJ` but allows to remove the contexts `A`
and `B`. -/
def MKIMP_CONJ_CONTRA_CTXT (th1 th2 : Thm) : HolM Thm := do
  let (a, bcd) ← dest_imp (concl th2)
  let (b, cd) ← dest_imp bcd
  let (c, d) ← dest_imp cd
  MP (INST [(a, A_), (b, B_), (c, C_), (d, D_)] MKIMP_CONJ_CONTRA_CTXT.lem) (CONJ th1 th2)

def MKIMPL_CONJ_CONTRA_CTXT (th : Thm) : HolM Thm := do
  let (c, ab) ← dest_imp (concl th)
  let (a, b) ← dest_imp ab
  MP (INST [(a, A_), (b, B_), (c, C_)] MKIMPL_CONJ_CONTRA_CTXT.lem) th

def MKIMPR_CONJ_CONTRA_CTXT (th : Thm) : HolM Thm := do
  let (a, cd) ← dest_imp (concl th)
  let (c, d) ← dest_imp cd
  MP (INST [(a, A_), (c, C_), (d, D_)] MKIMPR_CONJ_CONTRA_CTXT.lem) th

def MKIMP_CONJ_CO_CTXT (th1 th2 : Thm) : HolM Thm := do
  let (b, a) ← dest_imp (concl th1)
  let (d, c) ← dest_imp (← dest_imp (concl th2)).2
  MP (INST [(a, A_), (b, B_), (c, C_), (d, D_)] MKIMP_CONJ_CO_CTXT.lem) (CONJ th1 th2)

def MKIMPL_CONJ_CO_CTXT (th : Thm) (c : Term) : HolM Thm := do
  let (b, a) ← dest_imp (concl th)
  MP (INST [(a, A_), (b, B_), (c, C_)] MKIMPL_CONJ_CO_CTXT.lem) th

def MKIMPL_CONJ_CO2_CTXT (th : Thm) : HolM Thm := do
  let (c, ba) ← dest_imp (concl th)
  let (b, a) ← dest_imp ba
  MP (INST [(a, A_), (b, B_), (c, C_)] MKIMPL_CONJ_CO2_CTXT.lem) th

def MKIMPR_CONJ_CO_CTXT : Thm → HolM Thm := MKIMPR_CONJ_CONTRA_CTXT

/-! ### Implicational conversions -/

/-- An implicational conversion (`imp_conv`) maps a term `t` to a theorem of the form:
* `t' ==> t` if covariant
* `t ==> t'` if contravariant -/
abbrev ImpConv := Variance → Term → IM Thm

/-- Trivial embedding of conversions into implicational conversions. -/
def imp_conv_of_conv (c : Conv) : ImpConv := fun v t => do
  let (th1, th2) ← EQ_IMP_RULE (apply_conv c t)
  match v with
  | .Co => return th2
  | .Contra => return th1

/-- Retrieves the outcome of an implicational conversion, i.e., `t'`. -/
def imp_conv_outcome (th : Thm) (v : Variance) : HolM Term := do
  let (t1, t2) ← dest_binary_blind (concl th)
  match v with
  | .Co => return t1
  | .Contra => return t2

/-- `ALL_IMPCONV _ t` returns `t==>t` -/
def ALL_IMPCONV : ImpConv := fun _ t => IMP_REFL t

/-- The implicational conversion which always fails. -/
def NO_IMPCONV : ImpConv := fun _ _ => failwith (α := Thm) "NO_IMPCONV"

def bind_impconv (c : ImpConv) (v : Variance) (th : Thm) : IM Thm := do
  let (t1, t2) ← dest_imp (concl th)
  match v with
  | .Co => do IMP_TRANS (← c v t1) th
  | .Contra => do IMP_TRANS th (← c v t2)

def THEN_IMPCONV (c1 c2 : ImpConv) : ImpConv := fun v t => do bind_impconv c2 v (← c1 v t)

/-- Given a theorem `p ==> c`, returns the implicational conversion which:
* in the covariant case, matches the input term `t` against `c` and returns `s(p) ==> t`,
  where `s` is the matching substitution
* in the contravariant case, matches the input term `t` against `p` and returns
  `t ==> s(c)`, where `s` is the matching substitution -/
def MATCH_MP_IMPCONV (th : Thm) : ImpConv
  | .Co, t => apply_conv (GEN_PART_MATCH rand th) t
  | .Contra, t => apply_conv (GEN_PART_MATCH lhand th) t

/-! ### Interface -/

/-- From an implicational conversion builds a rule, i.e., a function which takes a theorem
and returns a new theorem.  (`Unchanged` is a failure here.) -/
def IMPCONV_RULE (c : ImpConv) (th : Thm) : HolM Thm := do
  MATCH_MP (← fail_if_unchanged (c .Contra (concl th))) th

/-- From an implicational conversion builds a tactic.  This includes `fail_if_unchanged`. -/
def IMPCONV_TAC (cnv : ImpConv) : Tactic := return fun g => do
  let th ← fail_if_unchanged (cnv .Co g.2)
  (← MATCH_MP_TAC th THEN TRY (ACCEPT_TAC TRUTH)) g

/-! ### Context handling -/

/-- `'a with_context`: a value depending on a context, with the functions to add terms to the
context, and to remove the facts about a variable.  The types of these two functions are
`List Term → HolM (WithContext α)` and `Term → HolM (WithContext α)`, unfolded. -/
inductive WithContext (α : Type) where
  | With_context (c : α)
      (aug : List Term → HolState → EStateM.Result String HolState (WithContext α))
      (dim : Term → HolState → EStateM.Result String HolState (WithContext α))

namespace WithContext
variable {α β : Type}

def apply : WithContext α → α
  | With_context c _ _ => c
def augment : WithContext α → List Term → HolM (WithContext α)
  | With_context _ a _ => a
def diminish : WithContext α → Term → HolM (WithContext α)
  | With_context _ _ d => d

instance [Inhabited α] : Inhabited (WithContext α) :=
  ⟨With_context default (fun _ s => .error "" s) (fun _ s => .error "" s)⟩

/-- Most combinators of upstream have the form
`let rec F c = With_context(f c, F o augment c, F o diminish c)`; this is `F`. -/
partial def lift [Inhabited β] (f : WithContext α → β) (c : WithContext α) : WithContext β :=
  With_context (f c)
    (fun ts => show HolM _ from do return lift f (← c.augment ts))
    (fun x => show HolM _ from do return lift f (← c.diminish x))

/-- The same for combinators with two arguments. -/
partial def lift2 [Inhabited β] (f : WithContext α → WithContext α → β)
    (c1 c2 : WithContext α) : WithContext β :=
  With_context (f c1 c2)
    (fun ts => show HolM _ from do return lift2 f (← c1.augment ts) (← c2.augment ts))
    (fun x => show HolM _ from do return lift2 f (← c1.diminish x) (← c2.diminish x))

end WithContext

abbrev CtxImpConv := WithContext ImpConv

def apply_with_context (c : CtxImpConv) (ctx : Term) (v : Variance) (t : Term) : IM Thm := do
  DISCH_CONJ ctx (← (← c.augment (Tset.strip_conj ctx)).apply v t)

def imp_conv_of_ctx_imp_conv (c : CtxImpConv) : ImpConv := c.apply

/-- Consider two implicational conversions `ic1`, `ic2`.  Suppose `ic1 Co A` returns
`B ==> A`, and `ic2 Co C` returns `D ==> C`, then `CONJ_IMPCONV ic1 ic2 Co (A /\ C)` returns
`B /\ D ==> A /\ C`.  Suppose `ic1 Contra A` returns `A ==> B`, and `ic2 Contra C` returns
`C ==> D`, then `CONJ_IMPCONV ic1 ic2 Contra (A /\ B)` returns `A /\ B ==> C /\ D`.

Additionally takes the context into account, i.e., if `ic2 Co C` returns `A |- D ==> C`,
then `CONJ_IMPCONV ic1 ic2 Co (A /\ B)` returns `|- C /\ D ==> A /\ B` (i.e., `A` does not
appear in the hypotheses). -/
def CONJ_CTXIMPCONV : CtxImpConv → CtxImpConv := .lift fun c v t => do
  let (t1, t2) ← dest_conj t
  match v with
  | .Co =>
    orFail (do
      let th1 ← c.apply .Co t1
      orFail (do
          let t1' ← imp_conv_outcome th1 .Co
          MKIMP_CONJ_CO_CTXT th1 (← apply_with_context c t1' .Co t2))
        (MKIMPL_CONJ_CO_CTXT th1 t2))
      (do MKIMPR_CONJ_CO_CTXT (← apply_with_context c t1 .Co t2))
  | .Contra =>
    orFail (do
      -- note: we remove t1 in case it appears in t2, since otherwise, t1 removes t2 and t2
      -- removes t1
      let t2s := Tset.remove (Tset.strip_conj t2) t1
      let th1 ← (← c.augment t2s).apply .Contra t1
      orFail (do
          let t1' ← imp_conv_outcome th1 .Contra
          let t1s := Tset.strip_conj t1
          let t1s' := Tset.strip_conj t1'
          let t1s'' := Tset.union t1s t1s'
          let th2 ← (← c.augment t1s'').apply .Contra t2
          let th2' ← DISCH_CONJ t1 (← DISCH_CONJ t1' th2)
          MKIMP_CONJ_CONTRA_CTXT (← DISCH_CONJ t2 th1) th2')
        (do MKIMPL_CONJ_CONTRA_CTXT (← DISCH_CONJ t2 th1)))
      (do MKIMPR_CONJ_CONTRA_CTXT (← apply_with_context c t1 .Contra t2))

/-- Consider two implicational conversions `ic1`, `ic2`.  Suppose `ic1 Co A` returns
`B ==> A`, and `ic2 Co C` returns `D ==> C`, then `DISJ_IMPCONV ic1 ic2 Co (A \/ C)` returns
`B \/ D ==> A \/ C`.  Suppose `ic1 Contra A` returns `A ==> B`, and `ic2 Contra C` returns
`C ==> D`, then `DISJ_IMPCONV ic1 ic2 Contra (A \/ B)` returns `A \/ B ==> C \/ D`. -/
def DISJ_CTXIMPCONV : CtxImpConv → CtxImpConv := .lift fun c v t => do
  let (t1, t2) ← dest_disj t
  orFail (do
      let th1 ← c.apply v t1
      orFail (do MKIMP_DISJ th1 (← c.apply v t2)) (MKIMPL_DISJ th1 t2))
    (do MKIMPR_DISJ t1 (← c.apply v t2))

/-- Consider two implicational conversions `ic1`, `ic2`.  Suppose `ic1 Contra A` returns
`A ==> B`, and `ic2 Co C` returns `D ==> C`, then `IMP_IMPCONV ic1 ic2 Co (A ==> C)` returns
`(B ==> D) ==> (A ==> C)`.  Suppose `ic1 Co A` returns `B ==> A`, and `ic2 Contra C` returns
`C ==> D`, then `IMP_IMPCONV ic1 ic2 Contra (A ==> C)` returns `(A ==> C) ==> (B ==> D)`.

Additionally takes the context into account, i.e., if `ic2 Co C` returns `B |- D ==> C`,
then `IMP_IMPCONV ic1 ic2 Co (A ==> C)` returns `|- (B ==> D) ==> (A ==> C)` (i.e., `B` does
not appear in the hypotheses). -/
def IMP_CTXIMPCONV : CtxImpConv → CtxImpConv := .lift fun c v t => do
  let (t1, t2) ← dest_imp t
  orFail (do
      let v' := v.neg
      let th1 ← c.apply v' t1
      let t1' ← imp_conv_outcome th1 v'
      let t1s := Tset.union (Tset.strip_conj t1) (Tset.strip_conj t1')
      let c' ← c.augment t1s
      let mk := match v with
        | .Co => MKIMP_IMP_CO_CTXT
        | .Contra => MKIMP_IMP_CONTRA_CTXT
      orFail (do mk th1 (← DISCH_CONJ t1 (← DISCH_CONJ t1' (← c'.apply v t2))))
        (MKIMPL_IMP th1 t2))
    (do MKIMPR_IMP_CTXT (← apply_with_context c t1 v t2))

def IFF_CTXIMPCONV : CtxImpConv → CtxImpConv := .lift fun c v t => do
  let (t1, t2) ← dest_iff t
  let (lr, l, r) := match v with
    | .Co => (MKIMP_CO_IFF, MKIMPL_CO_IFF, MKIMPR_CO_IFF)
    | .Contra => (MKIMP_CONTRA_IFF, MKIMPL_CONTRA_IFF, MKIMPR_CONTRA_IFF)
  orFail (do
      let th1 ← c.apply v (← mk_imp (t1, t2))
      orFail (do
          let th2 ← c.apply v (← mk_imp (t2, t1))
          orFail (MKIMP_IFF th1 th2) (lr th1 th2))
        (l th1))
    (do r (← c.apply v (← mk_imp (t2, t1))))

/-- Consider an implicational conversion `ic`.  Suppose `ic Contra A` returns `A ==> B` then
`NOT_IMPCONV ic Co ~A` returns `~B ==> ~A`.  Suppose `ic Co A` returns `B ==> A` then
`NOT_IMPCONV ic Contra ~A` returns `~A ==> ~B`. -/
def NOT_CTXIMPCONV : CtxImpConv → CtxImpConv := .lift fun c v t => do
  MKIMP_NOT (← c.apply v.neg (← dest_neg t))

def QUANT_CTXIMPCONV (mkimp : Term → Thm → HolM Thm) (sel : Term → HolM (Term × Term)) :
    CtxImpConv → CtxImpConv := .lift fun c v t => do
  let (x, b) ← sel t
  let c' ← c.diminish x
  mkimp x (← c'.apply v b)

/-- Consider an implicational conversion `ic`.  Suppose `ic Co A` returns `B ==> A` then
`FORALL_IMPCONV ic Co (!x.A)` returns `(!x.B) ==> (!x.A)`.  Suppose `ic Contra A` returns
`A ==> B` then `FORALL_IMPCONV ic Contra (!x.A)` returns `(!x.A) ==> (!x.B)`. -/
def FORALL_CTXIMPCONV : CtxImpConv → CtxImpConv := QUANT_CTXIMPCONV MKIMP_FORALL dest_forall

/-- Consider an implicational conversion `ic`.  Suppose `ic Co A` returns `B ==> A` then
`EXISTS_IMPCONV ic Co (?x.A)` returns `(?x.B) ==> (?x.A)`.  Suppose `ic Contra A` returns
`A ==> B` then `EXISTS_IMPCONV ic Contra (?x.A)` returns `(?x.A) ==> (?x.B)`. -/
def EXISTS_CTXIMPCONV : CtxImpConv → CtxImpConv := QUANT_CTXIMPCONV MKIMP_EXISTS dest_exists

/-- `:bool->bool->bool` -/
def iff_ty : Ty := .fn .bool (.fn .bool .bool)

/-- Applies an implicational conversion on the subformula(s) of the input term. -/
def SUB_CTXIMPCONV : CtxImpConv → CtxImpConv := .lift fun c v t => do
  let (n, ty) ← dest_const (strip_comb t).1
  let f ← sub n ty
  (f c).apply v t
where
  sub (n : String) (ty : Ty) : HolM (CtxImpConv → CtxImpConv) :=
    match n with
    | "==>" => return IMP_CTXIMPCONV
    | "/\\" => return CONJ_CTXIMPCONV
    | "\\/" => return DISJ_CTXIMPCONV
    | "!" => return FORALL_CTXIMPCONV
    | "?" => return EXISTS_CTXIMPCONV
    | "~" => return NOT_CTXIMPCONV
    | _ => if n == "=" && ty == iff_ty then return IFF_CTXIMPCONV else failwith "SUB_CTXIMPCONV"

/-- Takes a theorem which results of an implicational conversion and applies another
implicational conversion on the outcome. -/
def bind_ctximpconv (c : CtxImpConv) (v : Variance) (th : Thm) : IM Thm :=
  bind_impconv c.apply v th

def BIND_CTXIMPCONV : CtxImpConv → WithContext (Variance → Thm → IM Thm) :=
  .lift bind_ctximpconv

/-- Sequential combinator. -/
def THEN_CTXIMPCONV : CtxImpConv → CtxImpConv → CtxImpConv := .lift2 fun c1 c2 v t => do
  bind_ctximpconv c2 v (← c1.apply v t)

/-- Try combinator -/
def TRY_CTXIMPCONV : CtxImpConv → CtxImpConv := .lift fun c v t =>
  orFail (orUnchanged (c.apply v t) (ALL_IMPCONV v t)) (ALL_IMPCONV v t)

/-- Applies the first of two implicational conversions that succeeds. -/
def ORELSE_CTXIMPCONV : CtxImpConv → CtxImpConv → CtxImpConv := .lift2 fun c1 c2 v t =>
  orFail (c1.apply v t) (c2.apply v t)

/-- Makes an implicational conversion fail if applying it leaves a term unchanged. -/
def CHANGED_CTXIMPCONV : CtxImpConv → CtxImpConv := .lift fun c v t => do
  let th ← c.apply v t
  let (l, r) ← dest_imp (concl th)
  if aconv l r then failwith (α := Thm) "CHANGED_CTXIMPCONV" else return th

def UNCHANGED_OF_FAIL_CTXIMPCONV : CtxImpConv → CtxImpConv := .lift fun c v t =>
  orFail (c.apply v t) raise_unchanged

/-- Applies the conversions one after the other, again and again, until all of them raise
`Unchanged`. -/
partial def REPEAT_UNCHANGED_CTXIMPCONV (cs : List CtxImpConv) : CtxImpConv :=
  .With_context
    (fun v t => do loop v false (← IMP_REFL t) cs)
    (fun ts => show HolM _ from do
      return REPEAT_UNCHANGED_CTXIMPCONV (← cs.mapM (·.augment ts)))
    (fun x => show HolM _ from do
      return REPEAT_UNCHANGED_CTXIMPCONV (← cs.mapM (·.diminish x)))
where
  loop (v : Variance) (changed : Bool) (acc : Thm) : List CtxImpConv → IM Thm
    | [] => if changed then loop v false acc cs else return acc
    | c :: cs' => do
      match ← orUnchanged (do return some (← bind_ctximpconv c v acc)) (return none) with
      | some acc' => loop v true acc' cs'
      | none => loop v changed acc cs'

/-- Whether a conversion is applied to an atom, or to a formula made of others. -/
inductive Atomic where
  | Atomic
  | Non_atomic

partial def DEPTH_CTXIMPCONV.self (c : WithContext (Atomic → ImpConv)) : ImpConv := fun v t => do
  let sub : IM (Except String Thm) := do
    return .ok (← (SUB_CTXIMPCONV (.lift DEPTH_CTXIMPCONV.self c)).apply v t)
  match ← catchFailure sub fun s => return .error s with
  | .ok th1 => orFail (bind_impconv (c.apply .Non_atomic) v th1) (return th1)
  | .error "SUB_CTXIMPCONV" =>
    let th1 ← c.apply .Atomic v t
    orFail (bind_impconv (DEPTH_CTXIMPCONV.self c) v th1) (return th1)
  | .error _ => c.apply .Non_atomic v t

def DEPTH_CTXIMPCONV (c : WithContext (Atomic → ImpConv)) : CtxImpConv :=
  UNCHANGED_OF_FAIL_CTXIMPCONV (.lift DEPTH_CTXIMPCONV.self c)

partial def TOP_DEPTH_CTXIMPCONV.self (c : CtxImpConv) : ImpConv := fun v t =>
  orFail (do
      let th ← c.apply v t
      orFail (bind_impconv (TOP_DEPTH_CTXIMPCONV.self c) v th) (return th))
    ((SUB_CTXIMPCONV (.lift TOP_DEPTH_CTXIMPCONV.self c)).apply v t)

def TOP_DEPTH_CTXIMPCONV (c : CtxImpConv) : CtxImpConv :=
  UNCHANGED_OF_FAIL_CTXIMPCONV (.lift TOP_DEPTH_CTXIMPCONV.self c)

partial def ONCE_DEPTH_CTXIMPCONV.self (c : WithContext (Atomic → ImpConv)) : ImpConv :=
  fun v t =>
    catchFailure ((SUB_CTXIMPCONV (.lift ONCE_DEPTH_CTXIMPCONV.self c)).apply v t) fun s =>
      if s == "SUB_CTXIMPCONV" then c.apply .Atomic v t else c.apply .Non_atomic v t

def ONCE_DEPTH_CTXIMPCONV (c : WithContext (Atomic → ImpConv)) : CtxImpConv :=
  UNCHANGED_OF_FAIL_CTXIMPCONV (.lift ONCE_DEPTH_CTXIMPCONV.self c)

def CTXIMPCONV_RULE (c : CtxImpConv) (th : Thm) : HolM Thm := IMPCONV_RULE c.apply th

/-- The assumptions of the goal are the context.  This includes `fail_if_unchanged`. -/
def CTXIMPCONV_TAC (cnv : CtxImpConv) : Tactic := return fun g => do
  let cnv' ← cnv.augment (g.1.map fun p => concl p.2)
  (← IMPCONV_TAC cnv'.apply) g

/-! ### Rewrite implicational conversion -/

/-- Given a theorem `H1,...,Hn |- P ==> l = r`, returns the variables that occur in `P` and `r`
but not in the rest.  Basically represents the variables that are introduced by the
implicational rewrite (similar status as variables occurring in the r.h.s. of a rewrite but
not in the l.h.s.). -/
def indep_vars (th : Thm) : HolM (List Term) := do
  let (hs, c) := dest_thm (← SPEC_ALL th)
  let (p, c) ← dest_imp c
  let all_vars := union (frees p) (frees (← rhs c))
  let dep_vars := union (frees (← lhs c)) (freesl hs)
  return subtract all_vars dep_vars

/-- Given a list of variables to avoid `[v1,...,vk]`, a theorem of the form
`hs |- !x1...xn. p ==> !y1...ym. l = r`, and a term `t`, matches `t` with `l`, yielding the
substitution `s`, and returns the theorem `s(hs) |- !z1...zp. s(p) ==> s(l) = s(r)` where
`z1`, ..., `zp` are the variables among `x1`, ..., `xn`, `y1`, ..., `ym` that are not
instantiated by `s`, and renamed so as to avoid `v1`, ..., `vk`. -/
def GEN_IMPREWR_CONV (avs : List Term) (th : Thm) (t : Term) : HolM Thm := do
  let sel (tm : Term) : HolM Term := do lhs (strip_forall (← dest_imp tm).2).2
  let th' ← (← GEN_PART_MATCH_ALL sel th) t
  VARIANT_RULE avs (GENL (← indep_vars th') th')

/-- A conversion which returns not only a theorem but also a term which is one of the
theorem's hypotheses, and a list of terms which are the variables newly introduced by the
conversion.  See `IMPREWR_CONV` for an example. -/
abbrev AnnotConv := Term → HolM (Thm × Option Term × List Term)

/-- Takes a list of variables to avoid `av`, a theorem `th` of the form
`h1,..,hk |- !x1...xn. p ==> !y1...ym. l = r`, and a term `t` and returns a conversion with
hypotheses defined as follows: for a term `t`, if `t` matches `l` with substitution `s`,
then return the theorem `h1,...,hk,s(p) |- t = s(r)` and `s(p)`.

The purpose of the conversion with hypothesis is to be able to distinguish which hypothesis
comes from the input theorem and which is added by the conversion itself. -/
def IMPREWR_CONV (th : Thm) (avs : List Term) : AnnotConv := fun t => do
  let (vs, uh) ← SPEC_VARS (← GEN_IMPREWR_CONV avs th t)
  let (u, _) ← dest_imp (concl uh)
  return (← UNDISCH uh, some u, Tset.of_list vs)

def REWR_ANNOTCONV (th : Thm) (_avs : List Term) : AnnotConv := fun t => do
  let th' ← apply_conv (PART_MATCH lhs th) t
  let (_, t') ← dest_binary_blind (concl th')
  let new_vars := Tset.frees t'
  let old_vars := Tset.union (Tset.frees t) (Tset.freesl (hyp th'))
  return (th', none, Tset.subtract new_vars old_vars)

def ORDER_ANNOTCONV (cnv : AnnotConv) : AnnotConv := fun t => do
  let res ← cnv t
  let (l, r) ← dest_binary_blind (concl res.1)
  if term_order l r then return res else failwith "ORDER_ANNOTCONV"

/-- Takes a theorem, and returns a pattern with the corresponding conversion with hypotheses
(which also takes variables to avoid).

Special cases:
* usual term rewriting is handled with `REWR_CONV` instead of introducing a fake premise.
  Might be useful though to introduce a fake premise since the conversion would benefit from
  a better handling of variables occurring in the r.h.s. but not in the l.h.s.
* a theorem of the form `p ==> c` where `c` is not equational is turned into `p ==> c = T`
* a theorem of the form `p ==> ~c` is turned into `p ==> c = F` -/
def pat_cnv_of_thm (th : Thm) : HolM (Term × (List Term → AnnotConv)) := do
  let th ← SPEC_ALL th
  let lconsts := freesl (hyp th)
  let imprewr_concl (f : HolM Thm → HolM Thm) : HolM (List Term → AnnotConv) :=
    return IMPREWR_CONV (← GEN_MAP_CONCLUSION (fun th => f th) th)
  match concl th with
  | t@(.comb (.comb (.const "=" _) l) r) =>
    let loops ← if free_in l r then pure true else
      pure ((← can (term_match lconsts r l)) && (← can (term_match lconsts l r)))
    if loops then return (t, REWR_ANNOTCONV (← MAP_FORALL_BODY (fun th => EQT_INTRO th) th))
    else return (l, REWR_ANNOTCONV th)
  | t@(.comb (.comb (.const "==>" _) p) c) =>
    -- whether the pattern `r` matches `l`
    let matches_ (l r : Term) : HolM Bool := can (fo_term_match lconsts r l)
    match c with
    | .comb (.comb (.const "=" _) l) r =>
      let loops ← if free_in l r then pure true else
        pure (((← matches_ l r) && (← matches_ r l)) || is_var l)
      if loops then
        if ← matches_ p c then return (t, REWR_ANNOTCONV (← EQT_INTRO th))
        else return (c, ← imprewr_concl EQT_INTRO)
      else return (l, IMPREWR_CONV th)
    | .comb (.const "~" _) l => return (l, ← imprewr_concl EQF_INTRO)
    | l => return (l, ← imprewr_concl EQT_INTRO)
  | .comb (.const "~" _) l => return (l, REWR_ANNOTCONV (← EQF_INTRO th))
  | .const "T" _ => failwith "pat_cnv_of_thm"
  | l => return (l, REWR_ANNOTCONV (← EQT_INTRO th))

/-- An element of a net: the conversion, the free variables of the hypotheses of the theorem
and the theorem. -/
structure ImpRewr where
  cnv : List Term → AnnotConv
  vs : List Term
  th : Thm

abbrev ImpNet := Fo_nets.FoNet ImpRewr

private def net_of_thm_with (pat_cnv : Thm → HolM (Term × (List Term → AnnotConv)))
    (th : Thm) (net : ImpNet) : HolM ImpNet := do
  match ← attempt? (pat_cnv th) with
  | none => return net
  | some (p, cnv) =>
    let vs := Tset.freesl (hyp th)
    Fo_nets.enter vs (p, { cnv, vs, th }) net

def impconv_net_of_thm : Thm → ImpNet → HolM ImpNet := net_of_thm_with pat_cnv_of_thm

def patterns_of_thm (th : Thm) : HolM Term := return (← pat_cnv_of_thm th).1

/-- Apply a conversion net to the term at the top level, taking avoided variables as
parameter too. -/
def REWRITES_IMPCONV (net : ImpNet) (avs : List Term) : AnnotConv := fun t =>
  tryfind (fun e => e.cnv avs t) (Fo_nets.lookup t net)

/-- `ABS_CONV` for conversions with a further result; that of the last application of the
conversion is returned. -/
def ABS_ANNOTCONV {β : Type} (conv : Term → HolM (Thm × β)) (v bod : Term) : HolM (Thm × β) := do
  let (th, x) ← conv bod
  tryCatch (return (← ABS v th, x)) fun _ => do
    let renamed (avoid : List Term) : HolM (Term × Thm × β) := do
      let gv := mk_genvar (genvar_index avoid, type_of v)
      return (gv, ← conv (← vsubst [(gv, v)] bod))
    let avoid := bod :: hyp th
    let (gv, gth, x) ← renamed avoid
    let (gth, x) ← tryCatch (return (← ABS gv gth, x)) fun _ => do
      let (gv', gth', x') ← renamed (avoid ++ hyp gth)
      return (← ABS gv' gth', x')
    return (← renameBack v gth, x)

namespace IMPREWR_CTXCONV

abbrev AvConv := List Term → AnnotConv

/-- `c1 ++ c2`: a conversion that needs a hypothesis is the last one. -/
def seq (c1 c2 : AvConv) : AvConv := fun avs t => do
  let c1t ← c1 avs t
  match c1t with
  | (_, some _, _) => return c1t
  | (th1, none, vs1) =>
    tryCatch (do
      let (th2, ho2, vs2) ← c2 (Tset.union vs1 avs) (← rand (concl th1))
      return (← TRANS th1 th2, ho2, Tset.union vs1 vs2)) fun _ => return c1t
/-- `c1 + c2` -/
def seqOr (c1 c2 : AvConv) : AvConv := fun avs t =>
  tryCatch (seq c1 c2 avs t) fun _ => c2 avs t
/-- `!c` -/
partial def rep (c : AvConv) : AvConv := fun avs t => seq c (rep c) avs t

def COMB_QCONV (c : AvConv) (avs : List Term) (l r : Term) :
    HolM (Thm × Option Term × List Term) :=
  tryCatch (do
    match ← c avs l with
    | (th, some ho, vs) => return (← AP_THM th r, some ho, vs)
    | (th1, none, vs1) =>
      tryCatch (do
        let (th2, ho2, vs2) ← c (Tset.union vs1 avs) r
        return (← MK_COMB (th1, th2), ho2, Tset.union vs1 vs2))
        fun _ => return (← AP_THM th1 r, none, vs1))
  fun _ => do
    let (th2, ho2, vs2) ← c avs r
    return (← AP_TERM l th2, ho2, vs2)

def SUB_QCONV (c : AvConv) : AvConv := fun avs t =>
  match t with
  | .comb l r => COMB_QCONV c avs l r
  | .abs x ty b =>
    let v : Term := .var x ty
    ABS_ANNOTCONV (c (Tset.insert avs v)) v b
  | _ => failwith "SUB_QCONV"

partial def top_depth (c : AvConv) : AvConv := fun avs t =>
  seqOr (rep c) (seq (SUB_QCONV (top_depth c)) (top_depth c)) avs t

/-- Remove the theorems that have the variable free in a hypothesis. -/
def diminishNet (net : ImpNet) (v : Term) : ImpNet × List Thm :=
  let (net', es) := Fo_nets.filter (fun e => !Tset.mem v e.vs) net
  (net', es.map (·.th))

/-- `basic` has the basic rewrites. -/
partial def self (basic : ConvNet) (net : ImpNet) (ths : List Thm) :
    WithContext (Atomic → AnnotConv) :=
  let avs := Tset.flat_revmap (fun th => Tset.freesl (hyp th)) ths
  let cnv : AvConv := fun avs t =>
    tryCatch (REWRITES_IMPCONV net avs t) fun _ => return (← REWRITES_CONV basic t, none, [])
  .With_context
    (fun a t =>
      let f := match a with
        | .Atomic => top_depth cnv
        | .Non_atomic => cnv
      f (Tset.union (Tset.frees t) avs) t)
    (fun ts => show HolM _ from do
      let ths' ← ts.mapM fun t => ASSUME t
      let ths'' := (← MP_CLOSURE ths' ths') ++ ths' ++ (← MP_CLOSURE ths ths')
      return self basic (← itlistM impconv_net_of_thm ths'' net) (ths'' ++ ths))
    (fun v => show HolM _ from do
      let (net', ths) := diminishNet net v
      return self basic net' ths)

end IMPREWR_CTXCONV

def extra_basic_rewrites : HolM (List Thm) := do
  itlistM (fun th => mk_rewrites false th) (← runAll [NOT_FORALL_THM, NOT_IMP]) []

def IMPREWR_CTXCONV [BasicConvs] (ths : List Thm) : HolM (WithContext (Atomic → AnnotConv)) := do
  let bigger_net ← nets_of_thms false (← extra_basic_rewrites) (← basic_net)
  return IMPREWR_CTXCONV.self bigger_net (← itlistM impconv_net_of_thm ths Fo_nets.empty_net) ths

/-! ### Some useful implicational conversions -/

/-- The implication, in the direction given by the variance, for a result of a conversion with
hypotheses.  Adds existential quantifications for variables introduced by the rewrite.
(Upstream this code is repeated in the two following functions.) -/
def imp_of_annot (v : Variance) : Thm × Option Term × List Term → HolM Thm
  | (th, ho, new_vars) => do
    let (th1, th2) ← EQ_IMP_RULE th
    match v with
    | .Co =>
      let (p, th2') ← UNDISCH_TERM th2
      itlistM (fun v th =>
          tryCatch (REWR_RULE IMP_EXIST (GEN v th)) fun _ => return th)
        new_vars (← DISCH_IMP_IMP (p :: ho.toList) th2')
    | .Contra =>
      let th1' ← match ho with
        | none => pure th1
        | some h => REWR_RULE IMP_SYM (DISCH h th1)
      if new_vars.isEmpty then return th1' else
      MAP_CONCLUSION
        (itlistM (fun v th => tryCatch (GEN v th) fun _ => return th) new_vars) th1'

/-- Takes a conversion with hypotheses (with context) and makes an implicational conversion
out of it.  Basically turns a rewrite with hypotheses into an implicational rewrite without
hypotheses. -/
def REWR_IMPCONV_OF_CONV :
    WithContext (Atomic → AnnotConv) → WithContext (Atomic → ImpConv) := .lift fun c a v t => do
  let res ← imp_of_annot v (← c.apply a t)
  let (t1, t2) ← dest_imp (concl res)
  if t1 == t2 then raise_unchanged else return res

/-- Applies the implicational rewrite, with context simplifications. -/
def REWRITE_CTXIMPCONV [BasicConvs] (ths : List Thm) : HolM CtxImpConv := do
  return DEPTH_CTXIMPCONV (REWR_IMPCONV_OF_CONV (← IMPREWR_CTXCONV ths))

/-! ### Interface -/

/-- Preprocessor.  For now takes a theorem of the form `p ==> c1 /\ ... /\ ck` and returns the
list of theorems `p ==> c1`, ..., `p ==> ck`. -/
def preprocess (th : HolM Thm) : HolM (List Thm) := CONJUNCTS (IMPLY_AND th)

end Impconv

open Impconv

/-- Tactic for implicational rewrite: replaces any occurrence of `l` by `r` for each theorem
`!x1... xn. P ==> !y1... ym. l = r` of the list, even if `P` does not hold. -/
def IMP_REWRITE_TAC [BasicConvs] (ths : List (HolM Thm)) : Tactic := do
  CTXIMPCONV_TAC (← REWRITE_CTXIMPCONV (← ths.mapM preprocess).flatten)

/-- As `IMP_REWRITE_TAC`, but uses the theorems sequentially instead of simultaneously. -/
def SEQ_IMP_REWRITE_TAC [BasicConvs] (ths : List (HolM Thm)) : Tactic := do
  let cnvs ← ths.mapM fun th => do REWRITE_CTXIMPCONV (← preprocess th)
  match cnvs with
  | [] => CTXIMPCONV_TAC (← REWRITE_CTXIMPCONV [← TRUTH])
  | [cnv] => CTXIMPCONV_TAC cnv
  | _ => CTXIMPCONV_TAC (REPEAT_UNCHANGED_CTXIMPCONV cnvs)

namespace Impconv

/-- Tactic for implicational rewrite with assumptions. -/
def ASM_IMP_REWRITE_TAC [BasicConvs] : List (HolM Thm) → Tactic := ASM IMP_REWRITE_TAC

/-- Cases-like conversion for implicational theorems, i.e., for a theorem of the form
`h1,..,hk |- !x1...xn. p ==> !y1...ym. l = r`, and a term `t`, return
`(p ==> t') /\ (~p ==> t)`, where `t'` is the result of rewriting `t` by `l=r`. -/
def CASE_REWR_IMPCONV_OF_CONV :
    WithContext (Atomic → AnnotConv) → WithContext (Atomic → ImpConv) := .lift fun c a v t => do
  match ← c.apply a t with
  | (_, none, _) => failwith (α := Thm) "CASE_REWR_IMPCONV_OF_CONV"
  | (th, some h, _) =>
    let th' ← DISCH h th
    let th'' ← tryCatch (α := Thm) (m := HolM) (MATCH_MP MP_LEM1 th') fun _ => MATCH_MP MP_LEM2 th'
    imp_conv_of_conv (REWR_CONV th'') v t

def CASE_REWRITE_CTXIMPCONV [BasicConvs] (ths : List Thm) : HolM CtxImpConv := do
  return ONCE_DEPTH_CTXIMPCONV (CASE_REWR_IMPCONV_OF_CONV (← IMPREWR_CTXCONV ths))

end Impconv

/-- Tactic for casewise rewriting: turns an atom `A` containing an instance of `l` into
`(P ==> A') /\ (~P ==> A)`, for a theorem `!x1... xn. P ==> !y1... ym. l = r`.

If nothing can be rewritten, it fails with "Unchanged".  Upstream it raises the exception
`Unchanged` then, which `ORELSE` and `TRY` do not catch. -/
def CASE_REWRITE_TAC [BasicConvs] (th : HolM Thm) : Tactic := do
  CTXIMPCONV_TAC (← CASE_REWRITE_CTXIMPCONV (← preprocess th))

namespace Impconv

/-! ### Implicational conversions with multiple results -/

/-- Multiple implicational conversion (`imp_mconv`).  These do not raise `Unchanged`. -/
abbrev ImpMConv := Variance → Term → HolM (List Thm)
abbrev CtxImpMConv := WithContext ImpMConv

def mapply_with_context (c : CtxImpMConv) (ctx : Term) (v : Variance) (t : Term) :
    HolM (List Thm) := do
  (← (← c.augment (Tset.strip_conj ctx)).apply v t).mapM (DISCH_CONJ ctx)

/-- Consider two multiple implicational conversions `ic1`, `ic2`.  Suppose `ic1 Co A` returns a
list `[B1 ==> A; ...; Bk ==> A]`, and `ic2 Co C` returns `[D1 ==> C; ...; Dn ==> C]`, then
`CONJ_IMPMCONV ic1 ic2 Co (A /\ C)` returns
`[B1 /\ C ==> A /\ C; ...; Bk /\ C ==> A /\ C; A /\ D1 ==> A /\ C; ...; Dn ==> A /\ C]`.

And similarly for the contravariant case. -/
def CONJ_CTXIMPMCONV : CtxImpMConv → CtxImpMConv := .lift fun c v t => do
  let (t1, t2) ← dest_conj t
  let (left, right) := match v with
    | .Co => (MKIMPL_CONJ_CO2_CTXT, MKIMPR_CONJ_CO_CTXT)
    | .Contra => (MKIMPL_CONJ_CONTRA_CTXT, MKIMPR_CONJ_CONTRA_CTXT)
  let th1s ← (← mapply_with_context c t2 v t1).mapM left
  let th2s ← (← mapply_with_context c t1 v t2).mapM right
  return th1s ++ th2s

/-- Consider two multiple implicational conversions `ic1`, `ic2`.  Suppose `ic1 Co A` returns a
list `[B1 ==> A; ...; Bk ==> A]`, and `ic2 Co C` returns `[D1 ==> C; ...; Dn ==> C]`, then
`DISJ_IMPMCONV ic1 ic2 Co (A \/ C)` returns
`[B1 \/ C ==> A \/ C; ...; Bk \/ C ==> A \/ C; A \/ D1 ==> A \/ C; ...; Dn ==> A \/ C]`.

And similarly for the contravariant case. -/
def DISJ_CTXIMPMCONV : CtxImpMConv → CtxImpMConv := .lift fun c v t => do
  let (t1, t2) ← dest_disj t
  let th1s ← (← c.apply v t1).mapM (MKIMPL_DISJ · t2)
  let th2s ← (← c.apply v t2).mapM (MKIMPR_DISJ t1)
  return th1s ++ th2s

/-- Consider two multiple implicational conversions `ic1`, `ic2`.  Suppose `ic1 Contra A`
returns a list `[A ==> B1; ...; A ==> Bk]`, and `ic2 Co C` returns
`[D1 ==> C; ...; Dn ==> C]`, then `IMP_IMPMCONV ic1 ic2 Co (A ==> C)` returns
`[(B1 ==> C) ==> (A ==> C); ...; (Bk ==> C) ==> (A ==> C); (A ==> D1) ==> (A ==> C); ...;
(A ==> Dn) ==> (A ==> C)]`.

And similarly for the contravariant case. -/
def IMP_CTXIMPMCONV (c : CtxImpMConv) : CtxImpMConv :=
  .With_context
    (fun v t => do
      let (t1, t2) ← dest_imp t
      let th1s ← (← c.apply v.neg t1).mapM (MKIMPL_IMP · t2)
      let th2s ← (← mapply_with_context c t1 v t2).mapM MKIMPR_IMP_CTXT
      return th1s ++ th2s)
    -- `CONJ_CTXIMPMCONV` is as upstream; `SUB_CTXIMPMCONV` uses only the first component
    (fun ts => show HolM _ from do return CONJ_CTXIMPMCONV (← c.augment ts))
    (fun x => show HolM _ from do return CONJ_CTXIMPMCONV (← c.diminish x))

/-- Upstream this is a second `IFF_CTXIMPCONV`. -/
def IFF_CTXIMPMCONV : CtxImpMConv → CtxImpMConv := .lift fun c v t => do
  let (t1, t2) ← dest_iff t
  let (left, right) := match v with
    | .Co => (MKIMPL_CO_IFF, MKIMPR_CO_IFF)
    | .Contra => (MKIMPL_CONTRA_IFF, MKIMPR_CONTRA_IFF)
  let th1s ← (← c.apply v (← mk_imp (t1, t2))).mapM left
  let th2s ← (← c.apply v (← mk_imp (t2, t1))).mapM right
  return th1s ++ th2s

/-- Consider one multiple implicational conversion `ic`.  Suppose `ic Contra A` returns a list
`[A ==> B1; ...; A ==> Bk]`, then `NOT_IMPMCONV ic Co ~A` returns
`[~B1 ==> ~A; ...; ~Bk ==> ~A]`.

And similarly for the contravariant case. -/
def NOT_CTXIMPMCONV : CtxImpMConv → CtxImpMConv := .lift fun c v t => do
  (← try_list (c.apply v.neg) (← dest_neg t)).mapM MKIMP_NOT

def QUANT_CTXIMPMCONV (mkimp : Term → Thm → HolM Thm) (sel : Term → HolM (Term × Term)) :
    CtxImpMConv → CtxImpMConv := .lift fun c v t => do
  let (x, b) ← sel t
  let c' ← c.diminish x
  (← try_list (c'.apply v) b).mapM (mkimp x)

/-- Consider one multiple implicational conversion `ic`.  Suppose `ic Co A` returns a list
`[B1 ==> A; ...; Bk ==> A]`, then `FORALL_IMPMCONV ic Co (!x.A)` returns
`[(!x.B1) ==> (!x.A); ...; (!x.Bk) ==> (!x.A)]`.

And similarly for the contravariant case. -/
def FORALL_CTXIMPMCONV : CtxImpMConv → CtxImpMConv := QUANT_CTXIMPMCONV MKIMP_FORALL dest_forall

/-- Consider one multiple implicational conversion `ic`.  Suppose `ic Co A` returns a list
`[B1 ==> A; ...; Bk ==> A]`, then `EXISTS_IMPMCONV ic Co (?x.A)` returns
`[(?x.B1) ==> (?x.A); ...; (?x.Bk) ==> (?x.A)]`.

And similarly for the contravariant case. -/
def EXISTS_CTXIMPMCONV : CtxImpMConv → CtxImpMConv := QUANT_CTXIMPMCONV MKIMP_EXISTS dest_exists

/-- Applies a multiple implicational conversion on the subformula(s) of the input term. -/
def SUB_CTXIMPMCONV : CtxImpMConv → CtxImpMConv := .lift fun c v t => do
  let (n, ty) ← dest_const (strip_comb t).1
  let f ← sub n ty
  (f c).apply v t
where
  sub (n : String) (ty : Ty) : HolM (CtxImpMConv → CtxImpMConv) :=
    match n with
    | "==>" => return IMP_CTXIMPMCONV
    | "/\\" => return CONJ_CTXIMPMCONV
    | "\\/" => return DISJ_CTXIMPMCONV
    | "!" => return FORALL_CTXIMPMCONV
    | "?" => return EXISTS_CTXIMPMCONV
    | "~" => return NOT_CTXIMPMCONV
    | _ => if n == "=" && ty == iff_ty then return IFF_CTXIMPMCONV else failwith "SUB_CTXIMPMCONV"

partial def DEPTH_CTXIMPMCONV.self (c : WithContext (Atomic → ImpMConv)) : ImpMConv :=
  fun v t =>
    tryCatch (do
      let ths ← (SUB_CTXIMPMCONV (.lift DEPTH_CTXIMPMCONV.self c)).apply v t
      return (← c.apply .Non_atomic v t) ++ ths)
    fun s => if s == "SUB_CTXIMPMCONV" then c.apply .Atomic v t else failwith s

/-- Applies a multiple implicational conversion once to the first suitable sub-term(s)
encountered in bottom-up order. -/
def DEPTH_CTXIMPMCONV : WithContext (Atomic → ImpMConv) → CtxImpMConv :=
  .lift DEPTH_CTXIMPMCONV.self

/-! ### Rewrite implicational conversions -/

/-- Multiple conversion with hypotheses (`annot_mconv`). -/
abbrev AnnotMConv := Term → HolM (List (Thm × Option Term × List Term))

/-- As `pat_cnv_of_thm`, but loops are not avoided. -/
def target_pat_cnv_of_thm (th : Thm) : HolM (Term × (List Term → AnnotConv)) := do
  let th ← SPEC_ALL th
  match concl th with
  | .comb (.comb (.const "=" _) l) _ => return (l, REWR_ANNOTCONV th)
  | .comb (.comb (.const "==>" _) _) c =>
    let (pat, th') ← match c with
      | .comb (.comb (.const "=" _) l) _ => pure (l, th)
      | .comb (.const "~" _) l => do
        pure (l, ← GEN_MAP_CONCLUSION (fun th => EQF_INTRO th) th)
      | _ => do pure (c, ← GEN_MAP_CONCLUSION (fun th => EQT_INTRO th) th)
    return (pat, IMPREWR_CONV th')
  | .comb (.const "~" _) l => return (l, REWR_ANNOTCONV (← EQF_INTRO th))
  | .const "T" _ => failwith "target_pat_cnv_of_thm"
  | l => return (l, REWR_ANNOTCONV (← EQT_INTRO th))

def target_impconv_net_of_thm : Thm → ImpNet → HolM ImpNet := net_of_thm_with target_pat_cnv_of_thm

def target_patterns_of_thm (th : Thm) : HolM Term := return (← target_pat_cnv_of_thm th).1

namespace DEEP_IMP_REWR_MCONV

def map_fst (f : Thm → HolM Thm) (p : Thm × Option Term × List Term) :
    HolM (Thm × Option Term × List Term) := return (← f p.1, p.2)

def COMB_MCONV (c : AnnotMConv) (l r : Term) : HolM (List (Thm × Option Term × List Term)) := do
  let ls ← (← c l).mapM (map_fst fun th => AP_THM th r)
  let rs ← (← c r).mapM (map_fst fun th => AP_TERM l th)
  return ls ++ rs

/-- As in `ABS_CONV`, `v` is renamed apart from `b` and the hypotheses at hand if necessary. -/
def ABS_MCONV (c : AnnotMConv) (v b : Term) : HolM (List (Thm × Option Term × List Term)) := do
  let ths ← c b
  tryCatch (ths.mapM (map_fst fun th => ABS v th)) fun _ => do
    let hyps (ths : List (Thm × Option Term × List Term)) (acc : List Term) : List Term :=
      itlist (fun (th, _, _) acc => hyp th ++ acc) ths acc
    let attempt (avoid : List Term) : HolM (Term × List (Thm × Option Term × List Term)) := do
      let gv := mk_genvar (genvar_index avoid, type_of v)
      return (gv, ← c (← vsubst [(gv, v)] b))
    let avoid := b :: hyps ths []
    let (gv, gths) ← attempt avoid
    let aths ← tryCatch (gths.mapM (map_fst fun th => ABS gv th)) fun _ => do
      let (gv', gths') ← attempt (hyps gths avoid)
      gths'.mapM (map_fst fun th => ABS gv' th)
    aths.mapM (map_fst (renameBack v))

def SUB_MCONV (c : AnnotMConv) : AnnotMConv
  | .comb l r => COMB_MCONV c l r
  | .abs x ty b => ABS_MCONV c (.var x ty) b
  | _ => return []

partial def top_depth (c : AnnotMConv) : AnnotMConv := fun t => do
  let ths ← SUB_MCONV (top_depth c) t
  return ths ++ (← c t)

partial def self (net : ImpNet) (ths : List Thm) : WithContext (Atomic → AnnotMConv) :=
  let avs := Tset.flat_revmap (fun th => Tset.freesl (hyp th)) ths
  .With_context
    (fun a t =>
      let avs' := Tset.union (Tset.frees t) avs
      let cnv : AnnotMConv := fun t => mapfilter (fun e => e.cnv avs' t) (Fo_nets.lookup t net)
      match a with
      | .Atomic => top_depth cnv t
      | .Non_atomic => cnv t)
    (fun _ => show HolM _ from return self net ths)
    (fun v => show HolM _ from do
      let (net', ths) := IMPREWR_CTXCONV.diminishNet net v
      return self net' ths)

end DEEP_IMP_REWR_MCONV

/-- Multiple conversion which returns all the possible rewrites (on one subterm only) by one
theorem. -/
def DEEP_IMP_REWR_MCONV (ths : List Thm) : HolM (WithContext (Atomic → AnnotMConv)) :=
  return DEEP_IMP_REWR_MCONV.self (← itlistM target_impconv_net_of_thm ths Fo_nets.empty_net) ths

/-- Takes a multiple conversion with hypotheses (which also takes a context as parameter) and
makes a multiple implicational conversion out of it.  Basically extends
`REWR_IMPCONV_OF_CONV` to the multiple conversion case. -/
def REWR_IMPMCONV_OF_MCONV :
    WithContext (Atomic → AnnotMConv) → WithContext (Atomic → ImpMConv) :=
  .lift fun c a v t => do (← c.apply a t).mapM (imp_of_annot v)

/-! ### Target rewriting -/

namespace HINT

def EXISTSs (i : TmInst) (p : Term) : HolM Thm := do
  let (codom, dom) := i.unzip
  let f (i : Term × Term) (ps : List Term) : HolM (List Term) := do
    return (← vsubst [i] (← dest_exists (← hd ps)).2) :: ps
  match ← rev_itlistM f i [← list_mk_exists (dom, p)] with
  | h :: ps =>
    rev_itlistM (fun (p, t) th => EXISTS (p, t) th) (← zip ps codom.reverse) (← ASSUME h)
  | [] => failwith "EXISTSs" -- impossible

/-- Match the `n`-th conjunct `b` to a fact. -/
def hmatch (vs : List Term) (n : Nat) (b : Term) : HolM (Term → HolM (TmInst × Nat)) := do
  let (lvs, lcs) := (variables b).partition (mem · vs)
  if lvs.isEmpty then failwith "EXISTS_CTXIMPCONV" else
  return fun h => do
    let (_, i, j) ← term_match lcs b h
    if j.any fun (a, b) => a != b then failwith "EXISTS_CTXIMPCONV" else
    return (if i.isEmpty then lvs.zip lvs else i, n)

def conv (ts : List Term) (v : Variance) (t : Term) : HolM Thm := do
  match v, t with
  | .Co, .comb (.const "?" _) _ =>
    let (vs, b) := strip_exists t
    let bs := Impconv.strip_conj b
    let (s, n) ← tryfind_fun
      (← mapfilteri (fun n b => do let f ← hmatch vs n b; return tryfind f) bs) ts
    let th ← EXISTSs (vs.map fun v => (rev_assocd v s v, v)) b
    let th' ← DISCH_HD th
    let (h, _) ← dest_imp (concl th')
    match Impconv.strip_conj h with
    | [] | [_] => DISCH T_ th
    | hs =>
      let (hs1, hs') ← chop_list n hs
      let h' :: hs2 := hs' | failwith "EXISTS_CTXIMPCONV" -- impossible
      let hs_th ← CONJ_ACI_RULE (mk_eq (h, ← list_mk_conj (h' :: (hs1 ++ hs2))))
      let th1 ← CONV_RULE (LAND_CONV (REWR_CONV hs_th)) th'
      let th2 ← UNDISCH (CONV_RULE (REWR_CONV IMP_CONJ) th1)
      let vs' := subtract vs (s.map Prod.snd)
      itlistM (fun v th =>
        tryCatch (REWR_RULE LEFT_FORALL_IMP_THM (GEN v th)) fun _ => return th) vs' th2
  | _, _ => failwith "EXISTS_CTXIMPCONV"

partial def self (ts : List Term) : CtxImpConv :=
  .With_context (fun v t => conv ts v t)
    (fun ts' => show HolM _ from return self (Tset.union ts' ts))
    (fun _ => show HolM _ from return self ts)

end HINT

/-- Instantiates an existential formula by a fact of the context that matches one of its
conjuncts.  Upstream this is a second `EXISTS_CTXIMPCONV`. -/
def HINT_EXISTS_CTXIMPCONV : CtxImpConv := HINT.self []

/-- Takes a theorem which results of an implicational conversion and applies a multiple
implicational conversion on the outcome. -/
def bind_impmconv (c : ImpMConv) (v : Variance) (th : Thm) : HolM (List Thm) := do
  let (t1, t2) ← dest_imp (concl th)
  match v with
  | .Co => (← c v t1).mapM fun th' => IMP_TRANS th' th
  | .Contra => (← c v t2).mapM fun th' => IMP_TRANS th th'

namespace TARGET_REWRITE_IMPCONV

/-- The union of ordered lists. -/
def flat (l : List (List Thm)) : List Thm := setify.uniq compare_thm (itlist merge l [])
where
  merge : List Thm → List Thm → List Thm
    | [], l2 => l2
    | l1, [] => l1
    | h1 :: t1, h2 :: t2 =>
      if thm_lt h1 h2 then h1 :: merge t1 (h2 :: t2) else h2 :: merge (h1 :: t1) t2

partial def search (one_step_sths : Thm → IM (List Thm)) (post : Thm → IM Thm) (ts : List Term)
    (v : Variance) (ths : List Thm) : IM Thm := do
  let pool := flat ((← ths.mapM one_step_sths).map fun l =>
    l.mergeSort fun a b => compare_thm a b != .gt)
  let st ← getThe HolState
  let is_one_sol (g : Term) (th : Thm) : HolM Bool := do
    let sel ← imp_conv_outcome th v
    return (find_term? (fun t => (fo_term_match [] g t).eval st matches .ok _) sel).isSome
  -- As upstream, only the first target counts, since `is_one_sol` returns a truth value and
  -- does not fail.
  let is_sol (th : Thm) : HolM Bool := do
    let g :: _ := ts | failwith "tryfind"
    is_one_sol g th
  let sol : IM (Option Thm) := do
    let th ← (findM is_sol pool : HolM Thm)
    return some (← post th)
  match ← orFail (orUnchanged sol (return none)) (return none) with
  | some th => return th
  | none =>
    if pool.isEmpty then failwith (α := Thm) "TARGET_REWRITE_IMPCONV: no path found" else
    search one_step_sths post ts v (← pool.mapM post)

end TARGET_REWRITE_IMPCONV

/-- Target rewrite implicational conversion: `TARGET_REWRITE_IMPCONV sths ts` is an
implicational conversion which applies all the possible implicational rewrites on the input
term until one of the resulting terms matches one of the terms in `ts`.

Note that we allow several target terms and not just one.  See `TARGET_REWRITE_TAC` for a
justification. -/
def TARGET_REWRITE_IMPCONV [BasicConvs] (sths : List Thm) (ts : List Term) : HolM ImpConv := do
  let PRE := (TRY_CTXIMPCONV (← REWRITE_CTXIMPCONV [])).apply
  let POST := TRY_CTXIMPCONV (TOP_DEPTH_CTXIMPCONV HINT_EXISTS_CTXIMPCONV)
  let step := (DEPTH_CTXIMPMCONV (REWR_IMPMCONV_OF_MCONV (← DEEP_IMP_REWR_MCONV sths))).apply
  return fun v t => do
    let post := bind_ctximpconv POST v
    let one_step_sths (uh : Thm) : IM (List Thm) := do
      let uh' ← orUnchanged (bind_impconv PRE v uh) (return uh)
      (← bind_impmconv step v uh').mapM post
    TARGET_REWRITE_IMPCONV.search one_step_sths post ts v [← IMP_REFL t]

end Impconv

/-- Tactic version of `TARGET_REWRITE_IMPCONV`: rewrites with the theorems `sths`, one position at
a time and in all possible ways, until implicational rewriting with `th` becomes possible,
and then rewrites with `th`.  As upstream, it often does not terminate if there is no way.

Since the target theorem is preprocessed, it can yield several theorems.  Therefore, there is
not just one possible target pattern but several. -/
def TARGET_REWRITE_TAC [BasicConvs] (sths : List (HolM Thm)) (th : HolM Thm) : Tactic := do
  let sths' := (← sths.mapM preprocess).flatten
  let ths ← preprocess th
  IMPCONV_TAC (THEN_IMPCONV (← TARGET_REWRITE_IMPCONV sths' (← ths.mapM patterns_of_thm))
    (imp_conv_of_ctx_imp_conv (← REWRITE_CTXIMPCONV ths)))

/-- Attempts to instantiate existential goals from the context: the assumptions, or the premises
of the implications where the existential subformula occurs. -/
def HINT_EXISTS_TAC : Tactic := CTXIMPCONV_TAC (TOP_DEPTH_CTXIMPCONV HINT_EXISTS_CTXIMPCONV)

end HOL
