import HOL.Library.Counterparts.Cart
import HOL.Mathlib.FiniteDomains
import HOL.Mathlib.ListOps

namespace HOL.Vec

theorem dim_fintype (N : Type) [Nonempty N] [Fintype N] : dim N = Fintype.card N := by
  rw [dim_eq, max_eq_left Nat.card_pos, Nat.card_eq_fintype_card]

theorem dim_fin (n : ℕ) [Nonempty (Fin n)] : dim (Fin n) = n := by
  rw [dim_fintype, Fintype.card_fin]

end HOL.Vec

namespace HOL.Mathlib
open Vec
variable {A M N : Type} [Nonempty A] [Nonempty M] [Nonempty N]

@[hol_native] theorem native_dimindex (s : N → Prop) :
    Const.dimindex s = max (Nat.card N) 1 := dim_eq N

@[hol_light_simp] theorem fintype_dim (N : Type) [Nonempty N] [Fintype N] :
    Fintype.card N = Const.dimindex (@Set.univ N) := (dim_fintype N).symm

@[hol_native] theorem native_lambda (g : ℕ → A) :
    (Const.lambda g : Fin (dim N) → A) = fun i => g (i.val + 1) := by
  let P := fun f : Fin (dim N) → A => ∀ i, 1 ≤ i ∧ i ≤ dim N → nth f i = g i
  have ex : ∃ f, P f := by
    refine ⟨fun i => g (i.val + 1), ?_⟩
    rintro (_ | i) ⟨lo, hi⟩
    · omega
    · rw [nth_succ _ (show i < dim N from hi)]
  have h : P (Const.lambda g) := Classical.epsilon_spec ex
  funext i
  have hi := h (i.val + 1) ⟨Nat.succ_pos _, i.isLt⟩
  rw [nth_succ _ i.isLt] at hi
  exact hi

omit [Nonempty A] in
@[hol_native] theorem native_nth (x : Fin (dim N) → A) (i : ℕ) :
    nth x i = x (Seg.abs (dim N) (dim_pos N) i) := rfl

@[hol_native] theorem native_rep (n : ℕ) (i : Fin n) : Seg.rep n i = i.val + 1 := rfl

@[hol_native] theorem native_finite_index (i : ℕ) :
    Vec.index N i = Seg.abs (dim N) (dim_pos N) i := rfl

@[hol_native] theorem total_index {n : ℕ} [NeZero n] (i : ℕ) :
    Seg.abs n (NeZero.pos n) i = Fin.ofNat n (if i ≤ n then i - 1 else 0) := by
  apply Fin.ext
  rw [Fin.val_ofNat]
  unfold Seg.abs
  have := NeZero.pos n
  split
  · next hi => rw [ite_eq_left hi.2, Nat.mod_eq_of_lt (by omega)]
  · next hi =>
    have e : (if i ≤ n then i - 1 else 0) = 0 := by split <;> omega
    rw [e, Nat.zero_mod]

@[hol_native] theorem native_index {n : ℕ} (hn : 0 < n) (i : Fin n) :
    Seg.abs n hn (i.val + 1) = i := Seg.abs_rep _ _ i

-- Consume the interval produced by forall_Icc instead of competing with it
-- for the same pair of inequalities. Only dimension ranges become Fin.
@[hol_native] theorem native_range (P : ℕ → Prop) :
    (∀ i ∈ Finset.Icc 1 (dim N), P i) = (∀ i : Fin (dim N), P (i.val + 1)) := by
  rw [← forall_Icc]
  apply propext
  constructor
  · exact fun h i => h _ ⟨Nat.succ_pos _, i.isLt⟩
  · rintro h (_ | i) ⟨lo, hi⟩
    · omega
    · exact h ⟨i, hi⟩

local instance : Nonempty (Fin (dim M + dim N)) := ⟨⟨0, Nat.add_pos_left (dim_pos M) _⟩⟩

@[hol_native] theorem native_pastecart (x : Fin (dim M) → A) (y : Fin (dim N) → A) :
    Const.pastecart x y = fun i => Fin.append x y (Fin.cast (dim_fin _) i) := by
  rw [Const.pastecart, native_lambda]
  funext i
  let j := Fin.cast (dim_fin (dim M + dim N)) i
  change Export.Cond (j.val + 1 ≤ dim M) (nth x (j.val + 1)) (nth y (j.val + 1 - dim M)) = Fin.append x y j
  generalize j = k
  induction k using Fin.addCases with
  | left k =>
    rw [Fin.append_left, Fin.val_castAdd, Export.Cond,
      ite_eq_left (show k.val + 1 ≤ dim M from k.isLt), nth_succ _ k.isLt]
  | right k =>
    rw [Fin.append_right, Fin.val_natAdd, Export.Cond, ite_eq_right (by omega),
      show dim M + k.val + 1 - dim M = k.val + 1 by omega, nth_succ _ k.isLt]

@[hol_native] theorem native_pcross (s : (Fin (dim M) → A) → Prop) (t : (Fin (dim N) → A) → Prop) :
    Const.PCROSS s t = pred (_root_.Set.image2
      (fun x y i => Fin.append x y (Fin.cast (dim_fin (dim M + dim N)) i))
      (_root_.Set.ofPred s) (_root_.Set.ofPred t)) := by
  funext z
  change (∃ x y, (s x ∧ t y) ∧ z = Const.pastecart x y) = _
  apply propext
  constructor
  · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
    exact ⟨x, hx, y, hy, (native_pastecart x y).symm⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, y, ⟨hx, hy⟩, (native_pastecart x y).symm⟩

@[hol_native] theorem native_vector (l : List A) :
    (Const.vector l : Fin (dim N) → A) = fun i => Const.EL i.val l := by
  rw [Const.vector, native_lambda]
  rfl

-- Extra entries are ignored, but a short list must retain the HOL
-- out-of-bounds sequence rather than a caller-supplied constant.
@[hol_guarded] theorem vector_bounded (l : List A) (h : dim N ≤ l.length) :
    (Const.vector l : Fin (dim N) → A) = fun i => l[i.val]'(i.isLt.trans_le h) := by
  rw [native_vector]
  exact funext fun i => EL_eq_getElem (i.isLt.trans_le h)

@[hol_native high] theorem vector_ofFn (v : Fin (dim N) → A) :
    (Const.vector (List.ofFn v) : Fin (dim N) → A) = v := by
  rw [vector_bounded _ (by simp)]
  funext i
  rw [List.getElem_ofFn]

theorem ofFn_vector (l : List A) (h : dim N ≤ l.length) :
    List.ofFn (Const.vector l : Fin (dim N) → A) = l.take (dim N) := by
  rw [vector_bounded l h]
  apply List.ext_getElem (by simp [h])
  intro i _ _
  rw [List.getElem_ofFn, List.getElem_take]

@[hol_native] theorem native_fstcart (z : Fin (dim (Fin (dim M + dim N))) → A) :
    Const.fstcart (M := M) (N := N) z = fun i => z (Fin.cast (dim_fin _).symm (Fin.castAdd (dim N) i)) := by
  rw [Const.fstcart, native_lambda]
  funext i
  rw [nth_succ _ (show i.val < dim (Fin (dim M + dim N)) by rw [dim_fin]; omega)]
  rfl

@[hol_native] theorem native_sndcart (z : Fin (dim (Fin (dim M + dim N))) → A) :
    Const.sndcart (M := M) (N := N) z = fun i => z (Fin.cast (dim_fin _).symm (Fin.natAdd (dim M) i)) := by
  rw [Const.sndcart, native_lambda]
  funext i
  change nth z (i.val + 1 + dim M) = _
  rw [show i.val + 1 + dim M = dim M + i.val + 1 by omega,
    nth_succ _ (show dim M + i.val < dim (Fin (dim M + dim N)) by rw [dim_fin]; omega)]
  rfl

@[hol_native] theorem cast_refl {n : ℕ} (h : n = n) (i : Fin n) : Fin.cast h i = i := rfl

@[hol_native] theorem left_index {m n : ℕ} (h : 0 < m + n) (i : Fin m) :
    Seg.abs (m + n) h (i.val + 1) = Fin.castAdd n i := Seg.abs_rep _ _ (Fin.castAdd n i)

@[hol_native] theorem right_index {m n : ℕ} (h : 0 < m + n) (i : Fin n) :
    Seg.abs (m + n) h (i.val + 1 + m) = Fin.natAdd m i := by
  rw [show i.val + 1 + m = (Fin.natAdd m i).val + 1 by rw [Fin.val_natAdd]; omega]
  exact Seg.abs_rep _ _ _

@[hol_native] theorem right_range (P : ℕ → Prop) :
    (∀ i ∈ Finset.Icc (dim M + 1) (dim M + dim N), P i) =
      (∀ i : Fin (dim N), P (i.val + 1 + dim M)) := by
  rw [← forall_Icc]
  apply propext
  constructor
  · exact fun h i => h _ (by omega)
  · intro h i hi
    have e := h ⟨i - (dim M + 1), by omega⟩
    simpa only [show i - (dim M + 1) + 1 + dim M = i by omega] using e

@[hol_native] theorem right_offset (n : ℕ) : n + 1 + dim M - dim M = n + 1 :=
  Nat.add_sub_cancel _ _

-- A type used solely through its dimension ranges over all positive lengths.
-- Quantifying over lengths lets Lean infer them from the vectors themselves.
theorem forallDim (P : ∀ n : ℕ, 0 < n → Prop) :
    (∀ (N : Type) [Nonempty N], P (dim N) (dim_pos N)) =
    (∀ {n : ℕ} [NeZero n], P n (NeZero.pos n)) := by
  apply propext
  constructor
  · intro h n hn
    have transport {k : ℕ} (hk : 0 < k) (e : k = n) (p : P k hk) : P n (NeZero.pos n) := by
      subst k
      exact p
    exact transport _ (dim_fin n) (h (Fin n))
  · intro h N inst
    let _ : NeZero (dim N) := ⟨(dim_pos N).ne'⟩
    exact h

-- Do not simplify a length independently of its dependent tuple and casts.
theorem transportLength (k d : ℕ) (hk : 0 < k) (hd : 0 < d) (e : d = k)
    (P : ∀ n : ℕ, 0 < n → n = k → Prop) : P d hd e = P k hk rfl := by
  subst d
  rfl

-- The binary numeral types of cart.ml are not definitionally Fin types.
-- Use the proved recurrences instead of assuming their sizes.
hol_export DIMINDEX_TYBIT0 as dimBit0
hol_export DIMINDEX_TYBIT1 as dimBit1

private theorem dimUnit : dim Unit = 1 := (dim_fintype Unit).trans Fintype.card_unit
private theorem bit0_step (N : Type) [Nonempty N] (n : ℕ) (h : dim N = n) :
    dim (Types.tybit0 N) = 2 * n := (dimBit0 (A := N)).trans (congrArg (2 * ·) h)
private theorem bit1_step (N : Type) [Nonempty N] (n : ℕ) (h : dim N = n) :
    dim (Types.tybit1 N) = 2 * n + 1 := (dimBit1 (A := N)).trans (congrArg (fun k => 2 * k + 1) h)

open Lean Meta

private def lengthProp (body d : Expr) (k? : Option Expr) : MetaM Expr := do
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    withLocalDeclD `pos (← mkAppM ``LT.lt #[mkNatLit 0, n]) fun pos => do
      let replace (eq : Option Expr) := body.replace fun t => Id.run do
        if t.isAppOfArity ``dim 2 && t.appFn!.appArg! == d.appFn!.appArg! then return some n
        if t.isAppOfArity ``dim_pos 2 && t.appFn!.appArg! == d.appFn!.appArg! then return some pos
        if t.isAppOfArity ``dim_fin 2 && some t.appFn!.appArg! == k? then return eq
        return none
      match k? with
      | none => mkLambdaFVars #[n, pos] (replace none)
      | some k => withLocalDeclD `eq (← mkEq n k) fun eq =>
        mkLambdaFVars #[n, pos, eq] (replace (some eq))

private partial def numeralDim (ty : Expr) : Option (ℕ × Expr) := do
  if ty.isConstOf ``Unit then return (1, mkConst ``dimUnit)
  let odd := ty.isAppOfArity ``Types.tybit1 2
  guard (odd || ty.isAppOfArity ``Types.tybit0 2)
  let (n, h) ← numeralDim ty.appFn!.appArg!
  let step := mkConst (if odd then ``bit1_step else ``bit0_step)
  return (2 * n + (if odd then 1 else 0), mkApp4 step ty.appFn!.appArg! ty.appArg! (mkNatLit n) h)

-- Transport every occurrence together, including both sides of an equality.
-- The motive must be well typed: an enclosing binder may own another tuple
-- of this length, in which case transport waits for that outer binder.
private def normalizeLength (body : Expr) : MetaM (Option Simp.Result) := do
  let some d := body.find? fun t => t.isAppOfArity ``dim 2 && !t.hasLooseBVars &&
    t.appFn!.appArg!.isAppOfArity ``Fin 1
    | return none
  let k := d.appFn!.appArg!.appArg!
  let hk ← mkAppM ``Iff.mpr #[mkApp (mkConst ``Fin.pos_iff_nonempty) k, d.appArg!]
  transport body d k hk (mkApp2 (mkConst ``dim_fin) k d.appArg!)
where
  transport (b d k hk e : Expr) : MetaM (Option Simp.Result) := do
    let P ← lengthProp b d k
    unless ← isTypeCorrect P do return none
    let hd := mkAppN (mkConst ``dim_pos) d.getAppArgs
    let pf := mkApp6 (mkConst ``transportLength) k d hk hd e P
    return some { expr := P.beta #[k, hk, ← mkEqRefl k], proof? := some pf }

private theorem cardLengthPos (N : Type) : 0 < max (Nat.card N) 1 := le_max_right _ 1

simproc_decl vectorBinder (∀ _, _) := fun e => do
  if e.bindingDomain!.containsConst (· == ``Fin) && e.containsConst (· == ``dim) then
    if let some r ← normalizeLength e then return .visit r
    if let some d := e.bindingDomain!.find? fun t => t.isAppOfArity ``dim 2 &&
        (numeralDim t.appFn!.appArg!).isSome then
      let some (k, h) := numeralDim d.appFn!.appArg! | return .continue
      let hk := mkApp (mkConst ``Nat.succ_pos) (mkNatLit (k - 1))
      if let some r ← normalizeLength.transport e d (mkNatLit k) hk h then return .visit r
  let .forallE name (.sort (.succ .zero)) (.forallE _ ne body _) _ := e | return .continue
  unless ne.isAppOf ``Nonempty && body.containsConst (· == ``dim) do return .continue
  withLocalDeclD name (.sort 1) fun ty =>
    withLocalDeclD `inst (ne.instantiate1 ty) fun inst => do
      let b := body.instantiateRev #[ty, inst]
      if let some r ← normalizeLength b then
        let pf ← mkForallCongr (← mkLambdaFVars #[ty] (← mkForallCongr (← mkLambdaFVars #[inst] r.proof?.get!)))
        return .visit { expr := ← mkForallFVars #[ty, inst] r.expr, proof? := some pf }
      let d := mkApp2 (mkConst ``dim) ty inst
      unless (b.find? fun t => t == d).isSome do return .continue
      let P ← lengthProp b d none
      if P.containsFVar ty.fvarId! || P.containsFVar inst.fvarId! then
        -- The carrier is also used outside its dimension. Keep that type
        -- and transport all its lengths together, including dependent casts.
        let h := mkApp2 (mkConst ``dim_eq) ty inst
        let some (_, _, k) := (← inferType h).eq? | return .continue
        let hk := mkApp (mkConst ``cardLengthPos) ty
        let some r ← normalizeLength.transport b d k hk h | return .continue
        let pf ← mkForallCongr (← mkLambdaFVars #[ty] (← mkForallCongr (← mkLambdaFVars #[inst] r.proof?.get!)))
        return .visit { expr := ← mkForallFVars #[ty, inst] r.expr, proof? := some pf }
      let pf := mkApp (mkConst ``forallDim) P
      let some (_, _, out) := (← inferType pf).eq? | return .continue
      let .forallE _ t (.forallE i h rhs bi) _ := out | return .continue
      let expr := Expr.forallE name t (.forallE i h rhs.headBeta bi) .implicit
      return .visit { expr, proof? := some pf }

attribute [hol_native_proc] vectorBinder

/- Reindex complete tuples at the tactic boundary.  Keeping the equality of
   lengths explicit makes packing followed by unpacking cancel even when
   the HOL index type is itself a finite sum. -/
namespace Tuple
variable {m n : ℕ}

def pack {k : ℕ} (h : k = n) (x : Fin n → A) : Fin k → A := fun i => x (Fin.cast h i)
def unpack {k : ℕ} (h : k = n) (x : Fin k → A) : Fin n → A := fun i => x (Fin.cast h.symm i)

omit [Nonempty A] in
@[hol_light_simp] theorem pack_unpack {k : ℕ} (h : k = n) (x : Fin k → A) :
    pack h (unpack h x) = x := rfl
omit [Nonempty A] in
@[hol_light_simp] theorem unpack_eq {k : ℕ} (h : k = n) (x : Fin k → A) (y : Fin n → A) :
    (unpack h x = y) = (x = pack h y) :=
  propext ⟨fun e => congrArg (pack h) e, fun e => congrArg (unpack h) e⟩
omit [Nonempty A] in
@[hol_light_simp] theorem eq_unpack {k : ℕ} (h : k = n) (x : Fin k → A) (y : Fin n → A) :
    (y = unpack h x) = (pack h y = x) :=
  propext ⟨fun e => congrArg (pack h) e, fun e => congrArg (unpack h) e⟩

variable [NeZero m] [NeZero n]

private theorem sumLength (m n : ℕ) [NeZero m] [NeZero n] :
    dim (Fin (dim (Fin m) + dim (Fin n))) = m + n := by rw [dim_fin, dim_fin, dim_fin]

@[hol_light_simp] theorem append (x : Fin m → A) (y : Fin n → A) :
    Fin.append x y = unpack (sumLength m n)
      (Const.pastecart (pack (dim_fin m) x) (pack (dim_fin n) y)) := by
  rw [native_pastecart]
  unfold pack unpack
  have aux {a b : ℕ} (ha : a = m) (hb : b = n) (e : m + n = a + b) :
      Fin.append x y = fun i => Fin.append (fun j => x (Fin.cast ha j))
        (fun j => y (Fin.cast hb j)) (Fin.cast e i) := by subst a b; rfl
  exact aux (dim_fin m) (dim_fin n) (congrArg₂ (· + ·) (dim_fin m) (dim_fin n)).symm

omit [Nonempty A] in
theorem tuple_eq (x y : Fin n → A) :
    (x = y) = (pack (dim_fin n) x = pack (dim_fin n) y) :=
  propext ⟨congrArg _, fun h => congrArg (unpack (dim_fin n)) h⟩

-- An unpacked append already supplies its HOL sum index type.
run_meta do
  addSimpTheorem Export.holLightSimpExt ``tuple_eq true false .global (eval_prio low)

@[hol_light_simp] theorem left (z : Fin (m + n) → A) :
    pack (dim_fin m) (fun i : Fin m => z (Fin.castAdd n i)) =
      Const.fstcart (M := Fin m) (N := Fin n) (pack (sumLength m n) z) := by
  rw [native_fstcart]
  rfl

@[hol_light_simp] theorem right (z : Fin (m + n) → A) :
    pack (dim_fin n) (fun i : Fin n => z (Fin.natAdd m i)) =
      Const.sndcart (M := Fin m) (N := Fin n) (pack (sumLength m n) z) := by
  rw [native_sndcart]
  funext i
  apply congrArg z
  exact Fin.ext (congrArg (· + i.val) (dim_fin m).symm)

end Tuple

end HOL.Mathlib
