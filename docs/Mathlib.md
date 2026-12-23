# Mathlib の実数との接続

HOLLight4 は Mathlib に依存せず、接続のための口だけを持ちます。Mathlib と両方に依存する小さなパッケージを別に作り、そこで `HOL.CompleteField ℝ` を示すと、つながります。このパッケージは HOLLight4 には含まれません。以下はそのひな形です。Mathlib v4.37.1 と Lean 4.37.1 でビルドできることを確かめました。

Lake には npm の peer dependency にあたる仕組みがなく、組み合わせの検査は行われません。**HOLLight4 と Mathlib は同じ版の Lean を使う必要があります。** HOLLight4 の `lean-toolchain` にある版に対応する Mathlib のタグを選んでください。

## `lakefile.toml`

```toml
name = "HOLLight4Mathlib"
defaultTargets = ["HOLLight4Mathlib"]

[[require]]
name = "HOLLight4"
path = "../HOLLight4"        # HOLLight4 の場所

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "v4.37.1"

[[lean_lib]]
name = "HOLLight4Mathlib"
```

`lean-toolchain` は HOLLight4 のものをコピーします。

## `HOLLight4Mathlib.lean`

```lean
import HOL
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Real.Sqrt

instance : HOL.CompleteField ℝ where
  add_comm := add_comm
  add_assoc := add_assoc
  zero_add := zero_add
  neg_add_cancel := neg_add_cancel
  sub_eq_add_neg := sub_eq_add_neg
  mul_comm := mul_comm
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_add := mul_add
  zero_ne_one := zero_ne_one
  inv_mul_cancel _ := inv_mul_cancel₀
  inv_zero := inv_zero
  div_eq_mul_inv := div_eq_mul_inv
  le_refl := le_refl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ := le_antisymm
  le_total := le_total
  lt_iff_not_le _ _ := not_le.symm
  add_le_add_left x _ _ h := add_le_add_right h x
  mul_nonneg _ _ := mul_nonneg
  exists_lub S h h' := (Real.exists_isLUB (s := {x | S x}) h h').imp fun _ h => ⟨fun _ hx => h.1 hx, fun _ hM => h.2 hM⟩

noncomputable instance : HOL.RealPort ℝ := .ofCompleteField
instance : HOL.RealPort.Lawful ℝ := HOL.RealPort.lawful_ofCompleteField
instance : HOL.LawfulCast ℝ := ⟨Nat.cast_zero, Nat.cast_succ⟩
instance (n : ℕ) [n.AtLeastTwo] : HOL.LawfulNumeral ℝ n := ⟨rfl⟩
instance : HOL.LawfulPow ℝ := ⟨pow_zero, pow_succ⟩
instance : HOL.LawfulMaxMin ℝ := ⟨fun _ _ => max_eq_right, fun _ _ => max_eq_left, fun _ _ => min_eq_left, fun _ _ => min_eq_right⟩

open HOL RealPort in
@[hol_port] theorem toHol_abs (x : ℝ) : toHol |x| = HOL.Const.real_abs (toHol x) := by
  have h := HOL.Native.real_abs (toHol x)
  rw [h]
  split <;> rename_i h <;> rw [show (0 : HOL.Types.real) = toHol (0 : ℝ) from Lawful.zero.symm, ← Lawful.le] at h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos (le_of_not_ge h), Lawful.neg]

/-! ### 使用例 -/
namespace HOLLight4Mathlib
hol_transfer ℝ : REAL_COMPLETE REAL_ABS_TRIANGLE SQRT_UNIQUE

/-- HOL の `sqrt` は、負でない数では Mathlib の `Real.sqrt` と一致する。負の数では一致しない。 -/
theorem toHol_sqrt (x : ℝ) (h : 0 ≤ x) :
    HOL.RealPort.toHol (Real.sqrt x) = HOL.Const.sqrt (HOL.RealPort.toHol x) :=
  (SQRT_UNIQUE x (Real.sqrt x) ⟨Real.sqrt_nonneg x, Real.sq_sqrt h⟩).symm

example (x y z : ℝ) : |x - z| ≤ |x - y| + |y - z| := by hol_light "REAL_ARITH_TAC"
example (x y : ℝ) : (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by hol_light "CONV_TAC REAL_RING"
example : ∀ x : ℝ, ∃ n : ℕ, x < n := by hol_light "MESON_TAC[REAL_ARCH_LT]"
end HOLLight4Mathlib
```

## できること

- `hol_light` は、`ℝ` のゴールを HOL の実数のゴールとして証明します。`ℝ → Prop` や `ℝ × ℝ → ℝ` のように、`ℝ` と `→`、`×` から作った型の変数も翻訳します。
- `hol_transfer ℝ : 名前 …` は、`HOL.Native.名前` を `ℝ` の定理として言い直し、現在の名前空間に同じ名前で加えます。`hol_transfer ℝ : *` は、実数の現れる定理すべてについて行います(約 700 個)。名前の衝突を避けるため、`namespace` の中で使ってください。
- `|x|` のように Lean 本体に型クラスのない関数は、上の `toHol_abs` のような等式を証明して `@[hol_port]` を付けると対応します。

どちらも Lean のカーネルが検査する普通の証明で、使う公理は `propext`、`Classical.choice`、`Quot.sound` だけです。

## 制限

- `HOL.Native.*` は HOL の実数 `HOL.Types.real` についての定理のままです。`ℝ` の定理は `hol_transfer` で作ります。
- 対応を登録していない関数(`sqrt`、`sup`、`inf`、`sum`、`real_sgn`、整数乗など)は、言い直した定理の中に `HOL.Const.sum s (HOL.Transfer.to f)` のような形で残ります。`hol_transfer ℝ : *` の約 700 個のうち、半分近くにこうした形が残ります。
- HOL と Mathlib で値の違う関数があります。HOL の `sqrt (-4)` は `-2` ですが、Mathlib では `0` です。HOL の `sup` は、空集合や上に有界でない集合では値が決まっていません。これらは `@[hol_port]` で無条件に対応させられないので、上の `toHol_sqrt` のように条件付きの定理にします。
- `List ℝ` のように `→` と `×` 以外で `ℝ` から作った型は翻訳しません。`Int` から `ℝ` へのキャストと整数乗も未対応です。
