# Mathlib の実数との接続

`HOLLean` 本体は Mathlib に依存しません。`HOL.Native` の実数定理は `HOL.Types.real` についての定理です。Mathlib の `ℝ` を使うときだけ、別パッケージ `mathlib/` の `HOLLeanMathlib` を読み込みます。

## ビルド

リポジトリのルートから次を実行します。Lean と Mathlib の版は両パッケージで揃えてください。

```sh
cd mathlib
lake exe cache get Mathlib.Algebra.Order.Archimedean.Real.Basic Mathlib.Analysis.Real.Sqrt
lake build
```

別の Lake プロジェクトから使う場合は、`lakefile.toml` に次の依存を追加します。パスはプロジェクトの位置に合わせてください。

```toml
[[require]]
name = "HOLLeanMathlib"
path = "../hol-lean/mathlib"
```

## 使い方

```lean
import HOLLeanMathlib

example (x y z : ℝ) : |x - z| ≤ |x - y| + |y - z| := by
  hol_light "REAL_ARITH_TAC"

namespace Transferred
hol_transfer ℝ : REAL_COMPLETE REAL_ABS_TRIANGLE
end Transferred
```

`hol_light` は `HOL.RealPort` の同型を使ってゴールを HOL の実数に移します。`hol_transfer` は指定した定理を現在の名前空間に Mathlib の実数の定理として作ります。

[接続の実装](../mathlib/HOLLeanMathlib.lean) は `HOL.Port` を読み込み、`HOL.CompleteField ℝ`、`HOL.RealPort ℝ`、`HOL.RealPort.Lawful ℝ`、キャスト・数字・冪・最大最小の `HOL.LawfulCast`、`HOL.LawfulNumeral`、`HOL.LawfulPow`、`HOL.LawfulMaxMin` を登録します。また絶対値の対応を `hol_port` に登録しています。

`hol_transfer` は未登録の関数を自動で Mathlib の関数に置き換えません。例えば平方根は `HOL.Const.sqrt` と HOL 実数への変換を含んだまま残り、`Real.sqrt` にはなりません。平方根の対応には非負の仮定が必要なので、無条件の `hol_port` の書き換えとしては登録していません。[利用例とテスト](../mathlib/test/Real.lean) を参照してください。Mathlib を使わない一般の接続や HOL の実数での `grind` には `import HOL.Port` を使います。
