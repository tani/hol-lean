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

[接続の実装](../mathlib/HOLLeanMathlib.lean) では `HOL.CompleteField ℝ` を示し、絶対値の対応を `hol_port` に登録しています。HOL の平方根と `Real.sqrt` の対応には非負の仮定が必要です。[利用例とテスト](../mathlib/test/Real.lean) を参照してください。
