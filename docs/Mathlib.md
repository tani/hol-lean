# HOL Lean と Mathlib

Lake パッケージ `HOLLean` の標準依存に Mathlib が含まれます。別パッケージやローカルインスタンスは不要です。`import HOL` は Mathlib 全体ではなく、接続に必要なモジュールを読み込みます。

```lean
import HOL

namespace Demo
example (x y : ℝ) : 0 ≤ x ∧ 0 ≤ y → 0 ≤ x * y := HOL.Native.REAL_LE_MUL x y

example (x y : ℝ) : (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by
  hol_light "CONV_TAC REAL_RING"
end Demo
```

## 変換の境界

- `HOL/Mathlib/Real.lean` で `hol_map_type "real" := ℝ` を登録します。`HOL.Native.*` と `hol_export` のどちらも最初から Mathlib の `Real` を使います。四則・自然数乗・自然数と整数のキャスト・比較・絶対値・最大最小も Lean の演算です。
- `HOL/Mathlib/Construction.lean` は `realax.ml` の商型構成について体の公理と完備性を証明し、Mathlib の順序体同型から `mk_real`、`dest_real` と基本演算の対応を証明します。これは定義の正当化に必要な内部処理で、ゴールや定理を別の実数型に移送する処理ではありません。
- HOL の平方根は負の実数でも符号を保ち、Mathlib の平方根は負の実数で 0 です。無条件には置換せず、`HOL.Mathlib.sqrt_eq` は `0 ≤ x` を要求します。上限も空集合や上に有界でない集合での仕様が異なります。
- `HOL/Mathlib/Sets.lean` は `Set α` を述語として扱い、所属・等号・包含・和・共通部分・差・空集合・全体集合・有限性を `hol_light` 用に変換します。
- `HOL/Mathlib/Sum.lean` は `Finset.sum` の自然数・整数・実数の和を HOL の `nsum`・`isum`・`sum` に対応させます。任意の無限集合の和を Mathlib の級数に読み替えるものではありません。
- HOL の型は非空です。多相的なゴールでは `[Nonempty α]` が必要になる場合があります。整数乗など、対応のない演算は自動で HOL の演算に翻訳されません。

## バージョン更新

1. `lean-toolchain` と `lakefile.toml` の Mathlib の `rev` を同じリリースに合わせます。
2. `lake update mathlib` で `lake-manifest.json` を更新します。
3. `lake build HOL.Tests.Mathlib Examples.Demo` で公開 API を検査し、`lake build` で公理監査と全試験を実行します。

`import HOL.Core` は証明器と HOL の理論だけを読み込み、Mathlib や `HOL.Native.*` を読み込みません。Mathlib の直接の import は `HOL/Mathlib/Imports.lean` にまとめています。
