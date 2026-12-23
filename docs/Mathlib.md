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

- 自然数の階乗・素数・偶奇・互いに素は `Nat.factorial`、`Nat.Prime`、`Even`、`Odd`、`Nat.Coprime` を使います。整数の `coprime` は `Int.gcd a b = 1` のままです。
- 合同式は `Nat.ModEq` と `Int.ModEq` に対応します。剰余の等式を直接書いた箇所は等式のままなので、`HOL.Native.CONG` で両者を書き換えられます。
- `UNIONS`・`INTERS` は `Set (Set α)` を引数に取ります。たとえば `HOL.Native.IN_UNIONS S x` は `x ∈ ⋃₀ S ↔ ∃ s ∈ S, x ∈ s` の証明です。
- `COUNTABLE` は `Set.Countable`、濃度の比較は `Cardinal.mk` を使います。`s HAS_SIZE n` では `s.Finite ∧ s.ncard = n` の有限性を残します。無限集合でも `s.ncard = 0` になるためです。

- `HOL/Mathlib/Real.lean` で `hol_map_type "real" := ℝ` を登録します。`HOL.Native.*` と `hol_export` のどちらも最初から Mathlib の `Real` を使います。四則・自然数乗・自然数と整数のキャスト・比較・絶対値・最大最小も Lean の演算です。
- `HOL/Mathlib/Construction.lean` は `realax.ml` の商型構成について体の公理と完備性を証明し、Mathlib の順序体同型から `mk_real`、`dest_real` と基本演算の対応を証明します。これは定義の正当化に必要な内部処理で、ゴールや定理を別の実数型に移送する処理ではありません。
- HOL の平方根は負の実数でも符号を保ち、Mathlib の平方根は負の実数で 0 です。無条件には置換せず、`HOL.Mathlib.sqrt_eq` は `0 ≤ x` を要求します。上限も空集合や上に有界でない集合での仕様が異なります。
- `HOL.Native.*` と `hol_export` では、集合演算の引数として使われる述語を `Set α` として公開します。たとえば `HOL.Native.INTER_COMM s t` は `s ∩ t = t ∩ s` の証明です。通常の述語の型は `α → Prop` のままです。
- `CARD` は有限性が仮定や部分集合関係から確認できるとき `Set.ncard` に対応します。無限集合に対する HOL の `CARD` は未規定なので、一般の場合は `HOL.Mathlib.card` を使います。有限性を別途証明した場合は `HOL.Mathlib.card_eq_ncard` で書き換えられます。
- `nsum`・`isum`・`sum` は Mathlib の `∑ᶠ` に対応します。無限集合でも非ゼロ項が有限個ならその和を取り、無限個なら 0 です。収束する級数を表す `∑'` ではありません。
- `nproduct`・`iproduct`・`product` は Mathlib の `∏ᶠ` に対応します。1 でない因子が有限個ならその積を取り、無限個なら 1 です。空積も 1 です。
- 自然数区間と、`∀ s, FINITE s ⇒ …` の形で和や積を取る定理は `Finset.sum`・`Finset.prod` を使います。たとえば `HOL.Native.NSUM_ADD f g s` の `s` は `Finset α` で、有限性の証明は不要です。
- HOL の型は非空です。多相的なゴールでは `[Nonempty α]` が必要になる場合があります。整数乗など、対応のない演算は自動で HOL の演算に翻訳されません。

## 有限次元の直積

`real^3` は `Fin 3 → ℝ` です。添字型が次元にしか使われない定理では長さ `n : ℕ` を引数から推論します。HOL の型は非空なので、一般の長さには `[NeZero n]` が必要です。添字型そのものを使う場合、有限なら `HOL.Vec.dim_fintype` で `Fintype.card` に変換できます。無限なら HOL の次元は 1 です。

```lean
example (x : Fin 2 → ℝ) (y : Fin 3 → ℝ) :
    (fun i => Fin.append x y (Fin.castAdd 3 i)) = x :=
  HOL.Native.FSTCART_PASTECART x y
```

`1 ≤ i ∧ i ≤ n` の範囲で量化した HOL の成分番号は `j : Fin n` の `j.val + 1` に対応します。範囲制限のない `$` は、従来の証明再生と同じく 0 と上限を超える番号を先頭に対応させます。`Fin.ofNat` で単純に剰余を取るのとは異なります。

## バージョン更新

1. `lean-toolchain` と `lakefile.toml` の Mathlib の `rev` を同じリリースに合わせます。
2. `lake update mathlib` で `lake-manifest.json` を更新します。
3. `lake build HOL.Tests.Mathlib Examples.Demo` で公開 API を検査し、`lake build` で公理監査と全試験を実行します。

`import HOL.Core` は証明器と HOL の理論だけを読み込み、Mathlib や `HOL.Native.*` を読み込みません。Mathlib の直接の import は `HOL/Mathlib/` の `Imports.lean`、`NumberTheory.lean`、`BigOperators.lean` にまとめています。
