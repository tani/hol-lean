# HOL Lean

[HOL Light](https://github.com/jrh13/hol-light) を Lean 4（v4.37.1）に再実装したパッケージです。Lake 名は `HOLLean`。Lean 本体のライブラリだけで動作し、Mathlib には依存しません。Mathlib の実数連携は任意の入れ子パッケージ `mathlib/` に分離しています。

目的は次の三つです。

1. HOL Light のカーネル、導出規則、タクティク、コア理論を名前と動作を保って移植する。
2. カーネルの健全性と標準公理の無矛盾性を Lean で証明する。
3. HOL の定理を Lean の定理に翻訳し、Lean のカーネルで検査する。

移植済みなのは `hol_lib.ml` が読み込むコア（`define.ml` まで）です。`Library/` や `Multivariate/` は未移植です。詳細は [PORTING.md](PORTING.md) を参照してください。

## 使い方

```lean
import HOL

hol_prove ID_IMP : `!p:bool. p ==> p` by
  GEN_TAC THEN DISCH_TAC THEN ACCEPT_TAC (ASSUME `p:bool`)

hol_export ID_IMP as id_imp
#check id_imp  -- id_imp (p : Prop) : p → p

example (P Q : Prop) : (P ∧ Q) → (Q ∧ P) := by
  hol_light "MESON_TAC[]"
```

例は [Examples/Demo.lean](Examples/Demo.lean) にあります。

### コマンド

| コマンド | 内容 |
|---|---|
| `` hol_prove NAME : `tm` by tac `` | 定理を証明して登録 |
| `` hol_define NAME : `f x = ...` `` | `new_definition` |
| `` hol_new_recursive_definition NAME num_RECURSION : `...` `` | 再帰定義 |
| `` hol_new_inductive_definition (A, B, C) : `...` `` | 帰納的定義（規則・帰納法・場合分け） |
| `` hol_define_type (IND, REC) : "..." `` | `define_type` による型定義 |
| `` hol_define_rec NAME : `f x = ...` `` | 停止性を証明する一般再帰定義 |
| `hol_do e` | 状態を変更する ML 式 |
| `` hol_check `tm` ``、`` hol_check `:ty` `` | 項・型の表示 |
| `hol_thm NAME`、`hol_eval e` | 定理・式の表示 |
| `hol_export NAME as leanName` | Lean の定理として書き出し |
| `hol_certify NAME` | HOL で導出できることを Lean の定理として証明 |

引用内では HOL Light の構文（バッククォート、空白なし適用、`;` 区切り、`fun x -> ...`、合成 `o`）が使えます。変換など項を値として取る関数にも引用を直接適用できます。

```lean
hol_eval NUM_REDUCE_CONV `2 EXP 10`
hol_eval INST[`1`,`m:num`](SPEC_ALL ADD_SYM)
```

### タクティク `hol_light`

`hol_light "tac"` は Lean のゴールを HOL に翻訳し、HOL のタクティクで証明して Lean の証明に戻します。`using h₁, h₂` で仮定を渡せます。

- 命題論理、`=`、`↔`、`∀`、`∃`、`if`、関数、組、`Nat`/`Int` の演算、`List`、`Option`、`⊕`、集合などに対応。
- `Int.gcd`、`Int.lcm`、`Int.natAbs`、剰余などの表現や、外部実数の接続に応じて最大 8 通りの翻訳を試します。
- 対応外の項は変数、`Type` の型は型変数として扱います。型は空でない必要があります。
- `Type 1` 以上や、束縛変数に依存する型は扱えません。

詳細と対応表は [PORTING.md](PORTING.md) を参照してください。

### ほかの実数との接続

```lean
import HOL.Port
```

汎用の実数型 `R` には `HOL.CompleteField R` を示し、`HOL.RealPort R` と `HOL.RealPort.Lawful R` を登録すると、`hol_light` による証明や `hol_transfer R : THM` が使えます。`import HOL` は Port を読み込みません。

Mathlib の `ℝ` は任意パッケージ `HOLLeanMathlib` を使います。ビルド方法と制限は [docs/Mathlib.md](docs/Mathlib.md) を参照してください。未登録の関数（例: 平方根）は移送後も HOL の関数として残ります。

### ファイルをまたぐ状態

HOL の状態は `.olean` に保存され、`import` 先に引き継がれます。宣言を加えたモジュール同士を相互 import せずに読み込むとエラーになります。定理名は状態全体で一意で、同じ定理の再証明は元の証明を残します。

## 保証と限界

**Lean に書き出した定理は Lean のカーネルが検査します。** 生成証明と `hol_light` の書き換え証明は `propext`、`Classical.choice`、`Quot.sound` 以外の公理に依存しないことを監査します（利用者が `using` で渡した仮定の証明は対象外です）。ただし、書き出された命題が意図した内容かは読んで確認する必要があります。

`hol_prove` の定理は HOL カーネルを実行して得た値で、健全性と標準理論のモデル存在は Lean で証明しています。その実行系、`.olean`、構文解析器、表示器は信頼する必要があります。`hol_certify NAME` を使うと、導出の全ステップを Lean のカーネルで検査し、実行系への信頼を外せます。`new_axiom` や `mk_thm` などは使えますが、理論は非標準になり得ます（`Decls.standard` で判定）。

形式化の詳細と残る限界は [docs/Verification.md](docs/Verification.md) を参照してください。

## ビルド

```sh
lake build
```

試験と例も含みます。一部だけビルドするには `lake build HOL.Library.Export.Lists` のようにモジュールを指定します。保存証明をすべて再生する監査は既定に含まれず、`lake build LibraryAudit` で実行します。`lake build CertifiedTheory` は `hol_certify` 用の補助モジュールです（[docs/Verification.md](docs/Verification.md)）。

[mise](https://mise.jdx.dev/) を使うと、必要なツールをまとめて用意できます（Linux で確認）。

```sh
mise install              # Lean、opam、Python など
mise run build            # lake build と同じ
mise run audit            # 保存証明の監査
mise run mathlib          # 任意の Mathlib 連携
mise run upstream         # OCaml と比較対象の HOL Light を .upstream に用意
mise run compare syntax   # test/syntax で本家と比較（ほかの test/ も同様）
```

比較対象の版は `test/upstream.sh` で固定しています。

Mathlib 連携:

```sh
cd mathlib
lake exe cache get Mathlib.Algebra.Order.Archimedean.Real.Basic Mathlib.Analysis.Real.Sqrt
lake build
```

本家との比較にはビルド済みの HOL Light が別に必要です。`test/*/README.md` を参照してください。

## 構成

| 場所 | 内容 |
|---|---|
| `HOL/Spec`、`HOL/Meta`、`HOL/Semantics` | 構文・理論・健全性・モデル |
| `HOL/Kernel`、`HOL/Syntax`、`HOL/Proof` | カーネル、構文、タクティク、自動証明、定義、数値計算 |
| `HOL/Frontend`、`HOL/Export`、`HOL/Certify` | コマンド、`hol_light`、Lean への証明翻訳、導出の検査 |
| `HOL/Library` | コア理論、Lean 対応表、`HOL.Native.*` |
| `HOL/Port` | 汎用実数の接続（明示的 import） |
| `HOL/Audit.lean`、`HOL/Tests`、`test/` | 公理監査、ビルド時試験、本家比較試験 |

主な対応: HOL の `num`/`int` → `Nat`/`Int`、`ind` → `HOL.Export.Individual`、`list`/`option`/`+`/`#`/`char` → `List`/`Option`/`⊕`/`×`/`UInt8`、集合は `A → Prop`、`real` は `HOL.Types.real`。詳細は [PORTING.md](PORTING.md)。

## ライセンス

HOL Light は John Harrison ほかの著作物です。著作権表示とライセンスは [LICENSE-HOL-Light](LICENSE-HOL-Light) にあります。
