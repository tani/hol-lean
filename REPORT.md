# 検証済み HOL Light を Lean 内で実行する

**A Verified HOL Light Inside Lean: Correct-by-Construction Derivation, Kernel-Checked Export, and Host-Goal Proof**

Masaya Taniguchi（コードおよび著者情報はリポジトリの履歴による）  
Version: 2026-12-25, code snapshot `2900860`（性能測定は `24ba750`; HOL Lean / Lake package `HOLLean`）
Repository: <https://github.com/tani/hol-lean>  
Status: technical report / preprint for archival and priority record

---

## 概要

本報告は、HOL Light の論理とコア証明器を Lean 4 上で再実装し、その健全性を Lean 自身で証明し、さらに HOL Light の証明を Lean のカーネルが検査できる形で Lean の定理・タクティクに統合した研究の到達点をまとめる。形式的な中心は次の三点である。

1. HOL Light の単純型付き高階論理（多相型、定数定義、型定義、十個の原始推論規則）を Lean の帰納型として提示し、導出関係 `Derives`、整形式性 `Wf`、標準理論判定 `Decls.standard` を定義した。さらに Lean の型を非空な `Type 1` の値として解釈するモデルを与え、健全性 `soundness` と標準理論のモデル存在 `standard_has_model`、矛盾不能性 `consistency` / `consistency_F` を証明した。
2. カーネルの定理型 `Thm` は証明項 `prf : Prf` とともに `valid : Derives thy.decls hyps concl` を持ち、型レベルで「導出可能な定理」を表す。実行時には命題である `valid` は消去される一方、`Prf` の記録と規則適用時の項検査が残る。
3. `hol_certify NAME` は任意の保存済み定理の証明記録を Lean の証明項に変換し、`NAME.derivation : Derives NAME.theory 仮定 結論` と `NAME.theory_wf : Wf NAME.theory` を Lean のカーネルに検査させる。標準ライブラリの全 287 宣言の整形式性は補助モジュール `HOL.Library.CertifiedTheory` で証明できる。加えて `hol_export` とタクティク `hol_light` は、HOL Light の定理・タクティクを Lean の定理や Lean のゴールに接続する。

実装は約 197 個の Lean ファイル、約 76,900 行（`HOL/Proof` だけで約 50,100 行）であり、HOL Light の `hol_lib.ml` が読み込むコアを `define.ml` まで移植している。上流 HOL Light の commit `a2a2741` と比較した 16 の比較試験群・22,072 ケースで差異は 0 件だった（比較不能な探索打ち切り 463 件を除く）。公開定理 3,006 件を Lean に書き出し、全 6,041 件の保存証明履歴の監査を実行できる。一方、本報告は「HOL Light 全体の移植」や「自動証明の最強性」を主張しない。スコープはコアであり、任意の解釈 API に残る課題（後述の `Faithful`、`ReadingCoherence`）と、先行研究に対する位置づけを明示する。

**キーワード:** HOL Light, Lean 4, LCF, higher-order logic, dependent type theory, proof translation, kernel checking, verified proof assistant, HOL semantics

---

## 1 はじめに

HOL Light は OCaml 上で LCF 方式を実装した対話的証明器であり、抽象データ型 `thm` と小さなカーネルによって定理を守る。本研究の出発点は次の問いである。

> HOL Light の論理と証明器を、Lean の依存型理論の中で「意味を持ち、実行でき、Lean の定理としても使える」形にできないか。

この問いに対する本報告の貢献を、先行研究との差とともに明確にしておく。

### 1.1 本報告の貢献

| # | 貢献 | 根拠となる実装・定理 |
|---|---|---|
| C1 | 型定義を含む HOL Light コアの健全性・無矛盾性を Lean で証明 | `HOL/Semantics/Soundness.lean`, `HOL/Semantics/Extension.lean`, `HOL/Spec/Theory.lean` |
| C2 | HOL の導出を Lean のカーネルで検査する証明変換器を実用化 | Hol の `Prf` から `Derives` の証明項を作る `HOL/Certify/Derivation.lean`、`hol_certify` |
| C3 | (型付き埋め込み `Code` による) Lean 内の計算的な HOL 意味論と、型代入で変数が合流する条件の意味論的特徴づけ | `HOL/Embedding.lean`, `HOL/Fibres.lean`, `HOL/Semantics/Inst.lean` |
| C4 | HOL Light コア（構文、カーネル、タクティク、自動証明、数値計算、定義機構）を Lean で実行 | `HOL/Kernel/`, `HOL/Syntax/`, `HOL/Proof/`（約 50,100 行） |
| C5 | HOL の定理を Lean の定理に書き出し、Lean のゴールを HOL Light のタクティクで証明 | `HOL/Export/`, `HOL/Frontend/Tactic.lean`, `hol_light` |
| C6 | 上流 HOL Light との名前・構文・規則・タクティク・数値・SMT・定義の大規模比較 | `test/` 18 群、22,072 ケースで差異 0 |

ここで C3 の型付き埋め込みは、単に型付きの証明項を保持するだけでなく、**Lean の型が必ず非空であり、HOL の型はその Lean の型に解釈できる**という構造を用いる。この点は、HOL の型を単なる構文として深く埋め込む Lean-auto や、HOL 風の論理を Lean で形式化する HOLean との差を理解するために重要である（第5節）。

### 1.2 本報告が主張しないこと

- HolLean（HOL Light の大規模 Lean 4 移植）より広いライブラリを移植した、という主張はしない（第5節）。
- `hol_export` のすべての正しさが無条件に証明された、という主張はしない。`hol_export_correct` は簡約前の命題が任意のモデルで妥当であることを `Faithful` を仮定せず示すが、公開命題への変換が Lean のカーネルで等式として検査されることと、表示された命題が意図した内容かは別に確認する必要がある（第2.6節）。
- Lean のカーネルやコンパイラ、HOL の実行系、`.olean`、構文解析器、表示器を信頼しない、という主張はしない。信頼境界と `hol_certify` による削減範囲を明示する（第2.5、6節）。
- 自動証明の性能で Lean の `grind`、`aesop`、`lean-auto + Duper` に勝つ、という主張はしない。むしろ比較結果は、用途が異なることを支持する（第4.1節）。

### 1.3 時系列と先取権の注意

本リポジトリの最初のコミットは 2026-12-22、本報告のコードスナップショットは 2026-12-25（commit `2900860`）、性能測定は `24ba750` である。一方、同じ時期に複数の近いプロジェクトが公開されている。本報告はそれらを隠さず第5節で比較し、**「HOL Light を Lean に移植した最初の仕事」とは主張しない**。本報告の独自性は、検証済みカーネル、実行可能な HOL Light 証明器、型定義、Lean の定理への書き出し、Lean のゴールを HOL Light で解くタクティク、導出の Lean カーネル検査を一つのパッケージで統合した点にある（第7.1節に詳細な時系列表）。

---

## 2 形式化と証明

### 2.1 理論、項、導出関係

`HOL/Spec/Syntax.lean` は型 `Ty` と項 `Term` を定義する。型は型変数、`bool`、関数型、型構築子適用からなる。項は変数、定数、適用、ラムダ抽象からなり、型は `typeOf` で計算される。`HOL/Spec/Theory.lean` は宣言の履歴 `Decl`（`newType`, `newConst`, `newAxiom`, `constDef`, `typeDef`）を定義し、理論は宣言リスト `Decls` である。

重要な定義は次の三つである。

- `WT T t`：理論 `T` の下で項 `t` がwell-typedであること。定数はインスタンス化された型 `σ.subst i` を持ち、等式 `=` は組み込みである。
- `Derives T Γ φ`：理論 `T` の下で仮定列 `Γ` から `φ` が導出可能であること。原始規則 `refl`, `trans`, `mkComb`, `abs`, `beta`, `assume`, `eqMp`, `deductAntisym`, `inst`, `instType`, `ax` と、仮定の扱いを抽象化する `weaken` からなる。`inst` の `OkSubst`、`instType` の `OkTySubst` は代入の項・型のwell-formednessを要求する。
- `Wf T`：理論 `T` が整形式であること。各宣言について、`newType` の相異なる名前、`newConst` の型と名前、`newAxiom` の型（bool型）、`constDef` の閉性・型変数条件、`typeDef` の表層型・絶対・表現定数・型変数の条件と「型定義の証人 `Derives T [] (P x)`」を要求する。

このように `Derives` は、HOL Light の `fusion.ml` の十規則に対応する帰納的関係として定義される。`Wf` は実行カーネルが到達できない不正な理論を排除するために必要な条件であり、のちの健全性定理の前提になる。

### 2.2 Lean 内のモデル、健全性、無矛盾性

`HOL/Semantics/Model.lean` は、HOL の型を Lean の「非空な型」に解釈する。

```lean
structure HolType : Type 1 where
  carrier : Type
  nonempty : Nonempty carrier
```

`bool` は `Prop`、関数型は Lean の関数型、型構築子適用は `TyInterp` により解釈される。`Interp` は型解釈 `ty : TyInterp` と、各定数の多相的な解釈 `const` からなる。`Model T M` は、等式 `=` が Lean の等号として解釈され、定数が多相型のインスタンス化と一貫し（`uniform`）、理論の公理が妥当であること（`axioms`）を述べる。

`HOL/Semantics/Soundness.lean` の主定理は

```lean
theorem soundness {T : Decls} (hT : Decls.Wf T) {M : Interp} (hM : Model T M)
    {Γ : List Term} {φ : Term} (d : Decls.Derives T Γ φ) : Valid M Γ φ
```

である。導出の各規則について、対応する意味論的性質を帰納法で示す。文脈 `T` が `Wf` であることが、`abs` の束縛変数条件や `inst`/`instType` の代入の型条件を意味論に反映させるために使われる。

標準理論については、`Decls.standard` を「`newAxiom` が HOL Light の三つの公理（eta, select, infinity）を、それぞれの導入に必要な定義の文脈で述べたものだけである」と定義する。`HOL/Semantics/Extension.lean` はモデルの宣言ごとの拡張（定数追加、定義、型定義、公理追加）を構成し、

```lean
theorem standard_has_model {T : Decls} (hT : Decls.Wf T) (hs : T.standard = true) :
    ∃ M, Model T M

theorem consistency {T : Decls} (hT : Decls.Wf T) (hs : T.standard = true) :
    ¬ Decls.Derives T [] (.var "p" .bool)

theorem consistency_F {T : Decls} (hT : Decls.Wf T) (hs : T.standard = true)
    (h1 : Std.defT ∈ T) (h2 : Std.defAll ∈ T) (h3 : Std.defF ∈ T) :
    ¬ Decls.Derives T [] Std.tF
```

を示す。モデルは Lean の `Type 1` 内の型を用いて構成されるため、集合論の宇宙や追加の無矛盾性公理を仮定しない。これは、HOL の型を非空な Lean の型として直接的・計算的に解釈する設計の利点であり、集合論的なモデル（ZFSet など）を経由する形式化との比較で特徴づけられる。

標準理論には `newType` や `newConst` で未定義の型・定数を宣言することも許される。これは公理を持たない限り無害であり、モデル側ではその型・定数を任意の非空型・値として解釈する。

### 2.3 型付き埋め込み `Code`

`HOL/Embedding.lean` は、HOL のwell-typedな項を Lean の型インデックス付きデータ型に埋め込む。

```lean
inductive Code (T : Decls) : Ty → Type where
  | var (x : String) (a : Ty) (ok : T.wfTy a) : Code T a
  | con (c : String) (a : Ty) (ok : T.wfTy a)
      (instanceOf : ∃ σ i, (c, σ) ∈ T.tmConsts ∧ σ.subst i = a) : Code T a
  | app {a b : Ty} : Code T (.fn a b) → Code T a → Code T b
  | lam (x : String) (a : Ty) {b : Ty} (ok : T.wfTy a) : Code T b → Code T (.fn a b)
```

`Code.erase` は埋め込みを HOL の項に戻し、`Code.denote` は Lean の関数適用・ラムダ抽象によって直接意味を解釈する。主要定理は次のとおり。

- `Code.typed`：`p : Code T a` ならば `T.WT p.erase ∧ p.erase.typeOf = a`。
- `Code.exact_image`：`T.WT t ∧ t.typeOf = τ` であることと、`p.erase = t` を満たす `p : Code T τ` が一意に存在することは同値（`∃ p, p.erase = t ∧ ∀ q, q.erase = t → q = p`）。
- `Code.agrees`：`p.denote M δ ρ = p.erase.eval M δ ρ a`。埋め込みの意味論と HOL 項の意味論が一致する。
- `Code.term_subst`：項代入 `vsubst θ` と `Code` の対応が可換。
- `Code.type_subst`：型代入 `Term.inst i` が、`Ty.den_subst` を通して Lean の型値の cast と整合する。
- `Code.entails_iff`：`Entails M Γ p` は `Valid M Γ p.erase` と同値（型付きの前提と通常の HOL 前提が一致する）。
- `Code.derivation` / `Code.standard`：導出可能性と標準理論のモデル存在を、型付き埋め込みの validity に持ち上げる。

ここで `Code` は単なる構文の写像ではなく、型付き項の denotation が Lean の意味論で定義され、`erase` との一致が証明される。これは「HOL の型システムを Lean に埋め込む」という主張を、SDK の型付きデータ型と意味論の両面で具体化したものである。`Type 1` 以上の型を Lean の型として扱う制限、依存型の除外は Lean 側の `hol_light` 翻訳の制限と同じく明示している。

### 2.4 型代入と変数合流の特徴づけ（`HOL/Fibres.lean`）

HOL Light の `INST_TYPE` は、型変数に型を代入したとき、同じ変数名で異なる型を持つ自由変数が同じ型になる（合流する）場合を扱わなければならない。名前だけで変数を識別すると、`x:A` と `x:bool` が代入後に同じ `x:bool` になるため、モデル意味論での扱いが繊細になる。

`HOL/Fibres.lean` はこの問題を、環境の制限と `Support` を用いて正確に特徴づける。`Compatible I δ i S η` は、型代入 `i` の後で同じ型になる変数が同じ値を持つという条件である。

```lean
def Compatible (I : TyInterp) (δ : TyVal) (i : TySubst) (S : String → Ty → Prop)
    (η : Val I (δ.subst I i)) : Prop :=
  ∀ x a b, S x a → S x b → a.subst i = b.subst i → HEq (η x a) (η x b)

theorem compatible_iff (S : String → Ty → Prop) (η : Val I (δ.subst I i)) :
    Compatible I δ i S η ↔
    ∃ ρ : Val I δ, ∀ x a, S x a → HEq (ρ x (a.subst i)) (η x a)
```

`instance_truth` は、型代入後の式の真偽が、合流する変数について `Compatible` を満たす環境すべてに対して元の式の真偽と一致することを示す。`instance_sequent` はこれを導出（仮定列つき）に拡張する。`no_merge` は、代入によって異なる変数が合流しないとき、環境の制限が消え、`AtVal M δ Γ' φ' ↔ AtVal M (δ.subst M.ty i) Γ φ` となることを示す。

また `nonreflection` は、型変数を `bool` に特殊化する代入 `i := [(.bool, "A")]` により、`x:A` と `x:bool` が合流するため、代入前には導出できない `x:A = y:A ⊢ x:bool = y:bool` のような状況が生じることを示す。HOL Logic の文脈条件（型代入で異なる変数が同一にならない）がこの合流を避けるための条件であることと対比でき、HOL Light の実際の規則である `INST_TYPE` の意味論を正確に記述している。この結果は、単純に「HOL の型を Lean の型に翻訳する」だけでは保存されない意味論的細部を明らかにする。

### 2.5 カーネル、定理型、実行時の信頼境界

`HOL/Kernel/Thm.lean` の定理型は次である。

```lean
inductive Prf where
  | refl (t : Term)
  | trans (p q : Prf)
  | mkComb (p q : Prf)
  | abs (x : String) (ty : Ty) (p : Prf)
  | beta (t : Term)
  | assume (t : Term)
  | eqMp (p q : Prf)
  | deductAntisym (p q : Prf)
  | instType (i : TySubst) (p : Prf)
  | inst (θ : TmSubst) (p : Prf)
  | ax (φ : Term)
  | definition (name : String)
  | typeDefAbsRep (tyname : String)
  | typeDefRepAbs (tyname : String)
  | stored (name : String)

structure Thm where
  thy : Theory
  hyps : List Term
  concl : Term
  prf : Prf
  valid : Derives thy.decls hyps concl
```

`valid` は `Prop` であり、Lean のカーネルが定理を検査するための証明項として機能する。一方、実行時のコンパイルでは命題の証明項は消去されるため、`valid` を保持すること自体は実行時の計算コストを直接増やさない。実行時のコストは、`Prf` の保存と、呼び出し側の項・型を `Theory.check` で検査する処理、項・型のデータ表現（共有部分の扱いを含む）に由来する。この区別は性能評価で重要である。

実行時の HOL 操作は `HolM` モナド上で定理を作る。`HOL/Kernel/Thm.lean` の `Thm.refl`, `Thm.assume`, `Thm.beta`, `Thm.inst`, `Thm.instType`, `Thm.abs` は証明項を受け取る軽量版として検査を省くが、通常のカーネル API は呼び出し側の項を理論に照らして検査する。この設計は、型付きカーネルの安全性を保ちつつ、大規模ライブラリのビルドを現実的な速度で行うためのものである。

### 2.6 エクスポートの正しさと前提

`HOL/Export/Statement.lean` は、HOL の項を Lean の式に翻訳する関係 `Represents` と、翻訳語彙 `Vocabulary` を定義する。`HOL/ExportFaithful.lean` は、翻訳結果を解釈する `Interpretation M` と、対応表が解釈に一致することを述べる `Faithful` を定義する。

- `HOL/Export/Correctness.lean` の `hol_export_correct` は、`Receipt` が成功したとき、Lean 環境に公開定理 `n`、簡約前の定理 `n.raw`、両者の等式 `n.correspondence` があり、任意のモデル `M` と型評価 `δ` について `raw` が妥当であることを結論する。この結論は `compile_total_correct` と HOL 理論の健全性から直接得られ、`Faithful` を仮定しない。
- `recheck_correct` は、`validated env th n` が成功したときの同様の関係を与える。
- `prepare_total`, `compile_total_correct`, `generate_total`, `verification_total` は、標準理論、対応表の被覆 `Covers`、有限非循環な保存先の下でのステートメント生成・検証の全域性を扱う。`Covers` は対応表に項目が存在することであり、意味論的正しさではない。
- `HOL/ExportEligible.lean` の `Certificate` は、`standard`、`dictionary`、`dag`、`histories` を保持し、`Certificate.eligible` がモデルと合わせて `Eligible` を導く。`Eligible` は `Faithful` を仮定せず、対応表の被覆と各保存証明の履歴を含む。

`HOL/ExportInterpretation.lean` の `ReadingCoherence` は、対応表から解釈と `Faithful` を構成するための任意の十分条件であり、`ReadingCoherence.interpretation` と `ReadingCoherence.faithful` が証明されている。現行の対応表が `ReadingCoherence` を満たすことの形式的証明は与えていないが、`hol_export_correct` の意味論的結論は `Faithful` を前提としないため、エクスポートの健全性と `Eligible` はこの条件に依存しない。`hol_export` の公開命題が表示する数学的内容の意図との一致は、対応表の個別検査と利用者の読解に支えられている。`HOL/Export/Total.lean` には、自由な命題変数を公理に使うと `∀ p : Prop, p` が導出され得ることや、`Thm.valid` が `Thm.prf` の保存先の存在を保証しないことといった反例も含まれる。

---

## 3 実装

### 3.1 構成と規模

| ディレクトリ | 行数（概算） | 内容 |
|---|---:|---|
| `HOL/Spec` | 511 | 構文、理論、導出関係、標準理論 |
| `HOL/Meta` | 1,006 | 型検査・メタ定理 |
| `HOL/Semantics` | 1,852 | モデル、健全性、拡張、型代入の意味論 |
| `HOL/Kernel` | 3,063 | カーネル、共有項検査、定理型 |
| `HOL/Syntax` | 2,261 | 字句・構文解析、表示 |
| `HOL/Proof` | 50,095 | タクティク、書き換え、MESON/METIS、数値計算、代数、実数、集合 |
| `HOL/Frontend` | 1,860 | コマンド、`hol_light`、Port |
| `HOL/Export` | 3,422 | Lean への証明翻訳、検証関数、健全性 |
| `HOL/Certify` | 713 | `Prf` から `Derives` を構成する証明変換器 |
| `HOL/Library` | 1,539 | コア理論、Lean 対応表、`HOL.Native.*` |
| `HOL/Port` | 1,060 | 実数の汎用接続、`CompleteField` |
| `HOL/Tests` | 4,293 | ビルド時試験 |
| `HOL/*.lean` | 5,261 | 入口、監査、`Certified`、`Embedding` など |

`HOL` 以下の Lean ファイルは 197 個、合計約 76,936 行である。リポジトリ全体の履歴は 58 コミットで、最初のコミットは 2026-12-22 である。本報告のコードスナップショットは commit `2900860`（2026-12-25）であり、性能・ライブラリ監査の測定は直前の commit `24ba750` で `git status` がクリーンな状態で行った（`2900860` はエクスポート API の証明整理を含む）。

### 3.2 上流 HOL Light との比較

移植対象は HOL Light の `hol_lib.ml` が読み込むコア（`define.ml` まで）である。`HOL/Library/Core.lean` は上流の順序でモジュールを読み込み、上流の証明スクリプトの内容を変えずに実行する。`Library/` や `Multivariate/` は対象外である。`PORTING.md` と `test/names/counterparts.md` に、上流のファイルごとの状態と、移植しなかった名前・改名した名前を列挙している。

上流 HOL Light（commit `a2a2741`）と同じ入力に対する比較試験の結果は次のとおり。

| 試験群 | ケース数 | 差異 | 打ち切り（比較不能） |
|---|---:|---:|---:|
| `syntax` | 6,414 | 0 | 0 |
| `arith` | 478 | 0 | 0 |
| `calc` | 888 | 0 | 0 |
| `define` | 790 | 0 | 6 |
| `impconv` | 562 | 0 | 26 |
| `ind` | 1,322 | 0 | 1 |
| `int` | 2,482 | 0 | 4 |
| `iterate` | 1,946 | 0 | 2 |
| `lists` | 828 | 0 | 0 |
| `metis` | 488 | 0 | 14 |
| `real` | 1,625 | 0 | 0 |
| `sets` | 2,176 | 0 | 3 |
| `simp` | 338 | 0 | 0 |
| `smt` | 371 | 0 | 0 |
| `tactics` | 366 | 0 | 0 |
| `thecops` | 998 | 0 | 407 |
| 合計 | 22,072 | 0 | 463 |

`syntax` は上流と Lean の表示・構文解析の往復を比較し、6,414 ケースで 0 差異だった。`oracle` は 0 mismatches。`names` では 48 ファイルについて上流 7,008 名、Lean 5,836 名を比較し、1,172 名が `test/names/counterparts.md` に「未移植または改名」として明記されている。差異 0 は「移植した範囲の観測可能な挙動が上流と一致する」ことを示すものであり、未移植ライブラリの存在や、実行環境（メモリ・時間）の差を隠すものではない。打ち切り 463 件は上流側の時間制限で比較を行わなかったものである。

### 3.3 Lean への書き出しと監査

`HOL/Library/Export` のモジュールは、仮定のない ML 識別子名の定理を `HOL.Native.«NAME»` として Lean に書き出す。公開定理は 3,006 件、保存定理は 6,041 件である。HOL の項・型は `hol_map_type` / `hol_map_const` の対応表で Lean の `Nat`, `Int`, `List`, `Option`, `⊕`, `×`, `UInt8`, `A → Prop`（集合）などに翻訳され、未登録の宣言は `HOL.Const.*` / `HOL.Types.*` として保持される。

監査についての事実を分けて記す。

- `HOL/Export/Export.lean` の書き出しは、生成された証明項と `hol_light` の翻訳用書き換え証明について、`propext`, `Classical.choice`, `Quot.sound` 以外の公理に依存しないことを監査する。`HOL/Tests/ExportLibrary.lean` は公開定理 3,006 件を再検査する。
- `HOL/ExportLibraryAudit.lean` は、対応表の被覆、依存関係、全 6,041 件の保存証明履歴をコンパイル時に再生し、`validated 3006 public proofs and 6041 stored theorems` と報告する。測定時スナップショット（commit `24ba750`）で `lake build LibraryAudit` を実行した結果は、20 コア ARM マシン（負荷平均約 14）で **30.3 秒、最大 RSS 約 1.46 GB** だった。これは Lean のコンパイル時に実行される計算であり、付属ライブラリの `Eligible` が恒久的な Lean 定理として環境に残るわけではない。
- `HOL/Certify` の `hol_certify` は、特定の定理の `Prf` を `Derives` の Lean 証明項に変換する。`HOL/Library/CertifiedTheory` は、`hol_certify` をライブラリ後に追加した定数・型について使うための補助モジュールで、全 287 宣言の整形式性 `HOL.Library.theory_wf` をビルド時に証明する。このモジュールのビルドは開発時測定で約 10 分かかり、既定のビルドには含まれない。

### 3.4 `hol_certify` の詳細

`HOL/Certify/Derivation.lean` の `certify` は、定理名 `NAME` と宣言名を受け取り、次の三つを作る。

| 宣言 | 内容 |
|---|---|
| `NAME.theory` | 証明に必要な最後の宣言までの理論 |
| `NAME.theory_wf` | `Wf NAME.theory`（型定義の証人を含む） |
| `NAME.derivation` | `Derives NAME.theory 仮定 結論` |

変換は `Prf` の各構築子を `HOL/Certify/Rules.lean` の補題に写す。保存定理への参照 `.stored n` は、再帰的にその定理の導出を構成し、理論の単調性で持ち上げる。型定義の `new_basic_type_definition` の証人（`⊢ P x`）も同じ変換器で導出するため、`theory_wf` の証明に追加の信頼はない。得られる `NAME.derivation` と `NAME.theory_wf` の公理依存は、標準の三公理だけであることを `HOL/Tests/Certify.lean` で確認している。

拒否試験では、別の定理の証明へのすり替え、定義の差し替え、前提の型不一致、未宣言の定数・公理、存在しない保存定理、自己参照、束縛変数の仮定への漏れ、型定義の証人の欠落・取り違えなど、改竄した証明記録がすべて拒否され、失敗時に Lean の環境が元に戻ることが確認されている。所要時間の目安は開発時の測定で、1 推論あたり数ミリ秒、`ADD_SYM` 約 25 秒、`INT_ADD_SYM` は依存定理と型定義を含めて約 10 分だった（負荷のあるマシン）。これは大規模ライブラリ全体を毎回 `hol_certify` する設計ではなく、必要な定理を選んでカーネル検査するための機能である。

### 3.5 タクティク `hol_light` と Port

`HOL/Frontend/Tactic.lean` の `hol_light` は、Lean のゴールを HOL の項に翻訳し、`HOL.Tactic` のタクティクで証明し、得られた HOL の定理を `HOL/Export` で Lean の証明に戻す。対応する型・定数は次のとおり。

- Lean の `Prop`, `Nat`, `Int`, `List`, `Option`, `α ⊕ β`, `α × β`, 実数ポートなど。
- 論理結合子、等式、量詞、条件分岐、関数適用、ラムダ、自然数・整数の演算、リスト、集合、辞書登録された定数。
- `Int.gcd`, `Int.lcm`, `Int.natAbs`, 剰余などについて最大 8 通りの翻訳を試す。
- 対応外の項は変数、`Type` の型は型変数として扱う。型は非空である必要があり、`Type 1` 以上や束縛変数に依存する型は扱わない。
- `using h₁, h₂` で仮定を渡せるが、利用者が渡した仮定の証明は公理監査の対象外である。生成されたブリッジと書き換え証明は監査される。
- `HOL.RealPort R` と `HOL.CompleteField R` により外部の実数を HOL の実数に接続できる。`import HOL` は Port を読み込まず、`import HOL.Port` で明示的に有効化する。Mathlib の `ℝ` は任意の入れ子パッケージ `mathlib/` の `HOLLeanMathlib` に分離されている。本体は Mathlib に依存しない。

`hol_light` は、HOL のタクティクが証明した命題と Lean のゴールの一致を `isDefEq` で確認し、証明が宣言を増やした場合や別の定理を証明した場合を拒否する。証明失敗時は HOL のゴールと試した翻訳の失敗理由をエラーに含める。

---

## 4 評価

### 4.1 自動証明の比較

**目的.** `hol_light` が Lean の既存の自動化に対してどのような追加価値を持つかを測る。テストは、HOL Light のヘルプ文書から取った 32 問（`INTEGER_RULE`, `NUMBER_RULE`, `INTEGER_TAC`, `NUMBER_TAC`, `ARITH_RULE`, `ARITH_TAC`, `INT_ARITH`, `INT_ARITH_TAC`, `REAL_ARITH`, `REAL_ARITH_TAC`, `REAL_RING`, `REAL_FIELD`, `INT_RING`, `NUM_RING`, `SET_RULE`, `SET_TAC`, `MESON`, `MESON_TAC`, `METIS` の例）と、外部の古典的な一階問題集である Pelletier の 1–46 問（命題論理・一階論理のうち等式を含まないもの、非空型 `α` を仮定）の合計 78 問である。

**比較構成.** 次の 24 構成を、同じ Lean 4.37.1 / Mathlib v4.37.1 / Duper v4.37.0 / lean-auto v4.37.0 の環境で、各 1 定理ずつ独立プロセスで 60 秒の壁時計制限をかけて実行した（7 並列、20 コア ARM マシン、負荷平均約 14）。成功した証明は `#print axioms` で公理依存を検査し、三公理以外を含むものは成功に数えない。

- Lean の単一タクティク 12 構成：`grind`, `aesop`, `duper [*]`, `auto`（lean-auto + Duper、native モード）, `omega`, `simp`, `tauto`, `linarith`, `nlinarith`, `ring`, `field_simp; ring`, `norm_num`。
- HOL Light の単一タクティク 12 構成（各々 `hol_light "..."` の文字列）：`MESON_TAC[]`, `METIS_TAC[]`, `ARITH_TAC`, `INT_ARITH_TAC`, `REAL_ARITH_TAC`, `INTEGER_TAC`, `NUMBER_TAC`, `SET_TAC[]`, `CONV_TAC INT_RING`, `CONV_TAC NUM_RING`, `CONV_TAC REAL_RING`, `CONV_TAC REAL_FIELD`。

ただし `hol_light*` は 12 個の HOL タクティクの**最良の結果の和集合**であり、1 回の統合タクティクではない。各 `hol_light "..."` 呼び出し自身は内部で最大 8 通りの翻訳を試す。検証の都合で `SET_TAC` などは Lean 側の `simp` の補題選択を共有せず、各ツールの既定の設定を用いた。

**主な結果.** 問題カテゴリは、Pelletier 46、一般一階 2、集合 3、整除・合同 8、線形算術 9、環・体 10 である。

| 構成 | Pelletier /46 | 一階 /2 | 集合 /3 | 整除 /8 | 線形 /9 | 環・体 /10 | 合計 /78 | 中央値 ms |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `grind` | 30 | 1 | 2 | 0 | 9 | 9 | 51 | 28 |
| `aesop` | 14 | 0 | 1 | 0 | 1 | 1 | 17 | 75 |
| `duper [*]` | 44 | 2 | 2 | 0 | 0 | 0 | 48 | 129 |
| `lean-auto + duper` | 44 | 2 | 1 | 0 | 0 | 0 | 47 | 131 |
| `omega` | 0 | 0 | 0 | 0 | 5 | 0 | 5 | 23 |
| `simp` | 2 | 0 | 1 | 0 | 1 | 0 | 4 | 21 |
| `tauto` | 18 | 0 | 0 | 0 | 0 | 0 | 18 | 58 |
| `linarith` | 0 | 0 | 0 | 0 | 2 | 5 | 7 | 53 |
| `nlinarith` | 0 | 0 | 0 | 0 | 2 | 5 | 7 | 85 |
| `ring` | 1 | 0 | 0 | 0 | 0 | 4 | 5 | 33 |
| `field_simp; ring` | 0 | 0 | 0 | 0 | 0 | 2 | 2 | 114 |
| `norm_num` | 2 | 0 | 1 | 0 | 1 | 0 | 4 | 39 |
| HOL `MESON_TAC[]` | 46 | 2 | 0 | 0 | 0 | 0 | 48 | 60 |
| HOL `METIS_TAC[]` | 44 | 2 | 0 | 0 | 0 | 0 | 46 | 66 |
| HOL `ARITH_TAC` | 2 | 0 | 0 | 0 | 8 | 5 | 15 | 113 |
| HOL `INT_ARITH_TAC` | 0 | 0 | 0 | 0 | 4 | 5 | 9 | 85 |
| HOL `REAL_ARITH_TAC` | 0 | 0 | 0 | 0 | 3 | 2 | 5 | 619 |
| HOL `INTEGER_TAC` | 2 | 0 | 0 | 6 | 0 | 4 | 12 | 157 |
| HOL `NUMBER_TAC` | 2 | 0 | 0 | 8 | 0 | 4 | 14 | 200 |
| HOL `SET_TAC[]` | 46 | 2 | 3 | 0 | 5 | 5 | 61 | 53 |
| HOL `CONV_TAC INT_RING` | 0 | 0 | 0 | 0 | 0 | 4 | 4 | 221 |
| HOL `CONV_TAC NUM_RING` | 2 | 0 | 0 | 0 | 0 | 1 | 3 | 127 |
| HOL `CONV_TAC REAL_RING` | 0 | 0 | 0 | 0 | 0 | 4 | 4 | 496 |
| HOL `CONV_TAC REAL_FIELD` | 2 | 0 | 0 | 0 | 2 | 5 | 9 | 170 |
| **HOL タクティクの和集合** | **46** | **2** | **3** | **8** | **8** | **10** | **77** | — |
| **Lean 単一タクティクの和集合** | 44 | 2 | 3 | 0 | 9 | 10 | 68 | — |

（中央値は成功した証明の定理実行時間。プロセス起動・モジュール読み込みは含まない。`SET_TAC` の高い数値は、内部での簡易 SMT/MESON 呼び出しを含む。）

**HOL Light が追加するカバレッジ.** Lean の `grind` / `aesop` / `duper` / `auto` のいずれでも解けなかった 10 問のうち、HOL タクティク群で解けたのは次の 10 問である。

- 整除・合同 8 問：`INTEGER_RULE_1`〜`5`（整数の整除・`gcd`・合同式）、`INTEGER_TAC_1`（連立一次合同式の結果式）、`NUMBER_RULE_1`（`gcd` と `coprime`）、`NUMBER_TAC_1`（互いに素な法による合同式）。
- Pelletier 1–46 の 2 問：`P34`, `P38`（`MESON_TAC[]` と `SET_TAC[]` が証明）。

Lean の数学タクティク 12 構成も含めた全 Lean 構成の和集合でも、この 10 問は未解決だった。さらに、手で選んだ Mathlib の補題（`Int.emod_emod_of_dvd`, `Int.emod_eq_emod_iff_emod_sub_eq_zero`, `Int.dvd_iff_emod_eq_zero`, `Int.gcd_eq_gcd_ab`, `Nat.gcd_mul_right`, `Nat.modEq_and_modEq_iff_modEq_mul` など）を最大 3 組ずつ与えて 120 秒まで再試行すると、`INTEGER_RULE_1`, `INTEGER_RULE_2`, `NUMBER_TAC_1` の 3 問は `grind` または `duper`/`auto` で解けるようになった。残る 7 問（`INTEGER_RULE_3`〜`5`, `INTEGER_TAC_1`, `NUMBER_RULE_1`, `P34`, `P38`）は、試した補題集合では Lean 側で解けなかった。この補題集合は我々が選んだものであり、網羅的な補題選択や自動前提選択の結果ではない。

逆方向には、`INT_ARITH_TAC_2`（整数の絶対値不等式）を `grind` が解いたが、`hol_light` は解けなかった。`Int.natAbs` と Lean の `|x|` を結ぶ翻訳が未登録であるためであり、HOL 側の制限を示す具体例である。

**解釈.** 本テストでは、HOL Light のタクティクは、Lean の汎用タクティクや hammer が苦手とする整除・合同の領域と、Pelletier の一部の一階問題で補完的だった。同時に、Lean の `grind` は一般の論理・算術で高速に広く解き、`MESON_TAC[]` と `duper`/`auto` は同じ Pelletier 問題を高速に解いた。差は「HOL Light が一般的に強い」ことではなく、**HOL Light の決定手続きとタクティクの品揃えが、Lean の既存ツールでは不足する領域を覆う**ことにある。テストは HOL のヘルプ例を含むため選択に偏りがあり、難問集全体のベンチマークではない。

### 4.2 性能と信頼性の測定

- `hol_certify`：`ADD_SYM` 約 25 秒、`INT_ADD_SYM` 約 10 分（依存定理と型定義を含む、開発時測定）。`HOL/Tests/Certify.lean` の 12 回の `tryCertify` 呼び出しのうち、1 回は未改竄の対照で受理され、残る 11 例の改竄した証明記録はすべて拒否された。
- `LibraryAudit`：全 6,041 件の保存履歴を 30.3 秒、最大 RSS 1.46 GB（20 コア、負荷平均約 14）。`validated 3006 public proofs and 6041 stored theorems`。
- 既定の `lake build`：629 ジョブ成功。`CertifiedTheory` は別ターゲットで、開発時約 10 分。
- 上流比較：16 群・22,072 ケースで差異 0（打ち切り 463）。名前比較では上流 7,008 名、Lean 5,836 名、差 1,172 名を明記。

計測はすべて同一のマシン上で行われたが、負荷平均が約 14 の共有環境であり、時間は目安である。成功率と公理依存の検査は時間よりも安定している。

---

## 5 関連研究

### 5.1 検証済み HOL カーネルと健全性証明

Harrison は HOL Light の自己検証のための最初の形式化を示し [Harrison 2006]、Kumar, Arthan, Myreen, Owens は HOL with definitions の意味論と健全性を HOL4/CakeML 上で形式化し、Candle として検証済みの実装を得た [Kumar et al. 2014, 2016; Abrahamsson et al. 2022]。Urban は HOL Light の証明トレースを検査する x86-64 機械語の検証済みチェッカーを発表し、Fermat の最終定理の証明を検査している [Urban 2026]。これらは HOL の健全性・カーネル検証の強い先行研究だが、**Lean の内部で HOL Light の証明器を実行し、Lean の定理・タクティクに使う**ことを目的としていない。

Keller & Werner は HOL Light の証明を Coq に深く埋め込み、情報理論的な導出 `deriv` を構成し、それを Coq のカーネルで検査したうえで浅い解釈により Coq の定理に変換した [Keller & Werner 2010]。標準ライブラリ 1,726 定理を 10 時間で検査したと報告している。**したがって「HOL の導出をホストのカーネルで検査する」「深い埋め込みと浅い解釈を組み合わせる」こと自体は本研究の新規性ではない。** 本研究との違いは、対象が Lean 4 であり、HOL Light の実行可能な証明器・タクティク・型定義・ライブラリの書き出しと、Lean のゴールを解くタクティクを同じ体系に統合している点である。Keller & Werner の Coq 実装は新しい HOL のゴールをその場で探索する証明器ではなく、既存 HOL 証明の翻訳・検査が中心である。

### 5.2 HOL から他証明系への証明翻訳

HOL から Isabelle への翻訳 [Obua & Skalberg 2006]、HOL から Coq への翻訳 [Denney 2000]、HOL/NuPRL [Naumov et al. 2001]、OpenTheory [Hurd 2011]、Dedukti 経由 [Assaf & Burel 2015]、LCF 方式のスケーラブルな翻訳 [Kaliszyk & Krauss 2013]、HOL Light から Coq への hol2dk [Blanqui 2024]、HOL-Light と Rocq ライブラリの対応 [Blanqui & Gontard 2026] など、HOL の証明を他の証明系に持ち込む研究は多い。これらは主に既存の証明の変換・再利用を目的とする。本研究は既存定理の翻訳だけでなく、HOL Light のタクティクを Lean のゴールに適用する双方向の接続を目指している。

### 5.3 Lean 内の HOL: HolLean、HOLean、Lean-auto との比較

| 研究 | 論理・実装 | 型定義 | Lean の定理への書き出し | Lean のゴールを HOL で解く |
|---|---|---|---|---|
| **HolLean** [hol-light-family/HolLean, 2026] | HOL Light を Lean 4 のメタ言語として大規模移植（`hol_lib.ml`, `Library/`, `Multivariate/` の大部分、`EC/`, `ANT/`, `Probability/` など）。Lean を証明器として使わず、依存型・定理証明機能を使わない。`thm` はプライベートな抽象型。 | 移植 | しない（HOL の定理は Lean の `thm` 値） | しない |
| **HOLean** [pandaman64/HOLean, 2026] | HOL Light 風の論理（多相型、十規則、η/選択/無限）を Lean で形式化し、`ZFSet` モデルで健全性・無矛盾性を証明。Lean の前線 `hdef`/`htheorem`/`hby` と基本的な LCF 実行層を持つ。 | **未対応（deferred）** | しない（文の Lean 命題を公理として登録し、`Thm` 値は別名 `_hthm`） | 主眼ではない（Lean の式から HOL への翻訳はあるが、HOL タクティクを Lean のゴールに使う形ではない） |
| **Lean-auto** [Qian et al. 2025; Clune et al. 2024] | 依存型理論の項を単相化し、単純型ラムダ計算（monomorphic HOL 相当）を Lean に深く埋め込む。検査器 `ChkSteps.run_correct` などを Lean で証明。SMT/TPTP/Duper に渡して proof reconstruction する hammer。 | **対象外**（HOL の `new_basic_type_definition` に相当する拡張はない） | 主眼ではない（Lean のゴールから ATP への翻訳と proof reconstruction） | HOL Light のタクティク・ライブラリを Lean のゴールに使うものではない |
| **本研究** | HOL Light の core (`hol_lib.ml` から `define.ml` まで) を Lean で実装。論理の健全性と標準理論のモデル存在を証明。`Thm` に `valid : Derives ...` を持つ。`hol_certify` で導出を Lean カーネルに検査させる。 | **対応** | **対応（3,006 公開定理、対応表・監査付き）** | **対応（`hol_light`）** |

HolLean は本報告より早く（最初のコミット 2026-10-12）公開され、移植範囲は桁違いに広い。HolLean の README は Lean をメタ言語としてのみ使い、依存型と定理証明機能を使わないと明記している。本研究は範囲では HolLean に及ばないが、Lean の依存型・カーネル・命題を使うことで、HOL の健全性証明、導出の検査、Lean の定理としての利用、という軸を持っている。

HOLean は最も近い形式化である。HOLean は HOL Light の論理の健全性・無矛盾性を `ZFSet` モデルで証明し、型定義を将来課題と明記し、実行層と仕様の健全性については未証明であると述べている。本研究は Lean の型階層内の `Type 1` モデルで標準理論のモデル存在を示し、型定義を含む理論の整形式性と、`Prf` から構成した導出の Lean カーネル検査を持つ。逆に HOLean は、ローカル名前なし項による α 同値の同一視や、`hby` による対話的 HOL タクティクの設計を持ち、本研究とは設計上の長所が異なる。本研究は HOLean を引用し、優越性ではなく補完性を主張すべきである。

Lean-auto は「HOL を Lean に埋め込む」という言葉では近いが、目的は Lean のゴールを外部の自動証明器で解くための単相化・深い埋め込み・検査器であり、HOL Light の `INST_TYPE`、型定義、コアライブラリ、HOL Light のタクティクを Lean に持つものではない。また、本研究の `hol_light` は HOL Light の証明器を新しいゴールの探索に使う点で、hammer 型の `auto` と役割が異なる。本研究の比較実験でもこの違いが観察された。

### 5.4 Lean 向けの HOL 証明翻訳、Dedukti、Rocq

Deducteam の `lean-hollight` は hol2dk で HOL Light の基本ライブラリを Lean/Mathlib の型・関数に自動翻訳し、1,261 個の定理を Lean の公理として提供し、必要なら `reproduce` で証明を生成・検査できると述べている（Lean 4.31.0）。本研究の `hol_export` と目的が重なるが、`lean-hollight` は既存定理の翻訳・再利用が中心であり、HOL Light のカーネル・タクティクを Lean 内で実行したり、Lean のゴールを HOL Light で探索したりはしない。`rocq-hollight-logic` も同様に `logic` ライブラリの Rocq 翻訳である。

Inarch は Dedukti を交換層として複数の証明系のライブラリをグラフに接続し、HOL Light の基本ライブラリの全 7,719,765 証明ステップを二つの Lean 系カーネル（con-leche と Lean4Lean）で受理したと報告している。本研究は Dedukti や外部カーネルを要求せず、Lean のソース内で HOL の健全性を証明し、Lean の定理として直接書き出す。Inarch の「複数カーネルによる独立検査」は信頼性の観点で有用な比較対象であり、本研究の `hol_certify` と補完的である。

### 5.5 ホスト内で別の証明器を動かす研究

Immler, Rädle, Wenzel は HOL4 を Isabelle 内で仮想化し、HOL4 のタクティクを Isabelle の定理に使う将来の可能性を論じた [Immler et al. 2019]。本研究との違いは、(a) ホストが依存型理論の Lean であり、HOL と Lean の論理の橋渡し（型付き埋め込み、型代入の意味論、項・型の翻訳）が必要であること、(b) 健全性を Lean で証明したカーネルを持つこと、(c) Lean のゴールを HOL Light のタクティクで解く `hol_light` を実現していること、である。Leanabelle は逆方向に、Isabelle/HOL 内の型検査器で Lean の環境を検査し、結果を HOL に持ち込む研究である。`con-leche-hol` は Lean のカーネルの一貫性を HOL4 で証明する研究であり、これらも信頼転移の関連研究である。

### 5.6 定理型に導出を持たせる発想

Jensen, Larsen, Schlichtkrull, Villadsen は Isabelle/HOL で宣言的な一階証明器を検証し、定理を抽象データ型と健全性定理で扱った [Jensen et al. 2018]。同論文の 9.3 節と 12.2 節では、証明済みの式を `typedef` で部分型として定義することが多相的な意味論から難しく、検証済みの定理型を単純に作る設計が議論されている。本研究の `Thm.valid : Derives ...` は、Lean の依存型を使うことで「定理 ⇔ 導出可能性」をフィールドに持つ形を実現している。ただし、この**発想自体は新しくない**。本研究の貢献は、実用規模の HOL Light の論理・カーネル・証明器・型定義・Lean 統合において、これを動く形にしたことである。

Harrison の自己検証 [2006] は HOL Light の論理の自己形式化と検証済みカーネルの方向を示した。Kumar らの Candle [2016, 2022] は機械語までの検証を達成した。本研究は Lean の定理証明機能を借りて、ホスト証明系との相互運用までを狙う別の点を補う。

### 5.7 その他の関連研究

- 型付き HOL の意味論と定義拡張：Kumar et al. 2014/2016、Åman Pohjola & Gengelbach 2020（ad-hoc overloading の機械化意味論）、Guilloud et al. 2024（集合論における HOL 推論の機械化）。
- 証明系間の証明共有：Hurd 2011、Kaliszyk & Krauss 2013、Assaf & Burel 2015、Blanqui 2024、Blanqui & Gontard 2026。
- Lean の自動証明：de Moura & Ullrich 2021、Aesop [Limperg & From 2023]、Lean-SMT [Mohamed et al. 2025]、grind（arXiv:2602.04846）、Lean-auto [Qian et al. 2025]、Duper [Clune et al. 2024]。
- HOL の型代入の変数捕獲・文脈条件：HOL Logic マニュアル [41]、Åman Pohjola & Gengelbach 2020 の変数捕獲の議論。`HOL/Fibres.lean` の合流条件は、これらの意味論的議論を Lean で明示的な定理にしたものである。

---

## 6 限界と残課題

1. **範囲の限界.** 移植したのは `hol_lib.ml` のコア（`define.ml` まで）である。HOL Light の `Library/`, `Multivariate/`, `Examples/`, `EC/`, `Probability/`, `ANT/` などは移植していない。HolLean はこれらの大部分を移植しており、本研究は範囲ではなく検証・統合を貢献とする。
2. **自動検査の範囲.** コードスナップショット（commit `2900860`）には、全定理を自動的に検査するモード自体が存在しない。`hol_certify` は手動で指定した定理だけを検査し、`hol.certify` オプションや `CertifiedDerivations` の分割ビルドはこのコミットに含まれていない。`LibraryAudit` は全 6,041 件の保存履歴をコンパイル時に再生するが、これは Lean の定理として恒久的に残る証明ではなく、実行時計算の検査である。ライブラリ全体の `Derives` 証明を Lean の定理として保存するには、長時間のビルドとメモリが必要である。
3. **`Faithful` / `ReadingCoherence` の未証明.** `hol_export_correct` の意味論的結論は `Faithful` を仮定しない（`Universally` を直接与える）ので、エクスポートの健全性と `Eligible` にこの条件は不要である。`Faithful`/`ReadingCoherence` は任意の解釈 API として残しており、現行の対応表が `ReadingCoherence` を満たすことの形式化は未完了である。書き出した公開命題の内容が意図と一致するかは、利用者が確認する必要がある。多数の対応表の個別定義証明は検査されているが、対応表全体の意味論的健全性の形式化は今後の課題である。
4. **信頼境界.** `hol_prove` で得た定理値はコンパイルされた HOL カーネルの実行結果である。Lean が証明しているのはカーネルの健全性と標準理論のモデル存在であり、Lean のコンパイラ、実行系、`.olean`、構文解析器、表示器を信頼しないわけではない。`hol_certify` は個別定理についてはこの信頼を外すが、変換器が読むデータの意味論的意図を保証するものではない。`hol_light` の利用者が `using` で渡した仮定の証明は公理監査の対象外である。
5. **性能の限界.** `hol_certify` は大きな定理で分単位かかる。`hol_light` は Lean の `grind` に比べ一般的な問題で遅く、`Int` の絶対値など翻訳未対応の表現がある。`Type 1` 以上、依存型、束縛変数に依存する型、空の型は `hol_light` で扱えない。ベンチマークは HOL の例と Pelletier の一部に限られ、選択に偏りがあり、補題選択の自動化も行っていない。
6. **型付きモデルの制約.** モデルは `HolType : Type 1`（非空な Lean の型）を使っており、集合論的な意味論や一般的な Henkin モデル（関数型が全関数空間より小さいモデル）を扱うものではない。無矛盾性の証明としては十分だが、完全性定理などの意味論的研究には別の形式化が必要である。

---

## 7 先取権・時系列と結論

### 7.1 時系列

2026-12-25 時点で確認した公開リポジトリの最初のコミットと HEAD は次のとおり（`git log` による）。日付はプロジェクトの公開時期の目安であり、研究成果のすべてがその日付で公開されたわけではない。

| プロジェクト | 最初のコミット | 2026-12-25 時点の HEAD | 主な性格 |
|---|---:|---:|---|
| HOLean | 2026-08-23 | 2026-09-08 | HOL Light 風論理の Lean 形式化と ZFSet モデル、基本 LCF 層（型定義は未対応） |
| HolLean | 2026-10-12 | 2026-12-22 | HOL Light の大規模 Lean 4 メタ言語移植 |
| lean-hollight | 2026-10-23 | 2026-12-23 | hol2dk による HOL Light 基本ライブラリの Lean 翻訳（公理・再生成） |
| Leanabelle | 2026-11-27 | 2026-12-15 | Isabelle/HOL による Lean 環境の検査・HOL への転送（逆方向） |
| Inarch | 2026-12-14 | 2026-12-14 | Dedukti を介した複数証明系のライブラリ接続と複数カーネル検査 |
| 本研究 `hol-lean` | 2026-12-22 | 2026-12-25 (`2900860`; 測定 `24ba750`) | 検証済み HOL Light コアの Lean 実行、`hol_certify`、`hol_export`、`hol_light` |

この表から明らかなとおり、本研究は個々の構成要素（HOL の形式化、Lean への翻訳、カーネル検査、ホスト内証明器）において最初の研究ではない。特に HOLean（2026-08）、HolLean（2026-10）、Keller & Werner（2010）、Immler et al.（2019）、Lean-auto（2025）との関係を無視した新規性の主張は誤りである。本研究の先取権の主張は、**2026-12-25 時点で、HOL Light の型定義を含むコア証明器を Lean 内で実行し、その導出を Lean カーネルで検査でき、Lean の定理・タクティクに統合した実装と評価をまとめた技術報告**という限定的なものに留める。今後、同種の研究が別グループから発表された場合は、この日付付き記録と実装・比較結果が優先権の根拠となる。

### 7.2 結論

本研究は、HOL Light の論理とコア証明器を Lean 4 の依存型理論の中に実装し、次の三点を達成した。

1. **形式的健全性**：型定義・多相型・十規則を含む HOL Light の論理について、Lean 内のモデル意味論と健全性、標準理論のモデル存在、無矛盾性を証明した。型付き埋め込み `Code` は、HOL の型が非空な Lean の型として解釈できることを明示し、型代入による変数合流の意味論的条件（`Fibres`）を特徴づけた。
2. **カーネル検査可能な導出**：`Thm.valid : Derives ...` を型に持ち、`hol_certify` で任意の定理の導出を Lean のカーネルに検査させられるようにした。`Prf` からの変換は型定義の証人を含み、標準の三公理以外を必要としない。
3. **実用的な接続**：HOL Light のコア（約 5 万行の証明・タクティク・自動証明を含む）を Lean で実行し、上流との 22,072 ケースの比較で差異 0、公開定理 3,006 件の Lean 書き出し、`hol_light` による Lean のゴールの証明を実現した。小規模比較では `hol_light` が `grind`/`aesop`/`duper`/`lean-auto` の補完として整除・合同などで追加価値を持つことを確認した。

残課題は、`Faithful`/`ReadingCoherence` を任意の解釈 API として使う場合の対応表全体の形式化、全定理の恒久的なカーネル導出証明、性能・翻訳範囲の拡張である。エクスポートの健全性自体は `Faithful` を仮定しない。本報告の実装と証明は、HOL Light の成果を Lean に持ち込むための検証可能な基盤を提供する。

---

## 参考文献

1. Gordon, M. J. C., Milner, R., & Wadsworth, C. P. (1979). *Edinburgh LCF: A Mechanised Logic of Computation*. LNCS 78, Springer. DOI: 10.1007/3-540-09724-4.
2. Harrison, J. (2006). Towards Self-verification of HOL Light. *IJCAR 2006*, LNCS 4130, 177–191. DOI: 10.1007/11814771_17.
3. Harrison, J. (2009). HOL Light: An Overview. *TPHOLs 2009*, LNCS 5672, 60–66. DOI: 10.1007/978-3-642-03359-9_4.
4. Harrison, J. (1996). Optimizing Proof Search in Model Elimination. *CADE-13*, LNCS 1091, 313–327. DOI: 10.1007/3-540-61511-3_97.
5. Kumar, R., Arthan, R., Myreen, M. O., & Owens, S. (2014). HOL with Definitions: Semantics, Soundness, and a Verified Implementation. *ITP 2014*, LNCS 8558, 308–324. DOI: 10.1007/978-3-319-08970-6_20.
6. Kumar, R., Arthan, R., Myreen, M. O., & Owens, S. (2016). Self-Formalisation of Higher-Order Logic. *Journal of Automated Reasoning*, 56(3), 221–259. DOI: 10.1007/s10817-015-9357-x.
7. Abrahamsson, O., Myreen, M. O., Kumar, R., & Sewell, T. (2022). Candle: A Verified Implementation of HOL Light. *ITP 2022*, LIPIcs 237, 3:1–3:17. DOI: 10.4230/LIPIcs.ITP.2022.3.
8. Keller, C., & Werner, B. (2010). Importing HOL Light into Coq. *ITP 2010*, LNCS 6172, 307–322. DOI: 10.1007/978-3-642-14052-5_22.
9. Obua, S., & Skalberg, S. (2006). Importing HOL into Isabelle/HOL. *IJCAR 2006*, LNCS 4130, 298–302. DOI: 10.1007/11814771_27.
10. Denney, E. (2000). A Prototype Proof Translator from HOL to Coq. *TPHOLs 2000*, LNCS 1869, 108–125. DOI: 10.1007/3-540-44659-1_8.
11. Naumov, P., Stehr, M.-O., & Meseguer, J. (2001). The HOL/NuPRL Proof Translator. *TPHOLs 2001*, LNCS 2152, 329–345. DOI: 10.1007/3-540-44755-5_23.
12. Kaliszyk, C., & Krauss, A. (2013). Scalable LCF-Style Proof Translation. *ITP 2013*, LNCS 7998, 51–66. DOI: 10.1007/978-3-642-39634-2_7.
13. Hurd, J. (2011). The OpenTheory Standard Theory Library. *NFM 2011*, LNCS 6617, 177–191. DOI: 10.1007/978-3-642-20398-5_14.
14. Assaf, A., & Burel, G. (2015). Translating HOL to Dedukti. *EPTCS 186*, 74–88. DOI: 10.4204/EPTCS.186.8.
15. Blanqui, F. (2024). Translating HOL-Light proofs to Coq. *LPAR 2024*, EPiC Series in Computing 100, 1–18. DOI: 10.29007/6k4x.
16. Blanqui, F., & Gontard, A. (2026). Aligning HOL-Light and Rocq libraries formally. arXiv:2609.24598.
17. Immler, F., Rädle, J., & Wenzel, M. (2019). Virtualization of HOL4 in Isabelle. *ITP 2019*, LIPIcs 141, 21:1–21:18. DOI: 10.4230/LIPIcs.ITP.2019.21.
18. Jensen, J. B., Larsen, K. F., Schlichtkrull, A., & Villadsen, J. (2018). Programming and verifying a declarative first-order prover in Isabelle/HOL. *AI Communications*, 31(3), 281–299. DOI: 10.3233/AIC-180764.
19. Qian, Y., Clune, J., Barrett, C., & Avigad, J. (2025). Lean-Auto: An Interface Between Lean 4 and Automated Theorem Provers. *CAV 2025*, LNCS 15930, 175–196. DOI: 10.1007/978-3-031-98682-6_10.
20. Clune, J., Qian, Y., Bentkamp, A., & Avigad, J. (2024). Duper: A Proof-Producing Superposition Theorem Prover for Dependent Type Theory. *ITP 2024*, LIPIcs 309, 10:1–10:20. DOI: 10.4230/LIPIcs.ITP.2024.10.
21. Limperg, J., & From, A. H. (2023). Aesop: White-Box Best-First Proof Search for Lean. *CPP 2023*, 253–266. DOI: 10.1145/3573105.3575671.
22. Mohamed, A., Mascarenhas, T., Khan, H., Barbosa, H., Reynolds, A., Qian, Y., Tinelli, C., & Barrett, C. (2025). lean-smt: An SMT Tactic for Discharging Proof Goals in Lean. *CAV 2025*, LNCS 15930, 197–212. DOI: 10.1007/978-3-031-98682-6_11.
23. de Moura, L., & Ullrich, S. (2021). The Lean 4 Theorem Prover and Programming Language. *CADE-28*, LNCS 12699, 625–635. DOI: 10.1007/978-3-030-79876-5_37.
24. Wiedijk, F. (2011). Stateless HOL. *EPTCS 53*, 47–61. DOI: 10.4204/EPTCS.53.4.
25. Åman Pohjola, J., & Gengelbach, A. (2020). A Mechanised Semantics for HOL with Ad-hoc Overloading. *EPiC Series in Computing 73*, 498–515. DOI: 10.29007/413d.
26. Guilloud, S., Gambhir, S., Gilot, A., & Kunčak, V. (2024). Mechanized HOL Reasoning in Set Theory. *ITP 2024*, LIPIcs 309, 18:1–18:18. DOI: 10.4230/LIPIcs.ITP.2024.18.
27. Carneiro, M. (2026). Lean4Lean: Verifying a Typechecker for Lean, in Lean. *TYPES 2025*, LIPIcs 384, 2:1–2:23. DOI: 10.4230/LIPIcs.TYPES.2025.2.
28. Urban, J. (2026). Fermat’s Last Theorem in Thirty Seconds: A Verified x86-64 Checker for HOL Light Proofs. Hexagon preprint hexagon:2612.04538v2.
29. Pelletier, F. J. (1986). Seventy-five problems for testing automatic theorem provers. *Journal of Automated Reasoning*, 2(2), 191–216. DOI: 10.1007/BF02432151.
30. HolLean contributors. *HOL-Lean: a port of HOL Light to Lean 4*. Repository, <https://github.com/hol-light-family/HolLean>, first commit 2026-10-12, HEAD 8cc9f3e (2026-12-22).
31. HOLean contributors. *HOLean: A Lean 4 formalization of Higher-Order Logic*. Repository, <https://github.com/pandaman64/HOLean>, first commit 2026-08-23, HEAD 9be1f11 (2026-09-08).
32. Dedukti/Deducteam. *lean-hollight: HOL-Light libraries in Lean*. Repository, <https://github.com/Deducteam/lean-hollight>, first commit 2026-10-23, HEAD cfc7676 (2026-12-23).
33. Dedukti/Deducteam. *rocq-hollight-logic*. Repository, <https://github.com/Deducteam/rocq-hollight-logic>, HEAD 881963b (2025-12-03).
34. Residua Labs. *Inarch*. Repository, <https://github.com/residua-labs/Inarch>, first commit 2026-12-14, HEAD 73a055f.
35. Matichuk, D. *Leanabelle: Lean 4 proofs checked in Isabelle/HOL*. Repository, <https://github.com/danmatichuk/Leanabelle>, first commit 2026-11-27, HEAD ed9abad (2026-12-15).
36. Sutherland, A. V. *con-leche-hol: HOL verification of the con-leche Lean kernel*. Repository, <https://github.com/AndrewVSutherland/con-leche-hol>, 2026.
37. The HOL Light system, upstream commit `a2a2741`, <https://github.com/jrh13/hol-light> (comparison target).
38. The Lean mathematical library. *CPP 2020*, 367–381. DOI: 10.1145/3372885.3373824.
39. The `grind` tactic in Lean 4. arXiv:2602.04846 (2026).
40. LeanHammer (2026), <https://github.com/JOSHCLUNE/LeanHammer>.
41. HOL Theorem Prover. *The HOL Logic* (trindemossen-2), <https://hol-theorem-prover.org/docs/trindemossen-2/Logic>.

---

## 付録 A: ベンチマークの再現情報

ベンチマークは作業ディレクトリ内の `mathlib/.lake/bench/` で実行した。このディレクトリは **リポジトリにも Zenodo のアーカイブにも含まれない（未追跡の作業用ファイル）**。主要ファイルは `bench.json`（問題とタクティク構成）、`run.py`（1 定理ごとに独立プロセス、60 秒制限、7 並列、`#print axioms` の検査）、`results.jsonl`（1,872 実行の結果）である。したがって本報告のベンチマーク結果は、このアーカイブだけからはそのまま再現できない。再現性を確保するには、これら 3 ファイルを別途アーカイブに添付する必要がある。この付録では、再現に必要な構成を要約する。

- Lean: 4.37.1、Mathlib v4.37.1、Duper v4.37.0、lean-auto v4.37.0。
- すべての定理に次の import を共通に与えた：`Prelude0`（`HOLLeanMathlib`, `Mathlib.Tactic.Linarith`, `Ring`, `FieldSimp`, `Tauto`, `NormNum`, `Positivity`, `Auto.Tactic`, `Duper.Tactic`）。
- `auto` の native solver は `Auto.duperRaw` を `Auto.Native.solverFunc` に束縛し、`set_option auto.native true`。
- Lean 側の 12 構成：`grind`, `aesop`, `duper [*]`, `auto`, `omega`, `simp`, `tauto`, `linarith`, `nlinarith`, `ring`, `field_simp; ring`, `norm_num`。
- HOL 側の 12 構成：`hol_light "MESON_TAC[]"`, `"METIS_TAC[]"`, `"ARITH_TAC"`, `"INT_ARITH_TAC"`, `"REAL_ARITH_TAC"`, `"INTEGER_TAC"`, `"NUMBER_TAC"`, `"SET_TAC[]"`, `"CONV_TAC INT_RING"`, `"CONV_TAC NUM_RING"`, `"CONV_TAC REAL_RING"`, `"CONV_TAC REAL_FIELD"`。
- 78 問は Pelletier 1–46（46 問）と HOL Light ヘルプ文書の例（32 問：一般一階 2、集合 3、整除・合同 8、線形 9、環・体 10）。
- 追加の補題付き試験は、上記 10 問の `hol_light` のみ解けた問題に対して、`grind`/`duper`/`auto` に Mathlib の関連補題を最大 3 組与え、最大 120 秒で再試行した。追加補題は著者らが選定した。

## 付録 B: 主要な形式化宣言の一覧

| 宣言 | 内容 |
|---|---|
| `HOL.Decls.Derives` | HOL Light の導出関係（十規則 + `ax` + `weaken`） |
| `HOL.Decls.Wf` | 理論の整形式性（型定義の証人を含む） |
| `HOL.Decls.standard` | 三公理だけを許す標準理論判定 |
| `HOL.Model` / `HOL.Valid` | Lean 型に基づくモデルと妥当性 |
| `HOL.soundness` | `Wf T` とモデルから、任意の導出 `Γ ⊢ φ` の妥当性 |
| `HOL.standard_has_model` | 標準かつ整形式な理論のモデル存在 |
| `HOL.consistency` / `HOL.consistency_F` | 標準理論で任意の命題変数・`F` が導出されない |
| `HOL.Embedding.Code` | HOL の型付き項の Lean 埋め込み |
| `HOL.Embedding.Code.exact_image` | 埋め込みの像が型付き項と一意に対応 |
| `HOL.Embedding.Code.agrees` | 埋め込みの意味論と HOL 項評価の一致 |
| `HOL.Embedding.Code.type_subst` | 型代入と model の整合 |
| `HOL.Embedding.Compatible` / `compatible_iff` | 型代入で合流する変数の値の一致条件 |
| `HOL.Embedding.no_merge` | 合流しない場合の環境制限の消去 |
| `HOL.Thm` | `Thy`, `hyps`, `concl`, `prf`, `valid : Derives ...` |
| `HOL.Certify.certify` / `certifyTheory` | `Prf` から `Derives` と `Wf` の証明を作る |
| `HOL.Export.Statement.hol_export_correct` | 成功した書き出しと、任意のモデルでの簡約前の命題の妥当性 |
| `HOL.Export.Statement.recheck_correct` | 検証済みエクスポートの再検査の正しさ |
| `HOL.Export.Certificate.eligible` | 監査証明書とモデルから `Eligible` を導く |
| `HOL.Export.Graph.linearize_correct` | 証明 DAG の前提先行線形化 |
| `HOL.Export.Graph.storedNames_exact` | 保存参照の過不足ない列挙 |
| `HOL.Export.Statement.prepare_total` | 保存先から実行計画を作る全域性 |
| `HOL.Frontend.hol_light` | Lean のゴールを HOL のタクティクで証明するタクティク |

---

*本報告のコードスナップショットは 2026-12-25 時点の commit `2900860` に基づく（性能・ライブラリ監査の測定は `24ba750`）。コードはリポジトリに保存されている。比較結果・ベンチマークの生データは作業環境にのみ保存されており、このアーカイブには含まれていない。*
