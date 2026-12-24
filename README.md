# HOL Lean

[HOL Light](https://github.com/jrh13/hol-light)(John Harrison ほか作の定理証明器)を Lean 4 の中に再実装したものです。Lake パッケージ `HOLLean` は Lean と Mathlib の v4.37.1 を使います。`import HOL` で Mathlib との接続も読み込みます。

目的は次の三つです。

1. HOL Light の核(LCF カーネル)と、その上の導出規則・タクティク・理論を、名前・引数の順序・動作をできるだけ変えずに移植する。
2. 核の規則が健全であること、および HOL Light の標準の公理が無矛盾であることを Lean で証明する。
3. HOL で証明した定理を、`∀ m n : Nat, m + n = n + m` のような Lean 自身の言葉による定理に変換し、Lean のカーネルに検査させる。

現在移植が済んでいるのは、HOL Light の中核(`hol_lib.ml` が読み込むファイルすべて、`define.ml` まで)です。`Library/` や `Multivariate/` などのライブラリはまだありません。範囲は「移植の状況」と [PORTING.md](PORTING.md) を見てください。

## 使い方

```lean
import HOL

hol_prove ID_IMP : `!p:bool. p ==> p` by
  GEN_TAC THEN
  DISCH_TAC THEN
  ACCEPT_TAC (ASSUME `p:bool`)

hol_prove ADD_COMM_AGAIN : `!m n. m + n = n + m` by
  INDUCT_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES]

hol_export ADD_COMM_AGAIN as add_comm_again
#check add_comm_again   -- add_comm_again (m n : ℕ) : m + n = n + m

example (P Q : Prop) : (P ∧ Q) → (Q ∧ P) := by
  hol_light "MESON_TAC[]"
```

ほかの例は [Examples/Demo.lean](Examples/Demo.lean) にあります。

### コマンド

| コマンド | 意味 |
|---|---|
| `` hol_prove NAME : `tm` by tac `` | 定理を証明して `NAME` として登録する |
| `` hol_define NAME : `f x = ...` `` | `new_definition` |
| `` hol_new_recursive_definition NAME num_RECURSION : `...` `` | 再帰による定義 |
| `` hol_new_inductive_definition (A, B, C) : `...` `` | 帰納的定義(規則、帰納法、場合分けの三定理) |
| `hol_let NAME := e`、`hol_let (A, B) := e` など | ML の `let NAME = e;;`(`e` は定理) |
| `hol_define_type (IND, REC) : "tree = Leaf A \| Node tree tree"` | 帰納的な型の定義(`define_type`)。帰納法と再帰の定理に名前を付ける |
| `` hol_define_rec NAME : `f x = ...` `` | 一般の再帰による定義(`define`)。停止性は `define` が証明する |
| `hol_do e` | 状態だけを変える ML の式。例: `hol_do parse_as_infix ("<+>", (16, "right"))` |
| `` hol_check `tm` ``、`` hol_check `:ty` `` | 項とその型、または型を表示する |
| `hol_thm NAME`、`hol_eval e` | 定理、または式の値を表示する |
| `hol_export NAME as leanName` | Lean の定理として書き出す |

タクティクの部分は Lean の式ですが、HOL Light の書き方もそのまま使えます。バッククォートの項と型、空白なしの適用 `REWRITE_TAC[ADD; MULT]`、`fun th -> ...`、関数の合成 `o` です。これらはコマンドの中だけで有効で、他の場所での Lean の名前リテラル `` `foo `` には影響しません。

項を値として受け取る関数(変換や、項を組み立てたり分解したりする関数)も、本家と同じように引用に直接適用できます。

```lean
hol_eval NUM_REDUCE_CONV `2 EXP 64`          -- |- 2 EXP 64 = 18446744073709551616
hol_eval concl(REWRITE_CONV[ADD_CLAUSES] `0 + x`)   -- 0 + x = x
hol_let TWO_POW := NUM_REDUCE_CONV `2 EXP 10`
hol_eval SPEC(`1`)(ADD_SYM)                  -- |- forall n. 1 + n = n + 1
hol_eval INST[`1`,`m:num`](SPEC_ALL ADD_SYM) -- |- 1 + n = n + 1
```

リストの要素は `;` でも `,` でも区切れます。`;` のあるリストの中の `,` と、組のリストが必要な場所で要素が組でないときの `,` は、ML と同じく組を作ります。

引用の中の識別子には、本家の文字のほかに `α`、`n₁`、`é` など、Lean の識別子に使える文字も使えます(`λ`、`Π`、`Σ` は使えません)。`hol_do` で状態の `unicode_identifiers` を `false` にすると、本家と同じくエラーになります。

構文や型の誤りはその引用の位置に、失敗したタクティクはそのタクティクの位置に、失敗したときのゴールとともに報告されます。

### タクティク `hol_light`

`hol_light "tac"` または `hol_light tac` は、Lean のゴールを HOL のゴールに翻訳し、HOL のタクティクで証明し、その証明を Lean の証明に翻訳し直します。`using h₁, h₂` で渡した仮定は HOL のゴールの仮定になるので、`ASM_MESON_TAC` のように仮定を見るタクティクを使います。

```lean
example (l m : List Nat) : (l ++ m).length = m.length + l.length := by
  hol_light "REWRITE_TAC[LENGTH_APPEND; ADD_SYM]"
example (x y : Int) : max x y + min x y = x + y := by hol_light "INT_ARITH_TAC"
example (m n : Nat) (h : 2 * m = 2 * n) : m = n := by hol_light "ASM_ARITH_TAC" using h
```

- 翻訳できるもの: 命題論理の結合子、`=`、`↔`、`∀`、`∃`、`if`、関数、組、`Nat` と `Int` の数・四則・冪・剰余・比較・整除・gcd・合同式、`List`、`Option`、`⊕` とその主な関数、`Set` の集合演算、有限和・有限積など。HOL の定数との対応は [PORTING.md](PORTING.md) の Export の節にあります。
- `Int.gcd`、`Int.lcm`、`Int.natAbs` の値は `Nat` ですが、HOL の `gcd`、`lcm`、`abs` の値は `int` です。まずこれらを自然数の値をとる変数とみなして翻訳します(`t x <= n`)。`Nat` についての普通の証明にはこれで足ります。タクティクが失敗したときは、整数のゴールに直してもう一度試します。`x.natAbs ≤ n` のような関係は整数の関係 `abs x <= &n` に、`Int.gcd a b = 1` は `coprime(a,b)` に、ほかの場所の `x.natAbs` は `num_of_int (abs x)` になります。
- `x % n = y % n` は `(x == y) (mod n)` にもあたります。まず書かれたとおりに翻訳し、タクティクが失敗したときだけ、合同式に直したゴールでもう一度試します。したがって `INTEGER_TAC` と `NUMBER_TAC` がそのまま使えます。`REWRITE_TAC[INT_REM_EQ]` で明示的に直すこともできます。
- このように翻訳が複数あるゴールでは、MESON、METIS、leanCoP、nanoCoP の探索をまず一定の手数で打ち切りながらすべての翻訳を試し、どれでも証明できなければ打ち切らずに試し直します。すべて失敗したときは、最初の翻訳についてのエラーと、ほかの翻訳のゴールが表示されます。`SMT_TAC` の探索は打ち切られないので、最初の翻訳で終わらず、次の翻訳が試されないことがあります。そのときは `METIS_TAC` などを使います。
- それ以外の項は変数とみなします。`Type` に属するそれ以外の型は型変数とみなします。
- `List`、`Int` などの対応は、`import HOL`(または `HOL.Library.Export`)をしたファイルで使えます。
- HOL の型は空でないので、型変数になる型 `α` には `Nonempty α` が必要です。型クラスか、`α` 型の局所変数から見つけます。
- 変数の名前は HOL でもそのまま使えます。HOL が変数として読まない名前だけは変わり、`x!` は `x_` に、`T` は `T'` になります。
- `Type 1` 以上の型や、束縛変数に依存する型は扱えず、その旨のエラーになります。

### Mathlib との接続

`import HOL` だけで、Mathlib の実数・集合・有限和を含むゴールにも `hol_light` が使えます。インスタンスの追加は不要です。

```lean
example (x y z : ℝ) : |x - z| ≤ |x - y| + |y - z| := by hol_light "REAL_ARITH_TAC"
example (s t : Set ℕ) : s ∩ t = t ∩ s := by hol_light "SET_TAC[]"
example (s : Finset ℕ) : (∑ _i ∈ s, (0 : ℕ)) = 0 := by hol_light "REWRITE_TAC[NSUM_0]"
```

`HOL.Native.*` と `hol_export` は、実数・集合・有限和・有限積に加え、整礎関係や多項式なども Lean と Mathlib の型・演算で公開します。

```lean
example (x y : ℝ) : |x + y| ≤ |x| + |y| := HOL.Native.REAL_ABS_TRIANGLE x y
example (s t : Set ℕ) : s ∩ t = t ∩ s := HOL.Native.INTER_COMM s t
example (m : ℕ → ℕ) : WellFounded (measure m).rel := HOL.Native.WF_MEASURE m
example (s : Set ℝ) (a : ℝ) : IsLUB s a ↔ s.Nonempty ∧ BddAbove s ∧ sSup s = a :=
  HOL.Native.HAS_SUP_SUP s a
example (x y : Fin 3 → ℝ) : x = y ↔ ∀ i, x i = y i := HOL.Native.CART_EQ x y
example (s : Finset ℕ) (f g : ℕ → ℝ) :
    (∑ i ∈ s, (f i + g i)) = s.sum f + s.sum g := HOL.Native.SUM_ADD f g s
example (f : ℕ → ℝ) (s t : Finset ℕ) (h : Disjoint s t) :
    (s ∪ t).sum f = s.sum f + t.sum f := HOL.Native.SUM_UNION f s t h
example (f : ℕ → ℕ) : Function.Injective f ↔ ∃ g, Function.LeftInverse g f :=
  HOL.Native.INJECTIVE_LEFT_INVERSE f
```

対応範囲、更新手順は [docs/Mathlib.md](docs/Mathlib.md) を参照してください。

### ファイルをまたぐ状態

宣言、定理、構文の設定などの HOL の状態は `.olean` ファイルに保存され、`import` したファイルに引き継がれます。両方が宣言を加えていて、どちらも他方を `import` していない二つのモジュールを一緒に `import` すると、最初に HOL の状態を使うところでエラーになります。定理を加えただけのモジュールなら一緒に使えます。

定理の名前は HOL の状態全体で一つです。別の定理に同じ名前を使うとエラーになります。同じ定理を同じ名前でもう一度証明した場合は、同じファイルの中でもエラーにならず、最初の証明が残ります。`hol_define` などで同じ定義を繰り返した場合も同じで、本家と同じ警告が出ます。本家が証明の途中だけで使う補題は `MATCH_CONV.pth_0` のような点を含む名前で保存してあるので、`pth_0` や `simp1` は自由に使えます。

## 保証とその限界

保証は二段階あります。**強いのは、Lean に書き出した定理だけです。**

### 1. Lean に書き出した定理(`hol_export`、`hol_light`、`HOL.Native.*`)

HOL の証明を Lean の証明項に翻訳し、普通の定理として Lean のカーネルが検査します。

信頼する必要があるもの:

- Lean のカーネルと、Lean の三つの公理 `propext`、`Classical.choice`、`Quot.sound`。これ以外の公理を使っていれば書き出しは失敗します。

このプロジェクトの構文解析器、HOL カーネル、タクティク、翻訳器に誤りがあっても、誤った定理が書き出されることはありません。ただし、**書き出された命題が意図したものかどうかは、その Lean の命題を読んで確かめる必要があります。** HOL の定数と Lean の関数の対応(`+` は `Nat` の加法、など)は `HOL/Export/Num.lean`、`Builtin.lean` と `HOL/Library/Counterparts` にあり、証明に現れる定義や公理が対応先で成り立つことを Lean で証明してあります。対応先のない定数は `HOL.Const.名前`、型は `HOL.Types.名前` として自動的に定義されます。

#### `hol_export` の検証

`hol_export NAME as result` が成功すると、次の三つを参照できます。公開定理名の下の `raw` と `correspondence` は予約されます。

| 宣言 | 内容 |
|---|---|
| `result.raw` | HOL の仮定と結論から再構成した命題の証明 |
| `result.correspondence` | 簡約前と公開時の命題が等しいことの証明 |
| `result` | 上の等式で `result.raw` を移送した証明 |

`HOL.Export.exportCertified` は元の定理と出力名を添字とする `Receipt` を返します。証明の再生とは独立に、型付き構文から束縛変数を de Bruijn 添字で表した Lean の命題を生成し、再生側と照合します。宣言後は Lean カーネルの環境に対して三つの定理の型を再検査します。対応表も検査対象の環境から読み取ります。従来の `exportThm` と一括書き出しもこの検査を通ります。`hol_light` はこのうち簡約前の検査を使い、最終的には呼び出し側のゴールに対して検査されます。

`HOL.Export.Statement.hol_export_correct` が保証するのは、成功した書き出しの部分正当性です。登録された型・定数を語彙として、元の仮定と結論に対応する式が得られ、各 HOL モデルでの読みが妥当であり、公開命題との等式が Lean の定理になっていることを示します。`standard_export` は標準理論に対するモデルの存在も含みます。`recheck_correct` はインポート後の再検査について同じ保証を与えます。`HOL/Tests/ExportLibrary.lean` では公開定理 3,006 件を再検査します。語彙の解釈は `Reads.con` と `TypeReading.mapped`、カーネルとの境界は `HasTheorem` を参照してください。

#### 全域性と失敗条件

`import HOL` で次の定理を参照できます。

| 定理 | 保証 |
|---|---|
| `HOL.Export.Graph.linearize_correct` | 任意の証明オブジェクトを空でない配列に変換します。各前提は、対応する部分証明のある先行位置を指します。前提の順序と重複は保存され、配列の末尾は入力した証明です。ハッシュの単射性を仮定しません。 |
| `HOL.Export.Graph.linearize_exact`・`storedNames_exact` | 配列の各証明は元の証明の部分証明であり、すべての部分証明が配列に現れます。保存定理への参照も過不足なく一致します。 |
| `HOL.Export.Schedule.fromStore_total` | 元の証明の保存先が有限集合内にすべて存在し、循環がなければ、実際の探索関数 `plan` は成功します。各名前を重複なく依存先から先に並べ、再生対象の証明配列の前提と末尾を保証します。キャッシュを使う場合も成り立ちます。 |
| `HOL.Export.Statement.prepare_total` | 標準理論・記号の被覆・有限で非循環な保存先について、再生順序、簡約前の命題、三つの宣言の構造、忠実な解釈での妥当性、検査器の受理条件をまとめて示します。保存定理の理論が書き出し先の理論の一部なら、各保存定理の命題についても妥当性を示します。 |
| `HOL.Export.Statement.receipt_faithful` | 成功時に得た `Receipt` の環境にある三つの定理を、忠実な解釈での簡約前の命題の妥当性と結び付けます。 |
| `HOL.Export.Statement.compile_total_correct` | 型構成子と定数の登録が理論全体を覆うとき（`Covers`）、任意の `Thm` から仮定を含む命題を生成でき、上の解釈関係が成り立ちます。`standard_total` は標準理論のモデルの存在も示します。 |
| `HOL.Export.Statement.generate_total` | 同じ条件で、証明候補を受け取って三つの宣言を組み立てられます。証明候補の型は別途カーネルで検査します。 |
| `HOL.Export.Statement.verification_total` | 同じ条件で、検査器は三つの宣言がカーネル上の照合条件（`Agreement`）を満たすとき、かつそのときに限り受理します。 |

`Covers` は対応表に項目が存在するという十分条件です。個別の書き出しでは、使用する記号の対応だけで済む場合があります。登録の意味が正しいかどうかは別に確認が必要です。`HOL/Tests/TotalExport.lean` の `collapsed_boolean` は、標準理論でも `T` と `F` に同じ項を対応させられることを示します。

すべての入力で証明付きの書き出しが成功するという主張には反例があります。`HOL/Export/Total.lean` の `Counterexample` では、`newAxiom` で自由な命題変数を公理にすると、生成される命題が `∀ p : Prop, p` になることを示しています。また、`Thm.valid` は導出可能性を保証しますが、`Thm.prf` の保存先が実在することは保証しません。

保存先の仮定 `Schedule.Dependencies` は元の `Prf` 上で定義しています。停止証明では依存先の数から順位を構成し、実行時には順位も頂点集合も要求しません。探索は到達可能な部分をたどります。任意の外部関数が無限に新しい名前を返す場合には停止を保証しません。

型と項は構文、自由変数は生成順、定義の展開は残る宣言の数に従って再帰します。古いキャッシュによる再試行では毎回その項目を削除するため、再試行回数は元の項目数以下です（`Schedule.retries_lt`）。表示用の展開は最初の一巡と登録記号数に応じた追加の走査を行います。正規形への到達は要求せず、最終的な等式を Lean が検査します。

`Statement.Faithful` は指定されたモデルに対し、型と定数の対応が、対象の式に値を与える解釈 `Interpretation` と一致することを要求します。`Chain.holds_iff` は仮定から結論への含意の意味が一致することを示します。標準理論のモデルの存在から、個別の対応表に合う解釈の存在までは導いていません。

#### 入力と証明履歴

`HOL.Export.Eligible`（`HOL/ExportHistory.lean`）は標準理論、そのモデルに忠実な型・定数対応、有限で非循環な保存先に、次の二条件を加えます。翻訳の成功は適格性に含めません。

- 各保存先の `Prf` は `History` に従って、その保存先の仮定列と結論を導くこと。保存定理の参照先、α 同値、代入の側条件、仮定の順序も調べます。
- 証明中に現れる定義規則には `CertifiedEquation` があること。定数定義と型定義の二方向の等式を区別し、登録した証明項を入力環境の Lean カーネルで型検査し、独立に生成した等式と型が定義的に等しいことを要求します。簡約後の命題だけの証明や、証明を生成させるための記号 `rfl` は、この条件を自動的には満たしません。

`Eligible.derive` は保存済みの `Thm.valid` を使わず、依存関係に沿って各導出を再構成します。`Eligible.scheduled` は、任意のキャッシュによる省略の下で、実際の計画が生成され、各命令の部分証明に対応する導出と、忠実な解釈で真になる Lean 命題が存在することを示します。

#### 翻訳器の実行について証明したこと

`HOL.Export.Execution.runs_hol_export` は、コマンドが呼び出す `exportCertified (th.store key) store name witness` の**条件付きの成功**を示します。`Runs` と `RunsT` は実装の `MetaM` と `TransM` を実際のコンテキストと状態参照に適用し、結果と実行後の状態を指定します。結論には、公理監査後の環境に三つの定理が存在することと、その環境の対応表に忠実な解釈での命題の妥当性を含みます。

| 定理（`HOL.Export.Execution`） | 検査する処理 |
|---|---|
| `Step.runs`、`runs_nodes` | 15 種類の規則の局所仕様からの証明項の構築、型・項代入の逆順走査、前提の参照、補助定理への置換、末尾の結果の取得 |
| `runs_known`、`runs_fresh`、`runs_named` | 登録証明の利用、キャッシュ先の存在と型の照合、失効時の再探索、新しい補助定理の生成と結果の保存 |
| `registration`、`runs_certified` | 命題の照合、三つの宣言の登録と再検査、公開用の簡約の分岐、公理リストの検査と環境の復元 |

`Execution.runs_eligible` は `Eligible` と `LocalSteps` から、**入力環境で生成した命題と、最終環境に登録した簡約前の定理の型が一致する**ことまで示します。型と定数の登録を命題の生成時点まで保存すれば、キャッシュは変わって構いません。公理監査後の対応表の忠実性を別に仮定する必要はありません。

`sourceBinders` は公開定理と事前表示の量化変数を HOL の構文から決めます。型引数を使わない対応先でも型変数と非空性の証拠を残し、同名の変数を元の HOL 型で区別します。`Execution.binder_count` は、型変数ごとに二つ、自由項変数と仮定ごとに一つの束縛子を生成することを示します。

**適格性だけからは書き出しの成功を保証できません。** 公理の登録は型・定数対応や定義証明から独立しています。`HOL/Tests/TotalExport.lean` では、全称量化子に `P ↦ (∀ x, P x) ∧ True` を対応させます。通常の量化子との等しさを証明し、`T` と `!` の両方の定義証明をカーネルで検査しても、標準の公理表では η 公理を再生できません。対応する η 証明を追加すると同じ命題で成功します。`Execution.eligible_axiom` は、モデルと解釈をパラメータとし、キャッシュのない実行で二段階の公理検索がともに一致しない場合に、単一公理の適格性と実行の失敗を結び付けます。具体的な実行例の解釈やヒープを Lean 内で構成した定理ではありません。

出力名にも制約があります。`Execution.occupied_name` は三つの名前のいずれかに既存の非定理があると、それを保持する環境で成功証明を返せないことを示します。`HOL/Tests/CertifiedExport.lean` では、公開名が空いていても `.raw` が使用済みなら、反射律だけの `hol_export` が失敗することを確認します。

**局所条件の範囲。** `context_const` と `context_type` は実装が構築する辞書の検索を証明します。`eligible_definition` はこの辞書と適格性から手動登録した定義証明を取得し、その再生を個々の項と束縛子の生成、登録の保存、型推論と変換検査の条件に帰着します。一般の `LocalSteps` には、これらの条件のほか、代入・補助定理化での不変条件の保存、登録済みの証明の利用、再生と独立な命題生成の一致、簡約、宣言受理と読み戻し、公理監査、Lean の状態参照の性質が残ります。


**定義証明の欠落。** `Statement.Faithful.withProof` により、定義証明を削除しても対応表の意味の忠実性は保たれます。`Execution.faithful_obstruction` は、手動登録した定数について、依存先の探索と命題の生成が成功しても、定義証明を削除した表での初回実行が失敗する条件を示します。`Cold` は、既存の定理やキャッシュを利用できず、準備中に当該の対応が変わらないという条件です。任意の表を実現する Lean 環境の存在までは主張していません。

`HOL/Tests/TotalExport.lean` では標準の `T` を `True` に対応させ、保存先が一つの定義定理を使って検査します。`T_def` を登録しない場合は再生が失敗し、登録すると同じ命題で成功します。また、`Thm.valid` と `Thm.prf` の一致は構造体の型からは得られません。テストでは結論が異なる証明を拒否することも確認します。

標準ライブラリの `HOL.Native` 公開定理 3,006 件は、すべて Lean と Mathlib の語彙で記述されています。HOL 固有の表現は元の命題（`.raw`）と証明・変換の内部に残し、公開型に `HOL.*` が現れないことを検査します。

主な対応は次のとおりです。

| HOL | Lean |
|---|---|
| `num`、`int` | `Nat`、`Int` |
| `FACT`、`prime`、`EVEN`、`ODD` | `Nat.factorial`、`Nat.Prime`、`Even`、`Odd` |
| 自然数・整数の `coprime`、合同式 | `Nat.Coprime`、`IsCoprime`、`Nat.ModEq`、`Int.ModEq` |
| `BIT0`、`BIT1`、`NUMSUM` | `Nat.bit`。閉じた数値は通常の数字 |
| `?!`、単射・全射・全単射 | `∃!`、`Function.Injective`、`Function.Surjective`、`Function.Bijective` |
| `(A)list`、`(A)option`、`A+B`、`A#B`、`char` | `List A`、`Option A`、`A ⊕ B`、`A × B`、`UInt8` |
| 集合 `A->bool`、`x IN s` | `Set A`、`x ∈ s`。通常の述語は `A → Prop` |
| `FINITE s` | `s.Finite` |
| `s HAS_SIZE n`、`COUNTABLE s` | `s.Finite ∧ s.ncard = n`、`s.Countable` |
| `FINITE (:A)`、`INFINITE (:A)`、`(:A) HAS_SIZE n` | `Finite A`、`Infinite A`、`Finite A ∧ Nat.card A = n` |
| `INFINITY_AX`、`IND_SUC_0_EXISTS` | `Infinite α` と全射でない自己埋め込みの存在の同値、指定した一点だけを像から除く自己埋め込み |
| `s <=_c t`、`s =_c t`、`s <_c t` | `Cardinal.mk ↥s` と `Cardinal.mk ↥t` の比較 |
| `UNIONS S`、`INTERS S` | `S : Set (Set α)` に対する `⋃₀ S`、`⋂₀ S` |
| `UNIONS (IMAGE f s)`、`INTERS (IMAGE f s)` | `⋃ i ∈ s, f i`、`⋂ i ∈ s, f i` |
| 集合上の単射・全射・写像条件 | `Set.InjOn`、`Set.SurjOn`、`Set.MapsTo` |
| `HAS_SIZE_INDEX`、`CARD_EQ_BIJECTION`、`CARD_LE_INJ` の結論 | `Nonempty (Fin n ≃ s)`、`Nonempty (s ≃ t)`、`Nonempty (s ↪ t)` |
| `CARD s`、`ITSET f s b` | `hs : s.Finite` の下で `s.ncard`、さらに `LeftCommutative f` の下で `hs.toFinset.val.foldr f b`（`Multiset.foldr`） |
| `FINREC`、`iterato` | 重複のない列挙と `List.foldr`。全順序の有限領域では `Finset.sort`、一般の関係では `List.iterate` と極小元集合の `Set.Nonempty.some` |
| `WF_REC`、`WF_EREC` | `WellFounded`、先行する引数での `Set.EqOn`、`Function.IsFixedPt` |
| `WF_RESTRICT`、`WF_LEX_DEPENDENT` | `Set.WellFoundedOn`、`Sigma.Lex` |
| `nsum (1..n) f` | `∑ i ∈ Finset.Icc 1 n, f i` |
| `sum s f` | 一般の集合では `∑ᶠ i ∈ s, f i`、有限集合の引数では `s.sum f` |
| `SUM_SUM_PRODUCT`、`ITERATE_ITERATE_PRODUCT`、`CARD_UNIONS_IMAGE` | 有限な集合族を `Finset.sigma`、`Finset.biUnion`、`Set.PairwiseDisjoint` で扱う |
| `nproduct`、`iproduct`、`product` | 一般の集合では `∏ᶠ i ∈ s, f i`、有限集合の引数では `s.prod f` |
| `A^N`、`x$i` | `Fin n → A`、`x i`（範囲付きの添字は `i : Fin n`） |
| `pastecart`、`fstcart`、`sndcart` | `Fin.append`、`Fin.castAdd` と `Fin.natAdd` による射影 |
| `s PCROSS t` | `Set.image2 Fin.append s t` |
| `hreal`、非負実数の差の同値類 | `ℝ≥0` (`NNReal`)、`ℝ` |
| `is_nadd f` | `f : ℕ → ℕ` と直線 `n ↦ r * n`（`r : ℝ≥0`）との距離が有界 |
| `NADD_ADD`、`NADD_MUL`、`NADD_INV` | 点ごとの和・関数合成・逆数を表す数列の傾きと有界性 |
| `NADD_DIST`、`NADD_UBOUND`、`NADD_NONZERO` | `LipschitzWith`、`Asymptotics.IsBigO`、`Filter.Eventually` |
| `real` | Mathlib の `ℝ` (`Real`) |
| 実数の四則、`inv`、`pow`、`max`、`min`、比較、`&n` | `+` `-` `*` `/` `⁻¹` `^` `max` `min` `≤` `<`、自然数からの `↑n` と数字 |
| `real_abs`、`real_of_int` | 絶対値、`ℤ` から `ℝ` へのキャスト |
| `integer x`、`INT_DIVISION` | `x ∈ (Int.castRingHom ℝ).range`、除数が 0 でなければ剰余は `Set.Ico 0 \|n\|` に所属 |
| `int_gcd`、`INT_LCM` | `Ideal.span` による最大公約数・最小公倍数の特徴付け |
| `REAL_ABS_BETWEEN`、`REAL_ABS_SUB_ABS` | `Metric.ball`、絶対値関数の `LipschitzWith 1` |
| `dist`、`real_sgn`、`real_zpow`、`real_mod` | `Nat.dist`、`Real.sign`、整数乗、`AddCommGroup.ModEq` |
| `sqrt x` | 非負と分かれば `Real.sqrt x`、一般には `x.sign * Real.sqrt \|x\|` |
| `has_sup`、`has_inf`、`sup`、`inf` | `IsLUB`、`IsGLB`、非空性と有界性の下で `sSup`、`sInf` |
| `WF`、`MEASURE`、`minimal` | `WellFounded`、`measure` の関係、存在仮定の下で `Nat.find` |
| `recspace`、`CONSTR_IND`、`CONSTR_REC` | `WType` の帰納法と、葉の値を指定する一意な再帰関数 |
| `BOTTOM`、`CONSTR`、`recspace_tydef_1`、`recspace_tydef_2` | `WType.elim` と `Function.partialInv` による符号化と復号。符号化の像の外は `none` |
| `vector` | `List.ofFn` で座標を列挙し、`List.take` で得た接頭辞に不足分だけを追加 |
| `FILTER`、`ASSOC` | `List.filter` に `α → Bool`、`List.lookup` に `BEq` と `LawfulBEq` を使用 |
| `ALL2`、`ZIP`、`MAP2`、`ITLIST2` | `List.Forall₂`、`List.zip`、`List.zipWith`、`List.foldr`。`*_DEF` は右入力を `ℕ → β` から `List.ofFn` で必要な長さだけ取得 |
| `HD`、`LAST`、`EL` | 連結の法則は `head?`、`getLast?`、`l[i]?`。範囲外の値そのものには HOL の選択を保持 |
| `polynomial_function f` | `f ∈ (Polynomial.aeval (R := ℝ) id).range` |
| `REAL_POLYFUN_ROOTBOUND` | 非零の `p : Polynomial ℝ` に対し `(p.rootSet ℝ).ncard ≤ p.natDegree` |

### 2. HOL の中だけの定理(`hol_prove` で登録したもの)

Lean で証明してあること(`HOL/Semantics`、`HOL/Kernel`、`HOL/Audit.lean`):

- `Thm` 型の値は「その理論で導出できる」ことの証明を伴う。これを作る関数は、すべて型検査を通っている。
- 導出できる文は、理論のすべてのモデルで正しい(`HOL.soundness`、`HOL.Thm.sound'`)。
- 公理が `ETA_AX`、`SELECT_AX`、`INFINITY_AX` だけの理論にはモデルがあり、矛盾は導けない(`HOL.standard_has_model`、`HOL.consistency_F`)。モデルは Lean の中に作るので、これは Lean の論理に対する相対的な無矛盾性である。

限界:

- 個々の定理は、カーネルの関数を**実行して**得た値です。その定理自体を Lean のカーネルが検査するわけではありません。したがって上に加えて、Lean のコンパイラ、インタプリタ、実行時システム(コンパイルのための C コンパイラを含む)と、`.olean` ファイルが改変されていないことを信頼する必要があります。
- コマンドは、Lean の三つの公理以外の公理や `sorry` に依存するコードを拒否します。`unsafe` や `implemented_by` を使って偽の `Thm` を作るコードや、コマンドを通さずに状態を書き換えるコードは検出しません。
- 表示された定理を信じるには、構文解析器と表示器も信頼する必要があります。
- `new_axiom`、`mk_thm`、`CHEAT_TAC` は、本家と同じく公理を加えられます。理論が標準の公理だけを使うことは `Decls.standard` で判定できます。付属のライブラリについてはビルド時に検査しています。標準の三つ以外の公理を `hol_let` などで加えると、そのたびに警告が出ます。`import` したモジュールが加えた公理については警告が出ないので、`Decls.standard` で確かめてください。`hol_prove` の中で `CHEAT_TAC` を使うとエラーになります。

本家の HOL Light と同じ動作をすることは証明していません。構文、タクティク、書き換え、MESON、SAT/SMT、定理の文については、動いている本家と比較する試験が `test/` にあります。

## 構成

| 場所 | 内容 |
|---|---|
| `HOL/Spec` | 型、項、理論、導出可能性の定義、標準の公理 |
| `HOL/Meta`、`HOL/Semantics` | 代入などの補題、モデル、健全性、標準モデル |
| `HOL/Embedding.lean`、`HOL/Certified.lean`、`HOL/Fibres.lean` | 型付き項の一意な復元、認証済み項との往復、型代入での自由変数の合流 |
| `HOL/Kernel` | 理論 `Theory`、定理 `Thm`、十の基本規則 |
| `HOL/Syntax` | 項の操作、構文解析、型推論、表示 |
| `HOL/Proof` | 状態 `HolState` とモナド `HolM`、導出規則、タクティク、書き換え、MESON、SAT/SMT、数値と多項式の計算、帰納的な型の定義、実数の構成、線形算術、有理数と整数の計算、整除と gcd、集合、有限和、有限次元の直積 `A^N`、一般の再帰による定義 `define` |
| `HOL/Export` | HOL の証明から Lean の証明への翻訳、定数と型の対応 |
| `HOL/Frontend` | 状態の保存(`State`)、構文(`Syntax`)、コマンド(`Commands`)、タクティク `hol_light`(`Tactic`) |
| `HOL/Library` | 理論を読み込んだ状態(`Core`)、リスト・整数・集合などの Lean での対応先(`Counterparts`)、全定理の Lean 版 `HOL.Native.*`(`Export`) |
| `HOL/Mathlib` | Mathlib への接続と対応定理。`import HOL.Core` では読み込まない |
| `HOL/Audit.lean` | 公理への依存の検査 |
| `HOL/Tests`、`test` | ビルドの中で走る試験と、本家と比較する試験 |

## ビルド

[elan](https://github.com/leanprover/elan) があれば、次だけで済みます。試験と例も含みます。

```
lake exe cache get Mathlib.Algebra.Field.MinimalAxioms Mathlib.Algebra.Order.CompleteField \
  Mathlib.Analysis.Real.Sqrt Mathlib.Algebra.BigOperators.Finprod Mathlib.Data.Set.Card \
  Mathlib.Analysis.Asymptotics.Defs Mathlib.Topology.Instances.Nat Mathlib.Topology.MetricSpace.Lipschitz \
  Mathlib.Order.Sigma.Lex Mathlib.Order.WellFoundedSet Mathlib.Data.W.Basic \
  Mathlib.Order.Interval.Finset.Nat Mathlib.Algebra.Ring.Parity Mathlib.Data.Nat.Factorial.Basic \
  Mathlib.Data.Nat.Prime.Defs Mathlib.Data.Int.ModEq Mathlib.Order.WellFounded Mathlib.Data.Nat.Find \
  Mathlib.Basic.Real.Sign Mathlib.Data.Nat.Dist Mathlib.Algebra.Group.ModEq Mathlib.Algebra.Polynomial.Roots \
  Mathlib.Data.Nat.Bits Mathlib.Data.Nat.Factorization.Basic Mathlib.RingTheory.Coprime.Lemmas \
  Mathlib.Algebra.Ring.Subring.Basic Mathlib.RingTheory.Ideal.Span
lake build
```

理論の読み込みはビルド時に一度だけ行われます。必要な定理だけを読み込むには `import HOL.Library.Export.Lists` のように指定します。モジュールの一覧は `HOL/Library/Export/Common.lean` にあります。

本家との比較には、ビルド済みの HOL Light が別に必要です。`test/*/README.md` を見てください。

## 移植の状況

| | 本家のファイル |
|---|---|
| 移植済み(一部の省略あり) | `fusion` `basics` `nets` `printer` `preterm` `parser` `equal` `bool` `drule` `tactics` `itab` `simp` `theorems` `ind_defs` `class` `trivia` `canon` `meson` `firstorder` `metis` `thecops` `quot` `impconv` `sat` `smt` `pair` `compute` `nums` `recursion` `arith` `wf` `calc_num` `normalizer` `grobner` `ind_types` `lists` `realax` `calc_int` `realarith` `real` `calc_rat` `int` `sets` `iterate` `cart` `define` `lib` |
| 未移植 | `hol_lib.ml` が読み込まないすべて: `Library/`、`Multivariate/`、`Examples/`、`100/` など |

`ARITH_TAC`、`INT_ARITH_TAC`、`REAL_ARITH_TAC`、`REAL_FIELD`、`INTEGER_TAC`、`NUMBER_TAC`、`SET_TAC`、`define` などが使えます。省略と相違の一覧は [PORTING.md](PORTING.md) にあります。

## ライセンス

HOL Light は John Harrison ほかの著作物です。本家のソースを移植したものなので、本家の著作権表示とライセンスを [LICENSE-HOL-Light](LICENSE-HOL-Light) に収めました。
