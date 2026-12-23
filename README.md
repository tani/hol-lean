# HOLLight4

[HOL Light](https://github.com/jrh13/hol-light)(John Harrison ほか作の定理証明器)を Lean 4 の中に再実装したものです。使うのは Lean 4(v4.37.1)本体のライブラリだけで、Mathlib には依存しません。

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
#check add_comm_again   -- add_comm_again (m n : Nat) : m + n = n + m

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

- 翻訳できるもの: 命題論理の結合子、`=`、`↔`、`∀`、`∃`、`if`、関数、組、`Nat` と `Int` の数・四則・冪・剰余・比較・整除・gcd、`List`、`Option`、`⊕` とその主な関数、集合の演算 `HOL.Set.*` など。HOL の定数との対応は [PORTING.md](PORTING.md) の Export の節にあります。
- `Int.gcd`、`Int.lcm`、`Int.natAbs` の値は `Nat` ですが、HOL の `gcd`、`lcm`、`abs` の値は `int` です。まずこれらを自然数の値をとる変数とみなして翻訳します(`t x <= n`)。`Nat` についての普通の証明にはこれで足ります。タクティクが失敗したときは、整数のゴールに直してもう一度試します。`x.natAbs ≤ n` のような関係は整数の関係 `abs x <= &n` に、`Int.gcd a b = 1` は `coprime(a,b)` に、ほかの場所の `x.natAbs` は `num_of_int (abs x)` になります。
- `x % n = y % n` は `(x == y) (mod n)` にもあたります。まず書かれたとおりに翻訳し、タクティクが失敗したときだけ、合同式に直したゴールでもう一度試します。したがって `INTEGER_TAC` と `NUMBER_TAC` がそのまま使えます。`REWRITE_TAC[INT_REM_EQ]` で明示的に直すこともできます。
- このように翻訳が複数あるゴールでは、MESON、METIS、leanCoP、nanoCoP の探索をまず一定の手数で打ち切りながらすべての翻訳を試し、どれでも証明できなければ打ち切らずに試し直します。すべて失敗したときは、最初の翻訳についてのエラーと、ほかの翻訳のゴールが表示されます。`SMT_TAC` の探索は打ち切られないので、最初の翻訳で終わらず、次の翻訳が試されないことがあります。そのときは `METIS_TAC` などを使います。
- それ以外の項は変数とみなします。`Type` に属するそれ以外の型は型変数とみなします。
- `List`、`Int` などの対応は、`import HOL`(または `HOL.Library.Export`)をしたファイルで使えます。
- HOL の型は空でないので、型変数になる型 `α` には `Nonempty α` が必要です。型クラスか、`α` 型の局所変数から見つけます。
- 変数の名前は HOL でもそのまま使えます。HOL が変数として読まない名前だけは変わり、`x!` は `x_` に、`T` は `T'` になります。
- `Type 1` 以上の型や、束縛変数に依存する型は扱えず、その旨のエラーになります。

### ほかの実数との接続

このプロジェクトは Mathlib に依存しません。その代わり、よそで定義された実数の型 `R` をつなぐ口(型クラス `HOL.RealPort`)があります。`R` が完備順序体であること(`HOL.CompleteField R`)を示せば、HOL の実数との同型は `HOL.RealPort.ofCompleteField` が作ります。すると次のことができます。

```lean
example (x y : R) (h : 0 < x) : x * 2 + y / 1 ≥ y - x := by   -- R のゴールを HOL で証明する
  hol_light "ASM_REAL_ARITH_TAC" using h
hol_transfer R : REAL_COMPLETE REAL_LE_MUL                   -- HOL の定理を R の定理として言い直す
```

Mathlib の `ℝ` につなぐ小さなパッケージのひな形と制限は [docs/Mathlib.md](docs/Mathlib.md) にあります。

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

主な対応は次のとおりです。

| HOL | Lean |
|---|---|
| `num`、`int` | `Nat`、`Int` |
| `(A)list`、`(A)option`、`A+B`、`A#B`、`char` | `List A`、`Option A`、`A ⊕ B`、`A × B`、`UInt8` |
| 集合 `A->bool`、`x IN s` | `A → Prop`、`s x`。演算は `HOL.Set.union` など |
| `FINITE s` | `HOL.Set.Finite s`(要素をすべて含むリストがある) |
| `nsum (1..n) f` | `HOL.Set.nsum (HOL.Set.segment 1 n) f` |
| `A^N`、`x$i` | `Fin (HOL.Vec.dim N) → A`、`HOL.Vec.nth x i` |
| `real` | `HOL.Types.real`(`open scoped HOL.Reals` で `ℝ`)。HOL Light と同じ構成による型 |
| 実数の四則、`inv`、`pow`、`max`、`min`、比較、`&n` | `+` `-` `*` `/` `⁻¹` `^` `max` `min` `≤` `<`、自然数からの `↑n` と数字 |
| `real_abs`、`sqrt`、`sup`、`sum` など | `HOL.Const.real_abs` など、自動的に定義された関数 |

Lean 本体のライブラリには実数がないので、実数についての定理は HOL Light の構成した実数についての定理になります。Mathlib の `ℝ` など、ほかの実数とつなぐ方法は次の「[ほかの実数との接続](#ほかの実数との接続)」にあります。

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
| `HOL/Kernel` | 理論 `Theory`、定理 `Thm`、十の基本規則 |
| `HOL/Syntax` | 項の操作、構文解析、型推論、表示 |
| `HOL/Proof` | 状態 `HolState` とモナド `HolM`、導出規則、タクティク、書き換え、MESON、SAT/SMT、数値と多項式の計算、帰納的な型の定義、実数の構成、線形算術、有理数と整数の計算、整除と gcd、集合、有限和、有限次元の直積 `A^N`、一般の再帰による定義 `define` |
| `HOL/Export` | HOL の証明から Lean の証明への翻訳、定数と型の対応 |
| `HOL/Frontend` | 状態の保存(`State`)、構文(`Syntax`)、コマンド(`Commands`)、タクティク `hol_light`(`Tactic`) |
| `HOL/Library` | 理論を読み込んだ状態(`Core`)、リスト・整数・集合などの Lean での対応先(`Counterparts`)、全定理の Lean 版 `HOL.Native.*`(`Export`) |
| `HOL/Port` | ほかの実数との接続: 完備順序体の一意性(`Unique`)、型クラス(`Real`)、コマンド `hol_transfer`(`Command`) |
| `HOL/Audit.lean` | 公理への依存の検査 |
| `HOL/Tests`、`test` | ビルドの中で走る試験と、本家と比較する試験 |

## ビルド

[elan](https://github.com/leanprover/elan) があれば、次だけで済みます。試験と例も含みます。

```
lake build
```

4 コアの計算機で、何もない状態から約 11 分でした(途中まで別のプログラムも動かしていました)。メモリは最大で約 4 GB、`.lake` の中の定理の Lean 版(`HOL/Library/Export`)は約 590 MB になります。このうち、全定理の Lean への書き出しに約 4 分かかります。一部の定理だけでよければ、`import HOL` の代わりに `import HOL.Library.Export.Lists` のように必要なモジュールを読み込めば、残りはビルドされません。モジュールの一覧は `HOL/Library/Export/Common.lean` にあります。

理論の読み込みはビルド時に一度だけ行われます。`import HOL` だけのファイルの処理は 0.7 秒ほどで、HOL の状態を最初に使うところでは約 2.5 ミリ秒かかります。

本家との比較には、ビルド済みの HOL Light が別に必要です。`test/*/README.md` を見てください。

## 移植の状況

| | 本家のファイル |
|---|---|
| 移植済み(一部の省略あり) | `fusion` `basics` `nets` `printer` `preterm` `parser` `equal` `bool` `drule` `tactics` `itab` `simp` `theorems` `ind_defs` `class` `trivia` `canon` `meson` `firstorder` `metis` `thecops` `quot` `impconv` `sat` `smt` `pair` `compute` `nums` `recursion` `arith` `wf` `calc_num` `normalizer` `grobner` `ind_types` `lists` `realax` `calc_int` `realarith` `real` `calc_rat` `int` `sets` `iterate` `cart` `define` `lib` |
| 未移植 | `hol_lib.ml` が読み込まないすべて: `Library/`、`Multivariate/`、`Examples/`、`100/` など |

`ARITH_TAC`、`INT_ARITH_TAC`、`REAL_ARITH_TAC`、`REAL_FIELD`、`INTEGER_TAC`、`NUMBER_TAC`、`SET_TAC`、`define` などが使えます。省略と相違の一覧は [PORTING.md](PORTING.md) にあります。

## ライセンス

HOL Light は John Harrison ほかの著作物です。本家のソースを移植したものなので、本家の著作権表示とライセンスを [LICENSE-HOL-Light](LICENSE-HOL-Light) に収めました。
