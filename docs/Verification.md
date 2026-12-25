# 保証と検証

## 書き出した Lean 定理

`hol_export`、`hol_light`、`HOL.Native.*` の定理は Lean のカーネルが検査します。信頼するのは Lean カーネルと三つの公理 `propext`、`Classical.choice`、`Quot.sound` です。生成証拠と `hol_light` の翻訳用書き換え証明は、これ以外の公理に依存しないよう監査します。`using` で渡した利用者の仮定は監査しません。

`hol_export NAME as result` は説明用に次の三つを残します（`NAME.raw` と `NAME.correspondence` は予約）。`HOL.Export.exportCertified` は証明の再生とは独立に簡約前の Lean 命題を生成し、カーネル環境で三つの宣言を再検査して `Receipt` を返します。`HOL/Tests/ExportLibrary.lean` は公開定理 3,006 件を再検査します。

| 宣言 | 内容 |
|---|---|
| `result.raw` | 簡約前の命題の証明 |
| `result.correspondence` | 簡約前と公開命題の等式の証明 |
| `result` | 等式で移送した公開定理 |

`HOL.Export.Statement.hol_export_correct` と `recheck_correct` は、任意のモデルで簡約前の命題が妥当であることを仮定なしに示します。証明は `compile_total_correct` と HOL 理論の健全性から直接得られ、対応表の意味論的一致 `Faithful` は要求しません。`Faithful`、`ReadingCoherence`、`Interpretation` は `HOL/ExportFaithful.lean` と `HOL/ExportInterpretation.lean` に残る任意の解釈 API で、エクスポートの健全性や `Eligible` の結論には使いません。

## 全域性と実行

`HOL.Export.Graph.linearize_correct` は証明を前提が先行する配列にし、`storedNames_exact` は保存定理への参照を過不足なく対応させます。`Schedule.fromStore_total` は、保存先が有限かつ非循環なら実行計画 `plan` が成功することを示します。

`HOL.Export.Statement.prepare_total`、`compile_total_correct`、`generate_total`、`verification_total` は、標準理論、語彙の被覆 `Covers`、有限非循環な保存先の下で、命題生成・三つの宣言・カーネル照合条件 `Agreement` をまとめます。`Covers` は意味論的正しさではなく、対応表に項目があることを保証するだけです。`HOL/Export/Total.lean` の反例は、自由な命題変数を公理にすると `∀ p : Prop, p` が導出され得ること、また `Thm.valid` が `Thm.prf` の保存先の存在を保証しないことを示します。

`HOL.Export.Execution.runs_hol_export` は `exportCertified` の**条件付きの成功**を示します。`Runs`/`RunsT` は実際の `MetaM`/`TransM` の実行を扱い、公理監査後の環境と妥当性を結論に含みます。`runs_eligible` は `Eligible` と `LocalSteps` から、生成命題と公開直前の生定理の型が一致することを示します。一般の `LocalSteps` には、代入・補助定理・キャッシュ・公理監査などの局所条件が残ります。

`HOL.Export.Eligible` は標準理論、モデル、対応表の被覆 `Covers`、有限非循環な `Dependencies` に次を加えます。

- `History` による各保存証明の導出の再構成（保存参照、α 同値、代入条件、仮定の順序を含む）。
- `CertifiedEquation` による定義証明の検査。登録証明をカーネルで型検査し、原方程式またはカーネルで検査した等式による簡約形への移送を要求します。

`HOL/ExportEligible.lean` の `checkLibrary` はこれらに標準性と依存関係の検査（`checkDag`）を合わせ、結果を証明付きの `Certificate` として返します。`Certificate.eligible` は、これにモデルを加えると `Eligible` が得られることの証明です。`Eligible` は `Faithful` や `Interpretation` を仮定せず、各ノードの簡約前の命題が全モデルで妥当であることを `Universally` で直接記録します。

`lake build LibraryAudit` は付属ライブラリに `checkLibrary` を実行し、全 6,041 件の保存証明履歴（公開定理 3,006 件を含む）を再生します。既定のビルドには含まれません。検査はコンパイル時の計算なので、付属ライブラリの `Eligible` が Lean の定理として環境に残るわけではありません。

出力名の衝突や登録証明の欠落などの失敗条件は `HOL/ExportFailure.lean` と `HOL/Tests/CertifiedExport.lean` を参照してください。

## HOL 内の定理

`hol_prove` で得た定理は、実行中の HOL カーネルが返した値です。Lean で証明しているのはカーネルの健全性（`HOL.soundness`）と標準理論のモデル存在（`HOL.standard_has_model`、`HOL.consistency_F`）です。値自体を Lean カーネルが再検査するわけではないため、コンパイラ・実行時系・`.olean`・構文解析器・表示器は信頼の対象です。個々の定理については、次の `hol_certify` でこの信頼を外せます。

`new_axiom`、`mk_thm`、`CHEAT_TAC` は本家同様に使えますが、`new_axiom` は警告を出し、`mk_thm`/`CHEAT_TAC` を含む理論は `Decls.standard` が偽になります。`hol_prove` は証明中に宣言を加える操作を受け付けないため、`CHEAT_TAC` は失敗します。付属ライブラリの標準性と公理依存はビルド時に監査され、三公理以外の公理に依存する `hol_export` は対応する登録がない限り失敗します。`import` したモジュールが加えた公理は自動警告されないため、必要なら `Decls.standard` を確認してください。

### 導出の検査: `hol_certify`

`hol_certify NAME`（別名を付けるなら `hol_certify NAME as n`）は、証明記録を Lean の証明に変換し、次の三つを宣言します。

| 宣言 | 内容 |
|---|---|
| `NAME.theory` | 証明に必要な最後の宣言までの理論 |
| `NAME.theory_wf` | `Wf NAME.theory`。型定義の対象が空でないことの導出を含む |
| `NAME.derivation` | `Derives NAME.theory 仮定 結論` |

使った保存定理の導出も含め、全ステップと副条件を Lean のカーネルが検査します。使う公理は `propext`、`Classical.choice`、`Quot.sound` だけです。変換器、HOL の実行系、証明記録に誤りがあれば、検査に失敗します。`HOL.soundness NAME.theory_wf hM NAME.derivation` により、`NAME.theory` の任意のモデルで結論が妥当だと分かります。

- 保証するのは `NAME.derivation` の型に書かれた項の導出です。その項が意図した命題かは、読んで確認する必要があります。
- 理論に `new_axiom` の公理があれば、導出はその公理に相対的です。`NAME.theory.standard` で判定できます。
- 所要時間の目安は、1推論あたり数ミリ秒です。`ADD_SYM` は約25秒、`INT_ADD_SYM` は依存する定理と型定義も含めて約10分です（負荷のあるマシンでの実測）。検査済みの定理と理論は、同じモジュールと `import` 先で再利用されます。
- ライブラリより後に宣言した定数や型を使う定理には、ライブラリの全287宣言の整形式性が必要です。`import HOL.Library.CertifiedTheory` とすると、証明済みの `HOL.Library.theory_wf` を再利用できます。このモジュールのビルドには約10分かかり、既定のビルドには含まれません（`lake build CertifiedTheory`）。

改竄した証明記録が拒否されることは `HOL/Tests/Certify.lean` で確認しています。
