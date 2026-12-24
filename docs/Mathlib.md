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

- 自然数の階乗・素数・偶奇・互いに素は `Nat.factorial`、`Nat.Prime`、`Even`、`Odd`、`Nat.Coprime` を使います。整数の `coprime` は `IsCoprime` です。`int_of_real x` は `x` が整数値なら `⌊x⌋` に一致しますが、非整数を切り捨てる演算とはみなしません。
- 二進の構成子とタグ付き自然数は `Nat.bit`、タグと残りの部分は `Nat.bodd`、`Nat.div2` です。`NUMPAIR x y` は `2 ^ x * Nat.bit true y` なので、別の符号化を使う `Nat.pair` には置き換えません。
- `HOL.Mathlib.numPairEquiv : (ℕ × ℕ) ≃ ℕ+` は `NUMPAIR` の符号化です。`INJF` は正の符号を `k := n.factorization 2` と `(n / 2 ^ k).div2` に分けて再構成します。`INJF_INJ` は `Set.EqOn f g (Set.Ioi 0)` による判定です。
- `ZCONSTR c a f` は任意の表 `f : ℕ → α → Prop` に対し、下位ビットでタグ・値・子を分けます。`ZCONSTR_ZBOT` は添字 1 のタグだけで葉との違いが分かるので、子の表にも葉の偶数位置の表にも条件はありません。実際の `INJF` では添字 0 の値は `RecCoding.zeroCode` で選ばれた対に従い、`ZBOT` の偶数位置には HOL と同じ表全体の選択を使います。
- `NUM_REP_RULES`・`NUM_REP_INDUCT`・`NUM_REP_CASES` は任意の自己写像 `g` と初期点 `w` の軌道 `Set.range (fun n => g^[n] w)` に使えます。`num_tydef_1`・`num_tydef_2`・`ZERO_DEF`・`SUC_DEF` は `g : α ↪ α` と `w ∉ Set.range g` を要求します。
- `HOL.Mathlib.Individuals.orbitEquiv` は `ℕ` とこの軌道の同値です。`step` は `Function.Embedding`、`origin` はその像の外の点です。`hol_light` は `HOL.Export.Individual` と `ℕ` をそれぞれ `ind` と `num` に戻します。
- `INFINITY_AX` は `Infinite α ↔ ∃ f : α ↪ α, ¬Function.Surjective f` です。`[Infinite α]` と `a : α` があれば、`IND_SUC_0_EXISTS a` から `Set.range f = {a}ᶜ` を満たす自己埋め込みを得ます。`IND_SUC_SPEC` はこれとは別に、全射でない単射を `Classical.epsilon` で選び、その像の外から点を選びます。この単射がちょうど一点を除くとは仮定しません。
- `HOL.Mathlib.Individuals.step_eq_choice` と `origin_eq_choice` で `Individual` 上の選択が HOL のものと一致します。自然数の復元は `Function.LeftInverse` です。逆方向の合成が恒等写像になるのは軌道上だけです。
- 条件式は、変換後の命題に対する `Decidable` があればそれを使います。たとえば `NUMSEG_LT n` の `if n = 0 then … else …` は Lean の自然数の等値判定で簡約できます。
- `FILTER` と `FILTER_MAP` には `p : α → Bool` をそのまま渡せます。`ASSOC` と `MEM_ASSOC` は `[BEq α] [LawfulBEq α]` の下で `List.lookup` の最初の一致を使います。
- `LENGTH_EQ_LIST_OF_SEQ` は `Fin n → α` と `List.ofFn` で長さを特徴づけます。`HOL.Mathlib.vector_ofFn` は座標からリストを経由して元のベクトルに戻します。長さが次元以上のリストに対しては、逆の往復は `List.take` です（`HOL.Mathlib.ofFn_vector`）。
- `HOL.Native.vector (n := n) l d` は `n` 個の座標を `l.take n ++ (List.range (n - l.length)).map d` として列挙します。補完列 `d` の添字は不足分の先頭で 0 に戻ります。`HOL.Mathlib.ofFn_vector_total` は実際の HOL の補完列を使います。
- 一意存在・単射・全射・全単射には `∃!`、`Function.Injective`、`Function.Surjective`、`Function.Bijective` を使います。集合に制限した場合は `Set.InjOn`、`Set.SurjOn`、`Set.LeftInvOn` などを使い、像が指定した集合に入る条件は `Set.MapsTo` として区別します。
- 合同式は `Nat.ModEq` と `Int.ModEq` に対応します。剰余の等式を直接書いた箇所は等式のままなので、`HOL.Native.CONG` で両者を書き換えられます。
- `UNIONS`・`INTERS` は `Set (Set α)` を引数に取ります。たとえば `HOL.Native.IN_UNIONS S x` は `x ∈ ⋃₀ S ↔ ∃ s ∈ S, x ∈ s` の証明です。
- 集合族の像の合併・共通部分には `⋃ i ∈ s, f i`・`⋂ i ∈ s, f i` を使います。冪集合は `𝒫 s`、逆像は `f ⁻¹' t`、集合の非空性は `s.Nonempty` です。
- `COUNTABLE s` は `s.Countable`、可算性の濃度による特徴づけは `Cardinal.mk ↥s ≤ Cardinal.aleph0` です。全体集合では `Finite α`、`Infinite α`、`Countable α` を使います。`s HAS_SIZE n` は `s.Finite ∧ s.ncard = n`、`(:A) HAS_SIZE n` は `Finite A ∧ Nat.card A = n` です。無限集合でも `s.ncard = 0` になるため、有限性を残します。
- `HAS_SIZE_INDEX s n` は `Nonempty (Fin n ≃ s)`、`CARD_EQ_BIJECTION s t` は `Nonempty (s ≃ t)`、`CARD_LE_INJ s t` は `Nonempty (s ↪ t)` を結論とします。集合が空でも使えます。`INFINITE_ENUMERATE_SUBSET s` は `s.Infinite ↔ Nonempty (ℕ ↪ s)` です。

- `HOL/Mathlib/Real.lean` で `hol_map_type "real" := ℝ` を登録します。`HOL.Native.*` と `hol_export` のどちらも最初から Mathlib の `Real` を使います。四則・自然数乗・自然数と整数のキャスト・比較・絶対値・最大最小も Lean の演算です。
- `HOL/Mathlib/Construction.lean` は `realax.ml` の商型構成について体の公理と完備性を証明し、Mathlib の順序体同型から `mk_real`、`dest_real` と基本演算の対応を証明します。これは定義の正当化に必要な内部処理で、ゴールや定理を別の実数型に移送する処理ではありません。
- `open scoped NNReal` で使える `ℝ≥0` が HOL の `hreal` に対応します。`nadd` の同値類にしか依存しない算術は `ℝ≥0`、非負実数の形式差の同値類上の算術は `ℝ` に移します。列の特定の項や差を取る前のペアそのものを比較する場合は、代表元の情報を残します。
- `f : ℕ → ℕ` と `r : ℝ≥0` に対し、`h : BddAbove (Set.range fun n : ℕ => dist (f n : ℝ≥0) (r * n))` があれば、`HOL.Native.NADD_DIST f r h` は `∃ K, LipschitzWith K f` の証明です。`HOL.Mathlib.Sequences.tendsto_of_bounded_deviation h` は `f n / n` が `r` に収束することを示します。極限が存在するだけでは、この有界性は保証されません。
- `nadd_eq` は項ごとの距離、`nadd_le` は自然数の差 `f - g` の有界性で傾きを比較します。`NADD_COMPLETE` は上に有界な非空集合 `s : Set ℝ≥0` の上限の存在です。
- 代表元そのものの演算には `HOL.Mathlib.Sequences.Sequence` を使います。加法は点ごとの和、乗法は関数合成で、代表元上の乗法は可換とは限りません。`bounded_deviation x` で `f := x.val`、`r := value x` に対する有界性が得られます。傾きへの写像 `valueAddHom` と `valueMonoidHom` は `map_sum` と `map_list_prod` に渡せます。
- `nadd_abs` と `nadd_rep` は、ある傾きからのずれが有界な `ℕ → ℕ` の部分型を直接使います。前者は `Function.invFun Subtype.val` の左逆性、後者は往復で元の列が得られる条件を `Function.IsFixedPt` で表します。条件を満たさない列の変換結果をゼロとは仮定しません。
- 小文字の `nadd_of_num`・`nadd_add`・`nadd_mul`・`nadd_inv` は演算結果の列がこの往復の不動点であることを示します。傾きが等しいだけでなく、各項が一致します。
- `NADD_ADD` と `NADD_MUL` は傾き `r, s` の列 `f, g` から `f + g` と `f ∘ g` の傾き `r + s` と `r * s` を得ます。`NADD_INV` は `r = 0` なら零列、それ以外なら `n ↦ n * n / f n` を使います。代表元の等式には `HOL.Mathlib.Sequences` の `val_add`、`val_mul`、`val_inv`、`val_natCast` が使えます。
- 数列の増大度は `=O[Filter.atTop]`、上下両方の評価は `=Θ[Filter.atTop]`、十分大きな添字での性質は `∀ᶠ n in Filter.atTop, …` で表します。`NADD_BOUND` は添字 0 も含むので `n + 1` に対する `=O[⊤]`、`NADD_UBOUND` は `n` に対する `=O[Filter.atTop]` です。これらの自然数の評価は `hol_light` でも扱えます。
- 実数 `r` の代表元は、`ℝ≥0 × ℝ≥0` から差を取る関数による `{r}` の逆像です。非負実数 `r` の代表元は、`r * n` からの距離が有界な数列です。`hreal_tybij_2` には `Set (ℕ → ℕ)` を直接渡せます。`real_tybij_2` と同様に、`Set.range` への所属を `Function.IsFixedPt` で判定します。範囲外で二つの復号器の返す値が同じとは仮定しません。
- `dist (m,n)` は自然数の `Nat.dist m n` です。実数の距離には `dist x y` を使います。`REAL_ABS_BETWEEN` は `y ∈ Metric.ball x r` を開区間と半径の正値性で特徴付け、`REAL_ABS_SUB_ABS` は絶対値関数が `LipschitzWith 1` であることを示します。
- 実数の符号は `Real.sign`、整数乗は `x ^ (i : ℤ)`、`DECIMAL m n` は `(m : ℝ) / n`、合同は `AddCommGroup.ModEq` です。`INT_POS_EQ_SQUARE x` の平方根の型は実数です。結論は `0 ≤ x ↔ IsSquare (x : ℝ)` であり、`IsSquare x` ではありません。
- `integer x` は `x ∈ (Int.castRingHom ℝ).range` です。部分環の `sub_mem` などを使えます。`int_rep x` はこの所属と `(⌊x⌋ : ℝ) = x` の同値です。`num_of_int` は非負の場合に `Int.toNat` と一致します。
- 整数値の絶対値は `|x|`、偶奇は `Even`・`Odd` です。`INT_DIVISION m n` は `n ≠ 0` のとき `m % n ∈ Set.Ico 0 |n|` を与えます。負の除数も扱えます。`n = 0` では `INT_DIVISION_0` により商が 0、剰余が `m` になります。
- `a b : ℤ` に対し、`(int_gcd a b).2` は `Ideal.span {a, b} = Ideal.span {(a.gcd b : ℤ)}`、`INT_LCM a b` は `Ideal.span {a} ⊓ Ideal.span {b} = Ideal.span {(a.lcm b : ℤ)}` です。`int_coprime a b` は `IsCoprime a b` と `Ideal.span {a, b} = ⊤` を結びます。
- HOL の平方根は負の入力でも符号を保つため、一般には `x.sign * Real.sqrt |x|` として公開します。非負なら `HOL.Mathlib.sqrt_eq` により `Real.sqrt x` です。
- `has_sup`・`has_inf` は `IsLUB`・`IsGLB` です。非空で上または下に有界なら `sSup`・`sInf` を使います。条件が未確定なら `if` で場合分けし、上限・下限が存在しない側では HOL の空の選択に対応する `Classical.ofNonempty` を使います。負の `num_of_int` や証人がない `minimal` でも、値を 0 と仮定しません。
- 上限・下限が集合に属する場合の最大・最小は `IsGreatest`・`IsLeast` を使います。上界・下界の条件には `upperBounds`・`lowerBounds` や区間への包含を使います。
- `SUP_EQ`・`INF_EQ` では `upperBounds`・`lowerBounds` が等しければ `sSup`・`sInf` の等式も成立します。空集合や非有界な集合では各体系の中での等しさだけを使い、体系間で既定値が一致するとは仮定しません。
- `WF` は `WellFounded`、`MEASURE m` は `(measure m).rel` です。`HOL.Mathlib.fix_eq` は、先行する引数の値だけに依存する HOL の再帰方程式を `WellFounded.fix` が満たすことを証明します。存在仮定のある `minimal` は `Nat.find` です。
- `WF_EREC` の結論は `∃! f, Function.IsFixedPt H f` です。直積上の関係には `Prod.RProd`、写像で引き戻した関係には `InvImage` を使います。関数の分解条件は `Function.FactorsThrough` や `Set.range` の包含になります。
- `WF_RESTRICT` は `Set.WellFoundedOn`、辞書式順序は `Prod.Lex` または `Sigma.Lex` です。推移的な `r` に対する `WF_DHAIN_TRANSITIVE` は、自然数の `>` から `r` への関係準同型が存在しないことを `IsEmpty` で表します。単射性は仮定しません。
- `recspace A` は Mathlib の `WType` を使った `HOL.Mathlib.RecTree A` です。`RecTree.empty` は子のない木、`RecTree.node c a r` はタグ `c : ℕ`、値 `a : A`、子 `r : ℕ → RecTree A` を持ちます。`RecTree.encode` は `RecTree.algebra` を使う `WType.elim`、`ZRECSPACE` はその `Set.range` です。
- `DEST_REC_INJ f` は `WType.elim C f` が単射であるための必要十分条件を述べます。子がすべて符号化の像に入る入力上で `f` が単射なら十分です。到達しない入力同士では衝突しても構いません。
- 1 段の構成を埋め込み `f` で表すと、`BOTTOM f` と `CONSTR f` は `Function.partialInv` で葉・ノードを復号する式になります。`recspace_tydef_1 f` は `Function.IsPartialInv`、`recspace_tydef_2 f` は復号が成功する条件、`MK_REC_INJ f` は符号化の像から `Set.range some` への `Set.BijOn` です。`RecTree.partial_decode` は、実際の HOL 符号なら `some (RecTree.decode z)`、それ以外なら `none` を返すことを示します。HOL の全域関数 `decode` 自体が無効な入力に返す値は変更しません。
- `CONSTR_INJ` はタグ・値・子の組から木への `Function.Injective`、`CONSTR_BOT` は葉がその像に属さないことです。`CONSTR_IND` は `WType.mk` の帰納法です。`CONSTR_REC` は葉の値を指定すると再帰関数が一意になることを示します。ステップ関数は再帰結果に加えて元の子も参照できます。
- `ZRECSPACE_RULES`・`ZRECSPACE_CASES`・`ZRECSPACE_INDUCT` は任意の `f : RecTree A → C` の像を扱います。`f` が単射である必要はありません。たとえば `ZRECSPACE_CASES RecTree.encode` は符号を葉とノードに分け、`ZRECSPACE_INDUCT RecTree.encode s` は葉を含みノードの構成で閉じた `s` が符号全体を含むことを示します。
- `polynomial_function f` は `f ∈ (Polynomial.aeval (R := ℝ) id).range` です。`REAL_POLYFUN_ROOTBOUND p hp` は `p : Polynomial ℝ` と `hp : p ≠ 0` に対し、`(p.rootSet ℝ).ncard ≤ p.natDegree` を与えます。零多項式の `rootSet` は空ですが、評価が 0 になる点はすべての実数です。`REAL_POLYFUN_FINITE_ROOTS p` はこの違いを保ち、`{x | p.eval x = 0}.Finite ↔ p ≠ 0` を述べます。
- 自然数の最小・最大は `IsLeast`・`IsGreatest` です。`num_FINITE s` は `s.Finite ↔ BddAbove s`、`num_INFINITE_EQ s` は `s.Infinite ↔ IsCofinal s` です。`CARD_NUMSEG_LT n` の対象は `Finset.range n`、端点を含む `CARD_NUMSEG_LE n` では `Finset.range (n + 1)` です。
- `HOL.Native.*` と `hol_export` では、集合演算の引数として使われる述語を `Set α` として公開します。たとえば `HOL.Native.INTER_COMM s t` は `s ∩ t = t ∩ s` の証明です。通常の述語の型は `α → Prop` のままです。
- `CARD` は有限性が仮定や部分集合関係から確認できるとき `Set.ncard` に対応します。一般の場合も `if s.Finite then s.ncard else …` として公開します。無限集合では、すべての有限集合で `Finset.card` と一致する関数を HOL と同じ方法で選び、その値を使います。0 とは限りません。
- 逆に `hol_light` で `s.ncard` や `Nat.card α` を扱う場合、有限性が未確定なら HOL の `if FINITE s then CARD s else 0` に変換します。無限集合で 0 になるのは Mathlib 側の定義です。
- `nsum`・`isum`・`sum` は Mathlib の `∑ᶠ` に対応します。無限集合でも非ゼロ項が有限個ならその和を取り、無限個なら 0 です。収束する級数を表す `∑'` ではありません。
- `nproduct`・`iproduct`・`product` は Mathlib の `∏ᶠ` に対応します。1 でない因子が有限個ならその積を取り、無限個なら 1 です。空積も 1 です。
- 自然数区間と、`∀ s, FINITE s ⇒ …` の形で和や積を取る定理は `Finset.sum`・`Finset.prod` を使います。たとえば `HOL.Native.NSUM_ADD f g s` の `s` は `Finset α` で、有限性の証明は不要です。
- 複数の集合が有限の場合も同じです。`HOL.Native.SUM_UNION f s t` は `s t : Finset α` と `Disjoint s t` を使い、互いに素という条件は残ります。`{i | i < n}` は `Finset.range n`、部分集合での和は `Finset.filter` などで表します。
- `SUM_DIFF` の `t ⊆ s` のように有限性が包含関係から従う場合も両方を `Finset` にします。`SUM_GROUP` の集計先は無限でもよいので、内側だけを `Finset.filter` にします。`SUM_UNIV` の条件は `Function.support f ⊆ s` です。
- `SUM_SUM_PRODUCT` と `ITERATE_ITERATE_PRODUCT` は `s : Finset α` と `t : α → Finset β` から `s.sigma t` 上の和・積にまとめます。`CARD_UNIONS_IMAGE` は `Set.PairwiseDisjoint` を仮定し、`s.biUnion t` の要素数を返します。`SUM_UNIONS_NONZERO` では非ゼロ項に限って互いに素であれば十分です。
- 各 `i ∈ s` で `(t i).card = n` なら、`HAS_SIZE_PRODUCT_DEPENDENT s t n` から添字付きの対の個数が `s.card * n` と分かります。`HAS_SIZE_UNIONS` は互いに素な場合に和集合の個数を与えます。重なりがある場合は `CARD_UNIONS_LE` が上界を与えます。
- 差集合・像・条件付き集計の判定は `DecidableEq`・`DecidablePred`・`DecidableRel` を使います。具体的な型や述語に既存の判定手続きがあれば、`open Classical` は不要です。
- `ITSET` の再帰条件は空集合と `Finset.cons` で表します。`hs : s.Finite` と `LeftCommutative f` があれば `FINITE_RECURSION`・`FINITE_RECURSION_DELETE`・`ITSET_EQ` では列挙順に依存しない `hs.toFinset.val.foldr f b` が使えます。初期値 `b` での重複のない列挙についてのみ置換不変なら `hs.toFinset.toList.foldr f b` が使えます。置換で結果が変わる場合は HOL の選択を保ちます。
- `HOL.Mathlib.orderedElems_noncommFoldr` は、対象集合内の異なる添字の間でだけ更新が可換でも、順序付きの畳み込みを `Multiset.noncommFoldr` に移せます。この局所条件だけでは `ITSET` の大域的な再帰条件は保証できません。
- `FINREC` は重複のないリストの長さ・要素集合・`foldr` の結果を指定します。`iterato` は有限な台を全順序で並べられるとき `Finset.sort` を使い、積・和には `List.prod`・`List.sum` を使います。更新が左可換なら列挙順によらず `List.foldr` が使えます。
- 一般の関係では `List.iterate` の各段階で、残った台の極小元を `Set.Nonempty.some` で選びます。循環などで極小元が存在しなければ、HOL と同じく残った台から選びます。有限な台では重複なく列挙され、異なる要素間の関係が整礎なら後の要素が前の要素に先行しません。
- 再帰定義の `admissible` では、先行する引数で二つの関数が一致する条件を `Set.EqOn` で表します。`CASEWISE` は `List.findSome?` で最初に一致した節を選び、`Function.invFun` で引数を復元します。一致する節がなければ `Option.getD` で HOL の指定する既定値を使います。`WF_REC_CASES` は `Function.IsFixedPt` で再帰方程式を表します。
- `∀ op, monoidal op ⇒ …` は `[CommMonoid β]` を取る定理に変換します。たとえば `HOL.Native.ITERATE_OP f g s` は `Finset.prod` の乗法性です。加法・乗法の `support` には `s ∩ Function.support f`・`s ∩ Function.mulSupport f` を使います。結合法則や単位元を仮定しない任意の演算にこの変換は適用しません。
- `UNION_OF`・`INTERSECTION_OF` は条件を満たす部分族の `⋃₀`・`⋂₀` として表します。`cartesian_product k s` は `k.pi s` に `Set.EqOn f (fun _ => Classical.ofNonempty) kᶜ` という条件を加えます。`RESTRICTION` は `Set.piecewise` です。有限集合の `list_of_set` は長さや要素の所属など、順序に依存しない箇所で `Finset.toList` を使います。
- `ALL2` は `List.Forall₂` です。`ZIP_DEF`・`MAP2_DEF`・`ITLIST2_DEF` は右側の列 `s : ℕ → β` から左の長さだけ `List.ofFn` で取り出し、`List.zip`・`List.zipWith`・ペアのリストの `List.foldr` を使います。右入力 `r` に対して `s i := HOL.Const.EL i r` とすると、`r` が空になった後も `TL []` を含む HOL の挙動に戻ります。短い方で止める場合は `ZIP`・`MAP2` の出力または `ITLIST2` の左入力を右の長さまで `take` します。
- 非空リストの先頭・末尾、範囲内の添字は `head`・`getLast`・`l[n]` です。`HD_APPEND` と `LAST_APPEND` は `head?` と `getLast?` を `Option.or` で組み合わせ、`EL_APPEND` や `EL_TL` は `l[n]?` を使います。`none` 同士が等しくても、範囲外の HOL の値まで等しいとは限りません。
- `HD []`、`TL []`、`LAST []`、検索に失敗した `ASSOC` では、元の関数族に対する選択を `List.headD`、`List.tail?`、`List.getLastD`、`List.lookup` で指定します。`EL` の範囲外アクセスもこの `TL` の反復なので、すべて同じ値とは仮定しません。
- `_SEQPATTERN` は `Set.piecewise` を使い、候補が存在した最初の節を選びます。`_MATCH` はその節の候補が一意な場合に限りその値を返します。候補が複数あることは、次の節に移る理由にはなりません。
- HOL の型は非空です。多相的なゴールでは `[Nonempty α]` が必要になる場合があります。条件付き変換は公開する定理の仮定やその連言から条件を証明できる場合に適用します。`hol_light` への逆変換は全演算・全表記を対象にはしていません。

## 有限次元の直積

`real^3` は `Fin 3 → ℝ` です。添字型が次元にしか使われない定理では長さ `n : ℕ` を引数から推論します。HOL の型は非空なので、一般の長さには `[NeZero n]` が必要です。添字型そのものを使う場合、有限なら `HOL.Vec.dim_fintype` で `Fintype.card` に変換できます。無限なら HOL の次元は 1 です。

```lean
example (x : Fin 2 → ℝ) (y : Fin 3 → ℝ) :
    (fun i => Fin.append x y (Fin.castAdd 3 i)) = x :=
  HOL.Native.FSTCART_PASTECART x y
```

`1 ≤ i ∧ i ≤ n` の範囲で量化した HOL の成分番号は `j : Fin n` の `j.val + 1` に対応します。範囲制限のない `$` は、従来の証明再生と同じく 0 と上限を超える番号を先頭に対応させます。`Fin.ofNat` で単純に剰余を取るのとは異なります。

`tybit0`・`tybit1` の帰納法と再帰定理は `Fin` と `finSumFinEquiv` を使います。元の次元が `d` なら、それぞれ `Fin (2 * d)`、`Fin (2 * d + 1)` です。`finite_diff` は `Fin (max (m - n) 1)` になり、差が正でない場合も 1 要素を持ちます。

## バージョン更新

1. `lean-toolchain` と `lakefile.toml` の Mathlib の `rev` を同じリリースに合わせます。
2. `lake update mathlib` で `lake-manifest.json` を更新します。
3. `lake build HOL.Tests.Mathlib Examples.Demo` で公開 API を検査し、`lake build` で公理監査と全試験を実行します。

`import HOL.Core` は証明器と HOL の理論だけを読み込み、Mathlib や `HOL.Native.*` を読み込みません。Mathlib の直接の import は `HOL/Mathlib/` の `Imports.lean`、`NumberTheory.lean`、`BigOperators.lean` にまとめています。
