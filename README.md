# Lean-Formalizations

複数の研究で見つかった法則を、元のモデルごとに独立したまま Lean で証明します。研究をまたぐ定理の適用条件と、条件を外すと成立しなくなる例も収録します。

## ProofSelection　証明に必要な確認箇所を選ぶ

[Lean 4.8.0 の小規模ベンチマーク](ProofSelection/)です。反例を見逃さずに検査をどこまで減らせるかを、[全12問](ProofSelection/tasks/)で扱います。[研究記録（解答を含む）](ProofSelection/reference/Study.md)に、定式化と全探索の結果をまとめました。

## Elliptic Prime Witness　大きさと付値の条件を同じ素数で満たす

[Epistemic Exoskeleton v0.19 の原稿](https://github.com/boijaaa/Epistemic-Exoskeleton/blob/main/experiments/v19_theta_volume/ThetaVolume/Family.md)の第1〜4節を Lean 4.32.0 で形式化しました。13 の倍点族について、必要な大きさと付値の条件を同時に満たす素数が選択外に存在することを証明しました。指定の `Profile` と $j$ 不変量を持つ初期Θデータでは、この素数の存在を仮定せずに体積不等式を導けます。任意の初期Θデータに対する IUT III 系3.12は未証明です。

[主定理](EllipticPrimeWitness/Family.lean) · [補助命題](EllipticPrimeWitness/FamilyDetails.lean) · [体積比較](EllipticPrimeWitness/FamilyVolume.lean) · [検証記録と再現手順](EllipticPrimeWitness/README.md) · [再現用 ZIP](EllipticPrimeWitness.zip?raw=true)

**[第5節の結果](EllipticPrimeWitness/Family5/Family5.md)**　同じ族でレベル $\ell$ を変えた場合を調べました。$w=v_{13}(m)$ とすると、第5節の仮定の下で次の範囲に例外はありません。

| 検証方法 | 対象となる全レベルで成立する範囲 | 添字 $m$ に上限を置かずに成立するレベル |
|---|---|---|
| Lean | $w\le4$、または $w\ge5$ かつ $4\ell\ge5\cdot13^{w-3}$ | 5、7、11、17、19、23、37、43、73、89 |
| Lean・紙上証明・Python と C++ の有限検査 | $w\le7$ | $5\le\ell\le35701$、$\ell\ne13$ の素数3,792個 |

レベルと添字の両方を無制限にした場合は未解決です。[Lean の主定理](EllipticPrimeWitness/Family5/Family5.lean) · [第5節の検証手順](EllipticPrimeWitness/Family5/README.md)

再現手順はリポジトリでは `EllipticPrimeWitness/`、ZIP 展開後は `Family/` から開始します。第5節はその中の `Family5/` で検証します。

### 20段のべき乗条件と適応的観測

- [20段のべき乗条件と最小識別条件](EllipticPrimeWitness/TwentyLayerObstruction/README.md)　判定の同値性を Lean で証明し、紙上証明と有限検査で対象の38,760素数レベル（$5\le\ell\le464116$、$\ell\ne13$）について、全許容添字で20段同時成立を排除しました。
- [楕円曲線族における適応的補助素数と最小観測条件](EllipticPrimeWitness/AdaptiveAuxiliaryPrimes/README.md)　$\ell=686947$ で、補助素数を選び直すと全許容添字を初段で排除できることを Lean で証明しました。全素数レベルでの一律の結論は未解決です。

## Aion Intervention　質問をいつ選ぶか

480回路で、後から指定される入力に有効なゲートを選びます。通常の32回答を見てから追加質問を選べば **最悪1問**、先に全回路共通の質問を固定するなら **5問** が必要十分です。質問を打ち切る条件と、観測装置の内外を区別できる条件も証明しました。

1問と5問の証明は、有限個の場合を全部調べる所に `native_decide` を使います。この部分は Lean の検査だけでなく、コンパイラと実行系も信頼範囲に含みます。

[解説と再現手順](AionIntervention/README.md) · [Lean 証明](AionIntervention/AionIntervention.lean) · [再現用 ZIP](AionIntervention.zip?raw=true)

## Early Signals　初期の介入から共通定理を予測できたか

初期の事例を2条件に抽象化しても、6つの候補から **4規則** が残りました。各状況の正解が一つならこの4規則の判定は必ず一致します。公開版では抽象化した条件からの計算と、5研究から作った597条件、複数解の回路例を検証できます。

[結論と検証範囲](EarlySignals/README.md) · [Lean 証明](EarlySignals/Boundary.lean) · [操作できる解説と再現用 ZIP](EarlySignals.zip?raw=true)

## Multiple Solutions　4つの判断規則を見分ける最小の問題数

正解が複数あるとき、どの2配置にも共通の手があっても、3配置全体で使える手はないことがあります。各配置に正解が一つ以上あり、問題を先に固定して可否だけを受け取る場合、4規則を見分けるには **3問が必要十分** です。Lean で下限と具体例を証明し、ビット列の全4,495組を Python で検算しました。

[3問の具体例と検算結果](MultipleSolutions/README.md) · [Lean 証明](MultipleSolutions/Distinguish.lean) · [操作できる解説と再現用ZIP](MultipleSolutions.zip?raw=true)

## Math as One　Lean が通した定義を、人が疑う

ほかのフォルダーは証明する側、ここは定義を疑う側です。Lean が受け入れる間違った定義を17個作ると、「67×3は？」のような、人が答えられる質問6つで **16個** が見つかりました。残った1個は、何を問うかの約束の違いでした。中身を知らされない目隠し試験では、間違い22個のうち **18個** が見つかりました。

約1800万行の Lean(constantterm/gln)の定義1つにも9問聞き、9問までは耐えました。信じてよいかは、だれが言ったかではなく、ほかの人が同じ手順でやり直せるかで決めます。

[境界線と結果](MathAsOne/README.md) · [目隠し試験](MathAsOne/blindfold/README.md) · [約1800万行に聞く](MathAsOne/zeta_in_gln/README.md)

## Solipsistic Baseline　自分の Lean だけを基準にすると、何が見えるか

boijaaa の Lean だけを基準に、書き方の近さを測るベンチマークです。Claude が書いた分と GPT が書いた分で、限界を扱う定理の割合は **9.4%と9.6%** でした。公開されている9つの Lean も同じ数え方で採点しました。点は基準への近さで、証明の良し悪しではありません。

[結果と読み方](SolipsisticBaseline/README.md) · [採点プログラム](SolipsisticBaseline/baseline.py)

## Five Laws　何を記録すれば、正しい判断ができるか

ある回路に効く操作が存在すると分かっても、どのゲートを操作すればよいかまで分かるでしょうか。回路2と4は通常の32問にすべて同じ答えを返しますが、入力 `0100` で出力を変えられるのは、回路2では第1ゲート、回路4では第2ゲートだけです。

この例を出発点に、5研究で記録から判断できることを比べます。

> 同じ記録を返す候補すべてに通用する手が、記録ごとに少なくとも一つある。これが、記録だけを使って全候補で成功する決定的な方針が存在するための必要十分条件です。

[共通定理](FiveLaws/Common.lean) · [各研究への適用](FiveLaws/Compare.lean) · [証明の依存検査](FiveLaws/Audit.lean) · [検証ログ](FiveLaws/verification.txt)

| 独立した研究 | 証明したこと |
|---|---|
| [SIE](FiveLaws/SIE.lean) | 停止までの低迷の連続回数が2以上のとき、飽和停止の予測に必要な記憶と、実行か保留かを決めるのに必要な情報は異なる。 |
| [NL-SIE](FiveLaws/NLSIE.lean) | 指定した480回路で、外部入力の一手を選ぶには65記号、全入力の通常出力を復元するには68記号が必要十分。両方とも固定長で7ビット。 |
| [Aion-Kairos](FiveLaws/AionKairos.lean) | 回路1と25は一問追加すれば区別できる。回路2と4は通常32問の範囲内で何度聞いても区別できない。 |
| [Shanti](FiveLaws/Shanti.lean) | Yada-Relay の機械全体を正確な応答から識別するには、設計した5例で十分。質問を適応的に選んでも最悪時に4例では足りない。 |
| [Epistemic Exoskeleton](FiveLaws/Epistemic.lean) | 否定が必要だと判明しても、観測された例だけでは XOR と NAND のどちらか決まらない場合がある。 |

各研究のファイルが読み込むのは `Std` だけです。比較用ファイルで、[回路と式の対応](FiveLaws/Transport.lean)、[演算の制約](FiveLaws/Order.lean)、[実演数の下限](FiveLaws/RelayBound.lean)、[最小記号数](FiveLaws/Capacity.lean) を検証します。対象は各研究から選んだ法則です。研究全体の同値性や学習器の成功率までは主張しません。

### Five Laws の読み方と再検証

[再現用ZIPをダウンロード](FiveLaws.zip?raw=true)し、展開した `FiveLaws` フォルダーの [FiveLaws.html](FiveLaws/FiveLaws.html) をブラウザーで開くと、日本語の解説と証明を読めます。

Lean 4.13.0 と Python 3.10 以降を用意し、`FiveLaws` フォルダーで実行します。

```powershell
py -3 verify.py
```

Linux と macOS では `python3 verify.py` を使います。独立した5ファイルを別々の空フォルダーで検査した後に、比較用の証明と検算を実行します。

ソースの定理宣言は既存の証明・補題を含めて130件です。一般の存在証明には選択公理を使います。最小記号数を検査する `Capacity.lean` だけは `native_decide` を使い、コンパイラと実行系も信頼範囲に含めます。

[検証手順・出典・対象範囲](FiveLaws/README.md)

## だれが書いたか

Lean の証明、プログラム、文書は、Claude と ChatGPT が書きました。

## ライセンス

[MIT License](LICENSE)。Elliptic Prime Witness に同梱した LANA 由来のコードには [Apache License 2.0](EllipticPrimeWitness/LICENSE-LANA) が適用されます。
