# Solipsistic Baseline　自分の Lean だけを基準にすると、何が見えるか

**書いたAIが変わっても、よく似た書き方が残っていました。** 「これより短くはできない」「そういうものはない」のような限界を扱う定理は、Claude が書いた分で9.4%、GPT が書いた分で9.6%です。

このベンチマークの基準は、boijaaa の Lean だけです。点は「この基準にどれだけ近いか」を表し、証明の良し悪しや正しさを表すものではありません。目的や題材が違えば、書き方が違うのは自然なことです。

Solipsistic は「独我論的な」という意味です。基準が一人分しかないことを、そのまま題にしました。

[採点プログラム](baseline.py) · [基準の件数](reference.json) · [採点結果と対象の版](results.csv)

## 何を見るか

| 項目 | 数えるもの | 基準 |
|---|---|---:|
| 試す | 2以上の数が入った文を、計算だけで確かめる定理の割合 | 3.5% |
| 限界 | 結論に否定が入るか、名前が「ない・足りない・最短」などの定理の割合 | 9.5% |
| 説明 | 定理1件あたりの、コメントの文字数 | 36.2字 |
| 先置き | 定義のうち、証明したい文に名前をつけたものの割合 | 12.1% |

試す・限界・説明は、基準に届けば100点です。先置きは、基準以下なら100点で、多いほど下がります。4つの平均が全体の点です。届いた後の差は見ません。

## 基準はどこから来たか

| | 定理 | 試す | 限界 | 説明 | 先置き |
|---|---:|---:|---:|---:|---:|
| Claude が書いた分 | 791 | 5.6% | 9.4% | 42.2字 | 11.7% |
| GPT が書いた分 | 996 | 1.9% | 9.6% | 31.4字 | 12.4% |
| 合わせた基準 | 1,787 | 3.5% | 9.5% | 36.2字 | 12.1% |

GPT の分だけで基準を作って Claude の分を採点すると99点、逆にすると76点でした。いちばん違うのは「試す」です。

- Claude の分　[Epistemic-Exoskeleton](https://github.com/boijaaa/Epistemic-Exoskeleton/tree/1a45e3d5c9e8c21c30cc027cbd0372e224af9e38/experiments) の v0.9、v0.11〜v0.14
- GPT の分　同じリポジトリの v0.15 と、このリポジトリの [Five Laws](../FiveLaws/)、[Aion Intervention](../AionIntervention/)、[Multiple Solutions](../MultipleSolutions/)、[Early Signals](../EarlySignals/)

同じ文が v0.14 にも入っている v0.13 の `multiplication.lean`、ほかの人の証明を多く含む v0.16、写しを含む [Math as One](../MathAsOne/) は、基準に入れていません。

## ほかの Lean を採点した結果

並びは名前のアルファベット順です。2026年12月31日に取得した版を使いました。

| 対象 | 定理 | 試す | 限界 | 説明 | 先置き | 点 |
|---|---:|---:|---:|---:|---:|---:|
| [AlexKontorovich/PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd) | 150 | 0 | 14 | 100 | 100 | 54 |
| [constantterm/gln](https://github.com/constantterm/gln) | 1,199,532 | 1 | 9 | 0 | 29 | 10 |
| [dwrensha/compfiles](https://github.com/dwrensha/compfiles) | 5,641 | 37 | 59 | 100 | 60 | 64 |
| [ImperialCollegeLondon/FLT](https://github.com/ImperialCollegeLondon/FLT) | 2,247 | 4 | 20 | 100 | 100 | 56 |
| [lana-agents/iut](https://github.com/lana-agents/iut) | 15,459 | 2 | 12 | 100 | 100 | 54 |
| [leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4) | 188,845 | 3 | 16 | 100 | 100 | 55 |
| [leanprover-community/sphere-eversion](https://github.com/leanprover-community/sphere-eversion) | 906 | 6 | 14 | 100 | 90 | 53 |
| [lsernau/grh-lean](https://github.com/lsernau/grh-lean) | 25,325 | 2 | 9 | 100 | 100 | 53 |
| [teorth/pfr](https://github.com/teorth/pfr) | 930 | 3 | 5 | 100 | 92 | 50 |

点の違いは、次のような事情でも生まれます。

- compfiles は競技数学の問題集で、具体的な数を扱う題材が多く、「試す」が基準に近くなります。
- constantterm/gln は、コードからコメントを省いた形で公開されています。そのため「説明」は0になります。
- PrimeNumberTheoremAnd は、証明の多くを別のライブラリへ移した後の版で、数えた定理は150件です。移した先の証明は含みません。

公開されている証明があるから、こうして比べられます。

## 読むときに

- **点が高いほど良い、という意味ではありません。** boijaaa の書き方に近いほど高くなるだけです。
- 基準にした Lean は、筆算やセルオートマトンなど、計算で確かめやすい題材が中心です。書き方の好みと題材の影響は分けられません。
- 人が書いたか、AI が書いたかを判定する道具ではありません。
- Lean は実行せず、文字の形だけを数えます。証明が正しいかどうかは調べません。
- 「限界」は、結論のどこかに否定があれば数えます。限界を述べるための定理でなくても、数に入ることがあります。
- 項目も数え方も、基準の Lean を見た後で決めました。4つの項目の重みは同じにしています。

## 使い方

Python 3.11 以上の標準ライブラリだけで動きます。自分の Lean のフォルダーを採点できます。

```sh
python baseline.py score フォルダー
```

保存した結果は、次のように照合できます。

```sh
python baseline.py check
python baseline.py reference Epistemic-Exoskeletonのフォルダー
```

1行目は `results.csv` の点を件数から計算し直します。2行目は基準の件数を元の Lean から数え直します。上に書いた版の Epistemic-Exoskeleton が必要です。

## だれが書いたか

題と、自分の Lean を基準にするという方針は boijaaa、項目の選び方、プログラム、文書は Claude が担当しました。

## ライセンス

[MIT License](LICENSE)
