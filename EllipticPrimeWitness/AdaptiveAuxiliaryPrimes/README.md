# 楕円曲線族における適応的補助素数と最小観測条件

*Adaptive Auxiliary Primes and Minimal Observation Conditions in an Elliptic Curve Family*

[本編と再現手順](AdaptiveAuxiliaryPrimes.md) · [20段のべき乗条件](../TwentyLayerObstruction/README.md) · [楕円曲線族の素数存在証明](https://github.com/boijaaa/Lean-Formalizations/blob/main/EllipticPrimeWitness/README.md)

補助素数を変えると、それまで何段調べても区別できなかった添字を検出できることがあります。どの添字が残るかを観測して、次の補助素数を選ぶ方法を調べました。

| 結果 | 検証 |
|---|---|
| レベル686,947では同じ添字が一方の素数で全段を通り、他方の素数で全段失敗します。後者は全ての許容添字を初段で排除します。 | [Lean 証明](proofs/FinalDual.lean)と[素数存在定理](proofs/Level686947.lean) |
| レベル17,035,503,593では、比の検査に必要な最小の補助素数を1段の場合と2段の場合で決定しました。 | [紙上証明](docs/Minimum.md)と[有限検査](verify/recheck.py) |
| 任意の対象レベルで、先に指定した有限個の添字を一つの補助素数で検出できます。観測を始める段の上限は求まっていません。 | [紙上証明](docs/Tail.md) |

**全ての対象レベルで、先頭20段を使って全許容添字を排除できる補助素数が存在するかは未解決です。**

## 収録資料

- [補助素数の選択と短い周期](docs/OrbitAux.md)、[有限集合の同時検出と残る別解](docs/KummerAux.md)、[大きい素数でも別解が残る条件](docs/Size.md)
- [比の定義](docs/TwentyLayerObstruction.md)、[局所検査を全段通る添字](docs/EllLocal.md)、[57個の固定素数が課す条件](docs/Fixed57.md)
- [Lean の全モジュール検証ログ](logs/rebuild.log)、[数値検査ログ](logs/verify.log)、[ファイルの照合用ハッシュ](SHA256SUMS)

## 分担と出典

boijaaa が楕円曲線族と研究課題を提示し、最小識別条件と適応的観測を用いる方針を提案しました。ChatGPT が証明案の作成、Lean 実装、有限検査、本文の執筆を担当しました。

LANA Project 由来のコードには[同梱のライセンス](proofs/LICENSE-LANA)が適用されます。数学的な出典は各証明に記載しています。

[モジュール別の検証記録](logs/rebuild.log) には、内容が同一のモジュールの既存ログと、[公開版で再コンパイルしたモジュールのログ](logs/release.log) をまとめました。
