# 第5節　素数レベルを変えたときの例外の排除

[結論と検証方法](Family5.md) ・ [Lean の主定理](Family5.lean) ・ [原稿](Family.md) ・ [第1〜4節と先行研究](../README.md)

**すべての素数レベルで例外をゼロにする証明は未完成です。** 一方、下表の範囲では、元の「違反し得る添字は有限個」という結論を「違反する添字は存在しない」に強められます。以下では $w=v_{13}(m)$ と書きます。

| 結論が及ぶ範囲 | 検証の内訳 |
|---|---|
| 任意の対象レベル、$w\le4$ | Lean の *through_four* |
| 任意の対象レベル、$4\ell\ge5\cdot13^{w-3}$（$w\ge5$） | Lean の *large_level* |
| レベル 5、7、11、17、19、23、37、43、73、89、$m$ に上限なし | Lean の *certified*。剰余表の計算もカーネルで検証 |
| $5\le\ell\le1000$ の対象165レベル、$m$ に上限なし | 一段だけで素数を得る紙上証明と Python。体積への含意は Lean の *at_single* |
| $5\le\ell\le35701$ の対象3,792レベル、$m$ に上限なし | 連続する段の紙上証明と Python・C++ の全剰余検査。体積への含意は Lean の *from_five* |
| 任意の対象レベル、$w\le7$ | 直前の結果とレベルの上界の組合せ。Lean の *seven_from_certificates* は有限範囲の算術結果を仮定 |

各行は独立に読めます。165レベルは3,792レベルの内数です。例えば $m=13^7 b$、$\gcd(b,78)=1$ なら、$b$ の大きさとレベルの両方に上限はありません。

## 検証の内訳

- [Family5.lean](Family5.lean) の `certified` は上の10レベルを扱います。[Sets.lean](Sets.lean) に追加の9レベル分の剰余表、[LevelVolume.lean](LevelVolume.lean) にレベル5の証明があります。
- `sharp_cap` は、違反があるなら $w\ge5$ かつ $4\ell<5\cdot13^{w-3}$ が必要と示します。$w\le7$ では $\ell\le35701$ を調べれば十分です。
- [一段の検査](LevelSieve.md) と、[連続する段の検査](LayerSieve.md)・[隣り合う段の商を使った検査](FastLayers.md) の証明および再現コードを収録しています。3,792レベルの算術結果を `seven_from_certificates` の仮定に使います。
- [最終ファイルの検証ログ](logs/Family5.log) を含む9ファイル、計48件の依存公理報告を確認しました。報告件数は新規定理の数を表しません。

## 再現手順

リポジトリでは `EllipticPrimeWitness/Family5/`、ZIP 展開後は `Family/Family5/` で実行します。

~~~sh
python3 -B ../audit.py
python3 -B audit5.py
python3 -B CrossCheck.py
~~~

最初の二つは配布ファイルと保存済みログの照合、最後は各レベルで一つの添字列を直接計算する追加検算です。[全剰余の検査と Lean を再実行する手順](Family5.md#再検証) には Python 3.9 以上、C++17、Lean 4.32.0 および指定の LANA 環境を使います。
