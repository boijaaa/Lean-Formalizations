# Five Laws　5研究の独立形式化と比較

最初に FiveLaws.html を開くと、結論、反例、Lean の定理、証明項の依存検査、出典が読めます。全ファイルをオフラインで閲覧できます。

## 検証

Lean 4.13.0 と Python 3.10 以降を使用します。Lean の標準配布以外のパッケージは不要です。展開したフォルダーを作業ディレクトリにして実行します。

Windows PowerShell

```powershell
py -3 verify.py
```

Linux、macOS

```sh
python3 verify.py
```

同梱の lean-toolchain は elan を使用する場合のバージョン指定です。Lean が未導入なら、初回インストールにはネットワークが必要です。検証スクリプトは一時ディレクトリにソースをコピーし、5研究のそれぞれについて専用の空フォルダーで単独の検査を行います。その後に比較用のモジュールを検査します。既存の .olean は利用しません。検査時のログは verification.txt です。

独立モジュールは単体でも検査できます。例として、Lean 4.13.0 で `lean Shanti.lean` を実行します。比較モジュールの検査には上のスクリプトをご利用ください。

## 独立した5研究

| ファイル | 扱う法則 | 出典 |
|---|---|---|
| SIE.lean | 低迷回数、停止の予測、保留と実行の違い | [SIE の run](https://github.com/boijaaa/Structural-Intervention-Engine/blob/main/sie/sesm.py) |
| NLSIE.lean | 4入力回路の外部操作と内部操作 | [NL-SIE の機能圧縮](https://github.com/boijaaa/nonlinear-structural-intervention-engine/tree/main/experiments/functional_compression) |
| AionKairos.lean | 履歴の保存、誤った代表、質問による分離 | [v0.6 questions](https://github.com/boijaaa/Aion-Kairos/tree/main/v0.6/questions) と [v0.7 distillation](https://github.com/boijaaa/Aion-Kairos/tree/main/v0.7/mixed-reference/distillation) |
| Shanti.lean | 設計実演による規則同定と有限世代での継承 | [Yada-Relay](https://github.com/boijaaa/shanti-shanti-shanti/tree/main/experiments/yada/Yada-Relay) |
| Epistemic.lean | 演算子制約、観測不足、追加で必要な質問 | [演算子の生成](https://github.com/boijaaa/Epistemic-Exoskeleton/tree/main/experiments/v03_operator_synthesis) |

AionKairos.lean の Original 節は既存の AionIntervention.lean から対象型の略称を変更して再利用しました。ほかの研究の定義を import する独立モジュールはありません。Git blob の識別子は各ソース先頭にあります。参照した過去の外部プログラム自体の実行や再配布は不要です。

## 比較と補足

- Common.lean は決定的方針の存在、情報の復元、追加観測、有限記号数の下限を証明します。出発点は NL-SIE の十分性条件と前回の Choice.solves_iff_common です。
- Compare.lean は5研究を同じ定理の具体例として検査します。RelayBound.lean は一回の実演で受け取る情報を定めて、5例の最小性を証明します。
- Transport.lean は2研究の回路出力の一致を証明し、さらに別の研究の式への翻訳を通じて単調性を移します。
- Order.lean は記録を読む関数に単調性を要求すると、無制限の読み出しとは条件が変わることを示します。
- Capacity.lean は NL-SIE の5種類の最小記号数を証明します。Cert.lean はそのための符号表と下限の証人です。
- Audit.lean は証明項に指定した依存経路があること、想定外の公理がないことを検査します。依存経路の存在は、ほかの証明法がないことや5研究全体の同値性を意味しません。
- audit.py は候補の符号表を回路から再計算し、同梱データとの一致を調べます。Python の全列挙は補助検算です。明示的な `--generate` オプションを付けたときだけ Cert.lean を作り直します。

## 信頼する範囲

130件は、既存の証明と非公開補題も含め、ソース中の theorem 宣言を数えた値です。環境中には Lean が生成する補助定理もあるため、検査ログの環境内の件数とは一致しません。証明の穴や独自公理はありません。一般の存在証明では古典選択など Lean 標準の公理を使用します。追加の有限検査である Capacity.lean のみ native_decide を使い、Lean.ofReduceBool に依存します。この部分はコンパイラと実行系の正しさも前提です。

形式化したのは各プロジェクトから選んだ法則です。Python や Rust の全実装、学習結果の発見率、自己認識の成立、実世界での介入効果、研究全体の等価性を証明したものではありません。
