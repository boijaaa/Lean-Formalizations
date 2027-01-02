# 13 の倍点族で、大きさと付値の条件を同じ素数に保証する

Epistemic Exoskeleton　｜　Family.md 第1〜4節の形式化と第5節の部分結果　｜　Lean 4.32.0

## 第5節　レベルを変えたときに例外は残るか

[第5節の結果と証明](Family5/Family5.md) · [Lean の主定理](Family5/Family5.lean) · [検査の内訳と再現手順](Family5/README.md)

素数 $\ell\ge5$、$\ell\ne13$ を対象とし、$w=v_{13}(m)$ とします。第5節で指定する初期Θデータの下で、Lean では全対象レベルで $w\le4$ の場合と、10レベルで添字に上限を置かない場合を証明しました。また、違反があるなら $4\ell<5\cdot13^{w-3}$ となり、5段連続で同じ種類のべき乗条件が必要です。

紙上の証明と Python・C++ による剰余検査を合わせると、35,701以下の対象3,792レベルで全添字の例外を排除できます。上の不等式を使えば $w\le7$ の全対象レベルにも結論が及びます。外部の剰余検査は Lean では仮定として明示し、全レベル・全添字での結論は未解決です。

## 20段のべき乗条件と補助素数の選択

[20段のべき乗条件と最小識別条件](TwentyLayerObstruction/README.md) では、同じ族の二つの因子から作る比を使います。元の整数条件との同値性は Lean で証明しました。紙上証明と有限検査により、対象の38,760素数レベル（$5\le\ell\le464116$、$\ell\ne13$）の全てで、許容添字に上限を置かず先頭2段以内に同時成立を排除しました。

[楕円曲線族における適応的補助素数と最小観測条件](AdaptiveAuxiliaryPrimes/README.md) では、$\ell=686947$ で、同じ添字が補助素数を変えると全段通過から全段失敗に変わることと、後者が全許容添字を初段で排除することを Lean で証明しました。$\ell=17035503593$ の最小補助素数は紙上証明と有限検査で求めました。

先頭20段で全許容添字を排除する補助素数が、任意の対象レベルに存在するかは未解決です。各フォルダに検証手順、ソース、実行ログを収録しています。

## 第1〜4節　検査結果

2026年12月31日、追加した3ファイルがすべて終了コード0でコンパイルされました。

| ソース | 内容 | 行数 | 依存公理の確認件数 |
|---|---|---:|---:|
| [Family.lean](Family.lean) | 素数存在定理と数値例 | 1,496 | [35](logs/Family.log) |
| [FamilyDetails.lean](FamilyDetails.lean) | 原稿中の補助命題 | 145 | [4](logs/FamilyDetails.log) |
| [FamilyVolume.lean](FamilyVolume.lean) | 指定された初期Θデータへの適用 | 180 | [5](logs/FamilyVolume.log) |

計44件は公理を検査した宣言の数です。数学的に新しい結果の数を表すものではありません。

## 主定理

[Family.lean](Family.lean) の **Family.family_explicit** が、原稿第1節の素数存在命題です。

$$
X:s^2=t^3+1,\quad P=(78,\sqrt{474553}),\quad t_m=t([m]P).
$$

$J$ は、パラメータ $t$ に対応する次の曲線の $j$ 不変量です。

$$
E_t:y^2=x^3-2(t^6+20t^3-8)x^2+t^3(t^3-8)^3x.
$$

正整数 $m$ が $\gcd(m,6)=1$ かつ $w=v_{13}(m)\ge2$ を満たすなら、ある素数 $r\notin\{2,3,13\}$ が以下を同時に満たします。

$$
2r+1\ge13^{w-1},\qquad
v_r(t_m)<0,\qquad v_r(J(t_m))=3v_r(t_m)<0,\qquad
5\nmid v_r(J(t_m)).
$$

添字の上限も、有限個の例外も置いていません。素数の存在、曲線上の点の位数、剰余表、初期Θデータの存在は主定理の仮定に入っていません。$v_r$ は Lean の **padicValRat** を使っています。この関数は零に対して 0 を返すため、付値が負という結論は対象が零でないことも含みます。

## 先行研究との比較

[先行研究との比較と剰余検査の再現方法](Prior-Art.md) では、Darmon–Granville の有限性定理から、上の結論が有限個の例外を除いて従うことを示します。今回の証明では、法11と法191の検査を組み合わせて、その例外をすべて排除しました。調査した公開資料では、同じ条件で例外を残さない第三者の先行証明は確認できませんでした。

## 原稿との対応

[原稿の第1〜4節](Family-1-4-original.md) は比較用の旧版です。旧版に記載された「紙上に残る」という説明は、v0.19 公開時点の状況を表しています。

| 原稿 | 形式化した内容 | 主な定理名 |
|---|---|---|
| §1 | 実際の倍点の第1座標が有理数 $T(\mathbb Q,m)$ と一致する。どちらの平方根にも成立 | point_coordinates、nontorsion |
| §1 | $E_t$ の $c_4$、判別式、極における非特異性、$j$ 不変量の同定 | E_c4、E_disc、E_elliptic、E_j |
| §1 | $u_n=1,31,7,\ldots$、$m=13^{5n}u_nb$ に対する条件と $r>13^{3n}$ | u_period、index_conditions、progression |
| §2 | $\psi_{13}$ の次数 84、$\psi_{169}$ の次数 14280 と最高次係数 169 | degree13、df、lf |
| §2 | $C=(0,1)$ と $-C$ での値が零または符号付きの2冪になる | atC_polynomial、signed_power_at_C |
| §2 | 3 と 13 での非消滅。原稿の有理数 $A$ の付値が両方で 0 | threeZero、A_units、rawA_units |
| §3 | 還元位数 6 と 32、非ねじれ性、全添字を覆う剰余検査 | order11、order191、nontorsion、per、table11、table191 |
| §3 | 奇素数における5乗の排除、2・3・13 の除外 | fifth_prime、prime_step、odd_prime_raw |
| §4 | 分母への寄与、除法多項式の共通零点の排除、倍点の合成 | negative_input、noCommon、Tcomp、at_root、raw_chain |
| §4 | 還元位数と素数の大きさの下限 | order13_or_169、small_period、order_bound、root_bound |
| §4 | $v_r(J)=3v_r(t_m)$、同一の素数が全条件を満たすこと | jval、family_explicit |
| §4 | $m=11\,510\,083$、$r=3\,770\,051$ で付値が $-2,-6$ となる例 | examplePrime、exampleCoord、exampleResidue、sample_order、sample |

定理名にはすべて **Family.** が付きます。補助命題 atC_polynomial、signed_power_at_C、negative_input、raw_chain は [FamilyDetails.lean](FamilyDetails.lean) に置きました。

## 紙上の証明から変更した点

**有理数の分母を払う箇所**　$j=m/169$ とし、$X_j=\Phi_j(78)$、$Z_j=\Psi_j^2(78)$ と置きます。Lean の xNum と xDen がこの整数です。原稿で $A$ と呼んだ有理数は rawA、計算に使う整数は A です。

$$
\operatorname{rawA}(j)=\psi_{169}(t_j),\qquad
A(j)=\operatorname{rawA}(j)\,Z_j^{14280}.
$$

付値の差は 5 の倍数です。raw_chain は、選んだ同じ素数で $v_r(t_j)\ge0$、$v_r(\operatorname{rawA}(j))>0$、$5\nmid v_r(\operatorname{rawA}(j))$、$v_r(t_{169j})=-2v_r(\operatorname{rawA}(j))$ をまとめて証明します。

**還元の扱い**　原稿では二次捻り上の点を数えています。Lean では $X$ を素体の代数閉包で扱い、倍点の第1座標が素体に属することを証明しました。有限な第1座標は $r$ 通りで、同じ第1座標に対応する二点は符号を除いて一致します。最初の $r+1$ 倍点で無限遠点が出るか、二つの第1座標が一致します。後者では添字の差か和が点を零にし、異なる二添字の和は高々 $2r+1$ です。この方法で元の下限を保ちます。捻りへの座標変換やその点数公式を仮定する必要はありません。

**非ねじれ性**　法191の位数から、もし消える正の添字があれば32の倍数です。半分の添字の点は、標数零では非零の2等分点となる一方、法11では零になります。2等分点の方程式の分母を払うと、法11で分子と分母が同時に消えることになり、noCommon に反します。原稿のねじれ部分の単射性と同じ結論を、必要な場合に限定して直接示しています。

**有限計算**　剰余検査は mathlib の除法多項式と正規化した漸化式の一致を証明し、Lean のカーネルで実行しました。第4節の例では $r^2$ を法とし、$\psi_{169}(t_j)$ の剰余 $3\,099\,925r$ から付値を確定しています。旧版の Python ファイルも同梱しています。Lean の証明はその出力を読み込みません。

## 体積比較への適用

[FamilyVolume.lean](FamilyVolume.lean) は、上の数論命題と v0.19 の証明を接続します。$n\ge0,\ b>0,\ b\equiv1\pmod{18},\ 13\nmid b$ とし、初期データ $D$ について **Iut.Shift20.Profile D (3*n)** と **D.jmod が $J(t_m)$ の有理数からの像であること**を仮定します。Profile は、レベル5、選択素数が13のみ、選択場所、分岐指数、位数 $6+30n$ についての具体的な条件を含みます。定義は [ThetaShift.lean](ThetaShift.lean) にあります。

- **Family.witness** は、有理数の付値をモジュライ体の素点の付値に移します。
- **Family.family_surplus** は、$n>0$ の各段階で、該当する素数が一つ以上存在して、次の不等式が成り立つことを示します。

$$
\left(\frac{9n}{2}+\frac25\right)\log13
<\log13+\frac32\log r
\le \operatorname{logVol}(D,\operatorname{hullOf}(D,\operatorname{vcI}D)).
$$

- **Family.family_volume** は $n=0$ も含め、LANA が定義する具体版と合併版の両方を導きます。旧版の Iut.Global21.family が引数に取っていた「必要な素数の存在」を、この最終定理の引数から除きました。

任意のデータで Profile が成立するとは主張していません。各添字で Profile を満たす初期Θデータをゼロから構成する存在定理、IUT III の系3.12の一般証明は対象外です。第5節では [別の仮定と結論](Family5/Family5.md) を扱います。この検証結果だけで新規性の優先順位は確定しません。

## 再現

保存されたソースとコンパイル記録の整合性は、展開した Family ディレクトリで次のコマンドで確認できます。

~~~sh
python3 -B audit.py
~~~

Lean の新規3ファイルは Lean 4.32.0 で検査しています。標準の propext、Classical.choice、Quot.sound 以外の公理に依存しないことを、主要定理の #print axioms で確認しています。記録の照合と、Lean の再コンパイルは別の検査です。ソースの署名や第三者の独立検証を意味するものではありません。

### 数論部分だけを検証する場合

既に mathlib v4.32.0 のビルド環境がある場合は、それを使えます。次は新しい作業ディレクトリを用意する例です。Git、elan、Bash、Python 3 が必要です。

~~~sh
export FAMILY_DIR="$PWD"
git clone https://github.com/leanprover-community/mathlib4.git mathlib
cd mathlib
git checkout --detach 81a5d257c8e410db227a6665ed08f64fea08e997
lake exe cache get
lake env bash "$FAMILY_DIR/recheck.sh" mathlib
~~~

この経路では、同梱した LANA の Identities、EDS、Count の3ファイルを先にコンパイルします。完全な LANA プロジェクトを取得する必要はありません。

### 体積比較も検証する場合

展開した Family ディレクトリから開始します。必要なライブラリの初回取得やビルドには時間とディスク容量が必要です。

~~~sh
export FAMILY_DIR="$PWD"
git clone https://github.com/lana-agents/iut.git lana
cd lana
git checkout --detach 684d7466511692c69f7c5fe4e5a206d55c694320
scripts/fetch-lake-cache.sh
lake build $(awk '/^import (Iut|Mathlib)\./ {print $2}' "$FAMILY_DIR/"*.lean | sort -u)
lake env bash "$FAMILY_DIR/recheck.sh" all
~~~

既に同じ LANA 環境があり、数論のみを検証する場合は最後の all を core に替えます。この配布版を検査したときは固定版のライブラリと v0.19 のビルド済み依存モジュールを利用し、追加した各ファイルを直接コンパイルしました。既存3ファイルは公開版とバイト単位で一致することを確認済みです。上の新規取得手順全体は今回の検査で再実行していません。

### 出典と依存関係

- [元の Family.md](https://github.com/boijaaa/Epistemic-Exoskeleton/blob/d6257723c2c78fdc8095653f67bc3ff9daf49589/experiments/v19_theta_volume/ThetaVolume/Family.md) と同じディレクトリにある PoleLedger、ThetaShift、ThetaVolume のソースを同梱しました。
- [LANA の固定版](https://github.com/lana-agents/iut/tree/684d7466511692c69f7c5fe4e5a206d55c694320/Iut/Torsion) の3モジュールを standalone に収録しました。Family.lean の一部は Count.lean の補題を奇標数に適用できる形へ変更しています。LICENSE-LANA を参照してください。
- [Rubin–Silverberg, Mod 6 representations of elliptic curves, Theorem 2.1](https://www.math.uci.edu/~asilverb/bibliography/xsixproc3.pdf#page=3) の曲線を使っています。$E_t$ の不変量は今回のソース内で直接検算しています。

