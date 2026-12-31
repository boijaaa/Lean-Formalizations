# Family.md 第5節　素数レベルを変えたときの例外の排除

## 何が分かったか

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

## 1　仮定と結論

[元の Family.md 第5節](https://github.com/boijaaa/Epistemic-Exoskeleton/blob/d6257723c2c78fdc8095653f67bc3ff9daf49589/experiments/v19_theta_volume/ThetaVolume/Family.md) と同じ族を使います。$X:s^2=t^3+1$、$d=78^3+1=79\cdot6007$、$P=(78,\sqrt d)$、$t_m=t([m]P)$ とします。$J(t)$ は同稿第1節で定義した別の曲線 $E_t$ の $j$ 不変量です。正整数 $m$ は $\gcd(m,6)=1$、レベル $\ell$ は $5$ 以上で $13$ と異なる素数です。LANA の初期 Θ データ $D$ に次の三条件を課します。

$$
D.\mathrm{jmod}=J(t_m),\quad
D.\mathrm{badChars}=\{13\},\quad
D.\mathrm{qPilot.logQ}=6(1+w)\log13 .
$$

結論 *Family.Level.Both D* は LANA の *Corollary312Variant* が *concreteVariantData D* と *concreteVariantDataLit D* の両方で成り立つという命題です。各 $m$ から初期データを構成できるとは主張しません。この族の外の初期データや IUT III 系3.12全体は対象に含みません。

## 2　なぜ法11・191を替えるのか

素体の乗法群の位数はそれぞれ10と190です。対象の素数 $\ell$ が5と19以外なら、$\ell$ は両方の位数と互いに素です。どちらの法でも、すべての単元が $\ell$ 乗になります。したがって単元のべき剰余を比べる検査では候補を区別できません。固定した有限個の素体についても、十分大きい素数レベルで同じ現象が起きます。これを *fixed_pair* と *fixed_family* で形式化しました。ここから体積不等式の反例は出ません。

そこで補助素数 $p\equiv1\bmod\ell$ を選び直し、$x\mapsto x^{(p-1)/\ell}$ を比較します。補助素数 $p$ と、最終的に分岐をもたらす素数 $r$ は役割が異なります。

正整数 $j$ と除法多項式 $\psi_n$ に対して
$$
V_j=\psi_j(P)^2,\quad U_j=\phi_j(P),\quad
F(j)=V_j^{84}\psi_{13}(U_j/V_j),\qquad
A(j)=V_j^{14280}\psi_{169}(U_j/V_j)
$$
を斉次式として定めます。$F(j)$ は *Family.Layer.A*、$A(j)$ は旧版の *Family.A* です。二つを組み合わせれば
$$
G_c(j)=A(j)F(j)^c,\qquad
14280+84c=84(170+c)
$$
なので、$c\equiv-170\bmod\ell$ を選ぶだけで次数が $\ell$ の倍数になります。$V_j$ が補助素数で単元なら、べき剰余を計算するときに $V_j$ の因子が消えます。これで任意のレベルに同じ二つの除法多項式を使えます。

すべての奇素数で $G_c(j)$ の付値が $\ell$ の倍数なら、符号を含め $G_c(j)=2^a z^\ell$、$0\le a<\ell$ と書けます。二つの補助素数で許される $a$ の集合が交わらなければ矛盾です。Lean の *exists_balance* が次数の調整、*pair* が有限表からの排除、*from_no_class* が必要な素数の取り出し、*at_blend* が体積評価を担います。補助素数の組の存在は個別に証明する必要があります。

| レベル $\ell$ | $c$ | 補助素数の組 | Lean の定理 |
|---:|---:|---|---|
| 7 | 5 | 29 と 71 | `clean7` |
| 11 | 6 | 23 と 25037 | `clean11` |
| 17 | 0 | 103 と 647 | `clean17` |
| 19 | 1 | 3079 と 191 | `clean19` |
| 23 | 14 | 4831 と 3359 | `clean23` |
| 37 | 15 | 223 と 1777 | `clean37` |
| 43 | 2 | 26833 と 30187 | `clean43` |
| 73 | 49 | 3359 と 293 | `clean73` |
| 89 | 8 | 2671 と 179 | `clean89` |

レベル5には従来の法11・191の結果を使いました。例えばレベル7で $c=5$ のとき、法29では許される値が1だけなので $a=0$ です。法71では許される値が $20,30,32,48$ であり、$a=0$ が要求する1がありません。これは $j$ 全体に対する矛盾です。


## 3　体積の下界から5段の連立条件へ

元稿の記号に合わせて
$$
\alpha_\ell=6c_\ell=\frac{(\ell-3)(\ell+4)}{\ell(\ell+5)},\qquad
\beta_\ell=1-\frac1\ell
$$
と置きます。$0<\alpha_\ell<\beta_\ell<1$ です。既存の *exact_criterion* による目標は
$$
\alpha_\ell(1+w)\log13\ \le\ \mathrm{finiteMass}(D)+R(D)
$$
です。以下で $L_p$ は *finiteRow* の素数 $p$ の項、$B$ は固定項です。使用する行は相異なる素数に限り、$B+\sum L_p$ を有限質量の下界に使います。

- *offset* から $B+R(D)\ge\log(131/5)$ です。
- *twist_square* が $t_m^3+1=d\,y^2$ を有理数 $y$ について保証します。$p=79,6007$ では $v_p(d)=1$ です。$v_p(t_m)<0$ なら $3v_p(t_m)$ が奇数で、これが $v_p(J)$ です。$t_m$ が整なら $t_m^3+1$ の付値は正の奇数です。$t_m^3\equiv-1$ により $c_4$ は単元で、$v_p(J)=-3v_p(t_m^3+1)$ も負の奇数です。*pole79* と *pole6007* が両場合を扱います。*odd_row* から各行は $\frac12\log p$ 以上です。
- 13の行は、任意の整数 $k\ge0$ に対して $L_{13}\ge(1+k-13^k/\ell)\log13$ です。*selected_any* は実際の最大値を、任意の $k$ での値で下から評価します。
- $r\ge5$、$r\ne13$、$v_r(J)<0$、$\ell\nmid v_r(J)$ なら *rational_credit* により $L_r\ge\beta_\ell\log r$ です。ここでは $r\ge\ell+2$ を要求しません。

$k=1$ とし、$5\alpha_\ell\le3+2-13/\ell$ および
$$
13^6\cdot8^2\le(131/5)^2\cdot79\cdot6007
$$
を使うと、$B+R(D)+L_{13}+L_{79}+L_{6007}$ は $5\alpha_\ell\log13+\log8$ 以上です。これだけで $w\le4$ が従います。$w\ge5$ でも、別の素数 $r$ が上記の条件と $8r\ge13^{w-4}$ を満たせば十分です。実際、$\log8+\beta_\ell\log r\ge\alpha_\ell(w-4)\log13$ です。

そこで $m=13^5j$ と書き、$n=13^i j$、$0\le i\le4$ の5段を調べます。どれか一段で $F(n)=2^a z^\ell$ と書けなければ、$F(n)$ が3と13で単元であることから、奇素数 $r\notin\{3,13\}$ で $\ell\nmid v_r(F(n))$ のものが存在します。*Layer.at_root* と *Layer.persist* によって
$$
2r+1\ge13^{v_{13}(n)+1}\ge13^{w-4},\qquad v_r(J(t_m))=-6v_r(F(n))<0 .
$$
右辺は偶数なので $r=79,6007$ は起こりません。従って追加の一行に使えます。

以上から、違反があるなら次の**五つすべて**が同じ $j$ に対して成立します。Lean の *FiveAt* と *necessary* に対応します。

$$
F(13^i j)=2^{a_i}z_i^\ell\quad(0\le i\le4),\qquad
0\le a_i<\ell,\quad z_i\in\mathbb Z.
$$

これは必要条件です。仮にこの連立方程式に解があっても、体積不足や初期 Θ データの存在は導けません。

## 4　全添字の検査とレベルの上限

同梱の LayerSieve.md では、除法多項式の漸化式から $v_2(F(n))=56n^2$ を求めます。すると $a_{i+1}\equiv169a_i\bmod\ell$ です。特に、隣り合う二段がともに上式を満たすなら
$$
\frac{F(13n)}{F(n)^{169}}=
\frac{\psi_{13}(t_{13n})}{\psi_{13}(t_n)}\in(\mathbb Q^\times)^\ell .
$$
この等式は $V_{13n}=V_n^{169}\psi_{13}(t_n)^2$ から従います。補助素数 $p$ における点の位数を $h$ とすると、両辺の分母が単元である場合、$b=n\bmod h$ に対し
$$
A_p(b)=\psi_{13}(t_b)^{(p-1)/\ell}\pmod p,\qquad A_p(13b)=A_p(b)
$$
が必要です。従って5段連続する候補では、$b,13b,\ldots,13^4 b$ における値がすべて等しくなります。これを全候補 $b$ で調べます。分母が消える剰余類を含む検査には、斉次式の補正因子を使う別の表を用意しました。

| 対象レベル | 検査 | 2段で排除 | 3段で排除 | 4段で排除 | 5段後に残るレベル |
|---|---|---:|---:|---:|---:|
| 5～2746、13を除く | LayerSieve.py | 205 | 191 | 1 | 0 |
| 2747～35701 | FastLayers.cpp | 1,243 | 2,152 | 0 | 0 |
| 合計 | 3,792レベル | 1,448 | 2,343 | 1 | 0 |

段数は選んだ補助素数での結果です。4段を使ったのは $\ell=331$ です。どの検査にも添字 $m$ の打ち切りはありません。例えば周期 $h$ で同じ剰余類の添字が何個あっても、それらに共通する必要条件が破れれば、その剰余類をまるごと除けます。

ここで検査上限を決めた理由が重要です。$w\ge5$ のとき $k=w-3$ を13の行に代入します。もし $4\ell\ge5\cdot13^{w-3}$ なら $13^k/\ell\le4/5$ です。一方、
$$
13^{38}\le(131/5)^{10}79^5\,6007^5
$$
なので、$B+R(D)+L_{79}+L_{6007}\ge(19/5)\log13$ です。13の行と合わせると
$$
\mathrm{finiteMass}(D)+R(D)\ge
(19/5 + 1 + w - 3 - 4/5)\log13=(1+w)\log13.
$$
したがって反例には必ず $4\ell<5\cdot13^{w-3}$ が必要です。これが *sharp_cap* です。

| $w$ | 反例があり得るレベルの整数上限 |
|---:|---:|
| 0～4 | なし |
| 5 | 211 |
| 6 | 2,746 |
| 7 | 35,701 |

よって3,792レベルでの排除は、$w\le7$ でレベルの上限を外すのに十分です。単に試すレベル数を増やすだけでは、$w$ に上限がない場合へは移れません。

## 5　残る命題

ここまでの結果を合わせると、未解決なのは次の条件が重なる場合に限られます。

$$
w\ge8,\qquad 35701<\ell<\frac54\,13^{w-3},\qquad
m=13^5j,\qquad \mathrm{FiveAt}(\ell,j).
$$

この範囲で連立条件が起こらないと示せれば、*from_five* と同じ論法で十分です。すべての対象レベルで適切な補助素数が存在することは証明していません。補助素数の選択に失敗した場合も、他の場所から十分な体積が得られる可能性があります。


## 再検証

リポジトリでは `EllipticPrimeWitness/Family5/`、再現用 ZIP 展開後は `Family/Family5/` で開始します。[元の第5節を含む原稿](Family.md) と [第1〜4節の既存の証明](../README.md) を参照できます。原稿の記載には当時の形式化状況がそのまま残っています。

| ファイル | 内容 |
|---|---|
| Layer.lean、Balance.lean | 13倍での極と付値の保存、169倍との積、剰余表の検証条件 |
| Sets.lean、Obstruction.lean | 個別レベルの実表、固定した素体を使う検査の限界、一段での十分条件 |
| OddPoles.lean、LevelVolume.lean | 79と6007の奇数位数の極、素数ごとの体積、$w\le4$ |
| Chain.lean、Filter.lean | 5段の必要条件、2の付値公式と剰余表を入力とする二種類の排除法 |
| Family5.lean | レベルの上限、証明を結合した定理、外部検査を使う場合の仮定 |
| LevelSieve.md、LayerSieve.md、FastLayers.md | 一段の補正、2の付値の証明、隣り合う段の商と表の検証方法 |
| logs/、SHA256SUMS | 検証時の出力、配布ファイルの整合性検査 |

### 既存ログと外部有限計算

Python 3.9 以上の標準ライブラリと C++17 のコンパイラを使います。*.tsv* には補助素数などの候補を収録し、プログラムが検査に必要な条件を再計算します。

~~~sh
python3 -B ../audit.py
python3 -B audit5.py
python3 -B LevelSieve.py --verbose > one.out
cmp LevelSieve.out one.out
python3 -B LayerSieve.py --verbose > small.out
cmp LayerSieve.out small.out
g++ -O3 -std=c++17 FastLayers.cpp -o FastLayers
./FastLayers < FastLayers.tsv > large.out
cmp FastLayers.out large.out
python3 -B CrossCheck.py
~~~

CrossCheck.py は素数レベルの網羅を確認した上で、各レベルにつき一つの添字列を別の漸化式で直接照合する追加検算です。全添字を排除する本体はこれより前の検査です。audit5.py は保存済みログとファイルの整合性を調べます。Lean を実行し直すには次の手順を使います。

### Lean を再実行する

Lean 4.32.0 と [LANA 固定版](https://github.com/lana-agents/iut/tree/684d7466511692c69f7c5fe4e5a206d55c694320) を使用します。展開した Family5 ディレクトリから始めます。LANA を既に用意している場合は、依存モジュールのビルドと最後のコマンドをそのプロジェクトで実行できます。

~~~sh
export F5="$PWD"
git clone https://github.com/lana-agents/iut.git lana
cd lana
git checkout --detach 684d7466511692c69f7c5fe4e5a206d55c694320
scripts/fetch-lake-cache.sh
lake build $(awk '/^import (Iut|Mathlib)\./ {print $2}' "$F5"/../*.lean "$F5"/*.lean | sort -u)
lake env bash "$F5/recheck5.sh" all
~~~

体積を除く算術部分だけなら最後の all を core に変更します。今回の検証には、固定版のビルド済み依存モジュールを使いました。新規クローンからの手順全体は再実行していません。追加した Lean ソースの #print axioms 出力は標準の propext、Classical.choice、Quot.sound の範囲内です。外部表の全行や2の付値公式を Lean の公理として加えていません。これらが必要な定理には仮定が明示されています。

除法多項式の加法公式については [Silverman, The Arithmetic of Elliptic Curves, Exercise III.3.7](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=124) を参照してください。既存コードの出典・ライセンスは [親ディレクトリの README](../README.md) と同ディレクトリの LICENSE ファイルに記載されています。
