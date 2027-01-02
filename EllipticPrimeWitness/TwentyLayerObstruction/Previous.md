# 13の倍点族で素数の存在から対数体積の下限を導く

この文書では、従来の3,792レベルに基づく議論と、より大きいレベルでも使える局所評価を記録します。[本編](README.md) は、第5・6節と付録を用い、38,760レベルの検査と組み合わせて、全対象レベルに共通の範囲を $w\le19$ から $w\le23$ に広げています。

2027年1月3日　[楕円曲線族の素数存在証明・第5節](https://github.com/boijaaa/Lean-Formalizations/blob/main/EllipticPrimeWitness/Family5/Family5.md) の続き

## 結論

従来の3,792レベルの結果を二通りに使った。一つは各添字に対して得られる素数の個数と、対数体積への寄与の評価。もう一つは小さいレベル全体をその定理で処理し、それより上では別の局所評価を使う方法である。

| 対象 | 今回の到達点 |
|---|---|
| $5\le\ell\le35701$ の対象3,792レベル | 以前から添字の上限はない。今回、全レベル共通で互いに異なる素数を少なくとも $\lfloor w/3\rfloor$ 個取り出す。寄与の和に二次の下限を与える。 |
| 全対象レベル | 以前は $w\le7$。今回は $w\le19$ で両版の体積比較が成立する。 |
| $\ell>35701$ | $d\ge4,\ 5\cdot13^d\le4\ell$ なら $w\le4d+3$ で成立する。 |
| なお残る範囲 | 比較が破れるなら最後の20段がすべて同時にべき乗条件を満たす。従来の必要条件は5段だった。 |

以下は紙上証明、全剰余の有限検査、条件を明記した Lean の証明を合わせた結果である。結論は以下に指定するデータと比較式に限る。任意の初期データでの比較は未解決である。

## 1　比較する量と仮定

$X:y^2=x^3+1,\ D_0=78^3+1=79\cdot6007,\ P=(78,\sqrt{D_0}),\ t_m=x([m]P)$ とする。$J(t)$ は [Family.lean](https://github.com/boijaaa/Lean-Formalizations/blob/main/EllipticPrimeWitness/Family.lean) の曲線 $E_t$ の $j$ 不変量で、式は付録A第2節にある。$m>0,\ \gcd(m,6)=1,\ w=v_{13}(m)$ とし、$\ell$ は 5 以上かつ 13 以外の素数とする。
[LANA 固定版](https://github.com/lana-agents/iut/tree/684d7466511692c69f7c5fe4e5a206d55c694320) の初期 Θ データ $D$ について

$$
D.\mathrm{jmod}=J(t_m),\qquad D.\mathrm{badChars}=\{13\},\qquad
H=D.\mathrm{qPilot.logQ}=6(1+w)\log13
$$

を課す。各組から $D$ が存在することは仮定の外にある。以下の結論は条件を満たす $D$ に対する含意である。特に、選択された場所の集合と $J$ が極を持つ場所全体を区別する。

[Global21.exact_criterion](https://github.com/boijaaa/Epistemic-Exoskeleton/blob/main/experiments/v19_theta_volume/ThetaVolume/ThetaVolume.lean#L1412-L1423) によって、固定ラベルでの比較は

$$
\underbrace{A_\ell (1+w)\log13}_{C_\ell H}
\ \le\ T,\qquad T=M+R,\qquad
A_\ell=6C_\ell=\frac{(\ell-3)(\ell+4)}{\ell(\ell+5)},\qquad
\beta_\ell=1-\frac1\ell
\tag{1}
$$

と同値である。$M$ は有限部の対数体積 finiteMass、$R=(\mathrm{archMean}+\mathrm{gap})/\mathrm{meanLabels}$ である。$0<A_\ell<\beta_\ell<1$。固定ラベル版が成立すると置換込み版も従う。結論は従来と同じ Family.Level.Both D である。

$L_p$ を有理素数 $p$ の finiteRow、$B=2\log2+\frac12\log3$ とおく。既存の [LevelVolume.lean](https://github.com/boijaaa/Lean-Formalizations/blob/main/EllipticPrimeWitness/Family5/LevelVolume.lean) の four_cost と rational_credit、および各行の非負性から

$$
T_0=B+R+L_{13}+L_{79}+L_{6007}\ge5A_\ell\log13+\log8,\qquad
T\ge T_0+\sum_{r\in U} L_r,\qquad L_r\ge\beta_\ell\log r
\tag{2}
$$

を使える。ここで $U$ は $r\ge5,\ r\notin\{13,79,6007\},\ v_r(J(t_m))<0,\ \ell\nmid v_r(J(t_m))$ の成り立つ相異なる素数の有限集合である。式 (2) にレベル素数の行を別に足す操作はしない。

## 2　3段で必ず一つ取れることの検査

$\psi_n$ を $X$ の除法多項式、$V_j=\psi_j(P)^2,\ f=\psi_{13}$ として
$$F(j)=V_j^{84}f(t_j)\in\mathbb Z,\qquad
\mathcal P_\ell(j)\iff\exists a\in\{0,\ldots,\ell-1\},\ z\in\mathbb Z,\quad F(j)=2^a z^\ell.$$
$F$ は Family.Layer.A に当たる。[従来の検査表](https://github.com/boijaaa/Lean-Formalizations/blob/main/EllipticPrimeWitness/Family5/README.md) は各 $\ell$ ごとに、任意の正整数 $j$ で $\gcd(j,6)=1$ なら $\mathcal P_\ell(13^i j)$ が $i=0,\ldots,k-1$ の全てで成立することはない、と示していた。以下は選んだ補助素数での検査段数であり、全補助素数での最小性は主張しない。

| 必要とした段数 | 従来の表 | この文書で更新した表 |
|---|---:|---:|
| 2 | 1,448 | 1,448 |
| 3 | 2,343 | 2,344 |
| 4 | 1 | 0 |

元の表で唯一の4段は $\ell=331$、補助素数 $p=7283$ だった。今回は $p=15227$、$(p-1)/331=46$ を使う。以下の議論は [LayerSieve.md](https://github.com/boijaaa/Lean-Formalizations/blob/main/EllipticPrimeWitness/Family5/LayerSieve.md) と [FastLayers.md](https://github.com/boijaaa/Lean-Formalizations/blob/main/EllipticPrimeWitness/Family5/FastLayers.md) の商の検査による。

* $v_2(F(j))=56j^2$ より、連続した2段で上の表示が可能なら、指数は $a_{i+1}\equiv169a_i\bmod\ell$ を満たす。よって $F(13j)/F(j)^{169}$ は有理数の $\ell$ 乗になる。
* 除法多項式の合成公式から、この商は $f(t_{13j})/f(t_j)$ である。捻り $Y^2=X^3+D_0^3$ 上の $Q=(78D_0,D_0^2)$ の法 $p$ での位数は $h=7614$。$6\mid h,\ 13\nmid h$ なので、許される $j$ の剰余 $b$ は $\gcd(b,6)=1$ を満たし、13倍しても零にならない。$t_j\bmod p=x([b]Q)/D_0$ である。
* この全剰余で $f(t_b)$ が非零であることを確認する。$a(b)=f(t_b)^{46}\bmod p$ と置くと、3段すべてでべき乗なら $a(b)=a(13b)=a(169b)$ が必要である。添字は法 $h$ でとる。
* 点の加法を繰り返してこの位数と全剰余を検査した。候補数は **2,538 → 10 → 0**。以前の漸化式による検査でも同じ補助素数は3段で空になった。$j$ の全剰余を尽くすため $j$ の上限は不要である。

これで全3,792レベルで $k=3$ を共通に使える。

## 3　各段で得た素数の大きさと重複の排除

$m=13^w b,\ \gcd(b,78)=1$ と書く。$0\le t<w$ とし、$n=13^t b$ で $\mathcal P_\ell(n)$ が偽とする。この節の含意にはレベルの上限は要らない。

[Chain.lean](https://github.com/boijaaa/Lean-Formalizations/blob/main/EllipticPrimeWitness/Family5/Chain.lean) の earlier の前半を使う。$F(n)$ は3と13で単元である。素因数分解と $\ell$ が奇数であることから $r\ge5,\ r\ne13$ で $e=v_r(F(n))>0,\ \ell\nmid e$ となる素数がある。[Layer.lean](https://github.com/boijaaa/Lean-Formalizations/blob/main/EllipticPrimeWitness/Family5/Layer.lean) の at_root の証明中で $V_n$ が法 $r$ で非零と示されている。従って $t_n$ は $r$ で整であり、同補題と persist により
$$
v_r(t_{13n})=-2e,\qquad v_r(t_m)=-2e,\qquad v_r(J(t_m))=-6e.
$$
persist は何段でも繰り返せる。従来の earlier の引数のうち残り段数の上限は、ここで使う付値の保存には不要である。79と6007では $J(t_m)$ の付値が奇数なので、どちらも今回の $r$ にはならない。これで式 (2) の素数が得られた。

この $r$ では $t_{13^t b}$ が整で、次の $t_{13^{t+1}b}$ で初めて極が現れる。一度現れた極は以後の全段で残る。従って異なる段からこうして選んだ素数は必ず異なる。

**大きさの改善**　$r\nmid 6D_0$ なので上の捻りは法 $r$ で楕円曲線である。$Q$ は代数閉包上の同型 $(x,y)\mapsto(D_0x,D_0\sqrt{D_0}\,y)$ による $P$ の像である。Layer.root_bound と同じく $[n]Q\ne O$ かつ $[13n]Q=O$ だから、$Q$ の位数の13進付値は $t+1$ である。従ってこの有限群の位数 $h_r$ は $13^{t+1}$ で割り切れる。さらに $(-D_0,0)$ が有理な位数2の点であり、$2\mid h_r$。各横座標に高々2点、ほかに無限遠点が1個なので
$$
2\cdot13^{t+1}\ \le\ h_r\ \le\ 2r+1,\qquad\boxed{r\ge13^{t+1}}.
\tag{3}
$$
この強化には Hasse の評価も素数の分布に関する予想も使っていない。Lean の root_size は両整除性と点数の上限以降を扱う。

## 4　個数から対数体積へ

$w=s+kN,\ 0\le s<k$ とする。段 $s,\ldots,w-1$ を長さ $k$ の重ならない $N$ 個の区間に分ける。$i$ 番目の区間には第2節を $j=13^{s+ki}b$ で適用する。$s+ki\le t_i<s+k(i+1)$ のどこかでべき乗条件が破れる。第3節より、得た素数 $r_i$ は相異なり、$\log r_i\ge(s+ki+1)\log13$ である。$U=\{r_i:0\le i<N\}$ と置けば
$$
\boxed{\quad T-T_0\ \ge\ \sum_{r\in U}L_r
\ \ge\ \beta_\ell \frac{N(2s+2+k(N-1))}{2}\log13.\quad}
\tag{4}
$$

全3,792レベルで $k=3$ が使える。$s\in\{0,1,2\}$ と $\beta_\ell\ge4/5$ より
$$
\frac{N(2s+2+3(N-1))}{2}
=\frac{w(w-1)+s(1-s)}{6}\ \ge\ \frac{w(w-1)-2}{6}.
$$
実際の和は非負なので、$w$ が小さいときは零との大きい方を使える。従って
$$
\sum_{r\in U}L_r\ \ge\ \frac{2}{15}\bigl(w(w-1)-2\bigr)\log13 .
\tag{5}
$$
$w\ge10$ では式 (5) だけで $(1+w)\log13$ を超える。例えば $w=100$ では $N=33,s=1$。式 (4) より選んだ33素数だけで少なくとも $1320\log13$、式 (1) の必要量は $101\log13$ 未満となる。これは下限同士の比較であり、$D$ を数値構成して実測した値ではない。$w<10$ を含む対象3,792レベルの比較自体は、既存の from_five と検査の組合せでも既に成立している。

## 5　レベル上限を外す

ここでは $\ell>35701$ とする。$2,3,13,79,6007,\ell$ は全て異なる。この節では3段ごとの素数の存在を仮定しない。

付録A で $v_2(J(t_m))=v_3(J(t_m))=-6$ を直接計算した。初期データの等分体の各場所 $z\mid p$ で、[Kedlaya の命題3](https://kskedlaya.org/18.727/tate-curve.pdf#page=5) と既存の平方根により $2\ell\mid e_z$ が従う。これは $p=2,3$ の双方で成立する。以下では同資料の固定指数の評価を可変指数に強める。

$q=2\ell,\ \delta_2=2,\ \delta_3=1$ とおく。$\rho_z$ を対数殻の半径指数とする。$\nu(p)=1$ と正規化し、$\nu(u)=1/q$ ととる。$\log(1+u)$ の級数で $p^a/q-a$ が最小になる $a$ を選ぶ。同点は生じず
$$
1\le x=(p-1)p^a/q\le p,\qquad \rho_z\ge\delta_p+a-p^a/q .
$$
$\log x\ge(x-1)\log p/(p-1)$ を代入すると
$$
\rho_z\log p
\ge\left(\delta_p-\frac1{p-1}\right)\log p+\log\frac q{p-1}.
$$
モジュライ体は有理数体であり、各行に選ばれた場所にこの評価が使える。従って
$$
L_2+L_3\ge B+2\log\ell .
\tag{6}
$$
これは元の2と3の寄与を置き換えたもので、$B$ を重ねて足さない。実際、Global21.rows の証明と同様に有限個の行を抜き出し、行の非負性を使えば $M\ge L_2+L_3+L_{13}+L_{79}+L_{6007}+L_\ell$ となる。

[Family5.lean](https://github.com/boijaaa/Lean-Formalizations/blob/main/EllipticPrimeWitness/Family5/Family5.lean) の fixed_cost、selected_any、[LevelVolume.lean](https://github.com/boijaaa/Lean-Formalizations/blob/main/EllipticPrimeWitness/Family5/LevelVolume.lean) の offset と奇数位数の極の評価、付録Bの円分分岐の補題 第1・2節を合わせる。整数 $d\ge4$ に対し $5\cdot13^d\le4\ell$ とすれば

$$
\begin{aligned}
 B+R+L_{79}+L_{6007}&\ge (19/5)\log13,\\
 L_{13}&\ge(1+d-13^d/\ell)\log13\ge(d+1/5)\log13,\\
 L_\ell&\ge(1-2/(\ell-1))\log\ell\ge d\log13,\\
 L_2+L_3-B&\ge 2\log\ell\ge(2d+1/6)\log13.
\end{aligned}
$$

ここで $(5/4)^{12}\ge13$ から $\log\ell\ge(d+1/12)\log13$、また $5\cdot13^d/4\ge24d+3$ から $(1-2/(\ell-1))(d+1/12)\ge d$ となる。合計は

$$
\boxed{T\ \ge\ (4d+4+1/6)\log13.}
\tag{7}
$$
従って $w\le4d+3$ で式 (1) が成立する。$5\cdot13^4=142805\le4\cdot35702$ なので、$\ell>35701$ の全域で $d=4$ を使える。残りのレベルは3,792レベルの定理が引き受ける。これで全対象レベルで $w\le19$ が従う。$m$ 自体には上限を設けていない。

## 6　比較が破れるための必要条件を5段から20段へ

$\ell>35701$ とし、第5節と同じ $d$ をとる。第3節の素数 $r$ が一つ取れたなら、式 (7) の右辺に $\beta_\ell\log r$ を上乗せできる。$r\ne\ell$ なら相異なる行を使うだけでよい。**$r=\ell$ の場合**には一つの行を次のように評価する。

* $v_\ell(J)<0$ かつ $\ell\nmid v_\ell(J)$ なので、先の命題3を等分体の完備化で使うと $\ell\mid e_z$ である。同命題では剰余標数とレベルが等しくてもよい。付録Bの円分分岐から $\ell-1\mid e_z$ でもある。従って $\ell(\ell-1)\mid e_z$。
* $\nu(u)=2/(\ell(\ell-1))$ となる元を一様化元のべきでとる。級数の最小付値は $n=\ell$ の項で一意に達成される。実際、$n=\ell^a$ での値の隣接差は $2\ell^{a-1}-1$ で、$a=0$ で負、$a\ge1$ で正である。同じ $\ell$ 進付値の $n$ の中では最小の $n$ が最小項を与える。
* $\nu(2\ell)=1$ より、対数殻で $\rho_z\ge2-2/(\ell-1)$ となる。従って $L_\ell$ の一つの下限が、円分分岐による $(1-2/(\ell-1))\log\ell$ に加えてさらに $\log\ell$ を賄う。これだけで $\beta_\ell\log r$ を確保できる。

従って、対応する段 $t$ が $w\le t+4d+4$ を満たせば
$$
T\ge(4d+4+1/6+\beta_\ell(t+1))\log13
\ge A_\ell(1+w)\log13 .
$$
対偶をとる。比較が破れるなら $w\ge4d+4$ であり、**最後の $4d+4$ 段すべてで** $\mathcal P_\ell(13^t b)$ が成立する。特に $d=4$ とすれば

$$
\boxed{\quad w\ge20,\quad 35701<\ell,\quad 4\ell<5\cdot13^{\lfloor w/4\rfloor},\qquad
\forall i\in\{0,\ldots,19\},\quad
\mathcal P_\ell(13^i m/13^{20}).\quad}
$$

上のレベル制限は、式 (7) に $d=\lfloor w/4\rfloor$ を適用できれば比較が成立することから出る。例えば $20\le w\le23$ で残るのは $35701<\ell\le464116$ の中でこの同時条件を満たす場合に限られる。この区間は後に [本編の検査表](levels.tsv) によって全て排除された。

## 7　何をどう検証したか

| ファイル | 検証した範囲 |
|---|---|
| `Witness.lean` | root_size は捻りの点数に関する整除性から式 (3) を証明する。quadratic と triple_bound は、各区間で新しい極が得られること、極の保存、各行の寄与、有限和の評価を前提に、重複排除・個数・式 (4) と (5) を証明する。 |
| 同ファイルの large と through_nineteen | 大きい側では LargeRows に局所半径、13とレベルの下限、行の合算を明示した。小さい側では従来の結果を cert として受け取り、式 (7) と一律の範囲を導く。 |
| 同ファイルの last_block と twenty_obstruction | 一段がべき乗でない場合に、寄与を引いた後も LargeRows が成り立つという第6節の含意を前提に、最後の20段の同時条件を導く。 |
| [検証ログ](logs/) | Lean 4.32.0 と指定の mathlib による依存公理の確認。未証明の数論入力は型の引数として残る。 |
| [従来の有限検査](https://github.com/boijaaa/Lean-Formalizations/blob/main/EllipticPrimeWitness/Family5/README.md) | 3,792レベルに関する検査。レベル331の補助素数の変更は第2節を参照。 |
| 付録A と 付録B | 局所計算と円分分岐の紙上証明。後者は前回の一般評価を再掲した。今回使うのは主に第1・2節で、同資料の $\beta_\ell$ は本稿の $1-2/(\ell-1)$ に当たる。 |

### 検証の範囲

[本編の手順](README.md#verify) で Witness.lean を含む一式を検証できる。3,792レベルの従来の検査と、このディレクトリで提供する38,760レベルの検査は手法が異なる。後者は各レベルで先頭2段以内に排除するため、ここで用いた3段の条件にも十分である。

この結果を LANA の定理として一つの Lean ファイルで閉じるには、有限検査の正当性、捻りの群での整除性、2と3の付値計算と分岐、同一素数の場合の半径評価を元の型に接続する作業が残る。

---

# 付録A　13 の倍点族で 2 と 3 の対数体積を取り戻す

## 結論と適用範囲

[Family5 の第1節](https://github.com/boijaaa/Lean-Formalizations/blob/main/EllipticPrimeWitness/Family5/Family5.md)の仮定を置く。$m$ は正の整数、$\gcd(m,6)=1$、$w=v_{13}(m)$ とする。$\ell$ は 5 以上の素数で $\ell\ne13$。LANA の初期 Θ データ $D$ が次を満たすとする。

$$
D.\mathrm{jmod}=J(t_m),\qquad D.\mathrm{badChars}=\{13\},\qquad
D.\mathrm{qPilot.logQ}=6(1+w)\log13.
$$

この族では **$v_2(J(t_m))=v_3(J(t_m))=-6$** である。2 と 3 は選択外であっても、レベルが上がると両方の行の寄与が増える。以下の紙上証明と既存の 3,792 レベルの検査を合わせると、$w\le19$ の範囲で対象レベルすべてに対し固定ラベル版と置換込み版が成立する。$m$ 自体の上限はない。この主張に $D$ の存在証明は含まれない。

## 1　倍点の座標を二つの素数で追う

補助曲線 $X:y^2=x^3+1$、$d=78^3+1=474553$、$P=(78,\sqrt d)$、$t_m=x([m]P)$ とする。$\sqrt d$ の符号を変えても $t_m$ は変わらない。これは [Family.lean の point_coordinates](https://github.com/boijaaa/Lean-Formalizations/blob/main/EllipticPrimeWitness/Family.lean#L1042-L1054) に対応する。以下の $v_p$ は $v_p(p)=1$ の付値である。

まず $p=2,3$ のいずれについても、$T=(u,v)\in X(\mathbb Q_p)$ が $v_p(u)=-2$ を満たせば、$[m]T=(U,V)$ は有限点で
$$v_p(U)=-2,\qquad v_p(V)=-3$$
となる。実際、倍点の公式は
$$U=\phi_m(u)/\psi_m(u)^2.$$
分子と分母は整数係数の一変数多項式で、最高次項はそれぞれ $x^{m^2}$ と $m^2 x^{m^2-1}$ である。$p\nmid m$ なので各々の最高次項のみが最小付値をとる。従って分母は零でなく、分子と分母の付値差は $-2$。さらに $V^2=U^3+1$ から後者が従う。この議論は標数零での座標公式を使い、2 や 3 での良い還元を仮定しない。

参照　[Sutherland, 18.783, Lecture 5, Lemma 5.22 と Corollary 5.23](https://live.ocw.mit.edu/courses/18-783-elliptic-curves-fall-2025/mit18_783_f25_lec_full.pdf#page=70) および [Mathlib の DivisionPolynomial.Degree](https://github.com/leanprover-community/mathlib4/blob/81a5d257c8e410db227a6665ed08f64fea08e997/Mathlib/AlgebraicGeometry/EllipticCurve/DivisionPolynomial/Degree.lean) の leadingCoeff_Φ と leadingCoeff_ΨSq。

### 2 での計算

$d\equiv9\pmod{16}$。$Y^2-d$ に対して $v_2(3^2-d)\ge4>2v_2(6)$ より、Hensel の補題で $s=\sqrt d\equiv3\pmod8$ を選べる。$Q=(2,3)$ とおくと、$[2]Q=(0,1)$、$[3]Q=(-1,0)$ なので $Q$ の位数は 6 である。
$$
x(P-Q)=\left(\frac{s+3}{76}\right)^2-80.
$$
$v_2(s+3)=1$、$v_2(76)=2$ によりこの座標の付値は $-2$。したがって $(U,V)=[m]\,(P-Q)$ は前述の付値を持つ。$[m]Q=(2,3\varepsilon)$、$\varepsilon\in\{1,-1\}$ と書ける。加法公式から
$$
t_m-2=\left(\frac{V-3\varepsilon}{U-2}\right)^2-U-4
=\frac{12U-6-6\varepsilon V}{(U-2)^2}.
$$
分子各項の付値は順に $0,1,-2$、分母は $-4$。従って $v_2(t_m-2)=2$、$v_2(t_m)=1$。$t_m/2$ は奇単元で $v_2(t_m/2-1)=1$ だから、$v_2(t_m^3-8)=4$。

### 3 での計算

$d\equiv1\pmod3$ なので $s=\sqrt d\equiv1\pmod3$ を選ぶ。$C=(0,1)$ は位数 3 である。
$$
x(P-C)=\left(\frac{s+1}{78}\right)^2-78
$$
は付値 $-2$ を持つ。$(U,V)=[m]\,(P-C)$、$[m]C=(0,\varepsilon)$ と書くと
$$
t_m=\left(\frac{V-\varepsilon}{U}\right)^2-U
=\frac{2-2\varepsilon V}{U^2}.
$$
分子の付値は $-3$、分母は $-4$、従って $v_3(t_m)=1$。

## 2　もう一つの曲線の不変量

[実装にある式](https://github.com/boijaaa/Lean-Formalizations/blob/main/EllipticPrimeWitness/Family.lean#L483-L488)を使う。$t=t_m$ として
$$
a=-2(t^6+20t^3-8),\quad c=t^3(t^3-8)^3,\quad c_4=16(a^2-3c),
$$
$$
\Delta=4096t^6(t^3-8)^6(1+t^3)^3,\qquad J(t)=c_4^3/\Delta.
$$

| $p$ | $v_p(t)$ | $v_p(t^3-8)$ | $v_p(1+t^3)$ | $v_p(a)$ | $v_p(c)$ | $v_p(c_4)$ | $v_p(\Delta)$ | $v_p(J)$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 1 | 4 | 0 | 4 | 15 | 12 | 42 | −6 |
| 3 | 1 | 0 | 0 | 0 | 3 | 0 | 6 | −6 |

2 では $t^6,20t^3,-8$ の付値が $6,5,3$ なので最後の項が支配する。$a^2,3c$ の付値は $8,15$。3 では $a$ と $c_4$ が単元になる。従ってこの計算には未知の相殺がない。

## 3　分岐指数への変換

$K=D.\mathrm{Kt}$ は [全 $\ell$ 等分点に対する表現の核の固定体](https://github.com/lana-agents/iut/blob/684d7466511692c69f7c5fe4e5a206d55c694320/Iut/Cor312/ThetaData/AdmissiblePrime.lean#L109-L166) である。$z\mid p$、$p=2,3$、$e_z=e(K_z/\mathbb Q_p)$ とし、今度は整数正規化した付値 $v_z$ をとる。データ $D$ の楕円曲線 $E$ の $j$ 不変量は仮定により $J(t_m)$ なので
$$v_z(j(E))=-6 e_z.$$
ここで $E$ が先ほどのモデルと同型であるという仮定は要らない。

[Kedlaya, The Tate curve, Proposition 3](https://kskedlaya.org/18.727/tate-curve.pdf#page=5) を **$K_z$ で** 適用する。$\ell\nmid v_z(j(E))$ なら慣性群のある元が $E[\ell]$ に非自明に作用する。一方、$E[\ell]$ は全て $K_z$ 有理なのでこれは不可能である。従って $\ell\mid 6e_z$、さらに $\ell\ge5$ は素数なので $\ell\mid e_z$。

2 上では [$i^2=-1$](https://github.com/lana-agents/iut/blob/684d7466511692c69f7c5fe4e5a206d55c694320/Iut/Cor312/ThetaData/GlobalField.lean#L167-L174) と $(1+i)^2=2i$ から $2\mid e_z$。3 上では [Three21.sqrt_three](https://github.com/boijaaa/Epistemic-Exoskeleton/blob/main/experiments/v19_theta_volume/ThetaVolume/ThetaVolume.lean#L382-L396) によって $\sqrt3\in K$、従ってやはり $2\mid e_z$。合わせて **$2\ell\mid e_z$** が両方で従う。

## 4　対数殻の半径

$\nu=v_z/e_z$、$q=2\ell$ とおく。$\nu(p)=1$ であり、一様化元 $\pi_z$ を使い $u=\pi_z^{e_z/q}$ とすれば $\nu(u)=1/q$。
$$
\log(1+u)=\sum_{n\ge1}(-1)^{n+1}u^n/n,\qquad
\nu(u^n/n)=n/q-v_p(n).
$$
各 $v_p(n)=k$ における唯一の最小項は $n=p^k$。その値 $g(k)=p^k/q-k$ の差は
$$g(k+1)-g(k)=(p-1)p^k/q-1.$$
差は狭義増加する。$q=2\ell$ は $2^k$ にも $2\cdot3^k$ にもならず、$p=2,3$ のどちらでも同点がない。収束級数の唯一の最小項の付値が和の付値なので、$\nu(\log(1+u))=\min_{k\ge0}g(k)$ である。これは [Local21.dominant](https://github.com/boijaaa/Epistemic-Exoskeleton/blob/main/experiments/v19_theta_volume/ThetaVolume/ThetaVolume.lean#L102-L143) と同じ議論で、$q$ が素数であることは不要。$k$ の最小化点がレベルにより変わっても、任意の固定した $k$ から下限が得られる。

[LANA の局所対数殻](https://github.com/lana-agents/iut/blob/684d7466511692c69f7c5fe4e5a206d55c694320/Iut/Concrete/LocalConstruct/LocalLogShell.lean#L38-L44) は $(2p)^{-1}\log(1+\mathfrak m_z)$ であり、[半径](https://github.com/lana-agents/iut/blob/684d7466511692c69f7c5fe4e5a206d55c694320/Iut/WallEquiv/VcI.lean#L462-L466) は非零元の $-\nu$ の上限である。従って全ての $k\ge0$ について
$$
\rho_z\ge\nu(2p)+k-p^k/(2\ell).
$$
とくに **2 では $\nu(2p)=2$**、3 では 1 である。奇素数用の shell_peak を 2 に適用していない。

$\ell\ge35702$ のとき、2 で $k=17$、3 で $k=10$ とすれば
$$
\rho_{z\mid2}\ge19-131072/(2\ell)\ge17,\qquad
\rho_{z\mid3}\ge11-59049/(2\ell)\ge10.
$$
これらは各素数上の全ての場所で成り立つ。重みは各行で総和 1 なので、有限体積の2と3の行をそれぞれ $17\log2,10\log3$ で下から抑えられる。

## 5　3,792レベルとの接続

従来の定数 $B=2\log2+\tfrac12\log3$ を先に数えた場合、今回上乗せするのは
$$15\log2+\tfrac{19}2\log3>8\log13$$
だけである。不等式は $2^{30}3^{19}=1247968747541495808>665416609183179841=13^{16}$ より従う。実務上は Global21.rows 自体が古い $B$ を使っているので、その証明の2と3の項を上の下限に置き換える。古い不等式だけに差分を足す操作は正当化できない。

$\ell>35701$ なら 2, 3, 13, 79, 6007, $\ell$ は全て異なる。$L_p$ を有限部の各行とする。

* [Family5 の fixed_cost と selected_any](https://github.com/boijaaa/Lean-Formalizations/blob/main/EllipticPrimeWitness/Family5/Family5.lean#L21-L90) および同じファイルの sharp_cap の 79,6007 の評価、[LevelVolume の offset](https://github.com/boijaaa/Lean-Formalizations/blob/main/EllipticPrimeWitness/Family5/LevelVolume.lean) により、$B+R+L_{79}+L_{6007}\ge(19/5)\log13$、$L_{13}\ge (5-13^4/\ell)\log13\ge(21/5)\log13$。
* レベル上の円分分岐の下限 $L_\ell\ge(1-2/(\ell-1))\log\ell$ は $4\log13$ 以上。例えば $\ell\ge35702>13^4(6/5)$、$1-2/(\ell-1)>99/100$、さらに $(6/5)^{99}>13^4$ を使える。
* 以上に2と3の増分を合わせると $M+R\ge20\log13$。$6C_\ell<1$ なので $w\le19$ なら $C_\ell H=6C_\ell(1+w)\log13\le M+R$。

$5\le\ell\le35701,\ell\ne13$ は [既存の3,792レベルの結果](https://github.com/boijaaa/Lean-Formalizations/blob/main/EllipticPrimeWitness/Family5/Family5.md) をそのまま使い、$w$ の制限はない。大きい側では今回の局所評価を使う。どちらも固定ラベル版から置換込み版が従う。2・3の付値、分岐、対数殻への適用は今回の紙上証明であり、LANA の初期データからの全過程を Lean で再検証したという主張はしない。


---

# 付録B　レベル素数の分岐を使った対数体積の一律下限

## 結論と範囲

v0.19 と同じ LANA 固定版を用いる。任意の初期 Θ データ $D$ と許される素数 $\ell\ge5$ に対し、選択された極の量 $H=D.\mathrm{qPilot.logQ}$ が

$$H\le 89/2=44.50$$

なら固定ラベル版の体積比較が成立し、従って合併版も成立する。モジュライ体の次数を制限しない。$H$ は自然対数による量であり、`absLogQ` は $H/(2\ell)$ である。

これは **紙上の十分条件** である。v0.19 の既存の局所補題と古典的な Weil 対を組み合わせる。この十分条件が対象とする範囲を超えて、全データで成立するかは未証明である。

## 1　固定版で使える分岐

[LANA の AdmissiblePrimeData](https://github.com/lana-agents/iut/blob/684d7466511692c69f7c5fe4e5a206d55c694320/Iut/Cor312/ThetaData/AdmissiblePrime.lean#L109-L166) の `torsionBasis` と表現の作用条件は、数体 $F$ 上の楕円曲線 $E$ の幾何的 $\ell$ 等分点すべてに対する作用を指定している。[Basic.lean](https://github.com/lana-agents/iut/blob/684d7466511692c69f7c5fe4e5a206d55c694320/Iut/Cor312/ThetaData/Basic.lean#L124-L132) の $K=D.\mathrm{Kt}$ はこの表現の核の固定体である。したがって核の各元は $E[\ell]$ の点をすべて固定する。

非零点 $P\in E[\ell]$ を選ぶ。[Weil 対の非退化性と Galois 同変性](https://ocw.mit.edu/courses/18-783-elliptic-curves-spring-2021/94cf817bccece2b52ba143a8164a3a7c_MIT18_783S21_notes23.pdf#page=13)（Sutherland, Theorem 23.29）により、ある $Q\in E[\ell]$ で $\zeta=e_\ell(P,Q)\ne1$ となり、核は $\zeta$ も固定する。$\ell$ は素数なので $\zeta\in K$ は原始 $\ell$ 乗根である。

任意の $z\mid\ell$ で整数正規化付値 $v_z$ を使う。剰余体では $X^\ell-1=(X-1)^\ell$ より $\zeta\equiv1$。$1\le a<\ell$ に対し

$$\frac{1-\zeta^a}{1-\zeta}=1+\cdots+\zeta^{a-1}\equiv a\ne0.$$

このため $\ell=\prod_{a=1}^{\ell-1}(1-\zeta^a)$ の付値をとれば

$$e(z)=v_z(\ell)=(\ell-1)v_z(1-\zeta),\qquad \ell-1\mid e(z).$$

ここで $e(z)$ は $K$ の絶対分岐指数である。選択された極に限らず、$\ell$ 上のすべての場所に同じ整除性がある。

## 2　体積への寄与

[ThetaFinal.lean の Wild.first_tie](https://github.com/boijaaa/Epistemic-Exoskeleton/blob/main/experiments/v19_theta_volume/ThetaVolume/ThetaFinal.lean#L1033-L1040) に $p=\ell,\ v=z,\ q=\ell-1$ を代入する。$z$ の剰余標数は $\ell$、$\ell$ は奇素数、上で $q\mid e(z)$ を確認した。$q=p-1$ なので通常の `Wild.divisor` が要求する $q\ne p-1$ は満たさず、最初の同点の評価を使う。よって対数殻の指数は

$$\rho_z\ge\beta_\ell=1-\frac{2}{\ell-1}=\frac{\ell-3}{\ell-1}.$$

$v\mid p$ をモジュライ体 $k=\mathbb Q(j(E))$ の素点、$z(v)$ を切断で選ぶ $K$ の素点、$\lambda_v=[k_v:\mathbb Q_p]/[k:\mathbb Q]$ とする。各 $p$ で $\sum_{v\mid p}\lambda_v=1$ なので、$\ell$ の行の寄与は

$$\sum_{v\mid\ell}\lambda_v\rho_{z(v)}\log\ell\ \ge\ \beta_\ell\log\ell.$$

[Global21.rows](https://github.com/boijaaa/Epistemic-Exoskeleton/blob/main/experiments/v19_theta_volume/ThetaVolume/ThetaVolume.lean#L1497-L1559) に一元集合 $\{\ell\}$ を使う。$2,3,\ell$ は異なるので、有限部全体 $M=\mathrm{finiteMass}(D)$ が満たす新しい下限は

$$\boxed{M\ge B+\beta_\ell\log\ell},\qquad B=2\log2+\tfrac12\log3.$$

[前編の既存評価](https://github.com/boijaaa/Epistemic-Exoskeleton/blob/main/experiments/v19_theta_volume/ThetaVolume/ThetaVolume.md) は $M\ge B$ や $\log\ell<2[k:\mathbb Q]M$ などを含む。[後編](https://github.com/boijaaa/Epistemic-Exoskeleton/blob/main/experiments/v19_theta_volume/ThetaVolume/ThetaFinal.md) は極で $\ell\mid e(z)$ を使う。今回利用するのは別の整除性 $\ell-1\mid e(z)$ である。既存の極の下限と併用する際は同じ場所の下限の最大値をとる。$\ell$ 上の極を二重に加算してはいけない。

## 3　不等式と一律の範囲

[Global21.C_eq, exact_criterion](https://github.com/boijaaa/Epistemic-Exoskeleton/blob/main/experiments/v19_theta_volume/ThetaVolume/ThetaVolume.lean#L1397-L1423) と [arch_exact](https://github.com/boijaaa/Epistemic-Exoskeleton/blob/main/experiments/v19_theta_volume/ThetaVolume/ThetaVolume.lean#L1485-L1495) により、固定ラベル版の目標と下限は

$$C_\ell H\le M+R,\quad C_\ell=\frac{(\ell-3)(\ell+4)}{6\ell(\ell+5)},\qquad R\ge R_0=\log\pi+\frac{\ell+1}{2(\ell+5)}\log2.$$

実際、平均ラベル数は $(\ell+5)/4$ で、補正 `gap` は非負である。よって十分条件は

$$H\le T_\ell:=\frac{B+R_0+\beta_\ell\log\ell}{C_\ell}.$$

$C_\ell<1/6$ および $C_\ell/\beta_\ell=(\ell+4)(\ell-1)/(6\ell(\ell+5))<1/6$ だから、違反なら

$$H>T_\ell>6(B+\log\pi+\log\ell).$$

従って $H$ に上限があれば次数に依存しないレベルの上限が出る。$\ell\ge79$ では $T_\ell>44.6984$。$5\le\ell<79$ の素数19個は有理数で検算でき、$44.5075<T_{19}<44.5078$ で他はすべてこの上限を超える。よってこの十分条件の閾値が最も低いのは $\ell=19$ である。これは実際の不等式の最適値を与えない。

## 4　検算の境界

以下に閾値の検算方法を記す。比較は有理数上で処理する。$\pi$ には Machin の恒等式 $\pi=16\arctan(1/5)-4\arctan(1/239)$ と交代級数の上下界を用いる。恒等式は $\tan(2\arctan(1/5))=5/12$、$\tan(4\arctan(1/5))=120/119$ より得る。$x=2^a y,\ 1\le y<2$ と分け、$y$ と $2$ について $t=(y-1)/(y+1)$ として

$$0\le \log y-2\sum_{i=0}^{7}\frac{t^{2i+1}}{2i+1}\le \frac{2t^{17}}{17(1-t^2)}$$

を使う。下限を小数で表示する際は切り捨てる。確認するのは閾値の有理数比較である。Weil 対の適用、分岐の整除、既存の形式化への接続は紙上の議論であり、ここで LANA 全体を再ビルドしたわけではない。
