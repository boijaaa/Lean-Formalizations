# すべての段を見ても残る局所的な別解

## 何を観測したときの限界か

$D=474553=79\cdot6007$、$X:y^2=x^3+1$、$P=(78,\sqrt D)$ とし、$t_n=x([n]P)$、$V_n=\psi_n(P)^2$、$U_n=\phi_n(P)$ とする。[従来の第5節](https://github.com/boijaaa/Lean-Formalizations/blob/main/EllipticPrimeWitness/Family5/Family5.md)と同じく、$F(n)=V_n^{84}\psi_{13}(t_n)$ とする。

$\gcd(n,6)=1$ のとき $v_2(F(n))=56n^2$ なので、整数 $F(n)$ が $2^a z^\ell$ の形になる条件は、$G(n)=F(n)/2^{56n^2}$ が整数の $\ell$ 乗になる条件と同値である。この部分は [LayerSieve.md 第1節](https://github.com/boijaaa/Lean-Formalizations/blob/main/EllipticPrimeWitness/Family5/LayerSieve.md) を使う。

ここでは素数 $q$ を一つ観測するとは、すべての対象段 $i$ で $G(13^i j)$ が $\mathbb Z_q$ の $\ell$ 乗かを調べることをいう。これは法 $q$ での検査より強く、法 $q^e$ で任意の精度まで検査できる。各段・各素数で根が異なってよい。添字 $j$ は全観測で同一である。根そのものの大きさや異なる素数にまたがる整数としての整合性まで課す手法は、この範囲を超える。

## 命題

$\ell\equiv36041\pmod {216252}$ が素数であれば、ある正整数 $j$ が存在し、$\gcd(j,6)=1$ かつ
$$
\forall i\ge0,\quad\forall q\ \text{素数},\quad q\le 2\ell\ \Longrightarrow\
G(13^i j)\in(\mathbb Z_q^\times)^\ell.
$$
このようなレベルは無限に存在する。一方、この命題は整数のべき乗条件が成立することを意味しない。

より一般に、任意の有限な観測集合 $S$ を固定する。捻り
$$
E_D:Y^2=X^3+D^3,\qquad Q=(78D,D^2)
$$
で、$q\equiv1\bmod\ell$ の素数に対し $h_q$ を $Q\bmod q$ の位数とする。このとき $q>2\ell>6007$ なので良い還元である。次のどちらかに該当する素数を $S$ が一つも含まなければ、同じ結論が $q\in S$ の全体で成立する。

* $q\equiv1\bmod\ell$ で $8\mid h_q$ または $9\mid h_q$。
* $q\equiv1\bmod\ell$ で $\gcd(h_q,6)=1$、かつ $13^{(q-1)/\ell}\not\equiv1\bmod q$。

これは純粋な局所べき乗検査で全添字を排除するための必要条件であり、どちらかを満たせば十分という意味ではない。

## 1　レベル自身で通る添字の構成

この等差数列は $\ell\equiv5\bmod36$ と $\ell\equiv-1\bmod6007$ の連立である。$\gcd(36041,216252)=1$ より [Dirichlet の定理](https://math.mit.edu/classes/18.785/2017fa/LectureNotes18.pdf#page=1) を適用できる。$u=(\ell+1)/6$ とすると $\gcd(u,6)=1$ である。

法 $\ell$ で立方写像が全単射となるので、$Y$ を任意に選ぶごとに $X$ が一意に決まる。従って $\#E_D(\mathbb F_\ell)=\ell+1=6u$。$Q$ はこの群の2倍点ではない。実際、$Z=X+D$ とおくと $Y^2=Z^3-3DZ^2+3D^2Z$ であり、有限点 $R$ の2倍が有限なら
$$
Z([2]R)=\left(\frac{Z(R)^2-3D^2}{2Y(R)}\right)^2.
$$
一方 $Z(Q)=79D=79^2\cdot6007$。$\ell\equiv1\bmod4$ と $\ell\equiv-1\bmod6007$、および $6007\equiv3\bmod4$ が素数であることから、平方剰余の相互法則により $6007$ は法 $\ell$ で非平方である。

奇数位数の点は2倍点なので $Q$ の位数は偶数である。従って $[u]Q$ の位数は2または6である。$u$ の任意の倍数 $n$ で $\gcd(n,6)=1$ なら、$[n]Q$ の位数も2または6である。特に $[13n]Q=[n]Q\ne O$ で $[\ell n]Q\ne O$ である。捻りの同型 $(x,y)\mapsto(Dx,D\sqrt D\,y)$ で $P$ は $Q$ に移るので、同じ関係が法 $\ell$ の代数閉包上の $P$ についても成り立つ。

## 2　レベルの2乗までの持ち上げ

除法多項式の合成から、$g=\psi_\ell$ とおくと
$$
F(\ell n)\,g(t_n)=F(n)^{\ell^2}g(t_{13n}).
\tag{1}
$$
実際、$F(n)=\psi_{13n}(P)/\psi_n(P)$。これに $\psi_{ab}(P)=\psi_a([b]P)\psi_b(P)^{a^2}$ を適用する。使う添字はすべて奇数であり、これらの $\psi$ は横座標の整数係数多項式である。この合成公式は [FastLayers.md 第1節](https://github.com/boijaaa/Lean-Formalizations/blob/main/EllipticPrimeWitness/Family5/FastLayers.md) と同じ斉次対の合成から二乗の形で従い、標数零での最高次係数の符号から平方根が定まる。

法 $\ell$ で $g'=0$ が多項式として成り立つ。実際、[Sutherland, 18.783, Lemma 5.24, Theorem 5.25](https://ocw.mit.edu/courses/18-783-elliptic-curves-spring-2021/680a7686aabd24b22a15eeb96e733838_MIT18_783S21_notes5.pdf#page=14) から $[\ell]$ は非分離で、横座標の有理式 $\phi_\ell/g^2$ の微分は零、分子と分母は互いに素である。よって $g^2$ は $(g^2)'$ を割る。次数から $(g^2)'=0$ であり、標数は2と異なるので $g'=0$ となる。

前節の位数から $t_n,t_{13n}$ は $\ell$ 進整数で法 $\ell$ で等しく、$F(n)$ と $g(t_n)$ は単元である。従って一次の Taylor 展開により
$$
g(t_{13n})\equiv g(t_n)\pmod{\ell^2},\qquad
F(\ell n)\equiv F(n)^{\ell^2}\pmod{\ell^2}.
$$
右辺は単元の $\ell$ 乗である。法 $\ell^2$ からの持ち上げは、$b$ が単元、$k\ge2$ なら
$$
(b+c\ell^{k-1})^\ell\equiv b^\ell+c\ell^k b^{\ell-1}\pmod{\ell^{k+1}}
$$
となることから従う。各段で $c\bmod\ell$ を選べる。さらに $56(\ell n)^2$ は $\ell$ の倍数なので、正規化後も同じ結論が成立する。

## 3　すべての観測を同じ添字で通す

まず $q\in S$ で $q\equiv1\bmod\ell$ のものを集める。その $h_q$ を $h_q=d_q b_q$、$d_q=2^{v_2(h_q)}3^{v_3(h_q)}$ と分解する。仮定から $d_q\mid12$ で $\gcd(b_q,6)=1$。非負整数 $A$ を $13^{A+1}>2\max(S\cup\{2\ell\})+1$ となるようにとる。次の添字を使う。
$$
j=\ell\,u\,13^A\prod_{q\in S,\ q\equiv1\bmod\ell}b_q,\qquad
n_i=13^i j/\ell .
$$
$u\mid n_i$ かつ $\gcd(n_i,6)=1$ であるから、前節により $G(13^ij)$ はレベル素数で局所 $\ell$ 乗となる。

* $q\equiv1\bmod\ell$ で $d_q>1$ の場合、$[n_i]Q$ の位数はちょうど $d_q$。従って $[13n_i]Q=[n_i]Q\ne O$、$[\ell n_i]Q\ne O$ である。式 (1) を法 $q$ で使えば $F(\ell n_i)\equiv F(n_i)^{\ell^2}$ が従い、単元の $\ell$ 乗になる。
* $q\equiv1\bmod\ell$ で $d_q=1$ の場合は $[n_i]Q=O$ である。従って法 $q$ で $V_{n_i}=0$、$U_{n_i}\ne0$。斉次対の合成の最高次項より $V_{\ell n_i}=0$、$U_{\ell n_i}=U_{n_i}^{\ell^2}$。ゆえに $F(\ell n_i)\equiv13(U_{n_i}^{84})^{\ell^2}$ となる。仮定から $13$ は法 $q$ で $\ell$ 乗なので、ここでも単元の $\ell$ 乗である。
* $q\ne\ell,\ q\not\equiv1\bmod\ell$ の場合、$\gcd(q-1,\ell)=1$ なので法 $q$ で単元はすべて $\ell$ 乗。$q=2$ では正規化により $G$ は単元。3と13では [既存の units](https://github.com/boijaaa/Lean-Formalizations/blob/main/EllipticPrimeWitness/Family5/Balance.lean) を使う。他の奇素数が $F(13^ij)$ を割れば、[Layer.at_root](https://github.com/boijaaa/Lean-Formalizations/blob/main/EllipticPrimeWitness/Family5/Layer.lean) から $13^{A+1}\le 13^{v_{13}(13^ij)+1}\le2q+1$ となり、$A$ の選択に反する。

$q\ne\ell$ では単元の $\ell$ 乗根における微分が法 $q$ で非零なので任意の精度へ持ち上がる。以上で有限個の観測が一つの添字で全段にわたって満たされる。$q\le2\ell$ には $1\bmod\ell$ の素数が一つもないので、命題の最初の主張が従う。

## 4　見分けられる観測の具体例

$\ell=252293,\ u=42049,\ A=5,\ j=3938924300275601$ をとる。$q\le504586$ の全素数では全段が通る。これより大きい素数 $q=3532103=14\ell+1$ を使うと
$$
\psi_j(P)\equiv1796081,\qquad \psi_{13j}(P)\equiv1871505,\qquad
F(j)^{14}\equiv3381082\not\equiv1\pmod q .
$$
$\ell\mid j$ なのでこの添字では正規化因子が既に $\ell$ 乗であり、**整数のべき乗条件は初段で失敗する**。同じ添字について、小さい素数でどれだけ段数を増やしても残る別解が、観測する素数を一つ変えるだけで消える。これは当該レベルの全添字の排除ではない。

## 5　検証の区分

* EllLocal.lean の simultaneous は共通の添字の構成に関する整除性を、flat_lift は二乗零の差と微分からの合同を、projected_power と infinity_power は合成公式の代数的な帰結を証明する。等差数列の無限性、楕円曲線の良い還元、合成公式の適用、局所体の持ち上げ全体は紙上の論証である。
* python3 -B ell_local.py は5レベルで20段ずつ、レベルの二乗での合同と、別の素数で初段が失敗することを検査する。法の二乗での検査では、除法多項式の偶数添字を $2y$ で割った漸化式により分子と分母を直接計算する。これは既存の Family5/CrossCheck.py の方法に基づく。
* 追加の検査として、従来の検査表 small.out と large.out（このディレクトリには未収録）のあるディレクトリを引数にすれば、レベル331を $q=15227,\ h=7614$ に更新した表の3,792件も分類する。$8\mid h$ のみ1,450件、$9\mid h$ のみ1,915件、両方290件、$\gcd(h,6)=1$ の場合137件で、最後の137件ではすべて $13^{(q-1)/\ell}\not\equiv1\bmod q$ である。これは観測条件の分類であり、元の全剰余検査の代替ではない。

## 6　積の代わりに二つの因子を観測した場合

ここでは正規化値 $G$ と区別して二因子を $B_n,C_n$ と書く。$g(x)=256+1024x^3+1536x^6+52x^9+13x^{12}$ とし、$B_n=V_n^{12}g(t_n)$、$C_n=F(n)/B_n$ を使う。これらは Forms.lean にある次数12と72の斉次因子である。

前節の $\ell=252293$ の添字では、法 $\ell^2$ で
$$
B_j^{\ell-1}=5825445371,\qquad C_j^{\ell-1}=57826312480,\qquad
F(j)^{\ell-1}=1
$$
となる。最初の二つは互いの逆元で、積を観測すると区別できなくなる。既存の $v_2(V_j)=2(j^2-1)/3$ と $v_2(t_j)\ge1$ から $v_2(g(t_j))=8$、従って二因子の2進付値は $8j^2,48j^2$ となる。この添字では、どちらも $\ell$ の倍数であるため、各因子を正規化しても判定は変わらない。よってこの別解は因子を別々に見るとレベル自身の2乗で既に消える。

ただし、**二因子に分けても $q\le 2\ell$ の全局所検査を全段で通るレベルが無限に存在する**。先の等差数列に $\ell\equiv -1\bmod79$ を加える。すなわち $\ell\equiv2847317\bmod17083908$ で、初項と公差は互いに素である。ここでは $79$ も $6007$ も非平方なので、$D$ は法 $\ell$ で平方となる。$P$ の還元は $X(\mathbb F_\ell)$ に属する。以下は $S=\{q:q\le2\ell\}$ とし、$j=\ell u13^A$ を取る。

$X(\mathbb F_\ell)$ の位数は $6u$ である。この群の6で消える部分群は、位数が6の倍数であり、かつ6を割る。実際 $(2,3)$ の位数が6であり、2,3のいずれも $u$ を割らない。従ってこの部分群は $(2,3)$ で生成され、位数2の点の横座標は $-1$、位数6の点の横座標は $2$ である。第1節より $t_{n_i}\equiv x_0\bmod\ell$、$x_0\in\{-1,2\}$ である。$[\ell]$ の横座標 $\phi_\ell/\psi_\ell^2$ は法 $\ell$ で微分零であり、これらの点で分母は単元なので
$$
t_{\ell n_i}\equiv x([\ell]T)=x_0\pmod{\ell^2}
$$
となる。ここで $T$ は対応する標数零の位数2または6の点であり、$\gcd(\ell,6)=1$ より $[\ell]T=\pm T$ を使った。

直接計算すると $g(-1)=729,\ g(2)=186624$ で、両方で $\psi_{13}(x_0)=g(x_0)^7$ が成り立つ。従って
$$
B_{\ell n_i}^7\equiv F(\ell n_i)\pmod{\ell^2}.
$$
右辺は単元の $\ell$ 乗、$\gcd(7,\ell)=1$ なので $B_{\ell n_i}$ も単元の $\ell$ 乗である。実際 $7a=1+b\ell$ かつ $x^7=z^\ell$ なら $x=(z^a/x^b)^\ell$ となる。商 $C_{\ell n_i}$ も同様である。第2節により両方とも $\ell$ 進整数でのべき乗に持ち上がる。他の $q\le2\ell$ は第3節により、正規化後の両因子が単元であり、すべての単元が局所 $\ell$ 乗になる。ここで $q=2$ については各因子の2進付値を取り除いた値で判定した。

例えば $\ell=1766057$ は元の等差数列上にあり、$79$ が法 $\ell$ で非平方なので同じ議論が当てはまる。$j=2509103303700206759$ で両因子の判定が法 $\ell^2$ で20段とも通る一方、$q=31789027=18\ell+1$ では $F(j)^{18}\equiv21486871\ne1\bmod q$ となる。

## 7　追加の Lean 検査

EllLocal.lean の split_values と extract は二つの整数値での恒等式と、単元群における7乗からの復元を検証する。ChainExample.lean の no_power は $\ell=252293,\ q=3532103$ における規格化された整数漸化式の剰余 $W_n$ について
$$
\nexists z\in\mathbb F_q,\qquad W_{13j}=z^\ell W_j
$$
を仮定なしに証明する。$W_j$ と $W_{13j}$ を計算する際の各中間値はカーネルで検証される。漸化式と曲線の除法多項式の一致、正規化を経て大域条件に結びつける部分は紙上での議論である。両ファイルとも Lean 4.32.0、従来の mathlib 固定版で検証した。
