# 有限個の添字の同時検出と、どの有限段階でも残る別解

## 結論

$\ell\ge5,\ \ell\ne13$ を任意の素数とする。ここでいう補助素数は、$q\nmid 78D,\ q\equiv1\bmod\ell,\ 13\nmid h_q$ を満たすものである。$h_q$ は下記の点 $Q$ の還元の位数とする。次の結果は**紙上証明**である。

1. 固定した添字の20段のどこかで有理数のべき乗条件が破れれば、それを検出する補助素数は無限にある。有限個の添字を一つの補助素数で同時に検出できるための必要十分条件も、有限次元の線形代数で書ける。
2. この条件を満たす有限個の添字を全て検出し、さらに $8\mid h_q$ を満たす補助素数を正の密度で選べる。しかも、ここで構成する素数だけをいくつ組み合わせても、**全ての段、全ての精度で観測を通り抜ける共通の正整数 $j_*$ がある**。この $j_*$ は実際には第2段で整数のべき乗条件を破る。
3. 従って、真の別解をどれほど多く検出できても、また位数に関する必要条件を満たしても、有限個の試験入力での成功から全添字での成功は従わない。この結果は、別の選び方で万能な補助素数が存在する可能性を残す。

適応的観測では、各段階で既知の見落としを排除する素数を追加し、更新後も残る添字を調べる。その添字が真の例外かどうかも、観測と独立した付値で判定する。

## 1　有限個の添字に対する判定条件

[二因子への分解](TwentyLayerObstruction.md) と同じく
$$
D=474553=79\cdot6007,\quad X:y^2=x^3+1,\quad P=(78,\sqrt D),
\qquad E_D:Y^2=X^3+D^3,\quad Q=(78D,D^2)
$$
とする。$X$ から $E_D$ への同型は $(x,y)\mapsto(Dx,D\sqrt D\,y)$ である。$n$ は6と互いに素な正整数とし、
$$
t_n=x([n]P),\quad V_n=\psi_n(P)^2,\quad
G_n=V_n^{12}g_0(t_n^3),\quad H_n=V_n^{72}h_0(t_n^3),
\quad F(n)=G_nH_n,\quad R_n=H_n/G_n^6
$$
とおく。ここで $\psi_{13}(t)=g_0(t^3)h_0(t^3)$ は同資料の因数分解である。既存の Lean 定理 Family.Split.rational_test により、整数条件は $R_n\in\mathbb Q^{\times\ell}$ と同値である。また $v_2(R_n)=v_3(R_n)=v_{13}(R_n)=0$ である。

有限集合 $J$ と段数 $d\ge1$ に対し
$$
 A_j=\operatorname{span}_{\mathbb F_\ell}\{[R_{13^ij}]:0\le i<d\}
 \subset \mathbb Q^\times/\mathbb Q^{\times\ell},
 \qquad A=\sum_{j\in J}A_j
$$
とする。添字 $j$ の検出とは、ある $0\le i<d$ で $R_{13^ij}$ が法 $q$ で非 $\ell$ 乗になることとする。

**定理1**　$J$ の全てを同時検出する一つの補助素数の存在は
$$
 \exists\lambda\in A^*,\quad \forall j\in J,\quad \lambda|_{A_j}\ne0
 \tag{1}
$$
と同値である。成立すれば、そのような素数は正の密度を持つ集合を含む。

必要性を示す。$13\nmid h_q$ により全ての $G_n,H_n$ は $q$ 進単元である。実際、$[n]Q$ が有限点なら位数13ではなく、無限遠点なら斉次式の最高次係数 $13,1$ が単元となる。従って生成元の還元を $\mathbb F_q^\times/(\mathbb F_q^\times)^\ell\simeq\mathbb F_\ell$ に送ればよい。生成元の積が有理数の $\ell$ 乗なら、その根も $q$ 進単元なので関係式は保たれる。十分性は第3節で強めて示す。

**すぐに使える十分条件**　各 $A_j\ne0$ で $|J|\le\ell$ なら (1) が成り立つ。$a=\dim A>0$ とすると、零写像が重複するため、禁止された写像の和集合の大きさは高々 $1+|J|(\ell^{a-1}-1)<\ell^a$ である。一般にも $\sum_{j\in J}\ell^{-\dim A_j}\le1$ なら同じ議論が使える。特に固定した一つの $j$ の場合、ある段の非冪性だけで十分である。

この族では $\dim A_j$ は有理数の非冪となる段数に等しい。実際、$r\notin\{2,3,13\}$ がある段の $F(n)$ を割ると $[n]P$ は還元後に位数13で、以降 $[13^kn]P$ は無限遠点に還元される。従って以降の $F(13^kn)$ は全て $r$ 進単元となる。これは [Layer.lean](../proofs/Layer.lean) の at_root、persist と同じ現象である。異なる段の非零な付値の台が交わらず、符号は奇数乗に吸収できるので、非零の類は一次独立である。

## 2　別解を真の例外と区別する独立な付値

以下で用いる素数を
$$
 p=\begin{cases}8209&\ell\notin\{19,8209\},\\8971&\ell\in\{19,8209\}\end{cases}
$$
とする。$8208=2^4\cdot3^3\cdot19,\ 8970=2\cdot3\cdot5\cdot13\cdot23$ より $p\ne\ell,\ \ell\nmid p-1$ である。[Fixed57.md](Fixed57.md) 第3節の計算から
$$
 \gcd(j,78)=1\ \Longrightarrow\
 v_p(F(13j))=1+v_p(j),\qquad
 v_p(R_{13j})\in\{1+v_p(j),-6(1+v_p(j))\}.
 \tag{2}
$$

検算用に $B=[13]Q$ について法 $p^2$ での座標を載せる。各回の $[13]$ は $2,3,6,12,13$ の順で計算する。

| $p$ | $B$ | $[12]B$ | $(X([12]B)-X(B))/p\bmod p$ |
|---|---|---|---|
|8209|$(20086919,62794037)$|$(22237677,27595262)$|262|
|8971|$(3620823,14705307)$|$(68095400,27897972)$|7187|

両行とも $[12]B\equiv-B\bmod p$、縦座標差は単元なので $Q$ の還元の位数は169で $[169]Q$ の形式群パラメータ $z=-X/Y$ の付値は1。短い Weierstrass 方程式では $[m]z=mz+O(z^3)$ の係数は $p$ 進整数である。$m=p$ と $p$ と互いに素な $m$ を順に使えば $[169j]Q$ のパラメータの付値は $1+v_p(j)$ となる。$[13j]Q$ は位数13に還元されるので $V_{13j}$ は単元であり、除法多項式による $[13]$ の横座標の分母から (2) の最初の等式が従う。$G_{13j},H_{13j}$ の少なくとも一方が $p$ 進単元であることから残りも従う。

## 3　検出と見落としの同時指定

**定理2**　(1) が成立するとする。$J$ の全てを検出し $8\mid h_q$ を満たす補助素数の正の密度の集合 $\mathcal C$ が存在し、任意の有限集合 $S\subset\mathcal C$ に対して、ある $j_*>0,\ \gcd(j_*,78p)=1$ が次を満たす。
$$
 \begin{aligned}
 &\forall q\in S,\ \forall i\ge0,\quad
 R_{13^ij_*},\ G_{13^ij_*},\ H_{13^ij_*},\
 F(13^ij_*)/2^{56(13^ij_*)^2}\in(\mathbb Z_q^\times)^\ell,\\
 &R_{13j_*}\notin\mathbb Q^{\times\ell}.
 \end{aligned}
 \tag{3}
$$

**証明、第一歩**　次の合同条件を指定する。
$$
 q\equiv71\bmod432,\qquad
 q\equiv1\bmod\ell,\quad q\equiv1\bmod13,\quad
 q\equiv1\bmod p,\quad q\equiv1\bmod6007.
 \tag{4}
$$
$\ell=6007$ の場合も両立する。$q+1=72u_q$ と書くと $u_q\equiv1\bmod6$、$13p$ とも互いに素である。$q\equiv2\bmod3$ より立方写像は全単射で $\#E_D(\mathbb F_q)=q+1$ だから $13\nmid h_q$ である。$q\equiv3\bmod4$ と平方剰余相互法則より $(6007/q)=-1$。座標 $Z=X+D$ を使うと
$$
 Z(2W)=\left(\frac{Z(W)^2-3D^2}{2Y(W)}\right)^2,\qquad
 Z(Q)=79^2\cdot6007
$$
なので $Q$ は2倍点ではない。非零の有理2等分点が一つなので Sylow 2 部分群は位数8の巡回群であり、従って $8\mid h_q$。特に $[u_q]Q$ の位数は72を割り、8の倍数である。

**第二歩、Kummer 拡大で指定する値**　$m=\operatorname{lcm}(432,13,\ell,p,6007)$ と置く。ただし $6007-1=6006$ は $\ell$ で割れることがあるため、基礎体には全ての $6007$ 乗根を一律には入れない。次を使う。
$$
 m_0=432\cdot13\cdot\ell\cdot p,\qquad
 K=\mathbb Q(\mu_{m_0},\sqrt{6007},X[72]).
$$
$[K:\mathbb Q]$ は $\ell$ と互いに素である。実際 $\varphi(432)=144,\ \varphi(13)=12,\ \ell\nmid(p-1)$ で、$\mathrm{GL}_2(\mathbb Z/72)$ の位数の素因数は2と3だけである。合同条件 (4) を満たす素数の Frobenius の一つを $K$ 上で選び $\sigma$ とする。これは Dirichlet の定理から可能である。$\sigma$ は $\mu_\ell$ を固定する。以降、$K$ での Frobenius が $\sigma$ であることから使うのは、(4) のうち法 $m_0$ の条件と $(6007/q)=-1$ のみである。従って法6007の条件そのものは以降要求しない。

$T\in X[72]\setminus\{O\}$ の全てについて
$$
 g_0(x(T)^3),\qquad h_0(x(T)^3),\qquad \psi_\ell(T)
 \tag{5}
$$
をとり、$K^\times/K^{\times\ell}$ におけるこれらの類の張る部分空間を $B$ とする。(5) は2、3、13以外の全ての素点で単元である。実際、剰余標数 $r\notin\{2,3,13\}$ では良い還元で、72等分点の還元は単射である。$T,[13]T,[\ell]T$ のいずれも無限遠点に還元されず、除法多項式の零点判定から従う。$r=\ell$ の場合も点に関する零点判定が使える。例えば [Family.lean](../proofs/Family.lean) の smulZero は指数が標数の倍数である場合を除外していない。

このとき自然写像 $A\to K^\times/K^{\times\ell}$ は単射で、像は $B$ と自明に交わる。実際、$a$ を $R_n$ の積と逆数で表し、その類が $B$ に入ったとする。$r\notin\{2,3,13\}$ の上の素点 $\mathfrak r$ に対し $\ell\mid v_{\mathfrak r}(a)=e_{\mathfrak r}v_r(a)$。分岐指数 $e_{\mathfrak r}$ は Galois 拡大 $K/\mathbb Q$ の次数を割るので $\ell\mid v_r(a)$ である。残りの三素数で $v_r(a)=0$ であり、符号も奇数乗なので $a\in\mathbb Q^{\times\ell}$ となる。

**第三歩、Frobenius の選択**　$L$ を $K$ に $A$ の指定された生成元および (5) の全ての $\ell$ 乗根を添加した体とする。生成元の集合は Galois 作用で保たれるため $L/\mathbb Q$ は Galois 拡大である。原始 $\ell$ 乗根 $\zeta$ を固定する。Kummer 理論と直和 $A\oplus B$ より $\eta\in\mathrm{Gal}(L/K)$ を
$$
 \eta(\sqrt[\ell]{R_n})=\zeta^{\lambda([R_n])}\sqrt[\ell]{R_n}
$$
と指定し、(5) の根は全て固定させられる。ここで $n$ は $A$ の生成元に用いた添字を走る。

$\sigma$ の $L$ への持ち上げ $\tau$ を位数が $\ell$ と互いに素となるように選べる。任意の持ち上げの位数を $\ell^a b$、$\ell\nmid b$ と書き、$\ell^a$ の倍数かつ $\mathrm{ord}(\sigma)$ を法として1となる指数でべき乗すればよい。$\tau$ は $\mu_\ell$ を固定するので、$\sigma$ が固定する元の $\ell$ 乗根が $L$ にあればそれも固定する。根への作用が非自明なら位数が $\ell$ の倍数になるからである。

Chebotarev の密度定理で算術 Frobenius が $\eta\tau$ の共役類に入る素数をとり、悪い還元の素数、対象の有限個の有理数の分子・分母を割る素数など有限個を除く。これを $\mathcal C$ とする。各 $q\in\mathcal C$ で $L$ の上の素点を選び、Frobenius をちょうど $\eta\tau$ にできる。すると
$$
 R_n^{(q-1)/\ell}\equiv\zeta^{\lambda([R_n])}
$$
がその素点で成り立つ。従って (1) から $J$ の全てを検出でき、定理1の十分性も従う。

さらに、$T$ の還元の横座標が $\mathbb F_q$ に入るなら $\sigma(T)=\pm T$ である。これは還元後の両点の横座標の一致と72等分点での還元の単射性による。奇数指数の $\psi_\ell$ は横座標だけの多項式なので、(5) の三数は全て $\sigma$ で固定される。それらの $\ell$ 乗根は $\tau$ と $\eta$ の両方で固定され、還元すると $\mathbb F_q$ に入る。

**第四歩、全ての段で残る共通の添字**　有限個の $q$ を $S\subset\mathcal C$ として選び、
$$
 b=\prod_{q\in S}u_q,\qquad j_*=\ell b
$$
とする。$\gcd(j_*,78p)=1$ である。$n=13^ib,\ i\ge0$ と置く。各 $q\in S$ について $[n]Q,[\ell n]Q$ は両方とも位数が72を割る8の倍数である。捻りを戻すと各点の横座標は $\mathbb F_q$ にあり、良い還元での72等分点の同型により $X[72]$ の元の還元となる。従って前段から $g_0(t_{\ell n}^3),h_0(t_{\ell n}^3),\psi_\ell([n]P)$ は法 $q$ で全て非零の $\ell$ 乗である。除法多項式の合成公式から
$$
 V_{\ell n}=V_n^{\ell^2}\psi_\ell([n]P)^2
$$
も同様である。従って両因子と比が全て $\ell$ 乗であり、$56(\ell n)^2$ は $\ell$ の倍数なので正規化した整数も $\ell$ 乗である。$q\ne\ell$ で単元なので Hensel の補題から任意精度に持ち上がる。一方 (2) から $v_p(R_{13j_*})\in\{1,-6\}$ であり、これは $\ell$ の倍数ではない。これで (3) が示された。

## 4　繰り返し実験で何が起きるか

$\mathcal J=\{j>0:\gcd(j,78p)=1\}$ とし $d=20$ とする。任意の有限な $J\subset\mathcal J$ に対し $\lambda=v_p\bmod\ell$ は (2) により (1) を満たす。したがって、既知の見落としを全て検出する素数を毎回追加することができる。以前の選択と異なる $J$ で構成した素数同士でも、定理2の第四歩では各素数での合同と72等分点の性質のみを使うため、同じ積の構成が通る。

例えば $\mathcal J$ を小さい順に列挙し、第 $s$ 回に先頭 $s$ 個と過去の全ての $j_*$ を同時検出する素数を選ぶ。こうすると、各 $j\in\mathcal J$ は十分先の全ての回に検出されるが、どの有限回までの全観測にも共通の見落としがある。各見落としは $i\ge0$ の全段で通過し、別の付値で確実に非冪と分かる。

この議論で選ぶのは特定の素数の集合である。全ての補助素数を対象にした存在命題
$$
 \forall\ell\ \exists q\ \forall j\ \exists i<20,\quad
 R_{13^ij}\bmod q\notin(\mathbb F_q^\times)^\ell
$$
の真偽はまだ決まらない。万能な $q$ を示すには、$q$ を選ぶと同時に変わる位数 $h_q$ に対して、全ての許される剰余類を制御する追加の議論が要る。

## 参考

- [二因子への分解](TwentyLayerObstruction.md) 第2、3節、[Fixed57.md](Fixed57.md) 第3節、[EllLocal.md](EllLocal.md)、[Family.lean](../proofs/Family.lean)、[Layer.lean](../proofs/Layer.lean)。
- [Kummer 理論、Warwick の講義録 §11](https://warwick.ac.uk/fac/sci/maths/people/staff/visser/partiii/part_iii_elliptic_curves.pdf#page=23)。
- [Chebotarev の密度定理、MIT 18.785 講義録](https://math.mit.edu/classes/18.785/2018fa/LectureNotes28.pdf#page=6)。
- [Silverman, The Arithmetic of Elliptic Curves](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf)、形式群および良い還元と等分点に関する章。
