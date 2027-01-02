# 大きな補助素数でも別解が残る範囲

紙上証明です。$D=474553=79\cdot6007$、$E:Y^2=X^3+D^3$、$Q=(78D,D^2)$、$t=X/D$ とします。$E_0:y^2=x^3+1$ への同型で $x=t$ です。従来の比を有理関数として
$$
G(x)=13x^{12}+52x^9+1536x^6+1024x^3+256,\qquad
H(x)=\psi_{13,E_0}(x)/G(x),\qquad
R=H(t)/G(t)^6
$$
と書きます。$H$ はモニックな72次整係数多項式です。以下は良い素数 $q\nmid 6\cdot13D$ におけるこの比の検査です。値が単元で、法 $q$ で $\ell$ 乗でなければ、有理数としての $\ell$ 乗条件は成立しません。元の整数条件との同値は従来の Family.Split.rational_test を使います。

## 大きい補助素数で別解が必ず現れる十分条件

任意の素数 $\ell\ge5$、良い素数 $q\equiv1\pmod\ell$、正の整数 $k$ について
$$
 h=\operatorname{ord}_{E(\mathbb F_q)}Q,\qquad
 N=[E(\mathbb F_q):\langle[6]Q\rangle]
 =\frac{\#E(\mathbb F_q)\gcd(6,h)}{h},\qquad
 b_*=N(169^k-1)
$$
と置きます。次の不等式が成り立つとします。
$$
 q+1>
 \bigl(2+\ell^{k-1}(\ell-1)b_*\bigr)\sqrt q
 +\ell^{k-1}b_*+N\ell^k.
 \tag{3}
$$
このとき、正の整数 $j\equiv1\pmod6$ で
$$
 R([13^i j]Q)\in(\mathbb F_q^\times)^\ell\quad(0\le i<k)
$$
をすべて満たすものが存在します。各段で比は単元なので、同じ $j$ の有理数の比は Hensel の補題で $\mathbb Q_q$ でも $\ell$ 乗です。これは比を使う観測の限界についての定理です。整数 $F(j)$ を直接 $q$ 進体で検査する方法や、他の素数を追加した検査にはそのまま適用できません。

### 実際の巡回部分群のみに制限する

$H_6=\langle[6]Q\rangle$ とし、商写像 $\lambda:E\to E'=E/H_6$ をとります。$q$ 乗 Frobenius を $\pi$ とすると $\pi-1$ は微分が $-1$ で核は $E(\mathbb F_q)$ です。従って
$$
 \pi-1=\alpha\circ\lambda,\qquad \alpha:E'\longrightarrow E
$$
と分解でき、$\alpha$ は次数 $N$ の有限エタール同種写像です。$S=\lambda(T)$ と書けば、$S$ が有理点であることは $(\pi-1)T\in H_6$ と同値です。$\pi-1$ は代数閉包上全射なので $\alpha(E'(\mathbb F_q))=H_6$ です。よって $\gamma(S)=Q+\alpha(S)$ の有理点像は正確に $[1+6a]Q$ 全体です。周期を足して $1+6a$ を正にできます。

### 同時べき条件を表す曲線

$R$ の零点・極の合併は $E[13]\setminus\{O\}$ です。$\psi_{13}$ の根が単純で、位数13の点では横座標写像も不分岐だからです。零点の位数は1、極の位数は6で、無限遠では $R(O)=13^{-6}$ です。$R\circ[13^i]$ の零点・極はちょうど
$$
 E[13^{i+1}]\setminus E[13^i]
$$
にあります。各集合は互いに素で、$\gamma$ で引き戻した後の合併は $b_*$ 点です。すべて幾何点で数えています。

$E'$ の関数体に
$$
 y_i^\ell=R([13^i]\gamma(S)),\qquad 0\le i<k
$$
の根を添加して得る滑らかな射影曲線を $C$ とします。各段の右辺には、他の段がすべて単元である位数1または $-6$ の場所があります。ゆえに幾何学的にも根を添加するごとに次数は $\ell$ 倍です。実際、代数閉包上でその場所の完備化をとると、先に添加した根はすべて単元の根であり Hensel の補題で既に存在します。その場所で新しい根の付値の分母は $\ell$ になります。従って $C$ は幾何学的連結で次数は $\ell^k$ です。

各分岐点で分岐指数はちょうど $\ell$ です。分岐は馴分岐で、分岐点の上にはそれぞれ $\ell^{k-1}$ 個の幾何点があります。種数1の $E'$ 上の被覆に Riemann–Hurwitz を適用すると
$$
 2g(C)=2+\ell^{k-1}(\ell-1)b_*.
$$
Hasse–Weil の下界 $\#C(\mathbb F_q)\ge q+1-2g(C)\sqrt q$ から、分岐点の上の高々 $\ell^{k-1}b_*$ 点と $\gamma(S)=O$ の上の高々 $N\ell^k$ 点を除きます。(3) により少なくとも一つ有理点が残ります。そこから得る $j$ が結論を満たします。

### 補助素数探索への含意

(3) の簡明な十分条件は
$$
 \sqrt q>2+2N\ell^k169^k
$$
です。従って固定した $k$ と $\ell$ で全排除に成功する $q$ のうち、$N$ が所定の上限以下のものは有限個です。また $\#E(\mathbb F_q)\le(\sqrt q+1)^2$ を使えば、全排除に成功するには
$$
 h\le \frac{12\ell^k169^k(\sqrt q+1)^2}{\sqrt q-2}
$$
が必要です。$k=20,24$ でも成立しますが、係数は非常に大きく実用的な探索上限にはなりません。$N$ 自体が増える場合もあるので、$q$ だけの上限は得ていません。

## 用いた標準定理

- [Sutherland, Elliptic Curves, Lecture 5](https://math.mit.edu/classes/18.783/2025/LectureNotes5.pdf) と [同講義の商同種写像の定理](https://math.mit.edu/classes/18.783/2021/LectureSlides5.pdf) は除法多項式と同種写像に関する基本事項を扱います。
- [Sutherland, Lecture 9](https://math.mit.edu/classes/18.783/2013/LectureNotes9.pdf) は Frobenius の特性方程式を、[MIT の楕円曲線講義ノート](https://math.mit.edu/~setia/7370sp20.pdf) は良い還元と等分点の不分岐性を扱います。
- [Sutherland, Number Theory I, Lecture 25](https://math.mit.edu/classes/18.785/2015fa/LectureNotes25.pdf) の Chebotarev の密度定理を用いました。
- [Stacks Project, Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B) および [Mustaţă, The Weil conjectures for curves](https://websites.umich.edu/mmustata/lecture4.pdf) を用いました。
