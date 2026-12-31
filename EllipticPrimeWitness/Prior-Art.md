# 13 の倍点族の素数存在定理は、どこまで既知だったか

2026年12月31日　｜　Lean 形式化後の再調査　｜　対象は Family.md 第1〜4節

**調査した公開文献・公開コードでは、同じ全称命題を先に証明した第三者の資料を確認できなかった。** 新規性の有力な候補は、固定した点の倍点列に対し、対象の全添字で、所要の大きさと付値条件を満たす素数を一つ確保した点にある。既存の一般定理からも、有限個の例外を許せば同じ素数に両条件を保証できる。本稿では、一般定理が保証する範囲と、法11・191の計算によって例外を排除する箇所を区別する。

## 1　何を比較したか

[Epistemic-Exoskeleton の原稿](https://github.com/boijaaa/Epistemic-Exoskeleton/blob/d6257723c2c78fdc8095653f67bc3ff9daf49589/experiments/v19_theta_volume/ThetaVolume/Family.md)は 2026年12月31日 18時11分、[Lean-Formalizations の形式化](https://github.com/boijaaa/Lean-Formalizations/commit/482c389f252b6f42fd97f3bd56fdf60e471456eb)は同日 19時05分のコミットに収録された（日本時間）。同じプロジェクトで紙上証明が先に記録されている。コミットの時刻から、発見日や個人別の貢献までは確定できない。

[Family.family_explicit](https://github.com/boijaaa/Lean-Formalizations/blob/482c389f252b6f42fd97f3bd56fdf60e471456eb/EllipticPrimeWitness/Family.lean#L1033) は次を主張する。

$$
X:s^2=t^3+1,\qquad d=78^3+1=474553,\qquad
P=(78,\sqrt d),\qquad t_m=t([m]P).
$$

$J(t)$ は別の曲線 $E_t:y^2=x^3-2(t^6+20t^3-8)x^2+t^3(t^3-8)^3x$ の $j$ 不変量。$m>0$、$\gcd(m,6)=1$、$w=v_{13}(m)\ge2$ なら、ある素数 $r\notin\{2,3,13\}$ が同時に

$$
2r+1\ge13^{w-1},\qquad v_r(t_m)<0,\qquad
v_r(J(t_m))=3v_r(t_m)<0,\qquad 5\nmid v_r(J(t_m))
$$

を満たす。同じ $r$ が一つの $m$ について全条件を満たす。$m$ を変えれば $r$ は変わってよい。第 $m$ 項で初めて現れる原始素因子であることや、付値が必ず $-6$ になることは主張していない。

[Family.raw_chain](https://github.com/boijaaa/Lean-Formalizations/blob/482c389f252b6f42fd97f3bd56fdf60e471456eb/EllipticPrimeWitness/FamilyDetails.lean#L122) はさらに、$j=m/169$、$A=\psi_{169}(t_j)$ としたとき、同じ $r$ で $v_r(t_j)\ge0$、$v_r(A)>0$、$5\nmid v_r(A)$、$v_r(t_m)=-2v_r(A)$ となることを示す。ここで $\psi_{169}$ は $X$ の除法多項式である。

## 2　既存の定理から、有限例外を除く結論を導く

以下は今回の比較のための紙上の推論である。[Darmon–Granville（1995）定理1直後の帰結、p.514](https://www.math.mcgill.ca/darmon/pub/Articles/Research/12.Granville/pub12.pdf#page=2) をこの族に適用する。原論文が $P$ や $169$ を指定しているわけではない。

1. $f=\psi_{169}$ とする。標数零で次数 $D=(169^2-1)/2=14280$、最高次係数は $169$。非零の169等分点を正負で組にすると $D$ 個の異なる第1座標が得られ、これがすべて単根になる。[Silverman、演習 III.3.7](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=124) を参照。
2. $t_j=u/v$ を既約、$v>0$ と書く。整数係数斉次式 $F(u,v)=v^D f(u/v)$ について、$5\mid D$ だから各素数で $v_r(F(u,v))\equiv v_r(A)\pmod5$。非ねじれ性から $A\ne0$ である。
3. $S=\{2,3,13\}$ の外で全付値が5の倍数なら、$F(u,v)=c z^5$、$c=2^\alpha\cdot 3^\beta\cdot 13^\gamma$、$0\le\alpha,\beta,\gamma<5$、$z\in\mathbb Z$ と書ける。符号も $z$ に含める。各 $c$ について $z^5=F(u,v)/c$ は単根を14,280個持つ斉次式の方程式で、Darmon–Granville の有限性条件を満たす。$c$ は高々125通りなので $u/v$ は有限個である。
4. 正の $i,j$ で $t_i=t_j$ なら $[i]P=\pm[j]P$ となる。$P$ は非ねじれだから $i=j$。したがって、$S$ の外で $5\nmid v_r(A)$ となる素数を確保できない $j$ は有限個に限られる。
5. 得られた $r$ に対し、もし $v_r(t_j)<0$ なら、最高次係数が単元なので $v_r(A)=D v_r(t_j)$ となり矛盾する。ゆえに $t_j$ は $r$ で整、$v_r(A)>0$。良い還元での倍点公式により $v_r(t_m)=-2v_r(A)$ で、$[j]P$ の還元位数は13または169である。$P$ の還元位数 $L$ は従って $13^{w-1}$ の倍数。全倍点の有限な第1座標は $\mathbb F_r$ に属し、一つにつき高々二点なので $L\le 2r+1$。さらに $J$ の分子と分母の次数差は3なので、同じ $r$ で所要の付値が得られる。

以上で、同じ素数に全条件を保証する結論が**有限例外を除いて**従う。例外が空かどうかはこの定理の適用だけでは決まらない。元の Family.md 第5節にも関連する Faltings の議論がある。ここでは第1節の素数命題に直接適用した。

## 3　例外をすべて消す箇所

[Lean の剰余検査](https://github.com/boijaaa/Lean-Formalizations/blob/482c389f252b6f42fd97f3bd56fdf60e471456eb/EllipticPrimeWitness/Family.lean#L196) と [素数の抽出](https://github.com/boijaaa/Lean-Formalizations/blob/482c389f252b6f42fd97f3bd56fdf60e471456eb/EllipticPrimeWitness/Family.lean#L943) を照合した。

$A$ は3と13で単元である。上記の例外があると仮定すれば $A=2^a z^5$、$0\le a<5$、$z\in\mathbb Q^\times$ となる。法11で $A^2=1$ なので $4^a=1$、よって $a=0$。他方、法191で $A^{38}$ は $39,109,184$ のいずれかで、$a=0$ の場合に要求される1にはならない。

点の還元位数はそれぞれ6と32で、最小公倍数は96。法96で6と互いに素な32個の添字と5種類の $a$ を組み合わせ、今回あらためて数えた。

| 適用した条件 | $a=0$ | $a=1$ | $a=2$ | $a=3$ | $a=4$ | 残る組 |
|---|---:|---:|---:|---:|---:|---:|
| 添字条件のみ | 32 | 32 | 32 | 32 | 32 | 160 |
| 法11だけ | 32 | 0 | 0 | 0 | 0 | 32 |
| 法191だけ | 0 | 0 | 8 | 12 | 12 | 32 |
| 両方 | 0 | 0 | 0 | 0 | 0 | **0** |

この160組は無限個の添字を覆う剰余類と5乗類の組である。二つの検査を組み合わせると候補集合が空になる。他の素数や別の方法でも消せる可能性はある。

再計算には [配布した Family.py](https://github.com/boijaaa/Lean-Formalizations/blob/482c389f252b6f42fd97f3bd56fdf60e471456eb/EllipticPrimeWitness/Family.py) と同じディレクトリで次を実行する。

~~~python
from math import gcd
from Family import D, orbit, odd_psi_169
points = {11: orbit(11, 6), 191: orbit(191, 32)}

def ok(j, a, p):
    T = points[p]
    t = T[j % len(T)][0] * pow(D, -1, p) % p
    A = odd_psi_169(t, p)
    return A != 0 and pow(A * pow(2, -a, p), (p-1)//5, p) == 1

for ps in [(), (11,), (191,), (11, 191)]:
    print(ps, [sum(all(ok(j, a, p) for p in ps)
                   for j in range(96) if gcd(j, 6) == 1)
               for a in range(5)])
~~~

複数の有限群で候補を消す一般的な仕組みは [Bruin–Stoll、§3.2](https://arxiv.org/pdf/0906.1934#page=8) にある。ここでは $\mathbb Z\times\mathbb Z/5\mathbb Z$ の元 $(j,a)$ を $(j\bmod 6,a)$ と $(j\bmod 32,a)$ に写す形で理解できる。今回固有の部分は、この除法多項式と二つの還元を選んで全候補の排除に成功し、そのまま素数の下限まで導いた点にある。

## 4　他の先行定理はどこまで届くか

数式や変数名が違う先例を調べるため、有理数上の捻り $W^2=U^3+d^3$、$R=(78d,d^2)$ でも比較した。$d=79\cdot6007$ で、$U([m]R)=d\,t_m$。この曲線の $j$ 不変量は0で、上の $J(t_m)$ とは区別する。

| 比較先 | 一致する部分と、適用上の差 |
|---|---|
| [Rubin–Silverberg、定理2.1](https://www.math.uci.edu/~asilverb/bibliography/xsixproc3.pdf#page=3) | $X$ および $J(t)$ の公式がある。分子と分母はモニックで次数36と33。$v_r(t)<0$ で $v_r(J)=3v_r(t)$ は直ちに従う。 |
| [Nowroozi–Siksek、定理1・2](https://arxiv.org/pdf/2312.08997#page=2) | Silverman の原始素因子定理と Everest–Reynolds–Stevens の固定指数完全冪の有限性を整理している。この二つを別々に適用しただけでは、同一の素数に付値条件も課せるとは限らない。 |
| [Kym、定理4.2・4.6、v2](https://arxiv.org/html/2605.25797v2) | 指定した素数で重複度が割り切れない原始素因子を保証する先例。定理4.6は初項の分母 $D_1$ が2か3で割れ、添字が十分大きい素数の場合。今回の捻りの $R$ は整点なので $D_1=1$、しかも対象添字はすべて169の倍数。 |
| [Bhakta、§6.2](https://arxiv.org/pdf/2606.00466#page=24) | 有理関数の値の完全冪に関する頻度評価。ここで用いる $\psi_{169}(U/d)$ は無限遠点で極の位数が $2\cdot14280=28560$ であり、指数5と互いに素という同節の条件から外れる。 |
| [Akbary–Yazdani、§3、補題3.1・3.2と式(3.4)](https://arxiv.org/pdf/1505.06500#page=9) | 同論文の abc 仮定の下で、原始部分の対数は $m^2$ 以上のオーダーで増え、重複度2以上の部分の対数は $o(m^2)$ となる。十分大きな添字で重複度1の原始素因子が得られる。これは証明中の評価からの推論で、全対象添字の保証は得られない。 |
| [Grenfell、Large simple primes in elliptic denominators、定理2](https://hexagonmath.org/pdf/2612.03156v1#page=2) | 2026年12月の公開原稿。複素乗法の場合に十分大きな各添字で、大きな重複度1の原始素因子を扱う。漸近的には今回より強い性質を主張するが、今回の全対象添字を含む開始点は確認できなかった。外部入力を含む証明の妥当性を独立に認定したものではない。 |
| [Ghadermarzi、定理1.2](https://arxiv.org/pdf/2204.10950#page=3) | Mordell 曲線の非ねじれ整点で、$n\ge29$ の整倍点となる添字は高々一つ。分母が生じることと、その一つの素因子で大きさと5に関する条件が両立することには隔たりがある。 |

## 5　Lean の先例と体積比較

- [mathlib の除法多項式の次数と最高次係数](https://leanprover-community.github.io/mathlib4_docs/Mathlib/AlgebraicGeometry/EllipticCurve/DivisionPolynomial/Degree.html) には一般の補題がある。[LANA の Count.lean](https://github.com/lana-agents/iut/blob/684d7466511692c69f7c5fe4e5a206d55c694320/Iut/Torsion/Count.lean) は今回の証明が利用・改変した先行実装である。
- [Left to Solve の検証記録](https://lefttosolve.com/p/EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors) には2026年12月2日付で原始素因子に関する Lean の証明がある。主張は十分大きい添字での存在で、付値の5による非整除条件を含まない。
- [Valentim の TorsionPoleOrder.lean](https://github.com/adrianvalentim/Mochizuki-ABC-formalization/blob/main/lean/MochizukiABC/TorsionPoleOrder.lean) には、有理数を数体に移したときの付値公式、極の位数と分岐指数の積に関する整除性などがある。[分母判定](https://github.com/adrianvalentim/Mochizuki-ABC-formalization/blob/0cf5c74abc0b2b83319e61f7ce75912fd0d48387/RATIONAL_POLE_TEST.md) には、43での深さを決めた後に補助素数を選んで曲線を作る先例もある。今回の族では $m$ を指定した後に曲線を選び直せない。

### 分母だけの既存判定が使えるか

ここは今回の比較のための紙上計算で、追加の Lean 定理ではない。$B$ を $J(t_m)$ の既約分母の奇数部分、$\operatorname{rad}(B)$ を異なる素因数の積とする。Valentim の上記の十分条件は $B\le\operatorname{rad}(B)^6$ である。[ThetaShift 第2節](https://github.com/boijaaa/Epistemic-Exoskeleton/blob/d6257723c2c78fdc8095653f67bc3ff9daf49589/experiments/v18_theta_shift/ThetaShift/ThetaShift.md) の正のシフト $m=13^{5n}u_n b$、$n\ge1$ では、この条件は成立しない。

実際 $t=t_m$ とすると $t^3+1=d y^2$ を満たす $y\in\mathbb Q$ がある。素数 $p>3$ について次のように分ける。

- $v_p(t)<0$ なら極の位数は $-3v_p(t)$。$3v_p(t)=v_p(d)+2v_p(y)$ より $p\nmid d$ なら6の倍数、$p\mid d$ でも少なくとも3である。
- $v_p(t)\ge0$ で極になるのは $t^3$ が $0,8,-1$ のどれかに合同な場合だけである。Rubin–Silverberg の公式の分子は、これらの値ではそれぞれ $256,432^2,729$ の3乗で、いずれも単元。極の位数は順に $6v_p(t),6v_p(t^3-8),3v_p(1+t^3)$ となる。最後の場合も $p\nmid d$ なら6の倍数、$p\mid d$ なら少なくとも3である。

13での極の位数は $6+30n$。3での不足分を高々5、$d$ の各素因数での不足分を高々3と見積もっても、

$$
\frac{B}{\operatorname{rad}(B)^6}
\ \ge\ \frac{13^{30n}}{3^5\cdot474553^3}>1\qquad(n\ge1).
$$

これで、この一つの十分条件から直接解決できる可能性を除外できる。他の判定法や体積不等式自体が成立しないとは言えない。

[Family.family_surplus と Family.family_volume](https://github.com/boijaaa/Lean-Formalizations/blob/482c389f252b6f42fd97f3bd56fdf60e471456eb/EllipticPrimeWitness/FamilyVolume.lean#L153) は、既定の添字条件に加えて $D$ が所定の Profile を満たし、$D$ の $j$ 不変量が指定値であることを仮定する。正のシフトでは、一つの十分大きな素数が体積に必要な寄与を与える。全添字で初期Θデータの存在を Lean で構成したことや、[LANA の全称命題](https://github.com/lana-agents/iut/blob/main/README.md)・IUT III 系3.12一般の証明を意味しない。

## 6　調査の範囲と限界

公開論文、arXiv の本文検索、最近の公開原稿、GitHub、Lean の公開証明記録を対象にした。楕円可除列、除法多項式、原始素因子、重複度、完全冪、二変数斉次式、有限群のふるい、初期Θデータを分けて検索し、$474553$ や捻りの座標 $(37015134,225200549809)$、例の添字と素数の組も照合した。検索インデックスには未収録や更新遅れがあり、未公開の証明、異なる表現での先例、他の一般定理からの帰結をすべて排除することはできない。

公開した Lean 4.32.0 の証明ファイル3件を固定コミットおよび確認時の main と照合した。形式化を公開した時点の配布ファイル29件のハッシュと保存済みの依存公理報告44件を検査し、上記の剰余類の集計を実行した。今回の再調査では Lean の再ビルドや第三者の全証明の再検証は行っていない。44件は検査した宣言数である。

**要約**

> 固定した楕円曲線と非ねじれ点について、条件を満たすすべての倍点の添字で、13進付値に応じた大きさの下限と、極の位数が5の倍数でない条件を同時に満たす素数の存在を証明し、Lean で形式化した。一般の有限性定理が残す例外を法11と法191の計算で排除した。この例外のない形の第三者による先行証明は、調査した公開資料では確認できなかった。
