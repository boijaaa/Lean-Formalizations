"""よくある書き間違いを定義に入れて、9問のどれで崩れるかを数える。書き間違いも質問も Claude が作った(目隠しではない)。"""
import csv
from math import pi, sqrt, isclose, prod
# (名前, 質問の番号, ガンマ [(λ, μ)], Q, 知られている次数, 知られている導手)
DATA = [("ゼータ", (1, 2), [(.5, 0)], sqrt(1/pi), 1, 1), ("1−1/3+1/5−…", (3, 3), [(.5, .5)], sqrt(4/pi), 1, 4),
        ("Δ", (4, 4), [(1, 5.5)], 1/(2*pi), 2, 1), ("ゼータの別の書き方", (5, 5), [(.25, 0), (.25, .5)], sqrt(2/pi), 1, 1)]
deg = lambda g: 2*sum(l for l, _ in g)
con = lambda g, Q: (2*pi)**deg(g) * Q**2 * prod(l**(2*l) for l, _ in g)
DEG = {"2倍を忘れる": lambda g: sum(l for l, _ in g), "ガンマの個数を数える": lambda g: len(g), "λとμを取り違える": lambda g: 2*sum(m for _, m in g)}
CON = {"2πをπと書く": lambda g, Q: pi**deg(g)*Q**2*prod(l**(2*l) for l, _ in g), "Qの2乗を忘れる": lambda g, Q: (2*pi)**deg(g)*Q*prod(l**(2*l) for l, _ in g),
       "λ^2λ を λ^λ と書く": lambda g, Q: (2*pi)**deg(g)*Q**2*prod(l**l for l, _ in g), "λの積を忘れる": lambda g, Q: (2*pi)**deg(g)*Q**2,
       "(2π)^次数 を 2π と書く": lambda g, Q: 2*pi*Q**2*prod(l**(2*l) for l, _ in g), "λ^2λ を λ^2 と書く": lambda g, Q: (2*pi)**deg(g)*Q**2*prod(l**2 for l, _ in g),
       "λ^2λ を λ^−2λ と書く": lambda g, Q: (2*pi)**deg(g)*Q**2*prod(l**(-2*l) for l, _ in g), "λ^2λ を (2λ)^2λ と書く": lambda g, Q: (2*pi)**deg(g)*Q**2*prod((2*l)**(2*l) for l, _ in g)}
# 「リーマン予想」の書き間違い。崩れる理由は、知られている事実で書く
RH = [("例外(当たり前の零点)を忘れる", [6, 8], "ζ(−2)=0 なので、必ず偽になる。Lean で証明した(without_exception)"),
      ("例外の符号を逆にする", [6], "許されるのが 0、2、4、… になり、ζ(−2)=0 で偽になる"),
      ("例外から s=0 を外す", [8], "ゼータでは気づけない。ζ(0)=−1/2 で、0 に零点がないから。5で割った余りのL関数は s=0 で0になるので、偽になる"),
      ("例外の n を整数全部にする", [7], "ゼータでは気づけない。μ=0.7 なら s=0.6 が許され、まん中の帯に言い逃れの場所ができる"),
      ("1/2 を 1 と書く", [6], "ゼータの最初の零点 1/2+14.13…i で偽になる"),
      ("続きを作る前の足し算の式を使う", [6], "Lean では、収束しない足し算の値は0と決められている。まん中の帯が全部「零点」になり、偽になる")]
if __name__ == "__main__":
    for name, _, g, Q, d, c in DATA: assert isclose(deg(g), d) and isclose(con(g, Q), c), name
    rows = []
    for kind, T, i, f in [("次数", DEG, 0, lambda t, g, Q, d, c: isclose(t(g), d)), ("導手", CON, 1, lambda t, g, Q, d, c: isclose(t(g, Q), c))]:
        for n, t in T.items(): rows.append((kind, n, sorted({q[i] for _, q, g, Q, d, c in DATA if not f(t, g, Q, d, c)}), ""))
    rows += [("リーマン予想", n, q, why) for n, q, why in RH]
    chi = {1: 1, 2: -1, 3: -1, 4: 1}
    assert sum(chi[a]*a for a in chi) == 0   # L(0,χ) = −(1−2−3+4)/5 = 0
    with open("typos.csv", "w", encoding="utf-8", newline="") as h:
        w = csv.writer(h, lineterminator="\n"); w.writerow(["定義", "書き間違い", "崩れる質問", "理由"])
        for r in rows: w.writerow([r[0], r[1], " ".join(map(str, r[2])), r[3]]); print(r)
    print(len(rows), "個のうち崩れた", sum(bool(r[2]) for r in rows), " 質問1、2、6(ゼータだけ)で崩れた", sum(bool({1, 2, 6} & set(r[2])) for r in rows))
