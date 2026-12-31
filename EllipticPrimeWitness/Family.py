#!/usr/bin/env python3
"""Family.md の有限計算を検証します。Python 3.8 以上、標準ライブラリのみ。"""

from functools import lru_cache
from math import gcd


D = 78**3 + 1
N = 13**2
DEGREE = (N**2 - 1) // 2


def check(condition, *details):
    if not condition:
        raise ArithmeticError(details)


def add(P, Q, p):
    """Y² = X³ + D³ 上の群演算。無限遠点を None で表します。"""
    if P is None:
        return Q
    if Q is None:
        return P
    x, y = P
    u, v = Q
    if x == u:
        if (y + v) % p == 0:
            return None
        check(y == v and y != 0, P, Q, p)
        slope = (3 * x**2 * pow(2 * y, -1, p)) % p
    else:
        slope = ((v - y) * pow(u - x, -1, p)) % p
    a = (slope**2 - x - u) % p
    b = (slope * (x - a) - y) % p
    check((b**2 - a**3 - D**3) % p == 0, p, P, Q)
    return a, b


def orbit(p, order):
    """P に対応する (78D, D²) の全倍点を求め、位数を確認します。"""
    check(all(p % i for i in range(2, p)), p)
    check(gcd(6 * D, p) == 1, D, p)
    R = (78 * D % p, D**2 % p)
    points = [None]
    for _ in range(order):
        points.append(add(points[-1], R, p))
    check(points[-1] is None and len(set(points)) == order, p, points)
    return points[:-1]


def division(x, y, B, p):
    """y² = x³+B の標準の除法多項式を与えられた点で評価します。"""
    check((y**2 - x**3 - B) % p == 0 and (2 * y) % p, x, y, p)
    base = (0, 1, 2 * y, 3 * x**4 + 12 * B * x,
            4 * y * (x**6 + 20 * B * x**3 - 8 * B**2))

    @lru_cache(None)
    def f(i):
        if i < 5:
            return base[i] % p
        k = i // 2
        if i % 2:
            return (f(k + 2) * f(k)**3 - f(k - 1) * f(k + 1)**3) % p
        return (pow(2 * y, -1, p) * f(k)
                * (f(k + 2) * f(k - 1)**2 - f(k - 2) * f(k + 1)**2)) % p

    return f


def odd_psi_169(t, p):
    """s²=t³+1 上で ψ_i を、偶数 i のときのみ 2s で割って評価します。"""
    fourth = (4 * (t**3 + 1))**2 % p
    base = (0, 1, 1, 3 * t**4 + 12 * t, 2 * (t**6 + 20 * t**3 - 8))

    @lru_cache(None)
    def g(i):
        if i < 5:
            return base[i] % p
        k = i // 2
        if i % 2:
            left = g(k + 2) * g(k)**3
            right = g(k - 1) * g(k + 1)**3
            return ((left - fourth * right) if k % 2 else (fourth * left - right)) % p
        return (g(k) * (g(k + 2) * g(k - 1)**2 - g(k - 2) * g(k + 1)**2)) % p

    return g(N)


def residues(p, order, expected):
    points = orbit(p, order)
    rows = {}
    for j in range(order):
        # 6 と互いに素な整数の取り得る全剰余類
        if gcd(j, gcd(6, order)) != 1:
            continue
        x, y = points[j]
        t = x * pow(D, -1, p) % p
        value = odd_psi_169(t, p)
        f = division(x, y, D**3, p)
        check(value != 0 and f(N) == value * pow(D, DEGREE, p) % p, p, j)
        xn = (x - f(N - 1) * f(N + 1) * pow(f(N)**2, -1, p)) % p
        check(xn == points[(N * j) % order][0], p, j, xn)
        row = (t, value, pow(value, (p - 1) // 5, p))
        k = min(j, order - j)
        check(rows.setdefault(k, row) == row, p, j, row)
    check(rows == expected, p, rows)
    print(f"p = {p}, ord(P) = {order}, (±j, t, ψ169, ψ169^((p-1)/5))")
    for j, row in rows.items():
        print(j, *row)
    return {row[2] for row in rows.values()}


def main():
    check(D == 474553 and DEGREE == 14280 and DEGREE % 5 == 0)
    for p in (3, 13):
        a = division(0, 1, 1, p)(N)
        check(a != 0 and a == odd_psi_169(0, p), p, a)
        print(f"ψ169(0) = {a} (mod {p})")
    a = residues(11, 6, {1: (1, 1, 1)})
    b = residues(191, 32, {
        1: (78, 130, 39), 3: (89, 40, 184), 5: (26, 143, 184),
        7: (71, 133, 184), 9: (7, 108, 39), 11: (84, 85, 109),
        13: (120, 39, 109), 15: (103, 116, 39),
    })
    allowed = {i for i in range(5) if pow(2, 2 * i, 11) in a}
    check(allowed == {0} and 1 not in b, a, b)
    print("OK. No fifth-power class supported only at 2 passes both tests.")


if __name__ == "__main__":
    main()
