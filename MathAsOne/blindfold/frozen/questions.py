"""探す役の質問と、正しい答え。変種に聞く前に固定する。正しい答えは、Leanを使わず、ふつうの足し算・引き算・かけ算と、言葉で書いた色の規則から出す。"""
import csv, json, random, sys
V13 = "/home/claude/boijaaa/epistemic-exoskeleton/experiments/v13_carry_the_one/results/examples.csv"

ADD = [  # b, n, x, y
 (10, 3, 55, 55),               # 5+5 ちょうど10、次は 5+5+1
 (10, 4, 999, 1),               # くり上がりが続く
 (10, 8, 45362718, 54637281),   # 全部の桁が9。くり上がらない
 (10, 8, 45362718, 54637282),   # 全部の桁が9。右端だけで、最後までくり上がる
 (10, 8, 98765432, 98765432),   # 同じ数どうし
 (10, 8, 90807060, 1928374),    # 0が多い。上下の大きさが違う
 (10, 8, 13579024, 97531908),
 (60, 3, 1*3600+45*60+30, 2*3600+50*60+45),  # 1時間45分30秒 + 2時間50分45秒
 (12, 4, 11*1728+5*144+6*12+7, 6*144+5*12+5),# ダース
 (2, 8, 0b01011011, 0b00110110),
]
SUB = [
 (10, 3, 402, 87),
 (10, 5, 10000, 1),             # 借りが続く
 (10, 4, 5555, 5555),           # 同じ数
 (10, 8, 53535353, 35353535),
 (10, 8, 80706050, 9182736),
 (10, 8, 98765432, 12345678),
 (10, 8, 44444440, 24444441),   # 同じ数字の桁で、借りがある
 (60, 3, 3*3600, 45*60+30),     # 3時間 − 45分30秒
 (12, 4, 5*1728+3*12, 11*144+3*12+4),
 (2, 8, 0b11010010, 0b01101101),
]
MUL = [  # b, j, n, x
 (10, 7, 4, 89),
 (10, 9, 9, 12345679),          # 111111111
 (10, 5, 9, 86420248),          # ちょうど10の倍数
 (10, 2, 9, 95040516),
 (10, 3, 9, 73469218),
 (10, 8, 9, 50607925),
 (10, 6, 9, 98435170),
 (60, 45, 3, 1*3600+20*60+4),   # 1時間20分4秒 の45倍
 (12, 4, 5, 11*1728+3*144+9*12+6),
 (2, 1, 8, 0b10110100),
]
ROW = [  # R, t, w  0段目からt段目まで全部かく
 (30, 6, 8), (110, 8, 9), (90, 8, 9), (73, 6, 8), (45, 6, 8),
 (1, 4, 6), (184, 5, 7), (150, 6, 8), (135, 5, 7), (250, 12, 14),
]

def add(b, n, x, y):
    return (x + y) % b**n, [x % b**i + y % b**i >= b**i for i in range(1, n+1)]
def sub(b, n, x, y):
    return (x - y) % b**n, [x % b**i < y % b**i for i in range(1, n+1)]
def mul(b, j, n, x):
    return (x * j) % b**n, [(x % b**i) * j // b**i for i in range(1, n+1)]
NAMES = ["白白白","白白黒","白黒白","白黒黒","黒白白","黒白黒","黒黒白","黒黒黒"]
def rows(R, t, w):
    table = {k: R // 2**i % 2 == 1 for i, k in enumerate(NAMES)}
    half = w + 2*t + 3
    line, out = ["黒" if i == half else "白" for i in range(2*half+1)], []
    for s in range(t+1):
        out.append("".join("#" if c == "黒" else "." for c in line[half-w:half+w+1]))
        line = [line[0]] + ["黒" if table[line[i-1]+line[i]+line[i+1]] else "白" for i in range(1, 2*half)] + [line[-1]]
        # 端は、となりの続きの色で埋める(窓の中には届かない)
        line[0], line[-1] = line[1], line[-2]
    return out

L = lambda v: str(v).lower() if isinstance(v, bool) else str(v)
fmt = lambda a: f"({a[0]}, [{', '.join(map(L, a[1]))}])"
call = {
 "add": lambda q: (f"toString (Ask.add {' '.join(map(str,q))})", fmt(add(*q))),
 "sub": lambda q: (f"toString (Ask.sub {' '.join(map(str,q))})", fmt(sub(*q))),
 "mul": lambda q: (f"toString (Ask.mul {' '.join(map(str,q))})", fmt(mul(*q))),
 "row": lambda q: (f"\"/\".intercalate ((List.range {q[1]+1}).map fun t => Ask.row {q[0]} t {q[2]})", "/".join(rows(*q))),
}
CHOSEN = {"add": ADD, "sub": SUB, "mul": MUL, "row": ROW}

def rand_set(group, rng):
    """大きさ(何進か、何桁か、何段か)は選んだ10問と同じで、数や規則だけを無作為に選ぶ"""
    out = []
    for q in CHOSEN[group]:
        if group == "add": b, n, *_ = q; out.append((b, n, rng.randrange(b**n), rng.randrange(b**n)))
        if group == "sub":
            b, n, *_ = q; x, y = rng.randrange(b**n), rng.randrange(b**n); out.append((b, n, max(x,y), min(x,y)))
        if group == "mul": b, j, n, _ = q; out.append((b, rng.randrange(1, b), n, rng.randrange(b**n)))
        if group == "row": out.append((rng.randrange(256), q[1], q[2]))
    return out

def one_long():
    """hoho の v0.13 の1問。10進、途中式つき。足し算は200桁、×2から×9は 10j 桁。
    引き算は、足し算の200桁の上の数字を 9−a に変えたもの(借りる場面が、くり上がる場面と1対1に合う)"""
    out = {"add": [], "sub": [], "mul": []}
    for r in csv.DictReader(open(V13, encoding="utf-8")):
        if r["base"] != "10" or r["shown"] != "working": continue
        n, x, y = int(r["digits"]), int(r["first"]), int(r["second"])
        if r["method"] == "addition":
            out["add"].append((10, n, x, y)); out["sub"].append((10, n, 10**n - 1 - x, y))
        else:
            j, x = (x, y) if x < 10 else (y, x)
            out["mul"].append((10, j, n, x))
    return out

if __name__ == "__main__":
    for g in CHOSEN:
        print("==", g)
        for i, q in enumerate(CHOSEN[g], 1): print(i, q, "->", call[g](q)[1])
    print("one_long:", {g: [q[:3] if g=="mul" else q[:2] for q in v] for g, v in one_long().items()})
