"""目隠し試験を、最初からやり直して確かめる。Lean 4.13.0 と Python 3 だけで動く。

  python3 check.py          固定したファイルの照合、40個の変種への質問、答えの文の検査(数分)
  python3 check.py random   無作為の10問を200回ずつ(約10分。C にして動かす)

どちらも、results.csv と違えば止まる。
"""
import csv, hashlib, os, random, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE + "/frozen")
sys.dont_write_bytecode = True
import questions as Q
Q.V13 = HERE + "/one_question.csv"
read = lambda p: open(os.path.join(HERE, p), encoding="utf-8").read()
ORIGINAL, ASK, KEY = read("frozen/pub/Original.lean"), read("frozen/pub/Ask.txt"), {r["name"]: r for r in csv.DictReader(open(HERE + "/key.csv", encoding="utf-8"))}
RESULTS = {r["name"]: r for r in csv.DictReader(open(HERE + "/results.csv", encoding="utf-8"))} if os.path.exists(HERE + "/results.csv") else {}
group = lambda name: name[1:4]
source = lambda name: ORIGINAL if name == "Original" else read(f"variants/{name}.lean")
TRUE = {"add": lambda b, n, x, y: (x + y) % b**n, "sub": lambda b, n, x, y: (x - y) % b**n, "mul": lambda b, j, n, x: x * j % b**n}

def lean(src, *args):
    with tempfile.TemporaryDirectory() as d:
        open(d + "/x.lean", "w", encoding="utf-8").write(src)
        r = subprocess.run(["lean", d + "/x.lean", *args], capture_output=True, text=True)
        return r.returncode, r.stdout
def frozen():
    for f in ("FIXED.sha256", "VERDICT.sha256"):
        for line in read("frozen/" + f).split("\n"):
            if line:
                h, p = line.split()
                assert hashlib.sha256(open(f"{HERE}/frozen/{p}", "rb").read()).hexdigest() == h, p + " が固定したときと違う"
def failed(name, g, qs):
    pairs = [Q.call[g](q) for q in qs]
    rc, out = lean(source(name) + "\n" + ASK + "\ndef main : IO Unit := do\n" + "".join(f"  IO.println ({e})\n" for e, _ in pairs) + "#eval main\n")
    assert rc == 0, name + out[:500]
    return [i for i, ((_, a), w) in enumerate(zip(pairs, out.split("\n")), 1) if a != w]
def counterexample(name):
    """答えだけが、ふつうの計算と違う問題を1つ探す"""
    g = group(name); rng = random.Random(name)
    first = [tuple(map(int, re.findall(r"\d+", KEY[name]["witness"])))]
    more = [q for s in range(3) for q in Q.rand_set(g, rng)] + Q.CHOSEN[g]
    for q in first + more:
        call = f"(Ask.{g} {' '.join(map(str, q))}).1"
        rc, _ = lean(source(name) + "\n" + ASK + f"\nset_option maxRecDepth 10000\ntheorem no : {call} ≠ {TRUE[g](*q)} := by decide\n")
        if rc == 0: return f"{call} ≠ {TRUE[g](*q)}"
def statement(name):
    """答えの文(何進でも、何桁でも、答えはふつうの計算と同じ)が、この変種で成り立つか"""
    bad = counterexample(name)
    if bad: return "成り立たない: " + bad
    spec = read("AllBases.lean").split("/-! ## 何進でも", 1)[1]
    _, out = lean(source(name) + "\n" + ASK + "\n/-! ## 何進でも" + spec)
    line = next(l for l in out.split("\n") if f"'{group(name)}_ok' depends" in l)
    assert "sorryAx" not in line, name
    return "証明できる"
def one(name):
    g = group(name); L = Q.one_long()
    r = {"name": name, "broken": KEY[name]["broken"], "kind": KEY[name]["kind"],
         "questions_failed": " ".join(map(str, failed(name, g, Q.CHOSEN[g]))),
         "one_question_failed": "なし" if g not in L else " ".join(map(str, failed(name, g, L[g]))), "statement": ""}
    if r["broken"] == "1" and g != "row": r["statement"] = statement(name)
    return r

MAIN = '''
def ans (g : String) (q : List Nat) : String :=
  match g, q with
  | "add", [b,n,x,y] => toString (Ask.add b n x y)
  | "sub", [b,n,x,y] => toString (Ask.sub b n x y)
  | "mul", [b,j,n,x] => toString (Ask.mul b j n x)
  | "row", [R,t,w] => "/".intercalate ((List.range (t+1)).map fun s => Ask.row R s w)
  | _, _ => "?"
def main (a : List String) : IO Unit := do
  for l in ← IO.FS.lines a[1]! do
    IO.println (ans a[0]! ((l.splitOn " ").map String.toNat!))
'''
def ten(g, rng):
    """10進の8桁だけを無作為に。これは答え合わせの後で足した"""
    out = []
    for _ in range(10):
        x, y = rng.randrange(10**8), rng.randrange(10**8)
        out.append({"add": (10, 8, x, y), "sub": (10, 8, max(x, y), min(x, y)), "mul": (10, rng.randrange(1, 10), 9, x)}[g])
    return out
def baseline(name):
    """無作為の10問を200回。崩せた回の番号を返す(前半が選んだ10問と同じ大きさ、後半が10進だけ)"""
    g = group(name)
    qs = [q for s in range(200) for q in Q.rand_set(g, random.Random(f"{g}-{s}"))]
    if g != "row": qs += [q for s in range(200) for q in ten(g, random.Random(f"ten-{g}-{s}"))]
    with tempfile.TemporaryDirectory() as d:
        open(d + "/x.lean", "w", encoding="utf-8").write(source(name) + "\n" + ASK + MAIN)
        open(d + "/q.txt", "w").write("\n".join(" ".join(map(str, q)) for q in qs) + "\n")
        subprocess.run(["lean", "-c", "x.c", "x.lean"], cwd=d, check=True, capture_output=True)
        subprocess.run(["leanc", "-O3", "-o", d + "/x", d + "/x.c"], check=True, capture_output=True)
        out = subprocess.run([d + "/x", g, d + "/q.txt"], check=True, capture_output=True, text=True).stdout.split("\n")
    bad = {i // 10 for i, q in enumerate(qs) if out[i] != Q.call[g](q)[1]}
    return name, {s for s in bad if s < 200}, {s - 200 for s in bad if s >= 200}

if __name__ == "__main__":
    frozen(); print("固定したファイルは、固定したときのまま")
    if sys.argv[1:] == ["random"]:
        with ThreadPoolExecutor(os.cpu_count()) as ex: R = {n: (a, b) for n, a, b in ex.map(baseline, KEY)}
        broken = [n for n in KEY if KEY[n]["broken"] == "1"]
        assert not any(a or b for n, (a, b) in R.items() if n not in broken), "同じ意味のはずの変種が違う答えを出した"
        tot = [sum(s in R[n][0] for n in broken) for s in range(200)]
        t10 = [sum(s in R[n][1] for n in broken) for s in range(200)]
        print(f"同じ大きさの無作為な問題: 平均 {sum(tot)/200:.2f} 最小 {min(tot)} 最大 {max(tot)} / {len(broken)}、18個見つけた回 {sum(x >= 18 for x in tot)} / 200")
        print(f"10進の8桁だけ(計算の18個のうち): 平均 {sum(t10)/200:.2f}")
        with open(HERE + "/random.csv", "w", encoding="utf-8", newline="") as f:
            w = csv.writer(f, lineterminator="\n"); w.writerow(["name", "same_size_rate", "base_ten_only_rate"])
            for n in broken: w.writerow([n, f"{len(R[n][0])/200:.3f}", "" if group(n) == "row" else f"{len(R[n][1])/200:.3f}"])
        sys.exit()
    assert not any(failed("Original", g, Q.CHOSEN[g] + Q.one_long().get(g, [])) for g in Q.CHOSEN); print("元の定義は、全部の質問に正しく答える")
    rc, out = lean(read("AllBases.lean")); assert rc == 0 and "sorryAx" not in out; print("元の定義では、答えの文が証明できる")
    with ThreadPoolExecutor(os.cpu_count()) as ex: rows = list(ex.map(one, KEY))
    V = {r["name"]: r for r in csv.DictReader(open(HERE + "/frozen/verdict.csv", encoding="utf-8"))}
    assert all(V[r["name"]]["questions_failed"] == r["questions_failed"] for r in rows), "固定した判定と違う"
    if RESULTS: assert all(RESULTS[r["name"]] == r for r in rows), "results.csv と違う"
    else:
        with open(HERE + "/results.csv", "w", encoding="utf-8", newline="") as f:
            w = csv.DictWriter(f, rows[0].keys(), lineterminator="\n"); w.writeheader(); w.writerows(rows)
    B = [r for r in rows if r["broken"] == "1"]; C = [r for r in B if group(r["name"]) != "row"]
    print("間違いのある変種", len(B), "質問で崩れた", sum(r["questions_failed"] != "" for r in B))
    print("意味が同じ変種", len(rows) - len(B), "間違って崩した", sum(r["questions_failed"] != "" for r in rows if r["broken"] == "0"))
    print("計算の変種", len(C), "質問", sum(r["questions_failed"] != "" for r in C), "v0.13 の1問", sum(r["one_question_failed"] != "" for r in C), "答えの文", sum(r["statement"] != "証明できる" for r in C))
