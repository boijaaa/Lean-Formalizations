"""変種に質問する。使い方: judge.py ask 名前 ... / 名前が Original なら元の定義に聞く"""
import os, subprocess, sys, tempfile, json
from questions import CHOSEN, call, one_long
HERE = os.path.dirname(os.path.abspath(__file__))
ASK = open(HERE + "/pub/Ask.txt", encoding="utf-8").read()
def ask(module, exprs):
    src = f"import {module}\n{ASK}\nset_option maxRecDepth 100000\n" + "def main : IO Unit := do\n" + "".join(f"  IO.println ({e})\n" for e in exprs) + "#eval main\n"
    with tempfile.TemporaryDirectory() as d:
        p = d + "/q.lean"; open(p, "w", encoding="utf-8").write(src)
        r = subprocess.run(["lean", p], capture_output=True, text=True, env={**os.environ, "LEAN_PATH": HERE + "/pub/variants:" + HERE + "/orig"}, timeout=1800)
    if r.returncode or "error" in r.stdout: raise SystemExit(module + ": " + r.stdout[:800] + r.stderr[:800])
    return r.stdout.split("\n")[:len(exprs)]
def group(name): return "".join(c for c in name[1:] if c.isalpha())
def judge(name, g, qs):
    pairs = [call[g](q) for q in qs]
    got = ask(name, [e for e, _ in pairs])
    return [(i, a, w) for i, ((_, a), w) in enumerate(zip(pairs, got), 1) if a != w]
if __name__ == "__main__":
    L1 = one_long()
    for name in sys.argv[1:]:
        for g in ([group(name)] if name != "Original" else list(CHOSEN)):
            bad = judge(name, g, CHOSEN[g])
            long = judge(name, g, L1[g]) if g in L1 else None
            print(json.dumps({"name": name, "group": g, "chosen_bad": bad, "long_bad": None if long is None else [b[0] for b in long]}, ensure_ascii=False), flush=True)
