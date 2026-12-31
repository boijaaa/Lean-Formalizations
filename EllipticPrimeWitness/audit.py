"""Check saved artifacts and #print axioms reports. For a fresh build use recheck.sh."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def check(ok, why):
    if not ok:
        raise SystemExit(why)

def check_lean(name, logs):
    src = (ROOT / (name + ".lean")).read_text(encoding="utf-8")
    checks = re.findall(r"^#print axioms (\S+)", src, re.M)
    checks = {s if s.startswith("Family.") else "Family." + s for s in checks}
    targets = ({"Family.family_explicit", "Family.point_coordinates", "Family.progression",
                "Family.sample", "Family.rawA_units", "Family.odd_prime_raw"} if name == "Family"
               else {"Family.family_surplus", "Family.family_volume"})
    if name == "FamilyDetails":
        targets = {"Family.atC_polynomial","Family.signed_power_at_C","Family.raw_chain"}
    check(targets <= checks, f"{name}: missing target report in source")
    check(not re.search(r"\b(sorry|admit|native_decide|axiom|sorryAx|unsafe)\b", src),
          f"{name}: unexpected token in new source")
    txt = (logs / (name + ".log")).read_text(encoding="utf-8")
    check(not re.search(r"error[:(]|sorryAx|declaration uses .sorry.", txt), name + ": build failure")
    found = {}
    for decl, raw in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", txt):
        deps = {w.strip() for w in raw.split(",") if w.strip()}
        check(deps <= ALLOWED, f"{decl}: unexpected dependencies {deps - ALLOWED}")
        found[decl] = deps
    for decl in re.findall(r"'([^']+)' does not depend on any axioms", txt):
        found[decl] = set()
    check(checks <= set(found), f"{name}: missing {checks - set(found)}")
    print(f"{name}: {len(checks)} requested axiom reports checked")

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--logs", type=Path)
    opt = p.parse_args()
    logs = opt.logs or ROOT / "logs"
    if opt.logs is None:
        rows = (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
        for row in rows:
            expected, name = row.split("  ", 1)
            check(sha256((ROOT / name).read_bytes()).hexdigest() == expected, "Hash mismatch: " + name)
        print(f"{len(rows)} file digests checked")
    modules = ["Family", "FamilyDetails"]
    if opt.logs is None or (logs / "FamilyVolume.log").exists():
        modules.append("FamilyVolume")
    for mod in modules:
        if opt.logs is None:
            check((logs / (mod + ".status")).read_text().strip() == "0", mod + ": nonzero status")
        check_lean(mod, logs)
