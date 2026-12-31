#!/usr/bin/env bash
# See README.md. The caller supplies the mathlib or LANA Lake environment.
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-all}" in
  mathlib|core) modules=(Family FamilyDetails) ;;
  all) modules=(Family FamilyDetails PoleLedger ThetaShift ThetaVolume FamilyVolume) ;;
  *) echo "Usage: bash recheck.sh [mathlib|core|all]" >&2; exit 2 ;;
esac
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:${LEAN_PATH:-}"
lean --version
if [[ "${1:-all}" == "mathlib" ]]; then
  mkdir -p "$work/Iut/Torsion"
  for mod in Identities EDS Count; do
    (cd standalone; lean -o "$work/Iut/Torsion/$mod.olean" "Iut/Torsion/$mod.lean")
  done
fi
for mod in "${modules[@]}"; do
  echo "Checking $mod"
  lean -o "$work/$mod.olean" "$mod.lean" 2>&1 | tee "$work/$mod.log"
  if grep -Eq 'sorryAx|declaration uses .sorry.|Lean.ofReduceBool|Lean.trustCompiler' "$work/$mod.log"; then
    echo "Unexpected dependency in $mod" >&2; exit 1
  fi
done
python3 -B audit.py --logs "$work"
