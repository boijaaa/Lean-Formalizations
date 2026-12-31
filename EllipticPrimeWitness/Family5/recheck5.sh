#!/usr/bin/env bash
# From the pinned LANA project: lake env bash /path/to/Family5/recheck5.sh all
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-all}" in
 core) base=(Family); extra=(); opts=(--core) ;;
 all) base=(Family PoleLedger ThetaShift ThetaVolume FamilyVolume); extra=(LevelVolume Family5); opts=() ;;
 *) echo "Usage: bash recheck5.sh [all|core]" >&2; exit 2 ;;
esac
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:${LEAN_PATH:-}"
lean --version
compile() {
  echo "Checking $1"
  lean -o "$build/$1.olean" "$1.lean" 2>&1 | tee "$build/$1.log"
  if grep -Eq 'sorryAx|declaration uses .sorry.|Lean.ofReduceBool|Lean.trustCompiler' "$build/$1.log"; then
    echo "Unexpected dependency in $1" >&2
    exit 1
  fi
  echo 0 > "$build/$1.status"
}
(cd ..; for name in "${base[@]}"; do compile "$name"; done)
for name in Layer Balance Obstruction Chain OddPoles Filter Sets "${extra[@]}"; do
  compile "$name"
done
python3 -B audit5.py --logs "$build" "${opts[@]}"
