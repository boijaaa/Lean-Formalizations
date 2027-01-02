#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/Iut/Torsion"
export LEAN_PATH="$tmp:${LEAN_PATH:-}"
lean --version
for m in Iut/Torsion/Identities Iut/Torsion/EDS Iut/Torsion/Count Family Layer Balance Chain Forms Parity Separate Equivalent OneLevel Minimal23 Exact58193 CountPairs Witness Range NoCutoff Pass Level686947 Adaptive Coverage Numeric FinalDual; do
  echo "Checking $m"
  lean -j2 -o "$tmp/$m.olean" "$m.lean" 2>&1 | tee "$tmp/$m.log"
  if grep -Eq 'sorryAx|declaration uses .sorry.|Lean.ofReduceBool|Lean.trustCompiler' "$tmp/$m.log"; then
    echo "Unexpected dependency in $m" >&2; exit 1
  fi
done
echo "All modules checked."
