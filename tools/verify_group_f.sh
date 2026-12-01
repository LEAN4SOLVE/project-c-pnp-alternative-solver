#!/usr/bin/env bash
# Rebuild the canonical project and check the companion modules against its exact olean.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
src="$root/ledger/group-f"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cd "$root/lean"
lake build ProjectC
base_path=$(lake env printenv LEAN_PATH)
compiler=$(lake env which lean)
export LEAN_PATH="$out:$base_path"
for module in Sonnet_PartK Sonnet_PartK2; do
  "$compiler" -R "$root/ledger/part-k" -o "$out/$module.olean" "$root/ledger/part-k/$module.lean"
done
for module in GateLift RadiusLift PairComplete RandomOverlap WeightedStar SelfCentre SupportClosure Join; do
  "$compiler" -R "$src" -o "$out/$module.olean" "$src/$module.lean"
done
"$compiler" -R "$src" "$src/Audit.lean"
python3 -I "$root/tools/check_group_f.py"
python3 -I "$root/tools/extract_asi.py" --check
python3 -I "$root/tools/check_asi_matches.py" --check
