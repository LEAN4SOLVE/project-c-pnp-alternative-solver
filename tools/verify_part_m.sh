#!/usr/bin/env bash
# Run from a checkout with the pinned Mathlib installed and rustc on PATH.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
src="$root/ledger/part-m"
out=$(mktemp -d)
trap 'rm -r "$out"' EXIT
cd "$root/lean"
lake build ProjectC
base_path=$(lake env printenv LEAN_PATH)
compiler=$(lake env which lean)
export LEAN_PATH="$out:$base_path"
"$compiler" -R "$root/ledger/part-l" -o "$out/Sonnet_PartL.olean" "$root/ledger/part-l/Sonnet_PartL.lean"
for module in PartM CapacityOpt Recognize Port RareRows SwitchCount ProjectJoin; do
    "$compiler" -R "$src" -o "$out/$module.olean" "$src/$module.lean"
done
"$compiler" -R "$src" "$src/Audit.lean"
rustc --edition 2021 -O "$src/experiment.rs" -o "$out/experiment"
rustc --edition 2021 -O "$src/capacity.rs" -o "$out/capacity"
"$out/experiment" check
"$out/experiment" switch
"$out/experiment" bip 12 0 strict
"$out/capacity"
"$out/capacity" "$src/separator.cnf" > "$out/spectrum.tsv"
diff -u "$src/results/spectrum.tsv" "$out/spectrum.tsv"
python3 -B "$src/check_witness.py"
python3 -B "$src/check_mixed.py"
if [[ "${1:-}" == --random ]]; then
    for n in 16 24 32 48 60; do
        if (( n <= 32 )); then mode=random; count=24; else mode=fast; count=12; fi
        "$out/experiment" "$mode" "$n" 0 "$count" >> "$out/random.tsv"
    done
    diff -u <(tail -n +2 "$src/results/random.tsv") "$out/random.tsv"
fi
