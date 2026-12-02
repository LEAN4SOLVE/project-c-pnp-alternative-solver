#!/usr/bin/env bash
# Prerequisites: pinned Lean and Mathlib cached in lean/, rustc and Python 3.
set -euo pipefail
packet=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$packet/../.." && pwd)
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out"
for dep in "$repo"/lean/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$dep"
done
lean --version
rustc --version
# Reproduce the committed certificate in scratch and compare it byte for byte.
cp "$packet"/{certificate.py,latin.lrat} "$out/"
python3 "$out/certificate.py"
cmp "$out/D13Pin.lean" "$packet/D13Pin.lean"
(cd "$repo/ledger/group-g" && lean -o "$out/SparseSigns.olean" SparseSigns.lean)
cd "$packet"
for module in D13Bounds D13Endpoint D13Pin D13Reduction D13Incidence D13EndToEnd D13NAE D13Score; do
  lean -o "$out/$module.olean" "$module.lean"
done
lean D13Audit.lean
for harness in score replay; do
  rustc --edition=2021 -O -C overflow-checks=yes "$harness.rs" -o "$out/$harness"
  "$out/$harness"
done
rustc --edition=2021 -O "$repo/rust/rs190/main.rs" -o "$out/rs190"
"$out/rs190" >"$out/rs190.out"
cmp "$out/rs190.out" "$repo/preserved/fable-build-2026-12-01c/rs190.out"
echo "rs190 matched the original receipt byte for byte."
