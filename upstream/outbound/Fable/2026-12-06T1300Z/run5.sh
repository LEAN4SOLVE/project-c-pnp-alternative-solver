#!/usr/bin/env bash
# 4-module gate: BaseLo -> BaseHi -> TailA -> TailB.  Fable 2026-12-06.
# Required because a single-module prefix was OOM-killed twice (rc=137) on this 8 GB container.
# BOTH Base modules must print AXIOM AUDIT PASSED; their counts sum to the monolith's count.
export PATH="$HOME/.elan/bin:$PATH"
R=/home/claude/lean/projc
cd "$R" || exit 1
TC=$(tr -d ' \n' < lean-toolchain | sed 's|/|--|; s|:|---|')
PIN="$HOME/.elan/toolchains/$TC/bin/lean"
[ -f .lake/lean_path.cache ] || lake env printenv LEAN_PATH 2>/dev/null | tail -1 > .lake/lean_path.cache
LP=$(cat .lake/lean_path.cache)
OUT=.lake/build/lib/lean
mkdir -p "$OUT"
bash /home/claude/001/tools/container/prewarm.sh 2>/dev/null || true
FAIL=0; AUDITS=0
for m in BaseLo BaseHi TailA TailB; do
  echo "=== PASS $m  $(date -u +%H:%M:%S)"
  S=$(date +%s)
  # -j2 = core count.  NEVER lower: at -j1 the monolith OOM-died where -j2 completed.
  LEAN_PATH="$LP" "$PIN" -j2 -o "$OUT/$m.olean" -i "$OUT/$m.ilean" "$m.lean" > /tmp/$m.out 2>&1
  R0=$?
  E=$(date +%s)
  if [ $R0 -eq 0 ]; then
    echo "=== PASS $m done rc=0 in $((E-S))s  $(date -u +%H:%M:%S)"
    grep "AXIOM AUDIT PASSED" /tmp/$m.out && AUDITS=$((AUDITS+1))
  else
    echo "!!! PASS $m FAILED rc=$R0 in $((E-S))s$( [ $R0 -eq 137 ] && echo ' (OOM-killed)')"
    grep -v "deprecated\|^Hint\|^$\|linter\|Note:" /tmp/$m.out | head -15
    FAIL=1; break
  fi
done
echo "=== audits passed: $AUDITS (need 2)"
if [ $FAIL -eq 0 ] && [ $AUDITS -eq 2 ]; then echo "=== 4-module gate GREEN"; else echo "=== 4-module gate NOT GREEN"; exit 1; fi
