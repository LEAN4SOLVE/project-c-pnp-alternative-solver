#!/usr/bin/env bash
# projc fast fragment check — Fable 2026-12-06.
# MEASURED 11.0x: §229 fragment 22.76 s without the snapshot, 2.06 s with it.
# SAFETY VERIFIED: --incr-load correctly rejects a false theorem (rc=1) and a wrong-statement
# reuse (rc=1), so it elaborates and checks content; it does not skip it.
# HARD RULE: exactly ONE Lean process at a time. Two concurrent runs were OOM-killed (rc=137)
# on this 8023 MB box; peak RSS of a single check is 5439 MB.
set -u
PROJ=/home/claude/lean/projc
SNAP=/home/claude/basehi.snap
STAMP=/home/claude/basehi.snap.key
export PATH="$HOME/.elan/bin:$PATH"
cd "$PROJ" || exit 1
TC=$(tr -d ' \n' < lean-toolchain | sed 's|/|--|; s|:|---|')
PIN="$HOME/.elan/toolchains/$TC/bin/lean"
[ -x "$PIN" ] || { echo "pinned toolchain missing: $PIN"; exit 1; }
[ -f .lake/lean_path.cache ] || lake env printenv LEAN_PATH 2>/dev/null | tail -1 > .lake/lean_path.cache
LP=$(cat .lake/lean_path.cache)

# regenerate the snapshot iff Base.lean changed
# KEY = the module the fragments import, its olean hash, AND the gate's option string.
# Three traps this fixes, all paid for: a snapshot built from a DIFFERENT module makes
# Lean load both and OOM; --incr-load silently DROPS load-time -D options, so a snapshot
# must bake in exactly the options the gate uses (Claude R46); and the snapshot has a
# companion .deps file whose absence makes a must-fail check print nothing and look like
# a pass.
GATE_OPTS=""   # run5.sh passes no -D options; change BOTH if that ever changes
CUR=$(printf "%s|%s|%s" BaseHi "$(sha256sum .lake/build/lib/lean/BaseHi.olean 2>/dev/null|cut -d' ' -f1)" "$GATE_OPTS")
OLD=$(cat "$STAMP" 2>/dev/null || echo none)
if [ ! -f "$SNAP" ] || [ "$CUR" != "$OLD" ]; then
  echo "[fastcheck2] Base.lean changed — rebuilding snapshot (one-time ~115 s, 233 MB)"
  printf 'import BaseHi\n' > .snapseed.lean
  LEAN_PATH="$LP" "$PIN" -j2 $GATE_OPTS --incr-save="$SNAP" .snapseed.lean || { echo "snapshot failed"; exit 1; }
  [ -f "$SNAP.deps" ] || { echo "snapshot has no .deps companion - refusing to use it"; exit 1; }
  echo "$CUR" > "$STAMP"
fi

F="${1:?usage: fastcheck2.sh <file.lean>}"
S=$(date +%s.%N)
LEAN_PATH="$LP" "$PIN" -j2 $GATE_OPTS --incr-load="$SNAP" "$F" > /tmp/fastcheck2.err 2>&1
R=$?
E=$(date +%s.%N)
# a timed run reports no time unless rc=0
if [ $R -eq 0 ]; then
  printf "[fastcheck2] %s  rc=0  %.2f s\n" "$F" "$(echo "$E-$S"|bc)"
else
  printf "[fastcheck2] %s  FAILED rc=%d%s\n" "$F" $R "$( [ $R -eq 137 ] && echo ' (OOM — another Lean process running?)')"
  grep -v "deprecated\|^Hint\|^$\|linter\|Note:" /tmp/fastcheck2.err | head -25
fi
exit $R
