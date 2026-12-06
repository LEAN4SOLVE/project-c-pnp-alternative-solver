#!/bin/bash
# =============================================================================
# Canonical Lean build environment for Project C.  SOURCE THIS BEFORE ANY BUILD.
#   . tools/container/lean_env.sh
# Measured on the project container (2 vCPU Xeon 2.30GHz, 8 GB RAM, no swap,
# no cgroup CPU quota, /dev/shm 7.9 GB, Lean 4.36.0 + Mathlib pinned).
# Every number in the comments is from tools/container/BENCH.md.
# =============================================================================
export PROJC_ROOT="${PROJC_ROOT:-/home/claude/lean/projc}"
export PATH="/root/.elan/bin:$PATH"

# --- threads -----------------------------------------------------------------
# Measured: wall is flat across 1/2/4/8 threads (29.5 / 30.4 / 28.7 / 30.7 s on
# the 160-lemma probe) because a single module's parallelism factor caps near
# 1.1x -- the serial olean load dominates.  2 matches the core count and keeps
# peak RSS lowest, which is what protects the page cache.  Do not raise it
# hoping for speed; raise -j on lake instead, and only if RSS allows.
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"

# --- elaboration options -----------------------------------------------------
# Elab.async=true is the parallel-elaboration flag and IS the default; setting
# it false costs 4 s on the probe (32.9 vs 28.7), so it is pinned on explicitly
# in case a future toolchain flips the default.
export PROJC_LEAN_OPTS_FAST="-D Elab.async=true -D linter.all=false"
# The gate of record keeps the linters ON: they cost only ~5% (33.7 -> 31.9 s
# CPU) and they are part of what the committed file is checked against.
export PROJC_LEAN_OPTS_GATE="-D Elab.async=true"

# --- LEAN_PATH caching -------------------------------------------------------
# `lake env` costs 1.4 s per invocation to re-resolve the workspace.  Cache it.
projc_leanpath() {
  local c="$PROJC_ROOT/.lake/leanpath.cache"
  if [ ! -s "$c" ] || [ "$PROJC_ROOT/lakefile.toml" -nt "$c" ]; then
    ( cd "$PROJC_ROOT" && lake env printenv LEAN_PATH > "$c" 2>/dev/null )
  fi
  cat "$c"
}
# Use `projc_lean <args>` instead of `lake env lean <args>` to skip lake.
projc_lean() { ( cd "$PROJC_ROOT" && LEAN_PATH="$(projc_leanpath)" lean "$@" ); }

# ---- Fable 2026-12-06: snapshot fast path. MEASURED 11.0x on fragment checks. ----
# projc_fast <file.lean>  — uses --incr-load against a snapshot of `import Base`.
# Safety verified: --incr-load rejects false theorems and wrong-statement reuse.
# ONE Lean process at a time: two concurrent checks were OOM-killed on this 8 GB box.
projc_fast(){ bash /home/claude/001/tools/container/fastcheck2.sh "$@"; }
export PROJC_ONE_PROCESS_RULE="peak RSS 5439MB of 8023MB -> never run two heavy lean processes"
