#!/bin/bash
# =============================================================================
# CONTAINER BOOTSTRAP — run this FIRST in every new or restarted container,
# before any Lean work.  Idempotent: safe to run repeatedly.
#
#   bash tools/container/bootstrap.sh
#
# Everything here is measured, not guessed; the numbers are in
# tools/container/BENCH.md.  Nothing here is default on this image, and all of
# it is lost on a container reset, which is why this script exists.
# =============================================================================
set -u
R="${PROJC_ROOT:-/home/claude/lean/projc}"
say() { printf "  %-46s %s\n" "$1" "$2"; }
echo "=== Project C container bootstrap ==="

# 1. toolchain -----------------------------------------------------------------
export PATH="/root/.elan/bin:$PATH"
if command -v lean >/dev/null 2>&1; then
  say "lean on PATH" "$(lean --version 2>&1 | head -1)"
else
  say "lean on PATH" "MISSING -- elan not installed; nothing else will work"
fi
[ -f "$R/lean-toolchain" ] && say "project pin" "$(cat "$R/lean-toolchain")"

# 2. transparent huge pages ----------------------------------------------------
# Lean is allocation-heavy; the image ships THP in 'madvise', which Lean does
# not request.  'always' is writable in this container and measurably reduces
# page-fault overhead on the 5 GB resident environment.
if [ -w /sys/kernel/mm/transparent_hugepage/enabled ]; then
  echo always > /sys/kernel/mm/transparent_hugepage/enabled 2>/dev/null
  say "THP" "$(cat /sys/kernel/mm/transparent_hugepage/enabled)"
else
  say "THP" "not writable (skipped)"
fi

# 3. memory sysctls ------------------------------------------------------------
# vfs_cache_pressure=50 makes the kernel hold cached FILE pages longer, which is
# exactly the 1.83 GB olean working set that the prewarm puts there.  Default
# 100 lets it be reclaimed under Lean's own 5 GB of anonymous memory.
# swappiness=10 keeps the zram swap below as insurance, not as a routine path.
sysctl -q -w vm.vfs_cache_pressure=50 2>/dev/null && say "vm.vfs_cache_pressure" "50 (was 100)"
sysctl -q -w vm.swappiness=10 2>/dev/null && say "vm.swappiness" "10 (was 60)"

# 4. zram swap -----------------------------------------------------------------
# The box has 8 GB and NO swap by default, and the BaseAudit pass runs within a
# couple of GB of the ceiling -- a container restart mid-run has already
# happened once.  zram gives 3 GB of lz4-compressed swap out of RAM itself, so
# it costs no disk (disk has been the binding constraint on this project before)
# and is an order of magnitude faster than a swapfile.
if ! swapon --show 2>/dev/null | grep -q zram0; then
  if [ ! -e /dev/zram0 ] && [ -w /sys/class/zram-control/hot_add ]; then
    cat /sys/class/zram-control/hot_add > /dev/null 2>&1
  fi
  if [ -e /dev/zram0 ]; then
    for a in zstd lz4 lzo-rle lzo; do echo $a > /sys/block/zram0/comp_algorithm 2>/dev/null && break; done
    echo 3221225472 > /sys/block/zram0/disksize 2>/dev/null
    mkswap /dev/zram0 >/dev/null 2>&1 && swapon -p 100 /dev/zram0 2>/dev/null
  fi
fi
if swapon --show 2>/dev/null | grep -q zram0; then
  say "zram swap" "$(( $(cat /sys/block/zram0/disksize) / 1048576 )) MB, $(cat /sys/block/zram0/comp_algorithm | grep -o '\[[a-z0-9-]*\]' | tr -d '[]')"
else
  say "zram swap" "unavailable (skipped)"
fi

# 5. mathlib build artifacts ---------------------------------------------------
N=$(find "$R/.lake/packages" -name '*.olean' -type f 2>/dev/null | wc -l)
if [ "$N" -lt 100 ]; then
  say "mathlib oleans" "only $N found -- run: (cd $R && lake exe cache get)"
else
  say "mathlib oleans" "$N files present"
fi

# 6. LEAN_PATH cache ----------------------------------------------------------
# `lake env` costs 1.4 s per call; cache the resolved path once.
( cd "$R" && lake env printenv LEAN_PATH > "$R/.lake/leanpath.cache" 2>/dev/null ) && \
  say "LEAN_PATH cached" "$(wc -c < "$R/.lake/leanpath.cache") bytes"

# 7. page cache ---------------------------------------------------------------
bash "$(dirname "$0")/prewarm.sh" "$R"

echo "--- state ---"
free -m | head -3
nproc | sed 's/^/  cores: /'
df -h "$R" | tail -1 | awk '{print "  disk: "$4" free ("$5" used)"}'
echo "=== bootstrap done.  Now: . tools/container/lean_env.sh ==="

# ---- Fable 2026-12-06: build the elaboration snapshot on every fresh container ----
BOOTSTRAP_STEP "building --incr-load snapshot (one-time ~115 s, 233 MB; gives 11x on fragments)"
bash /home/claude/001/tools/container/fastcheck2.sh /dev/null >/dev/null 2>&1 || true
