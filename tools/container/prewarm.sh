#!/bin/bash
# =============================================================================
# THE SINGLE BIGGEST LEVER ON THIS HARDWARE.  Run before any Lean build.
#
# Measured: the 160-lemma probe takes 469 s with a cold page cache and 28 s with
# a warm one -- 16.5x.  The cause is not disk bandwidth (a parallel sequential
# read of the whole olean set runs at ~960 MB/s) but random mmap page faults as
# Lean touches the imported environment.  The read set that matters is the
# *.olean files only: 1.83 GB, which fits in 8 GB alongside Lean's ~5.2 GB peak.
# The sidecars (*.olean.private 3.77 GB, *.ilean, *.ir) are NOT in the hot path.
#
# Cost: 1.9 s.  Benefit: 469 s -> 36 s on a cold container.  Run it every time;
# when the cache is already warm it is a no-op costing under a second.
# =============================================================================
R="${1:-${PROJC_ROOT:-/home/claude/lean/projc}}"
T0=$(date +%s.%N)
find "$R/.lake/packages" "$R/.lake/build/lib" -name '*.olean' -type f -print0 2>/dev/null \
  | xargs -0 -P 4 -n 64 cat > /dev/null 2>&1
T1=$(date +%s.%N)
printf "prewarm: olean working set resident in %.1fs (buff/cache now %s MB)\n" \
  "$(echo "$T1 $T0" | awk '{print $1-$2}')" "$(free -m | awk '/^Mem:/{print $6}')"
