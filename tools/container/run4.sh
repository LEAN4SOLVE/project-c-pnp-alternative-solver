#!/bin/bash
# =============================================================================
# THE GATE OF RECORD — the four-pass verification of the canonical file.
# This is the only run whose result may be quoted in a receipt.
#
#   bash tools/container/run4.sh            # after split4.py has been run
#
# Previously this lived in a scratch file outside the repository and was lost on
# every container reset.  It is in the repo now, with the measured environment
# applied, and it prewarms the page cache first because that is worth ~13x on a
# cold container.  Linters stay ON here: they cost about 5% and they are part of
# what the committed file is checked against.
# =============================================================================
set -u
R="${PROJC_ROOT:-/home/claude/lean/projc}"
. "$(dirname "$0")/lean_env.sh"
bash "$(dirname "$0")/prewarm.sh" "$R"
cd "$R"
B="$R/.lake/build/lib/lean"
mkdir -p "$B"
pass () { # name, output-olean-or-empty, file
  local n="$1" o="$2" f="$3" t0 t1
  echo "=== PASS $n  $(date -u +%H:%M:%S)"
  t0=$(date +%s)
  if [ -n "$o" ]; then
    projc_lean $PROJC_LEAN_OPTS_GATE -o "$B/$o" "$f" 2>&1 | grep -E "error|sorry" | head -20
  else
    projc_lean $PROJC_LEAN_OPTS_GATE "$f" 2>&1 | grep -E "error|sorry|AXIOM" | head -20
  fi
  local rc=${PIPESTATUS[0]}
  t1=$(date +%s)
  echo "=== PASS $n done rc=$rc in $((t1-t0))s  $(date -u +%H:%M:%S)"
  [ "$rc" = 0 ] || echo "!!! PASS $n FAILED"
}
if [ -f "$R/BaseAudit.lean" ]; then
  # classic 4-pass: the prefix is elaborated twice (Base, then BaseAudit).
  pass "1 Base"      "Base.olean"  Base.lean
  pass "2 TailA"     "TailA.olean" TailA.lean
  pass "3 TailB"     ""            TailB.lean
  pass "4 BaseAudit" ""            BaseAudit.lean
  echo "=== four-pass run complete $(date -u +%H:%M:%S)"
else
  # merged 3-pass (split4.py --merge): Base carries the audit, so the 41k-line
  # prefix is elaborated ONCE instead of twice.  Same audit, same set: the audit
  # reads env.constants.map2, the current module's own declarations.
  pass "1 Base+Audit" "Base.olean"  Base.lean
  pass "2 TailA"      "TailA.olean" TailA.lean
  pass "3 TailB"      ""            TailB.lean
  echo "=== merged three-pass run complete $(date -u +%H:%M:%S)"
fi
