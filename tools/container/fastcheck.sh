#!/bin/bash
# =============================================================================
# FAST PATH for the development loop — NOT the gate of record.
#
# The four-pass gate re-elaborates the whole 41k-line Base prefix every turn.
# For iterating on a new section that is being appended at the end, that is
# wasted work: the prefix has not changed.  This script splits Base at the
# latest structurally safe boundary into BaseLo (reused, hash-keyed) and BaseHi
# (rebuilt), so only the tail is re-elaborated.
#
# SAFETY.  The cut is taken only at a top-level `/-! # §` header at section
# depth 1.  All 83 such points in the current file have ZERO live depth-1
# `variable` declarations; the only live depth-1 context is four `open`
# statements, which affect name resolution only and are replayed verbatim in
# BaseHi's prelude.  The split is therefore semantically equivalent EXCEPT for
# one thing: declarations marked `private` in BaseLo become inaccessible to
# BaseHi, where in the monolith they are visible.  That makes this path
# CONSERVATIVE -- it can report an error the monolith would not -- which is fine
# for iteration and is why it does NOT replace the gate.  If the fast path and
# the four-pass gate ever disagree, THE GATE WINS.
#
#   bash tools/container/fastcheck.sh <file-to-check.lean>
# =============================================================================
set -u
R="${PROJC_ROOT:-/home/claude/lean/projc}"
. "$(dirname "$0")/lean_env.sh"
TARGET="${1:-}"
cd "$R"
OUT=$(PROJC_ROOT="$R" python3 - <<'PY'
import re, os, hashlib
R=os.environ.get("PROJC_ROOT","/home/claude/lean/projc")
L=open(f"{R}/Base.lean").read().split('\n')
opener=re.compile(r'^(noncomputable\s+)?(section|namespace)\b')
depth=0; incom=0; lv=[]; lo=[]; best=None; bestopens=[]
for i,l in enumerate(L):
    s=l.strip()
    if '/-' in s or '-/' in s:
        incom += s.count('/-')-s.count('-/')
        if incom<0: incom=0
    if incom>0: continue
    if opener.match(s): depth+=1
    elif s=='end' or s.startswith('end '):
        depth-=1
        lv=[x for x in lv if x[0]<=depth]; lo=[x for x in lo if x[0]<=depth]
    elif re.match(r'^variable\b', s): lv.append((depth,s))
    elif re.match(r'^open\b', s): lo.append((depth,s))
    if s.startswith('/-! # §') and depth==1 and not [x for x in lv if x[0]==1]:
        best=i; bestopens=[x[1] for x in lo if x[0]==1]
assert best is not None, "no safe cut point found -- do not split"
lo_txt="\n".join(L[:best])+"\nend\n"
seen=set(); pre=[]
for o in bestopens:
    if o not in seen: seen.add(o); pre.append(o)
# L[best:] already carries Base.lean's own closing `end` for the file-level
# `noncomputable section`, so the tail must NOT add another one.
hi_txt="import BaseLo\nnoncomputable section\n"+"\n".join(pre)+"\n\n"+"\n".join(L[best:])+"\n"
h=hashlib.sha256(lo_txt.encode()).hexdigest()[:16]
open(f"{R}/BaseLo.lean","w").write(lo_txt)
open(f"{R}/BaseHi.lean","w").write(hi_txt)
old=""
try: old=open(f"{R}/.lake/baselo.hash").read().strip()
except OSError: pass
open(f"{R}/.lake/baselo.hash","w").write(h)
print(f"cut at line {best+1} of {len(L)} ({100*best/len(L):.1f}% prefix); "
      f"BaseLo {len(lo_txt.splitlines())} lines, BaseHi {len(hi_txt.splitlines())} lines")
print("REBUILD_LO=" + ("1" if old!=h or not os.path.exists(f"{R}/.lake/build/lib/lean/BaseLo.olean") else "0"))
PY
)
echo "$OUT" | grep -v '^REBUILD_LO='
NEED=$(echo "$OUT" | sed -n 's/^REBUILD_LO=//p')
if [ "$NEED" = "1" ] || [ ! -f "$R/.lake/build/lib/lean/BaseLo.olean" ]; then
  echo "building BaseLo.olean (one-off; reused until the prefix changes)..."
  projc_lean $PROJC_LEAN_OPTS_FAST -o "$R/.lake/build/lib/lean/BaseLo.olean" BaseLo.lean \
    2>&1 | grep -E "error" ; [ "${PIPESTATUS[0]}" = 0 ] || exit 1
fi
echo "checking BaseHi.lean (the tail only)..."
projc_lean $PROJC_LEAN_OPTS_FAST BaseHi.lean 2>&1 | grep -E "error"
[ "${PIPESTATUS[0]}" = 0 ] || exit 1
if [ -n "$TARGET" ]; then
  echo "checking $TARGET against the full prefix..."
  projc_lean $PROJC_LEAN_OPTS_FAST "$TARGET" 2>&1 | grep -E "error"
  [ "${PIPESTATUS[0]}" = 0 ] || exit 1
fi
echo "fastcheck: clean (conservative -- the four-pass gate remains the record)"
