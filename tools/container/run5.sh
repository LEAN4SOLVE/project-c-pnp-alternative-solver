#!/usr/bin/env bash
# 4-module gate: BaseLo -> BaseHi -> TailA -> TailB.  Fable 2026-12-06.
# Required because a single-module prefix was OOM-killed twice (rc=137) on this 8 GB container.
# ALL FOUR modules must print AXIOM AUDIT PASSED; their counts sum to the monolith's count.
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

# --- 2026-12-07, Fable.  THE STALENESS HOLE, CLOSED.  This gate used to compile whatever
# BaseLo..TailB happened to be on disk.  On 2026-12-07 it therefore returned GREEN on the PREVIOUS
# turn's file: 55 newly added theorems were in none of the four modules and the two audit counts
# were byte-identical to the turn before, which is what gave it away.  A gate that does not derive
# its inputs from the canonical file is not a gate.  So: re-split every run, then PROVE the split
# reconstructs the canonical file at the level of declaration names before compiling anything.
CANON=/home/claude/001/lean/ProjectC.lean
python3 -I /home/claude/001/tools/container/split5.py || { echo "!!! split5.py failed"; exit 1; }
python3 - "$CANON" "$R" <<'PYCHK' || exit 1
import re,sys
canon,root=sys.argv[1],sys.argv[2]
def names(path):
    ns,out=[],set()
    for line in open(path,encoding="utf-8"):
        s=line.rstrip("\n")
        m=re.match(r"^namespace\s+([A-Za-z_][\w.']*)",s)
        if m: ns.append(m.group(1)); continue
        m=re.match(r"^end\s+([A-Za-z_][\w.']*)\s*$",s)
        if m and ns and ns[-1]==m.group(1): ns.pop(); continue
        if re.match(r"^end\s*$",s): continue
        m=re.match(r"^(?:noncomputable )?(?:theorem|lemma)\s+([A-Za-z_][\w.']*)",s)
        if m: out.add(".".join(ns+[m.group(1)]))
    return out
want=names(canon)
got=set()
for m in ("BaseLo","BaseHi","TailA","TailB"): got |= names(root+"/"+m+".lean")
miss=sorted(want-got); extra=sorted(got-want)
print(f"[gate] canonical theorems {len(want)}; in modules {len(got)}")
if miss or extra:
    print(f"!!! SPLIT DOES NOT RECONSTRUCT THE CANONICAL FILE: {len(miss)} missing, {len(extra)} extra")
    for n in miss[:10]: print("   missing:",n)
    for n in extra[:10]: print("   extra:",n)
    sys.exit(1)
print("[gate] split reconstructs the canonical file by name: OK")
PYCHK
python3 -I /home/claude/001/tools/dup_check.py "$CANON" || { echo "!!! exact restatement without a DUPLICATE-BY-DESIGN marker"; exit 1; }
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
echo "=== audits passed: $AUDITS (need 4)"
if [ $FAIL -eq 0 ] && [ $AUDITS -eq 4 ]; then echo "=== 4-module gate GREEN"; else echo "=== 4-module gate NOT GREEN"; exit 1; fi
