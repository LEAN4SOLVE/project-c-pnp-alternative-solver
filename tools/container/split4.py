#!/usr/bin/env python3
"""Split the canonical file into the verification modules.

  python3 tools/container/split4.py             # DEFAULT: merged 3-pass, Base CARRIES the audit
  python3 tools/container/split4.py --classic   # old 4-pass, prefix elaborated twice

The merged mode is the default (measured 452 s for the whole gate against 1790 s for the classic
four-pass, with an identical audit count of 5071).  Base.lean and BaseAudit.lean differ by
exactly one thing: BaseAudit appends the §11 audit block to the same prefix.  #audit_axioms
iterates env.constants.map₂, which is the CURRENT MODULE's declarations only, so auditing the
prefix requires the prefix to be elaborated in the auditing module -- which is why the audit
cannot instead `import Base` (it would audit nothing and pass vacuously).  But for the same
reason the audit can be carried BY the Base pass: merged Base = prefix + audit is textually
BaseAudit, and additionally writes the olean.  That replaces two full elaborations of the
41k-line prefix with one.  Measured: ~1008 s of prefix elaboration becomes ~one pass.

Fable 2026-11-30T06:35Z, --merge added 2026-12-04T03:00Z."""
import io, sys
MERGE = "--classic" not in sys.argv
CANON="/home/claude/001/lean/ProjectC.lean"; D="/home/claude/lean/projc/"
s=open(CANON,encoding="utf-8").read()
A_LED="\n/-! # §10  The ledger"
A_REG="\n-- BEGIN GENERATED REGISTRY"
A_END="\n-- END GENERATED REGISTRY"
A_AUD="\n/-! # §11  Axiom audit"
for a in (A_LED,A_REG,A_END,A_AUD): assert s.count(a)==1, a
i,j,k,l = s.index(A_LED), s.index(A_REG), s.index(A_END), s.index(A_AUD)
assert i<j<k<l
prefix = s[:i]
ledger = s[i:j]
registry = s[j:k+len(A_END)+len("\n")]
audit = s[l:]
if MERGE:
    # Base carries the audit: textually identical to BaseAudit, and writes the olean.
    open(D+"Base.lean","w",encoding="utf-8").write(
        prefix.rstrip("\n")+"\n\n"+audit.rstrip("\n")+"\n\nend\n")
else:
    open(D+"Base.lean","w",encoding="utf-8").write(prefix.rstrip("\n")+"\n\nend\n")
open(D+"TailA.lean","w",encoding="utf-8").write("import Base\n"+ledger.rstrip("\n")+"\n")
open(D+"TailB.lean","w",encoding="utf-8").write("import TailA\n\n"+registry.lstrip("\n").rstrip("\n")+"\n")
if MERGE:
    # run4.sh selects its mode by the presence of this file; in merged mode Base
    # already carries the audit, so a stale BaseAudit would cause a redundant
    # second elaboration of the whole prefix.
    import os
    if os.path.exists(D+"BaseAudit.lean"): os.remove(D+"BaseAudit.lean")
else:
    open(D+"BaseAudit.lean","w",encoding="utf-8").write(prefix.rstrip("\n")+"\n\n"+audit.rstrip("\n")+"\n\nend\n")
for f in (("Base","TailA","TailB") if MERGE else ("Base","TailA","TailB","BaseAudit")):
    print(f, sum(1 for _ in open(D+f+".lean",encoding="utf-8")), "lines")
print("mode:", "MERGED 3-pass (Base carries the audit)" if MERGE else "classic 4-pass")
