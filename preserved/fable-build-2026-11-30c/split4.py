#!/usr/bin/env python3
"""Fable 2026-11-30T06:35Z -- split the canonical file into the four verification modules."""
import io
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
open(D+"Base.lean","w",encoding="utf-8").write(prefix.rstrip("\n")+"\n\nend\n")
open(D+"TailA.lean","w",encoding="utf-8").write("import Base\n"+ledger.rstrip("\n")+"\n")
open(D+"TailB.lean","w",encoding="utf-8").write("import TailA\n\n"+registry.lstrip("\n").rstrip("\n")+"\n")
open(D+"BaseAudit.lean","w",encoding="utf-8").write(prefix.rstrip("\n")+"\n\n"+audit.rstrip("\n")+"\n\nend\n")
for f in ("Base","TailA","TailB","BaseAudit"):
    print(f, sum(1 for _ in open(D+f+".lean",encoding="utf-8")), "lines")
