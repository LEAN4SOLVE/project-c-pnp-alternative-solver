#!/usr/bin/env python3
"""Split the canonical file into FOUR modules: BaseLo, BaseHi, TailA, TailB.  Fable 2026-12-06.

WHY: the canonical file outgrew single-module verification on this container.  Pass 1 of the
3-pass gate was OOM-killed twice (rc=137, 887 s and 896 s) after ~60 lines were appended to a
42k-line prefix whose peak RSS was already 5439 MB of 8023 MB.  Splitting is now necessary, not
merely faster.

THE AUDIT: `#audit_axioms` iterates `env.constants.map₂`, the CURRENT module's declarations only,
so one audit at the end would silently skip the other module.  BaseLo defines the elaborator and
audits itself; BaseHi imports BaseLo (elaborator already available) and audits itself; TailA and TailB audit themselves too, added 2026-12-07 after 24 bookkeeping theorems
were found to be sitting in the unaudited tails.  ALL FOUR lines
are required by run5.sh and their counts sum to the monolith's.

THE CUT: structural depth tracking copied verbatim from fastcheck.sh, which gets three things right
that a paraphrase got wrong -- doc comments containing the words section/namespace/end must not move
the depth; `open`/`variable` lines go out of scope at `end`; and a cut is only safe where no depth-1
`variable` is in scope.  Only plain depth-1 `open` lines are re-emitted, never one-shot `open ... in`.
Among the safe cuts we take the one nearest the midpoint, to halve the elaboration load.
`private` was stripped from the canonical on 2026-12-06 (10 names, each declared exactly once, so a
pure visibility widening) because otherwise a private in BaseLo would be invisible in BaseHi."""
import re, sys
CANON="/home/claude/001/lean/ProjectC.lean"; D="/home/claude/lean/projc/"
s=open(CANON,encoding="utf-8").read()
assert not re.search(r'^private ', s, re.M), "private declarations present: strip them first"
A_LED="\n/-! # §10  The ledger"; A_REG="\n-- BEGIN GENERATED REGISTRY"
A_END="\n-- END GENERATED REGISTRY"; A_AUD="\n/-! # §11  Axiom audit"
for a in (A_LED,A_REG,A_END,A_AUD): assert s.count(a)==1, a
i,j,k,l = s.index(A_LED), s.index(A_REG), s.index(A_END), s.index(A_AUD)
prefix, ledger = s[:i], s[i:j]
registry = s[j:k+len(A_END)+len("\n")]
audit = s[l:]
m = audit.index("#audit_axioms\n", audit.index('elab "#audit_axioms"'))
audit_def = audit[:m].rstrip("\n")

L = prefix.split("\n")
opener=re.compile(r'^(noncomputable\s+)?(section|namespace)\b')
depth=0; incom=0; lv=[]; lo=[]; cands=[]
for n_,line in enumerate(L):
    t=line.strip()
    if '/-' in t or '-/' in t:
        incom += t.count('/-')-t.count('-/')
        if incom<0: incom=0
    if incom>0: continue
    if opener.match(t): depth+=1
    elif t=='end' or t.startswith('end '):
        depth-=1
        lv=[x for x in lv if x[0]<=depth]; lo=[x for x in lo if x[0]<=depth]
    elif re.match(r'^variable\b',t): lv.append((depth,t))
    elif re.match(r'^open\b',t): lo.append((depth,t))
    if t.startswith('/-! # §') and depth==1 and not [x for x in lv if x[0]==1]:
        cands.append((n_, [x[1] for x in lo if x[0]==1 and not x[1].rstrip().endswith(' in')]))
assert cands, "no safe cut point found -- do not split"
mid=len(L)//2
best, bestopens = min(cands, key=lambda c: abs(c[0]-mid))
seen=set(); pre=[]
for o in bestopens:
    if o not in seen: seen.add(o); pre.append(o)
lo_txt="\n".join(L[:best])+"\n\n"+audit_def+"\n\n#audit_axioms\n\nend\n"
hi_txt=("import BaseLo\nnoncomputable section\n"+"\n".join(pre)+"\n\n"
        +"\n".join(L[best:]).rstrip("\n")+"\n\n#audit_axioms\n\nend\n")
open(D+"BaseLo.lean","w",encoding="utf-8").write(lo_txt)
open(D+"BaseHi.lean","w",encoding="utf-8").write(hi_txt)
open(D+"TailA.lean","w",encoding="utf-8").write("import BaseHi\n"+ledger.rstrip("\n")+"\n\n#audit_axioms\n")
open(D+"TailB.lean","w",encoding="utf-8").write("import TailA\n\n"+registry.lstrip("\n").rstrip("\n")+"\n\n#audit_axioms\n")
for f in ("BaseLo","BaseHi","TailA","TailB"):
    print(f, sum(1 for _ in open(D+f+".lean",encoding="utf-8")), "lines")
print(f"cut at prefix line {best+1} of {len(L)} ({100*best/len(L):.1f}%), {len(pre)} opens re-emitted")
