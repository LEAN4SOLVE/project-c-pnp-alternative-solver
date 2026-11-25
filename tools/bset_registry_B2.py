#!/usr/bin/env python3
"""Sonnet 2026-11-25: build ledger/B_CLAIM_STATUS_GROUP_B.md from ledger/claims_verbatim_B2.tsv and the Lean claimLedger rows 1288..1340.
Group B ids B-088..B-140 are new (row = 1200 + number); ids B-001..B-087 that Group B repeats keep their Group A rows.
Usage: python3 -I tools/bset_registry_B2.py <repo_root> <utc_stamp> <signer>"""
import collections, json, os, re, sys
root, stamp, signer = sys.argv[1:4]
lean = open(os.path.join(root, "lean", "ProjectC.lean"), encoding="utf-8").read()
tsv = open(os.path.join(root, "ledger", "claims_verbatim_B2.tsv"), encoding="utf-8").read().splitlines()[1:]
claims = collections.OrderedDict()
for line in tsv:
    occurrence, claim, first, last, raw = line.split("\t", 4)
    tag = json.loads(raw)
    if not tag.startswith("⟦CLAIM:" + claim):
        raise ValueError(f"Claim mismatch at occurrence {occurrence}")
    claims.setdefault(int(claim.removeprefix("B-")), []).append((f"occurrence {occurrence}, source lines {first}–{last}", tag))
new = sorted(k for k in claims if k >= 88)
if new != list(range(88, 141)):
    raise ValueError("Expected B-088 through B-140")
body = lean[lean.index("def claimLedger"):lean.index("/-- Ledger ids are pairwise distinct")]
ent = re.compile(r"⟨(\d+),\s*(\w+),\s*\[(.*?)\],\s*\"((?:[^\"\\]|\\.)*)\"⟩", re.S)
allrows = {int(a): (b, [x.strip().lstrip("`") for x in c.split(",") if x.strip()], d) for a, b, c, d in ent.findall(body)}
rows = {i: allrows.get(1200 + i, ("MISSING", [], "")) for i in new}
cnt = collections.Counter(v[0] for v in rows.values())
reused = sorted(k for k in claims if k < 88)
out = ["# ASI Answer Group B — B-claims B-088…B-140 (new) and repeats of B-001…B-087", "",
       f"Source: preserved/ASI_Answer_GroupB.md (verbatim); claim texts: ledger/claims_verbatim_B2.tsv ({sum(len(v) for v in claims.values())} occurrences of {len(claims)} distinct ids).",
       "New ids have `claimLedger` rows 1288…1340 (id = 1200 + B number). Repeated old ids keep their Group A rows (1000 + B number). Nothing is called false without a Lean proof.", "",
       "Totals (new ids): " + ", ".join(f"{k} {v}" for k, v in sorted(cnt.items())), "",
       "Repeated Group A ids in this answer: " + ", ".join(f"B-{k:03d} (row {1000+k}, x{len(claims[k])})" for k in reused), ""]
for i in new:
    st, names, note = rows[i]
    out.append(f"## B-{i:03d} — `{st}` (ledger row {1200+i})")
    out.append("")
    for rep, b in claims[i]:
        out.append(f"> [{rep}] " + b.replace("\n", "\n> "))
        out.append("")
    out.append("Lean: " + (", ".join(f"`{n}`" for n in names) if names else "— (none)"))
    out.append("")
    out.append("Status note: " + note)
    out.append("")
out += ["---", f"Signed: {signer} · {stamp}"]
open(os.path.join(root, "ledger", "B_CLAIM_STATUS_GROUP_B.md"), "w", encoding="utf-8").write("\n".join(out) + "\n")
print("B rows:", len(rows), dict(cnt))
