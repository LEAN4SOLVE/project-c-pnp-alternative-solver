#!/usr/bin/env python3
"""Sonnet 2026-11-25: build ledger/B_CLAIM_STATUS_SONNET.md from claims_verbatim_B.tsv and the Lean claimLedger rows 1001..1087.
Usage: python3 -I tools/bset_registry.py <repo_root> <utc_stamp> <signer>"""
import collections, json, os, re, sys
root, stamp, signer = sys.argv[1:4]
lean = open(os.path.join(root, "lean", "ProjectC.lean"), encoding="utf-8").read()
tsv = open(os.path.join(root, "ledger", "claims_verbatim_B.tsv"), encoding="utf-8").read().splitlines()[1:]
# GPT Astra · 2026-11-25T05:40:47Z. The source has occurrence IDs and independently repeated B IDs.
claims = collections.OrderedDict()
for line in tsv:
    occurrence, claim, first, last, raw = line.split("\t", 4)
    number = int(claim.removeprefix("B-"))
    tag = json.loads(raw)
    if not tag.startswith("⟦CLAIM:" + claim):
        raise ValueError(f"Claim mismatch at occurrence {occurrence}")
    claims.setdefault(number, []).append((f"occurrence {occurrence}, source lines {first}–{last}", tag))
if set(claims) != set(range(1, 88)):
    raise ValueError("Expected B-001 through B-087")
body = lean[lean.index("def claimLedger"):lean.index("/-- Ledger ids are pairwise distinct")]
ent = re.compile(r"⟨(\d+),\s*(\w+),\s*\[(.*?)\],\s*\"((?:[^\"\\]|\\.)*)\"⟩", re.S)
rows = {int(a) - 1000: (b, [x.strip().lstrip("`") for x in c.split(",") if x.strip()], d) for a, b, c, d in ent.findall(body) if 1001 <= int(a) <= 1087}
cnt = collections.Counter(v[0] for v in rows.values())
out = ["# ASI Answer Group A — B-claims B-001…B-087", "",
       f"Source: preserved/ASI_Answer_GroupA.md (verbatim); claim texts: ledger/claims_verbatim_B.tsv ({sum(len(v) for v in claims.values())} occurrences of {len(claims)} distinct ids).",
       "Statuses are those of `claimLedger` rows 1001…1087 in lean/ProjectC.lean (id = 1000 + B number). Nothing is called false without a Lean proof.", "",
       "Totals: " + ", ".join(f"{k} {v}" for k, v in sorted(cnt.items())), ""]
for i in sorted(claims):
    st, names, note = rows.get(i, ("MISSING", [], ""))
    out.append(f"## B-{i:03d} — `{st}` (ledger row {1000+i})")
    out.append("")
    for rep, b in claims[i]:
        out.append(("> " + (f"[{rep}] " if rep else "")) + b.replace("\n", "\n> "))
        out.append("")
    out.append("Lean: " + (", ".join(f"`{n}`" for n in names) if names else "— (none)"))
    out.append("")
    out.append("Status note: " + note)
    out.append("")
out += ["---", f"Signed: {signer} · {stamp}"]
open(os.path.join(root, "ledger", "B_CLAIM_STATUS_SONNET.md"), "w", encoding="utf-8").write("\n".join(out) + "\n")
print("B rows:", len(rows), dict(cnt))
