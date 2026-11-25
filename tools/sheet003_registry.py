#!/usr/bin/env python3
"""Sonnet 2026-11-25: build ledger/B_CLAIM_STATUS_SHEET003.md from ledger/claims_verbatim_003.tsv and the Lean claimLedger rows
1401..1420 (offered theorems), 1470 (proof-path table) and 1473..1501 (claims 073..101 = 1400 + claim number).
Claims 009 and 062 are repeated in the sheet; they keep their old rows 9 and 62.
Usage: python3 -I tools/sheet003_registry.py <repo_root> <utc_stamp> <signer>"""
import collections, json, os, re, sys
root, stamp, signer = sys.argv[1:4]
lean = open(os.path.join(root, "lean", "ProjectC.lean"), encoding="utf-8").read()
tsv = open(os.path.join(root, "ledger", "claims_verbatim_003.tsv"), encoding="utf-8").read().splitlines()[1:]
claims = collections.OrderedDict()
for line in tsv:
    occurrence, claim, first, last, raw = line.split("\t", 4)
    tag = json.loads(raw)
    if not tag.startswith("⟦CLAIM:" + claim):
        raise ValueError(f"Claim mismatch at occurrence {occurrence}")
    claims.setdefault(int(claim), []).append((f"occurrence {occurrence}, source lines {first}–{last}", tag))
new = sorted(k for k in claims if k >= 73)
if new != list(range(73, 102)):
    raise ValueError("Expected claims 073 through 101")
body = lean[lean.index("def claimLedger"):lean.index("/-- Ledger ids are pairwise distinct")]
ent = re.compile(r"⟨(\d+),\s*(\w+),\s*\[(.*?)\],\s*\"((?:[^\"\\]|\\.)*)\"⟩", re.S)
allrows = {int(a): (b, [x.strip().lstrip("`") for x in c.split(",") if x.strip()], d) for a, b, c, d in ent.findall(body)}
rows = {i: allrows.get(1400 + i, ("MISSING", [], "")) for i in new}
cnt = collections.Counter(v[0] for v in rows.values())
tcnt = collections.Counter(allrows.get(1400 + n, ("MISSING",))[0] for n in range(1, 21))
out = ["# ASI NP Sheet 003 — claims 073…101 and the twenty offered theorems", "",
       f"Source: preserved/ASI_NP_Sheet_003.md (verbatim); claim texts: ledger/claims_verbatim_003.tsv ({sum(len(v) for v in claims.values())} occurrences of {len(claims)} claim ids).",
       "New claims 073…101 have `claimLedger` rows 1473…1501 (id = 1400 + claim number); the offered theorems pnp_theory_thm1…20 have rows 1401…1420; the proof-path table is row 1470. Claims 009 and 062 repeat and keep rows 9 and 62. Nothing is called false without a Lean proof of the falsity; where a displayed line is refuted the refuting theorem is named.", "",
       "Totals (claims): " + ", ".join(f"{k} {v}" for k, v in sorted(cnt.items())),
       "Totals (offered theorems, all compiled in §91): " + ", ".join(f"{k} {v}" for k, v in sorted(tcnt.items())), "",
       "Repeats in this sheet: " + ", ".join(f"{k:03d} (x{len(claims[k])})" for k in sorted(claims) if k < 73), ""]
for i in new:
    st, names, note = rows[i]
    out.append(f"## {i:03d} — `{st}` (ledger row {1400+i})")
    out.append("")
    for rep, b in claims[i]:
        out.append(f"> [{rep}] " + b.replace("\n", "\n> "))
        out.append("")
    out.append("Lean: " + (", ".join(f"`{n}`" for n in names) if names else "— (none)"))
    out.append("")
    out.append("Status note: " + note)
    out.append("")
out += ["---", f"Signed: {signer} · {stamp}"]
open(os.path.join(root, "ledger", "B_CLAIM_STATUS_SHEET003.md"), "w", encoding="utf-8").write("\n".join(out) + "\n")
print("sheet 003 rows:", len(rows), dict(cnt), "theorems", dict(tcnt))
