#!/usr/bin/env python3
"""Build ledger/CLAIMS_LEDGER.md from (a) the verbatim claim TSV and (b) the Lean `claimLedger`.

The Lean file is the single source of truth for status / Lean names / notes; the sheet is the
single source of truth for claim text.  Usage: python3 -I tools/build_ledger.py <repo_root> <utc_stamp>
Signed: Sonnet.
"""
import collections, os, re, sys

root, stamp = sys.argv[1], sys.argv[2]
lean = open(os.path.join(root, "lean", "ProjectC.lean"), encoding="utf-8").read()
tsv = open(os.path.join(root, "ledger", "claims_verbatim.tsv"), encoding="utf-8").read().splitlines()[1:]

claims = collections.OrderedDict()
for line in tsv:
    i, rep, ln, body = line.split("\t", 3)
    claims.setdefault(int(i), []).append((rep, int(ln), body.replace("\\n", "\n").replace("\\t", "\t")))

body = lean[lean.index("def claimLedger"):lean.index("/-- Ledger ids are pairwise distinct")]
ent = re.compile(r"⟨(\d+),\s*(\w+),\s*\[(.*?)\],\s*\"((?:[^\"\\]|\\.)*)\"⟩", re.S)
entries = [(int(a), b, [n.strip().lstrip("`") for n in c.split(",") if n.strip()], d) for a, b, c, d in ent.findall(body)]

def section(lo, hi):
    return [e for e in entries if lo <= e[0] <= hi]

out = []
w = out.append
w("# CLAIMS LEDGER — ASI NP Sheet 001")
w("")
w(f"Generated {stamp} by Sonnet from `lean/ProjectC.lean` (`claimLedger`) and `ledger/claims_verbatim.tsv`.")
w("Do not edit by hand: re-run `python3 -I tools/build_ledger.py <repo> <utc>` after changing the Lean registry.")
w("")
counts = collections.Counter(e[1] for e in entries)
w("## Status totals")
w("")
w("| status | count |")
w("|---|---|")
for k, v in sorted(counts.items(), key=lambda kv: -kv[1]):
    w(f"| {k} | {v} |")
w(f"| **total entries** | **{len(entries)}** |")
w("")
w("Status meanings: `provedInLean` encoded and proved as stated · `provedCorrected` sheet statement false/over-stated, corrected form (and counterexample) proved · "
  "`definitionOnly` · `conditional` proved only as implication, hypothesis open · `externalLiterature` published result not formalised (verify) · "
  "`heuristic` · `rhetorical` · `credence` subjective probability · `unsupported` no proof/evidence · `falseAsStated` contradicted by source code or a proved counterexample · "
  "`empiricalReceipt` checked by compiling/running in this session · `unverifiable` outside this repo/session.")
w("")
w("## A. The 40 labeled claims (verbatim text from the sheet)")
for e in section(1, 40):
    i, st, names, note = e
    w("")
    w(f"### CLAIM {i:03d} — `{st}`")
    w("")
    occ = claims.get(i, [])
    first = occ[0]
    w("Verbatim (first occurrence, sheet line %d):" % first[1])
    w("")
    w("````")
    w(first[2])
    w("````")
    if len(occ) > 1:
        w("")
        w("Other occurrences (sheet lines): " + ", ".join(f"{o[1]} ({o[0] or 'plain'})" for o in occ[1:]))
    w("")
    w("Lean: " + (", ".join(f"`{n}`" for n in names) if names else "— (nothing to prove / not formalised)"))
    w("")
    w("Assessment: " + note)
for title, lo, hi in [("B. Unlabeled assertions in the sheet", 101, 199),
                      ("C. The twelve sheet theorems", 200, 299),
                      ("D. The Rust deliverable", 300, 399)]:
    w("")
    w(f"## {title}")
    w("")
    w("| id | status | Lean | assessment |")
    w("|---|---|---|---|")
    for i, st, names, note in section(lo, hi):
        ln = ", ".join(f"`{n}`" for n in names) if names else "—"
        w(f"| {i} | `{st}` | {ln} | {note.replace('|', '/')} |")
w("")
w("---")
w(f"Signed: Sonnet · {stamp}")
open(os.path.join(root, "ledger", "CLAIMS_LEDGER.md"), "w", encoding="utf-8").write("\n".join(out) + "\n")
print("entries:", len(entries), dict(counts))
print("labeled 1..40 present:", sorted(e[0] for e in section(1, 40)) == list(range(1, 41)))
