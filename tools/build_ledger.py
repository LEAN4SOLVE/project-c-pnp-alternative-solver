#!/usr/bin/env python3
"""Build ledger/CLAIMS_LEDGER.md from (a) the verbatim claim TSV and (b) the Lean `claimLedger`.

The Lean file is the single source of truth for status / Lean names / notes; the sheet is the
single source of truth for claim text.  Usage: python3 -I tools/build_ledger.py <repo_root> <utc_stamp>
Signed: Sonnet.  Revised by Fable 2026-11-24 (UTC): reversible unescaping, new status vocabulary.
"""
import collections, csv, os, re, sys

root, stamp = sys.argv[1], sys.argv[2]
signer = sys.argv[3] if len(sys.argv) > 3 else "Sonnet"   # [Fable 2026-11-25] signer is an argument, no longer hard-coded
lean = open(os.path.join(root, "lean", "ProjectC.lean"), encoding="utf-8").read()
tsv = open(os.path.join(root, "ledger", "claims_verbatim.tsv"), encoding="utf-8").read().splitlines()[1:]

def unesc(t):
    # [Fable 2026-11-24] exact inverse of extract_sheet.py's escaping (\\ -> \, \n -> newline, \t -> tab)
    return re.sub(r"\\(.)", lambda m: {"n": "\n", "t": "\t"}.get(m.group(1), m.group(1)), t)

claims = collections.OrderedDict()
for line in tsv:
    i, rep, ln, body = line.split("\t", 3)
    claims.setdefault(int(i), []).append((rep, int(ln), unesc(body)))
# [Sonnet 2026-11-25] sheet 002 claims (ids 41-72) live in their own TSV; ids do not collide with sheet 001's 1-40
claims2 = collections.OrderedDict()
_p2 = os.path.join(root, "ledger", "claims_verbatim_002.tsv")
if os.path.exists(_p2):
    for line in open(_p2, encoding="utf-8").read().splitlines()[1:]:
        i, rep, ln, body = line.split("\t", 3)
        claims2.setdefault(int(i), []).append((rep, int(ln), unesc(body)))

body = lean[lean.index("def claimLedger"):lean.index("/-- Ledger ids are pairwise distinct")]
ent = re.compile(r"⟨(\d+),\s*(\w+),\s*\[(.*?)\],\s*\"((?:[^\"\\]|\\.)*)\"⟩", re.S)
entries = [(int(a), b, [n.strip().lstrip("`") for n in c.split(",") if n.strip()], d) for a, b, c, d in ent.findall(body)]

def section(lo, hi):
    return [e for e in entries if lo <= e[0] <= hi]

out = []
w = out.append
w("# Claims ledger for the preserved ASI sheets and answer groups")
w("")
w(f"Generated {stamp} by {signer} (generator by Sonnet, revised by Fable) from `lean/ProjectC.lean` (`claimLedger`) and `ledger/claims_verbatim.tsv`.")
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
w("Status meanings: `proved` the matter, as encoded, is proved in Lean · `provedRefined` conclusion proved in a refined form; the literal wording has a Lean counterexample (both named) · "
  "`refuted` the opposite is proved in Lean (theorem named) · `partlyProved` named components proved; the remainder is OPEN (pending, not judged) · "
  "`definitionEncoded` a definition/setting encoded in Lean · `openMatter` no Lean proof yet either way (pending, not judged) · "
  "`receipt` an execution record (compile/run), not a Lean proposition.")
w("")
w("Rule: nothing is marked against a claim unless a Lean theorem in `lean/ProjectC.lean` proves the counter-statement; the Lean theorem `claimLedger_no_flag_without_lean_proof` checks this at compile time.")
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
    w("Lean: " + (", ".join(f"`{n}`" for n in names) if names else "— (none yet)"))
    w("")
    w("Status note: " + note)
w("")
w("## A2. ASI NP Sheet 002 — the labeled claims 41–72 (verbatim text from preserved/ASI_NP_Sheet_002.md)")
for e in section(41, 72):
    i, st, names, note = e
    w("")
    w(f"### CLAIM {i:03d} — `{st}`")
    w("")
    occ = claims2.get(i, [])
    if occ:
        first = occ[0]
        w("Verbatim (first occurrence, sheet-002 line %d):" % first[1])
        w("")
        w("````")
        w(first[2])
        w("````")
        if len(occ) > 1:
            w("")
            w("Other occurrences (sheet-002 lines): " + ", ".join(f"{o[1]} ({o[0] or 'plain'})" for o in occ[1:]))
    w("")
    w("Lean: " + (", ".join(f"`{n}`" for n in names) if names else "— (none yet)"))
    w("")
    w("Status note: " + note)
groups = [("B. Earlier assertions, shared claim IDs and Sheet 005 claims", 101, 199),
                      ("C. The twelve sheet theorems", 200, 299),
                      ("D. The Rust deliverable", 300, 399),
                      ("E. Sonnet eureka theorems (§28) and sandbox receipts", 400, 499),
                      ("F. Fable eureka theorems (§29–§32), formal P/NP, open matter 033, sandbox receipts", 500, 599),
                      ("G. Sheet 002 theorems 1–20 (ids 601–620)", 600, 699),
                      ("H. Sheet 002 Rust engine and receipts (ids 701–703)", 700, 799),
                      ("I. Sonnet extensions (§33–§35): QA/QB/QD, Keystone encodings, DPLL model, fixed-point bits", 800, 899),
                      ("J. GPT Astra proofs and verification receipts (rows 931-939 are Sonnet's B-set pass, see §55)", 900, 999),
                      ("K. ASI Answer Group A, B-claims B-001..B-087 (ids 1001..1087; per-claim status in ledger/B_CLAIM_STATUS_SONNET.md), Sonnet", 1000, 1099),
                      ("L. Sonnet follow-ups to the B-claims (ids 1101..1199)", 1100, 1199),
                      ("M. ASI Answer Group B, B-088..B-140 (ids 1288..1340 = 1200 + B number; per-claim text in ledger/B_CLAIM_STATUS_GROUP_B.md), Sonnet and GPT Astra", 1200, 1399),
                      ("N. Sheet 003 offered Lean propositions (1401–1420)", 1401, 1420),
                      ("O. Sheet 003 routes and tagged claims (1470, 1473–1501)", 1470, 1501),
                      ("P. Sheet 003 occurrences of earlier tags 009 and 062", 1700, 1799),
                      ("Q. Follow-ups and peer receipts (1800–1899)", 1800, 1899),
                      ("R. ASI Part A answers and paths", 2000, 2059),
                      ("Sheet 006 tagged claims (full source)", 8641, 8793),
                      ("Sheet 006 original theorem offers", 8901, 8920),
                      ("Sheet 006 extensions and source review", 8951, 8956),
                      ("Sheet 007 tagged claims (full source)", 9002, 9201),
                      ("Sheet 007 original theorem offers", 9301, 9320),
                      ("Sheet 007 ten gates", 9401, 9410),
                      ("Group F original tagged claims, including B-160", 13160, 13201),
                      ("Group F theorem offers", 13301, 13312),
                      ("Sheet 013 received theorem offers and incomplete sixth", 13321, 13326),
                      ("Layer 52 review and constructive extensions", 13401, 13408),
                      ("Answer Group E tagged claims", 12141, 12182),
                      ("Answer Group E theorem offers", 12201, 12215),
                      ("Answer Group E extensions", 12301, 12311),
                      ("Part F certificates, exact-cover separation and verifier control rank", 12501, 12511),
                      ("Part H signed transfer, support and certificates", 12701, 12708),
                      ("Part G quadratic counting, pinning and Euclidean feasibility", 12601, 12607),
                      ("Sheet 010 tagged claims", 10923, 10941),
                      ("Sheet 010 total residual and near-polar bounds", 10942, 10943),
                      ("Sheet 010 local optimality and polar variance", 12801, 12808),
                      ("Sheet 008 tagged claims and empirical gates", 10202, 10307),
                      ("Sheet 008 source receipts and mixed-witness extension", 10401, 10404),
                      ("Sheet 008 affine counting, certificates and source audit", 10501, 10508),
                      ("Sheet 007 extensions and source review", 9451, 9459),
                      ("Layer 45 preview slots from Sheets 006 and 007", 8165, 8201),
                      ("Layer 45 received proof offers", 8301, 8315),
                      ("Layer 45 claim and question review", 8401, 8415),
                      ("Clause interfaces, radius search and moment geometry (§131–§133)", 8001, 8011),
                      ("Layer 38 Sheet 004 tagged claims", 4066, 4130),
                      ("Layer 38 Sheet 004 submitted Lean propositions", 4201, 4220),
                      ("Layer 38 Sheet 004 BA questions and forecasts", 4301, 4350),
                      ("T. ASI Part C claims, including the repeat of B-059", 7059, 7174),
                      ("U. ASI Part C source offers", 7201, 7222),
                      ("S. Source reconciliation and additional results (§124)", 6000, 6099),
                      ("T. Direct Sheet 003 claim rows", 73, 100),
                      ("U. Additional follow-ups", 1600, 1699)]
assigned = set(range(1, 73))
for title, lo, hi in groups:
    assigned.update(range(lo, hi + 1))
unassigned = [e for e in entries if e[0] not in assigned]
tables = [(title, section(lo, hi)) for title, lo, hi in groups]
if unassigned:
    tables.append(("Other canonical ledger rows", unassigned))
for title, group in tables:
    w("")
    w(f"## {title}")
    w("")
    w("| id | status | Lean | status note |")
    w("|---|---|---|---|")
    for i, st, names, note in group:
        ln = ", ".join(f"`{n}`" for n in names) if names else "—"
        w(f"| {i} | `{st}` | {ln} | {' '.join(note.replace('|', '/').splitlines())} |")
w("")
w("---")
w(f"Signed: {signer} · {stamp}")
open(os.path.join(root, "ledger", "CLAIMS_LEDGER.md"), "w", encoding="utf-8").write("\n".join(out) + "\n")
print("entries:", len(entries), dict(counts))
print("labeled 1..40 present:", sorted(e[0] for e in section(1, 40)) == list(range(1, 41)))


# Preserve the entire repository-wide outstanding set, including historical overlaps.
with open(os.path.join(root, "ledger", "PENDING_PROOFS.tsv"), "w", encoding="utf-8", newline="") as pending:
    writer = csv.writer(pending, delimiter="\t", lineterminator="\n")
    writer.writerow(("ledger_id", "status", "lean_handles", "canonical_note"))
    for number, status, handles, note in sorted(entries):
        if status in ("partlyProved", "openMatter"):
            writer.writerow((number, status, " ".join(handles), " ".join(note.split())))
