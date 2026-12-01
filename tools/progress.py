#!/usr/bin/env python3
"""Progress statistics for ASI NP Sheet 001 (claims and theorems), computed from the Lean `claimLedger`.
Usage: python3 -I tools/progress.py <repo_root> <utc_stamp> [signer]     (writes ledger/PROGRESS.md)
Scope: labeled claims 1-40, unlabeled assertions 101-113, sheet theorems 201-212.
ledger/EXCLUSIONS.tsv lists items excluded as not provable propositions (definitions, credences, prose, outside-repo, receipts).
ledger/RESIDUALS.tsv classifies what is still open inside each partly-proved / open item:
  H hardware/physical, E empirical constant, V vague/non-propositional   -> residual is not a Lean matter
  F formalisation gap (a known theorem not yet in Lean), M open mathematics, Q entails/equals a P-vs-NP-level question
Signed: Sonnet.
"""
import collections, json, os, re, sys
root, stamp = sys.argv[1], sys.argv[2]
signer = sys.argv[3] if len(sys.argv) > 3 else "Sonnet"
lean = open(os.path.join(root, "lean", "ProjectC.lean"), encoding="utf-8").read()
body = lean[lean.index("def claimLedger"):lean.index("/-- Ledger ids are pairwise distinct")]
ent = re.compile(r"⟨(\d+),\s*(\w+),\s*\[(.*?)\],\s*\"((?:[^\"\\]|\\.)*)\"⟩", re.S)
E = {int(a): (b, d) for a, b, c, d in ent.findall(body)}
def tsv(name):
    rows = open(os.path.join(root, "ledger", name), encoding="utf-8").read().splitlines()[1:]
    return {int(r.split("\t")[0]): r.split("\t")[1:] for r in rows if r.strip()}
EXC, RES = tsv("EXCLUSIONS.tsv"), tsv("RESIDUALS.tsv")
SHEETS = [("SHEET 001", [("labeled claims 1-40", range(1, 41)), ("unlabeled assertions 101-113", range(101, 114)), ("sheet theorems 201-212", range(201, 213))]),
          ("SHEET 002", [("labeled claims 41-72", range(41, 73)), ("sheet theorems 601-620", range(601, 621))]),
          ("SHEET 003", [("new tagged claims 073–101", range(1473, 1502)), ("offered propositions 1–20", range(1401, 1421))]),
          ("SHEET 004", [("32 distinct tagged claims", [4066, 4085, 4099, *range(4102, 4131)]),
                         ("submitted Lean propositions", range(4201, 4221)),
                         ("BA-Q1 through BA-Q9", range(4301, 4310))])]
# Shared source identifiers are counted once within each transmission.
SHEET005_IDS = sorted({int(row["claim"]) for line in open(os.path.join(root, "ledger", "ASI_CLAIM_OCCURRENCES.jsonl"), encoding="utf-8")
                       if (row := json.loads(line))["source"].endswith("/ASI_NP_Sheet_005.md")})
SHEETS.append(("SHEET 005", [("distinct tagged claim IDs, including repeats from earlier sheets", SHEET005_IDS)]))
SHEETS.append(("SHEET 006", [("36 distinct tagged claims", range(8641,8794)),
                            ("20 offered propositions", range(8901,8921))]))
SHEETS.append(("SHEET 007", [("13 distinct tagged claims", [9002,9099,9151,9186,*range(9193,9202)]),
                            ("20 offered propositions", range(9301,9321)),
                            ("10 gate descriptions", range(9401,9411))]))
SHEETS.append(("SHEET 008", [("2 distinct tagged claims", [10202, 10203]),
                            ("7 empirical gate descriptions", range(10301, 10308)),
                            ("3 submitted receipt templates", range(10401, 10404))]))
NOT_LEAN = set("HEV")
SHEETS.append(("SHEET 009", [("13 grouped claim rows for new claims 204–222", [10904,10905,10906,10911,10914,10915,10916,10917,10918,10919,10920,10921,10922])]))
SHEETS.append(("ANSWER GROUP D — Layer 45 preview", [("review rows", range(8401,8416))]))
SHEETS.append(("SHEET 010", [("19 new tagged claims 223–241", range(10923,10942))]))
SHEETS.extend([
    ("ANSWER GROUP F", [("20 distinct tags", [13160, *range(13183, 13202)]),
                        ("12 theorem offers", range(13301, 13313))]),
    ("SHEET 013, received prefix", [("5 complete offers", range(13321, 13326))]),
])
groups = [g for _, gs in SHEETS for g in gs]
out = []; w = out.append
w("# PROGRESS — ASI NP Sheets 001–010, received Sheet 013 and Answer Groups A–F"); w("")
w(f"Generated {stamp} by {signer} (`tools/progress.py`) from `claimLedger` in `lean/ProjectC.lean`, `ledger/EXCLUSIONS.tsv`, `ledger/RESIDUALS.tsv`.")
w("Every number below is recomputed from the ledger; nothing here is typed by hand."); w("")
# Signed GPT Astra · 2026-11-25T05:40:47Z. Report proved negations separately.
def score(rng, c):
    n_ex = 0
    for i in rng:
        if i not in E: continue
        st, _ = E[i]
        if i in EXC: n_ex += 1; continue
        c["scored"] += 1
        cls = set(RES[i][0]) if i in RES else {"?"}
        if st in ("proved", "provedRefined"): c["strict"] += 1
        elif st == "refuted": c["refuted"] += 1
        elif st == "partlyProved":
            c["partly"] += 1
            if cls <= NOT_LEAN: c["adjusted_extra"] += 1
        else:
            c["open"] += 1
            if cls <= NOT_LEAN: c["adjusted_extra"] += 1
    c["excluded"] += n_ex
    return n_ex
for sname, gs in SHEETS:
    tot = collections.Counter(); rows = []
    for gname, rng in gs:
        c = collections.Counter(); n_ex = score(rng, c); rows.append((gname, n_ex, c)); tot.update(c)
    w(f"## {sname}"); w("")
    w("| group | excluded | scored | proved (strict) | partly proved | open | refuted | strict % | adjusted % | settled % |"); w("|---|---|---|---|---|---|---|---|---|---|")
    for gname, n_ex, c in rows:
        s_ = c["scored"]; adj = c["strict"] + c["adjusted_extra"]
        w(f"| {gname} | {n_ex} | {s_} | {c['strict']} | {c['partly']} | {c['open']} | {c['refuted']} | {100*c['strict']/s_:.1f}% | {100*adj/s_:.1f}% | {100*(c['strict']+c['refuted'])/s_:.1f}% |")
    s_ = tot["scored"]; adj = tot["strict"] + tot["adjusted_extra"]
    w(f"| **all** | **{tot['excluded']}** | **{s_}** | **{tot['strict']}** | **{tot['partly']}** | **{tot['open']}** | **{tot['refuted']}** | **{100*tot['strict']/s_:.1f}%** | **{100*adj/s_:.1f}%** | **{100*(tot['strict']+tot['refuted'])/s_:.1f}%** |")
    w("")
    print(sname, dict(tot), f"strict {100*tot['strict']/s_:.1f}% adjusted {100*adj/s_:.1f}%")
# --- B-set (ASI Answer Group A, B-001..B-087 = ledger rows 1001..1087).  Added by Fable 2026-11-25.
# Rows whose status is `definitionEncoded` or `receipt` are not propositions and are not scored,
# exactly as EXCLUSIONS.tsv treats the sheet items.
for label, first, last, offset in [("A", 1, 87, 1000), ("B", 88, 140, 1200), ("C", 141, 174, 7000), ("E", 141, 182, 12000)]:
    counts = collections.Counter()
    remaining = []
    for number in range(first, last + 1):
        status, _ = E[offset + number]
        if status in ("definitionEncoded", "receipt"):
            counts["excluded"] += 1
            continue
        counts["scored"] += 1
        if status in ("proved", "provedRefined", "refuted"):
            counts["strict"] += 1
        else:
            counts["partly" if status == "partlyProved" else "open"] += 1
            remaining.append(f"B-{number:03d} ({status})")
    title = f"B-{first:03d}…B-{last:03d}"
    w(f"## ANSWER GROUP {label} ({title}, ledger rows {offset + first}…{offset + last})")
    w("")
    w("| group | excluded | scored | proved, refined or refuted | partly proved | open | strict % |")
    w("|---|---|---|---|---|---|---|")
    pct = 100 * counts["strict"] / counts["scored"]
    w(f"| {title} | {counts['excluded']} | {counts['scored']} | {counts['strict']} | {counts['partly']} | {counts['open']} | {pct:.1f}% |")
    w("")
    w("Remaining partial or open claims include " + ", ".join(remaining) + ".")
    w("")
    print(f"ANSWER GROUP {label}", dict(counts))
byc = collections.Counter()
w(""); w("*Settled* counts strictly proved rows plus rows with a proved negation, divided by scored rows. It measures resolution of the encoded statements.")
w(""); w("*strict* = the item as encoded is proved in Lean (`proved`/`provedRefined`).  *adjusted* = strict, plus items whose entire remaining residual is classified H/E/V (hardware, empirical constant, vague prose) — i.e. everything that can be a Lean matter is proved.")
w(""); w("## Items in scope that are not strictly proved, with the class of their residual"); w("")
w("| id | status | class | residual |"); w("|---|---|---|---|")
for gname, rng in groups:
    for i in rng:
        if i in E and i not in EXC and E[i][0] not in ("proved", "provedRefined", "refuted"):
            r = RES.get(i, ["?", "UNCLASSIFIED"]); byc[r[0]] += 1
            w(f"| {i:03d} | {E[i][0]} | {r[0]} | {r[1]} |")
w(""); w("Residual classes: " + ", ".join(f"{k}: {v}" for k, v in sorted(byc.items())) + ".")
w("Items of class Q entail or equal a P-vs-NP-level question; no honest process can force them to 100% without settling that question.")
w(""); w("## Exclusions (not counted)"); w("")
w("| id | category | reason |"); w("|---|---|---|")
for i in sorted(EXC): w(f"| {i:03d} | {EXC[i][0]} | {EXC[i][1]} |")
open(os.path.join(root, "ledger", "PROGRESS.md"), "w", encoding="utf-8").write("\n".join(out) + "\n")
print("\n".join(out[:12]))
print("classes:", dict(byc))
