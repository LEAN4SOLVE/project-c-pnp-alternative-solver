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
import collections, os, re, sys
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
          ("SHEET 002", [("labeled claims 41-72", range(41, 73)), ("sheet theorems 601-620", range(601, 621))])]
groups = [g for _, gs in SHEETS for g in gs]
NOT_LEAN = set("HEV")
out = []; w = out.append
w("# PROGRESS — ASI NP Sheet 001 (claims and theorems)"); w("")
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
bc = collections.Counter(); brows = []
for i in range(1001, 1088):
    if i not in E: continue
    st, _ = E[i]
    if st in ("definitionEncoded", "receipt"): bc["excluded"] += 1; continue
    bc["scored"] += 1
    if st in ("proved", "provedRefined", "refuted"): bc["strict"] += 1
    elif st == "partlyProved": bc["partly"] += 1; brows.append((i, st))
    else: bc["open"] += 1; brows.append((i, st))
if bc["scored"]:
    w("## ANSWER GROUP A (B-claims B-001…B-087, ledger rows 1001…1087)"); w("")
    w("| group | excluded | scored | proved or refuted (strict) | partly proved | open | strict % |"); w("|---|---|---|---|---|---|---|")
    w(f"| **B-001…B-087** | **{bc['excluded']}** | **{bc['scored']}** | **{bc['strict']}** | **{bc['partly']}** | **{bc['open']}** | **{100*bc['strict']/bc['scored']:.1f}%** |")
    w("")
    w("No adjusted column: the B-rows have no residual classification in `ledger/RESIDUALS.tsv` yet, so only the strict figure is honest here.")
    w(""); w("Not strictly settled: " + ", ".join(f"B-{i-1000:03d} ({st})" for i, st in brows) + ".")
    w("")
    print("ANSWER GROUP A", dict(bc), f"strict {100*bc['strict']/bc['scored']:.1f}%")
# --- ASI Answer Group B (new ids B-088..B-140 = ledger rows 1288..1340).  Added by Sonnet 2026-11-25.
gc = collections.Counter(); grows = []
for i in range(1288, 1341):
    if i not in E: continue
    st, _ = E[i]
    if st in ("definitionEncoded", "receipt"): gc["excluded"] += 1; continue
    gc["scored"] += 1
    if st in ("proved", "provedRefined", "refuted"): gc["strict"] += 1
    elif st == "partlyProved": gc["partly"] += 1; grows.append((i, st))
    else: gc["open"] += 1; grows.append((i, st))
if gc["scored"]:
    w("## ANSWER GROUP B (new B-claims B-088…B-140, ledger rows 1288…1340)"); w("")
    w("| group | excluded | scored | proved or refuted (strict) | partly proved | open | strict % |"); w("|---|---|---|---|---|---|---|")
    w(f"| **B-088…B-140** | **{gc['excluded']}** | **{gc['scored']}** | **{gc['strict']}** | **{gc['partly']}** | **{gc['open']}** | **{100*gc['strict']/gc['scored']:.1f}%** |")
    w("")
    w("Repeated Group A ids inside Answer Group B keep their Group A rows and are counted there. Same scoring rule as Group A.")
    w(""); w("Not strictly settled: " + ", ".join(f"B-{i-1200:03d} ({st})" for i, st in grows) + ".")
    w("")
    print("ANSWER GROUP B", dict(gc), f"strict {100*gc['strict']/gc['scored']:.1f}%")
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
