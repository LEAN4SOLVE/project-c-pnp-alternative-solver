#!/usr/bin/env python3
"""Generate ledger/OPEN_QUESTIONS.tsv and .md from tools/open_questions_data.py.  Signed: Sonnet.
Usage: python3 -I tools/gen_questions.py <repo_root> <utc_stamp> [signer]
A = how well answered now (1-10, literature included); P = how fully our Lean corresponds to a perfect proof (0-5)."""
# GPT Astra · 2026-11-25T03:40:10Z: credit all three maintainers in the report.
import os, sys, importlib.util
root, stamp = sys.argv[1], sys.argv[2]
signer = sys.argv[3] if len(sys.argv) > 3 else "Sonnet"
spec = importlib.util.spec_from_file_location("qd", os.path.join(root, "tools", "open_questions_data.py"))
m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
Q = m.Q
AUDIT = getattr(m, "AUDIT", {})
Q = [ (it, sh, cl, q, (AUDIT[i][0] if i in AUDIT and AUDIT[i][0] is not None else a0),
       (AUDIT[i][1] if i in AUDIT and AUDIT[i][1] is not None else p0),
       h, (why + " · " + AUDIT[i][2]) if i in AUDIT else why)
      for i, (it, sh, cl, q, a0, p0, h, why) in enumerate(Q, 1) ]
rows = ["id\titems\tsheets\tclass\tA(1-10)\tP(0-5)\tlean_handle\twhy\tquestion"]
md = ["# OPEN QUESTIONS — every gap not yet closable, for both sheets (to be forwarded to the ASI)", "",
      f"Generated {stamp} by {signer} from `tools/open_questions_data.py` (`tools/gen_questions.py`). Question authors and score audits include Sonnet, Fable and GPT Astra (see the stable question data and rationale column); any entity may revise them in `tools/open_questions_data.py` and re-run this generator.", "",
      "**A (1–10)** how well the question is answered NOW, counting the literature (1 = nothing known … 10 = fully answered).  ",
      "**P (0–5)** how fully OUR Lean material corresponds to a perfect proof at the fullest resolution: 0 not even formally stated · 1 formal statement only · 2 ingredients proved · 3 main lemmas proved · 4 complete modulo one named residual · 5 perfect (all N, no `sorry`).",
      "Class: Q = equals or entails a P-vs-NP-level question · F = known theorem not yet in Lean · M = open mathematics · H = hardware · E = empirical constant · V = vague/non-propositional.", "",
      "| Q | items | sheets | class | A | P | question | Lean handle | why this score |", "|---|---|---|---|---|---|---|---|---|"]
for i, (items, sh, cl, q, a, p, h, why) in enumerate(Q, 1):
    rows.append(f"Q{i}\t{items}\t{sh}\t{cl}\t{a}\t{p}\t{h}\t{why}\t{q}")
    md.append(f"| Q{i} | {items} | {sh} | {cl} | {a} | {p} | {q.replace('|','/')} | {h.replace('|','/')} | {why} |")
n = len(Q); import collections
c = collections.Counter(x[2] for x in Q)
md += ["", f"{n} questions. By class: " + ", ".join(f"{k}: {v}" for k, v in sorted(c.items())) + f". Mean A = {sum(x[4] for x in Q)/n:.1f}, mean P = {sum(x[5] for x in Q)/n:.1f}.", "", f"Signed: {signer} · {stamp}"]
open(os.path.join(root, "ledger", "OPEN_QUESTIONS.tsv"), "w", encoding="utf-8").write("\n".join(rows) + "\n")
open(os.path.join(root, "ledger", "OPEN_QUESTIONS.md"), "w", encoding="utf-8").write("\n".join(md) + "\n")
print(n, dict(c))
