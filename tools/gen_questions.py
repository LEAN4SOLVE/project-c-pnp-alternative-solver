#!/usr/bin/env python3
"""Generate ledger/OPEN_QUESTIONS.tsv and .md from tools/open_questions_data.py.  Signed: Sonnet.
Usage: python3 -I tools/gen_questions.py <repo_root> <utc_stamp> [signer]
A = how well answered now (1-10, literature included); P = how fully our Lean corresponds to a perfect proof (0-5)."""
# GPT Astra · 2026-11-25T03:40:10Z: credit all three maintainers in the report.
import os, sys, importlib.util, json, re
from pathlib import Path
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
locations = {}
for record in (Path(root) / "ledger/ASI_ANSWER_LOCATIONS.jsonl").read_text(encoding="utf-8").splitlines():
    entry = json.loads(record)
    locations[entry["question"]] = f"../{entry['source']}#L{entry['source_line']}"
rows = ["id\titems\tsheets\tclass\tA(1-10)\tP(0-5)\tlean_handle\twhy\tquestion"]
md = ["# Question register — official ASI questions and local follow-ups", "",
      f"Generated {stamp} by {signer} from `tools/open_questions_data.py` (`tools/gen_questions.py`). Question authors and score audits include Sonnet, Fable and GPT Astra (see the stable question data and rationale column); any entity may revise them in `tools/open_questions_data.py` and re-run this generator.", "",
      "**A (1–10)** how well the question is answered NOW, counting the literature (1 = nothing known … 10 = fully answered).  ",
      "**P (0–5)** how fully OUR Lean material corresponds to a perfect proof at the fullest resolution: 0 not even formally stated · 1 formal statement only · 2 ingredients proved · 3 main lemmas proved · 4 complete modulo one named residual · 5 perfect (all N, no `sorry`).",
      "Class: Q = equals or entails a P-vs-NP-level question · F = known theorem not yet in Lean · M = open mathematics · H = hardware · E = empirical constant · V = vague/non-propositional.", "",
      "Sheet 003 uses the separate official series Q-C1 through Q-C7. The preceding ASI answer groups run through Q90. The ten earlier local follow-ups formerly labeled Q79–Q88 are now Q91–Q100, in their original order. An em dash means the official answer has no independent numerical review score yet.", "",
      "| Q | items | sheets | class | A | P | question | Lean handle | why this score |", "|---|---|---|---|---|---|---|---|---|"]
ids = [f"Q{i}" for i in range(1, len(Q) + 1)]
source = "preserved/ASI_NP_Sheet_003.md"
sheet = (Path(root) / source).read_text(encoding="utf-8")
diagnostics = {
    "Q-C1": ("097,099", "F", "np003_pair_curvature; np003_trace_zero_not_psd"),
    "Q-C2": ("098", "E", ""),
    "Q-C3": ("100", "F", "np003_face_laplacian"),
    "Q-C4": ("101", "E", "np003_complementary_pair"),
    "Q-C5": ("062", "F", "np003_no_constant_decider; np003_no_witness_stop"),
    "Q-C6": ("095,098", "E", "np003_flat_satisfiable"),
    "Q-C7": ("002,003", "H", ""),
}
for line_number, line in enumerate(sheet.splitlines(), 1):
    match = re.match(r"^\d+\. .*?— (Q-C[1-7]) \((.*?)\)\]", line)
    if match:
        label, title = match.groups()
        if label in ids:
            raise ValueError(f"Duplicate official diagnostic {label}")
        items, category, handles = diagnostics[label]
        ids.append(label)
        locations[label] = f"../{source}#L{line_number}"
        Q.append((items, "3", category, title, None, None, handles,
                  "See NP003_REVIEW.md for the answer and verification scope."))
if set(ids[-7:]) != set(diagnostics):
    raise ValueError("Sheet 003 diagnostic numbering changed")

# Keep local follow-ups when regenerating the public question register.
for identifier, item in m.FOLLOW_UPS:
    ids.append(identifier)
    Q.append(item)
    locations[identifier] = "QUESTIONS_CODEX_JQ93_ONWARD.md"
for identifier, (items, sh, cl, q, a, p, h, why) in zip(ids, Q):
    a = a if a is not None else "—"
    p = p if p is not None else "—"
    rows.append(f"{identifier}\t{items}\t{sh}\t{cl}\t{a}\t{p}\t{h}\t{why}\t{q}")
    label = f"[{identifier}]({locations[identifier]})" if identifier in locations else identifier
    md.append(f"| {label} | {items} | {sh} | {cl} | {a} | {p} | {q.replace('|','/')} | {h.replace('|','/')} | {why} |")
n = len(Q); import collections
c = collections.Counter(x[2] for x in Q)
md += ["", f"{n} questions. By class: " + ", ".join(f"{k}: {v}" for k, v in sorted(c.items())) + f". Mean among scored entries: A = {sum(x[4] for x in Q if x[4] is not None)/sum(x[4] is not None for x in Q):.1f}, mean P = {sum(x[5] for x in Q if x[5] is not None)/sum(x[5] is not None for x in Q):.1f}.", "", f"Signed: {signer} · {stamp}"]
open(os.path.join(root, "ledger", "OPEN_QUESTIONS.tsv"), "w", encoding="utf-8").write("\n".join(rows) + "\n")
open(os.path.join(root, "ledger", "OPEN_QUESTIONS.md"), "w", encoding="utf-8").write("\n".join(md) + "\n")
print(n, dict(c))
