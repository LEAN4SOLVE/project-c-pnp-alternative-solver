"""Cross-reference every preserved claim occurrence and theorem offer with canonical Lean.

Run tools/extract_asi.py --check first. The output preserves repeated tags, source lines,
partial verdicts, and the distinction between a submitted theorem and its surrounding prose.
"""
import argparse
import csv
import io
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEDGER = ROOT / "ledger"
BINDERS = {"lam_rep": "lam", "λ_rep": "lam", "λ₁": "mu1", "λ₂": "mu2", "hλ": "hlam"}


def indexed(stem):
    rows = map(json.loads, (LEDGER / (stem + ".jsonl")).read_text().splitlines())
    return list(rows)


def signature(text, name):
    start = re.search(r"^theorem\s+" + re.escape(name) + r"\b", text, re.M)
    if not start:
        raise ValueError(f"Missing declaration {name}")
    tail = re.sub(r"--[^\n]*", "", text[start.start():])
    depth = 0
    local_bindings = 0
    for token in re.finditer(r"[({⟨\[]|[)}⟩\]]|\blet\b|:=|^theorem\b", tail, re.M):
        value = token.group()
        if value == "theorem" and token.start() > 0:
            raise ValueError(f"Missing proof boundary for {name}")
        if value in ("(", "{", "⟨", "["):
            depth += 1
        elif value in (")", "}", "⟩", "]"):
            depth -= 1
        elif depth == 0 and value == "let":
            local_bindings += 1
        elif depth == 0 and value == ":=":
            if local_bindings == 0:
                break
            local_bindings -= 1
    else:
        raise ValueError(f"Missing proof boundary for {name}")
    statement = tail[:token.start()]
    for source, canonical in BINDERS.items():
        statement = re.sub(r"(?<!\w)" + source + r"(?!\w)", canonical, statement)
    return "".join(statement.split())


def claim_ids(source, tag):
    number = int(tag.split("-")[-1])
    if "ASI_Group_F_and" in source:
        return [13000 + number]
    if "GroupE" in source:
        return [12000 + number]
    if "GroupC" in source:
        return [7000 + number]
    if tag.startswith("B-"):
        return [(1000 if number <= 87 else 1200) + number]
    if "Sheet_010" in source:
        earlier = {2: 2, 74: 1474, 99: 4099, 150: 150, 194: 9194,
                   197: 9197, 212: 10911, 218: 10918}
        return [earlier[number] if number in earlier else 10700 + number]
    if "Sheet_009" in source:
        if number == 2:
            return [2]
        group = {207: 204, 208: 204, 209: 204, 210: 204, 212: 211, 213: 211}
        return [10700 + group.get(number, number)]
    if "Sheet_008" in source:
        return [10000 + number]
    if "Sheet_007" in source:
        return [9000 + number]
    if "Sheet_006" in source:
        return [8600 + number]
    if "Sheet_004" in source:
        return [4000 + number]
    if "Sheet_003" in source:
        return [{9: 1709, 62: 1762}.get(number, 1400 + number), number]
    return [number]


def build():
    canonical = (ROOT / "lean/ProjectC.lean").read_text()
    body = canonical.split("def claimLedger :", 1)[1].split("/-- Ledger ids", 1)[0]
    entries = {
        int(i): (status, tuple(re.findall(r"``([\w.]+)", names)))
        for i, status, names in re.findall(r'⟨(\d+),\s*(\w+),\s*\[(.*?)\],\s*"', body, re.S)
    }
    def mapped(ids):
        return (" | ".join(f"{i} {entries[i][0]}" for i in ids),
                " | ".join(" ".join(entries[i][1]) or "—" for i in ids) or "—")

    output = []
    claims = indexed("ASI_CLAIM_OCCURRENCES")
    for row in claims:
        source, tag = row["source"], row["claim"]
        label = " ".join(filter(None, (tag, row["repeat"])))
        output.append((source, row["first_line"], "claim", label, *mapped(claim_ids(source, tag))))

    offers = indexed("ASI_OFFERED_THEOREMS")
    for row in offers:
        name = row["name"]
        source_text = (ROOT / row["block"]).read_text()
        if "ASI_Group_F_and" in row["source"]:
            if row.get("truncated") or name.startswith("groupF_thm1_"):
                entry = 13326 if row.get("truncated") else 13301
                status, handles = mapped([entry])
                note = "partial source only; reconstruction separate" if entry == 13326 else "original false; corrected premise checked"
                output.append((row["source"], row["source_line"], "offered theorem", name, status + " " + note, handles))
                continue
            if name.startswith("groupF_thm10_"):
                source_text = source_text.replace("λ_cut", "cutWeight").replace("hλ_pos", "hWeight")
        if row["source"].endswith("/ASI_Answer_GroupE.md"):
            ordinal = int(re.match(r"partE_thm(\d+)_", name)[1])
            if ordinal in (2, 11):
                status, handles = mapped([12200 + ordinal])
                output.append((row["source"], row["source_line"], "offered theorem", name,
                               status + " original refuted, corrected theorem checked", handles))
                continue
        if row["source"].endswith("/ASI_NP_Sheet_002.md") and name.startswith(("one_univ_pnp_thm14_", "one_univ_pnp_thm19_")):
            handle = "Sheet002." + name
            source_header = signature(source_text, name)
            restored = signature(canonical, handle).replace("theoremSheet002.", "theorem", 1)
            if restored != source_header:
                raise ValueError(f"Restored source type differs for {name}")
            output.append((row["source"], row["source_line"], "offered theorem", name,
                           "original log-based signature restored and checked", handle))
            continue
        if row["source"].endswith("/ASI_NP_Sheet_007.md") and name.startswith(("pnp_layer41_thm3_", "pnp_layer41_thm5_")):
            # The earlier canonical versions inline local let-binding expressions.
            signature(canonical, name)
            output.append((row["source"], row["source_line"], "offered theorem", name,
                           "type checked by Sheet 007 kernel probe", name))
            continue
        if row["source"].endswith("/ASI_NP_Sheet_006.md"):
            # Four prior statements expand a local let; offer 17 has an extra hypothesis.
            # check_sheet006.py emits a kernel check of every exact source type.
            ordinal = int(re.match(r"pnp_unified_thm(\d+)_", name)[1])
            if ordinal in {2, 3, 5, 7, 17}:
                handle = ("Sheet006." if ordinal == 17 else "") + name
                signature(canonical, handle)
                output.append((row["source"], row["source_line"], "offered theorem", name,
                               "type checked by Sheet 006 kernel probe", handle))
                continue
        if signature(source_text, name) != signature(canonical, name):
            raise ValueError(f"Signature mismatch for {name} at {row['source']}:{row['source_line']}")
        output.append((row["source"], row["source_line"], "offered theorem", name,
                       "signature matches after spacing and binder normalization", name))

    sheet = json.loads((LEDGER / "SHEET004_SOURCE_INDEX.json").read_text())
    for answer in sheet["answers"]:
        ordinal = int(answer["label"].split("Q")[-1])
        output.append((sheet["source"], answer["first_line"], "answer", answer["label"],
                       *mapped([4300 + ordinal])))

    answers = indexed("ASI_ANSWER_LOCATIONS")
    with (LEDGER / "group-f/answers.tsv").open() as stream:
        group_f = {r["question"]: r for r in csv.DictReader(stream, delimiter="\t")}
    group_e = {}
    if any("GroupE" in answer["source"] for answer in answers):
        with (LEDGER / "group-e/answers.tsv").open() as stream:
            group_e = {answer["question"]: answer for answer in csv.DictReader(stream, delimiter="\t")}
    for row in answers:
        source, line, question = row["source"], row["source_line"], row["question"]
        if "GroupE" in source or "ASI_Group_F_and" in source:
            review = (group_e if "GroupE" in source else group_f)[question]
            if int(review["answer_line"]) != line:
                raise ValueError(f"Stale Group E answer span for {question}")
            ids = [int(i) for i in review["related_review_rows"].split()]
            status, handles = mapped(ids)
            output.append((source, line, "ASI answer", question,
                           review["scope"] + ("; related rows: " + status if ids else ""), handles))
            continue
        number = int(question[1:])
        i = (2000 if number <= 40 else 3000) + number
        if i in entries:
            result = mapped([i])
        else:
            # Jointly headed questions share a source span. These are the actual cited
            # claims within it, not a reconstructed verdict for the whole answer.
            end = min((a["source_line"] for a in answers
                       if a["source"] == source and a["source_line"] > line), default=10**9)
            ids = sorted({j for c in claims if c["source"] == source and line <= c["first_line"] < end
                          for j in claim_ids(source, c["claim"])})
            status, names = mapped(ids)
            result = ("per-question peer row absent; tagged claims in answer span: " + (status or "none"), names)
        output.append((source, line, "ASI answer", question, *result))
    stream = io.StringIO()
    writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
    writer.writerow(("source", "line", "kind", "item", "ledger row and status or match", "declarations"))
    writer.writerows(sorted(output))
    return stream.getvalue(), (len(claims), len(offers), len({r["name"] for r in offers}), len(answers) + len(sheet["answers"]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    content, counts = build()
    target = LEDGER / "ASI_MATCH_AUDIT.tsv"
    if args.check:
        if target.read_text() != content:
            raise SystemExit("Stale ASI_MATCH_AUDIT.tsv")
    else:
        target.write_text(content)
    print("%d claim occurrences, %d offered theorem occurrences audited (%d distinct), %d answer locations" % counts)
