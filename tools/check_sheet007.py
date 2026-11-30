"""Verify Sheet 007 byte spans, gate dependencies, claim statuses and all submitted Lean types."""
import argparse
import csv
from hashlib import sha256
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LEDGER = ROOT / "ledger"
SOURCE = "preserved/ASI_NP_Sheet_007.md"
DIGEST = "6f58de8409315eed196f80160a0e61a68d43d2acd219200e18c02213c5606c84"
TAGS = [2, 99, 151, 186, 193, *range(194, 202)]


def transmission(index):
    return [r for line in (LEDGER / (index + ".jsonl")).read_text().splitlines()
            if (r := json.loads(line))["source"] == SOURCE]


def expand_citations(line):
    result = []
    for family, first, last in re.findall(r"`(\w+_thm)(\d+)`(?:–`(\d+)`)?", line):
        result.extend(f"{family}{i}" for i in range(int(first), int(last or first) + 1))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--emit-lean", type=Path)
    args = parser.parse_args()
    raw = (ROOT / SOURCE).read_bytes()
    assert len(raw) == 43188 and sha256(raw).hexdigest() == DIGEST
    lines = raw.splitlines(keepends=True)
    offsets = [0]
    for line in lines:
        offsets.append(offsets[-1] + len(line))

    def span(lo, hi):
        left, right = offsets[lo - 1], offsets[hi]
        return dict(first_line=lo, last_line=hi, start_byte=left, end_byte=right,
                    sha256=sha256(raw[left:right]).hexdigest())

    claims = transmission("ASI_CLAIM_OCCURRENCES")
    assert len(claims) == 22 and sorted({int(c["claim"]) for c in claims}) == TAGS
    for c in claims:
        assert raw[c["start_byte"]:c["end_byte"]].decode() == c["verbatim"]
    offers = transmission("ASI_OFFERED_THEOREMS")
    assert [int(re.match(r"pnp_layer41_thm(\d+)_", x["name"])[1]) for x in offers] == list(range(1, 21))
    block, = transmission("ASI_LEAN_BLOCKS")
    code = (ROOT / block["block"]).read_bytes()
    assert code == b"".join(lines[block["first_line"]-1:block["last_line"]])
    assert sha256(code).hexdigest() == block["sha256"]
    review = list(csv.DictReader((LEDGER / "SHEET007_REVIEW.tsv").open(), delimiter="\t"))
    ids = [*(9000+i for i in TAGS), *range(9301, 9321), *range(9401, 9411), *range(9451, 9460)]
    assert [int(r["ledger_id"]) for r in review] == ids
    canonical = (ROOT / "lean/ProjectC.lean").read_text()
    canonical_whitespace = " ".join(canonical.split())
    spans = []
    for row in review:
        number = int(row["ledger_id"])
        names = ", ".join("``" + name for name in row["lean_handles"].split())
        assert f"⟨{number}, {row['status']}, [{names}]," in canonical_whitespace, number
        if number < 9300:
            occ = [c for c in claims if int(c["claim"]) == number-9000]
            assert row["occurrences"].split(",") == [str(c["occurrence"]) for c in occ]
        if 9301 <= number <= 9320:
            offer = offers[number-9301]
            assert row["lean_handles"] == offer["name"] and row["source_lines"] == str(offer["source_line"])
        sections = []
        for section in row["source_lines"].split(";"):
            nums = [int(s) for s in section.split("-")]
            sections.append(span(nums[0], nums[-1]))
        spans.append(dict(ledger_id=number, spans=sections))
    starts = [(1, "Opening")] + [(i, l.decode().strip()) for i, l in enumerate(lines, 1) if l.startswith(b"# PART ")]
    parts = [dict(label=label, **span(lo, hi-1)) for ((lo, label), (hi, _))
             in zip(starts, starts[1:] + [(len(lines)+1, "")])]
    assert len(parts) == 5 and b"".join(raw[x["start_byte"]:x["end_byte"]] for x in parts) == raw
    gate_rows = {int(r["ledger_id"]): r for r in review if r["source_item"].startswith("Gate C-")}
    gates = []
    for i, line in enumerate(lines, 1):
        if line.startswith(b"[GATE C-"):
            cites = lines[i].decode().strip()
            expanded = expand_citations(cites)
            assert expanded and len(expanded) == len(set(expanded))
            ordinal = int(re.match(rb"\[GATE C-(\d+):", line)[1])
            lo, hi = map(int, gate_rows[9400+ordinal]["source_lines"].split("-"))
            assert ordinal == len(gates)+1 and lo == i
            gates.append(dict(label=line.decode().strip(), citations=cites, expanded=expanded,
                              **span(lo, hi)))
    assert len(gates) == 10
    union = {n for g in gates for n in g["expanded"]}
    inventory = {re.match(r"(\w+?_thm\d+)_", r["name"])[1] for l in (LEDGER / "ASI_OFFERED_THEOREMS.jsonl").read_text().splitlines()
                 if re.match(r"(\w+?_thm\d+)_", (r := json.loads(l))["name"])}
    assert union <= inventory
    index = dict(source=SOURCE, byte_length=len(raw), sha256=DIGEST, sections=parts, gates=gates,
                 distinct_gate_citations=len(union), ledger_items=spans)
    content = json.dumps(index, ensure_ascii=False, indent=2) + "\n"
    path = LEDGER / "SHEET007_SOURCE_INDEX.json"
    if args.write:
        path.write_text(content)
    else:
        assert path.read_text() == content
    if args.emit_lean:
        body = code.decode().split("noncomputable section", 1)[1].rstrip()
        before = "rw [h_V_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]"
        assert body.count(before) == 1
        body = body.replace(before, before.replace("sum_add", "sum_sub"))
        probe = ["import ProjectC", "namespace Sheet007SourceVerification", "noncomputable section", body,
                 "end", "end Sheet007SourceVerification"]
        for offer in offers:
            name = offer["name"]
            probe.append(f"example : @Sheet007SourceVerification.{name} = @_root_.{name} := rfl")
        args.emit_lean.write_text("\n".join(probe) + "\n")
    print(f"Sheet 007 verified: {len(raw):,} bytes, {len(claims)} occurrences, {len(TAGS)} distinct tags, "
          f"{len(offers)} offers, {len(gates)} gates citing {len(union)} distinct handles, {len(review)} ledger rows.")


if __name__ == "__main__":
    main()
