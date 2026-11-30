"""Check the full Sheet 006 source, its canonical ledger and its distinct Lean statements."""
import argparse
import csv
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LEDGER = ROOT / "ledger"
SOURCE = "preserved/ASI_NP_Sheet_006.md"
DIGEST = "9e51b2d498aeb7b5e1b57d8a3d07c988c356de27a4ba2adf66477444efbd71f9"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def records(stem):
    rows = map(json.loads, (LEDGER / (stem + ".jsonl")).read_text().splitlines())
    return [row for row in rows if row["source"] == SOURCE]


def span(raw, offsets, lo, hi):
    a, b = offsets[lo-1], offsets[hi]
    return dict(first_line=lo, last_line=hi, start_byte=a, end_byte=b, sha256=digest(raw[a:b]))


def emit_probe(path, code, offers):
    # The 4.36 port of offer 11 normalizes the cast in Real.log_pow.
    before = "rw [Real.log_pow] at h_log\n  linarith"
    assert code.count(before) == 1
    fixed = code.replace(before, "rw [Real.log_pow] at h_log\n  exact_mod_cast h_log")
    body = fixed[fixed.index("noncomputable section"):].rstrip()
    output = ["import ProjectC", "namespace Sheet006SourceVerification", body,
              "end", "end Sheet006SourceVerification"]
    for i, offer in enumerate(offers, 1):
        name = offer["name"]
        canonical = ("Sheet006." if i == 17 else "") + name
        # Equality of proofs at the uninstantiated forall checks definitional equality of both types.
        output.append(f"example : @Sheet006SourceVerification.{name} = @_root_.{canonical} := rfl")
    path.write_text("\n".join(output) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate the byte-span index")
    parser.add_argument("--emit-lean", type=Path, help="emit twenty source proofs and twenty type checks")
    args = parser.parse_args()
    raw = (ROOT / SOURCE).read_bytes()
    assert len(raw) == 46301 and digest(raw) == DIGEST
    lines = raw.splitlines(keepends=True)
    offsets = [0]
    for line in lines:
        offsets.append(offsets[-1] + len(line))
    claims, offers = records("ASI_CLAIM_OCCURRENCES"), records("ASI_OFFERED_THEOREMS")
    tags = {41, 130, 136, 152, 154, 156, 163, *range(165, 194)}
    assert len(claims) == 41 and {int(x["claim"]) for x in claims} == tags
    for x in claims:
        assert raw[x["start_byte"]:x["end_byte"]].decode() == x["verbatim"]
    assert [int(re.match(r"pnp_unified_thm(\d+)_", x["name"])[1]) for x in offers] == list(range(1,21))
    block, = records("ASI_LEAN_BLOCKS")
    code = (ROOT / block["block"]).read_bytes()
    assert code == b"".join(lines[block["first_line"]-1:block["last_line"]]) and digest(code) == block["sha256"]
    review = list(csv.DictReader((LEDGER / "SHEET006_REVIEW.tsv").open(), delimiter="\t"))
    assert [int(r["ledger_id"]) for r in review] == [*(8600+i for i in sorted(tags)), *range(8901,8921), *range(8951,8957)]
    canonical = (ROOT / "lean/ProjectC.lean").read_text()
    items = []
    for row in review:
        number = int(row["ledger_id"])
        names = ", ".join(chr(96)*2+n for n in row["lean_handles"].split())
        assert f"⟨{number}, {row['status']}, [{names}]," in canonical, number
        if number < 8900:
            occ = [c for c in claims if int(c["claim"])+8600 == number]
            assert row["occurrences"].split(",") == [str(c["occurrence"]) for c in occ]
        if 8901 <= number <= 8920:
            offer = offers[number-8901]
            assert row["lean_handles"] == ("Sheet006." if number == 8917 else "")+offer["name"]
            assert str(offer["source_line"]) == row["source_lines"]
        spans = []
        for part in row["source_lines"].split(";"):
            bounds = [int(i) for i in part.split("-")]
            spans.append(span(raw, offsets, bounds[0], bounds[-1]))
        items.append(dict(ledger_id=number, spans=spans))
    sections = [(1,"Opening")]+[(i,l.decode().strip()) for i,l in enumerate(lines,1) if l.startswith(b"# PART ")]
    def sections_between(heads, end):
        return [dict(label=label, **span(raw, offsets, lo, hi-1))
                for ((lo,label), (hi,_)) in zip(heads, heads[1:]+[(end+1,"")])]
    parts = sections_between(sections, len(lines))
    assert b"".join(raw[p["start_byte"]:p["end_byte"]] for p in parts) == raw
    barriers = [(i,l.decode().strip()) for i,l in enumerate(lines,1) if l.startswith(b"### ")]
    forecasts = [dict(path=label, **span(raw, offsets, line, line))
                 for label, line in zip(("C-1","C-2","C-3","C-4/C-5"), range(122,126))]
    assert len(parts) == 5 and len(barriers) == 7 and all(lines[r["first_line"]-1].startswith(b"| **Path") for r in forecasts)
    index = dict(source=SOURCE, byte_length=len(raw), sha256=DIGEST, sections=parts,
                 barriers=sections_between(barriers,115), forecasts=forecasts, ledger_items=items)
    content = json.dumps(index, ensure_ascii=False, indent=2)+"\n"
    path = LEDGER / "SHEET006_SOURCE_INDEX.json"
    if args.write:
        path.write_text(content)
    else:
        assert path.read_text() == content
    if args.emit_lean:
        emit_probe(args.emit_lean, code.decode(), offers)
    print("Sheet 006 verified: 46,301 bytes, 41 occurrences, 36 distinct tags, 20 source propositions, 62 ledger rows.")


if __name__ == "__main__":
    main()
