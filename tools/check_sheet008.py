"""Check Sheet 008 source provenance and reconstruct the per-gate theorem index."""
import argparse
import csv
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "preserved/ASI_NP_Sheet_008.md"
DIGEST = "1fcbd37e4218fc082e261692ed0667a8a97593463690baa13d894878182476cd"


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def index():
    raw = SOURCE.read_bytes()
    assert digest(raw) == DIGEST
    lines = raw.splitlines(keepends=True)
    offsets = [0]
    for line in lines:
        offsets.append(offsets[-1] + len(line))

    def span(first, last):
        lo, hi = offsets[first - 1], offsets[last]
        return dict(first_line=first, last_line=last, start_byte=lo, end_byte=hi,
                    sha256=digest(raw[lo:hi]))

    program = ROOT / "preserved/extracted/ASI_NP_Sheet_008.block1.original.rs"
    assert b"".join(lines[38:822]) == program.read_bytes()
    src = (ROOT / "lean/ProjectC.lean").read_text()
    families = {}
    for name, prefix, number in re.findall(r"^theorem (((?:one_univ_pnp_|pnp_)\w*?thm)(\d+)_\w+)", src, re.M):
        families.setdefault(prefix, {})[int(number)] = name
    assert len(families) == 6 and all(set(f) == set(range(1, 21)) for f in families.values())
    gates = []
    for number in range(1, 8):
        line = 17 + number
        text = lines[line - 1].decode()
        assert text.startswith(f"| **Gate R-{number:02d}")
        refs = text.split(" | ")[2]
        names = []
        for family, lo, hi in re.findall(r"`(\w*thm)(\d+)`(?:–`(\d+)`)?", refs):
            names.extend(families[family][i] for i in range(int(lo), int(hi or lo) + 1))
        assert names
        gates.append(dict(gate=f"R-{number:02d}", row=10300+number, source=span(line, line),
                          assertions=text.rstrip(), cited_theorems=names))
    templates = []
    for ord_, (line, name) in enumerate(
        ((i, m[1]) for i, data in enumerate(lines, 1)
         if (m := re.search(r'lean_code.push_str\("theorem (rust_receipt\w+)', data.decode()))), 1
    ):
        templates.append(dict(name=name, row=10400+ord_, source=span(line,line)))
        assert re.search(r"^theorem " + name + r"\b", src, re.M)
    assert len(templates) == 3
    rows = list(csv.DictReader((ROOT / "ledger/SHEET008_REVIEW.tsv").open(), delimiter="\t"))
    for row in rows:
        entry = re.search(r"⟨" + row["ledger_id"] + r", (\w+), \[(.*?)\],\s*\"(.*?)\"⟩", src)
        assert entry and entry[1] == row["status"] and entry[3].endswith(row["finding"])
        assert re.findall(r"``([\w.]+)", entry[2]) == row["lean_handles"].split()
    labels = {r["ledger_id"] for r in rows}
    with (ROOT / "ledger/SHEET008_SUBCLAIMS.tsv").open() as file:
        details = list(csv.DictReader(file, delimiter="\t"))
    assert len({r["item"] for r in details}) == len(details)
    assert all(r["ledger_id"] in labels and lines[int(r["source_line"])-1].strip() for r in details)
    assert {r["item"].split(".")[0] for r in details} == {"Meta", "Task", *(f"R0{i}" for i in range(1,8))}
    names = sorted(name for members in families.values() for name in members.values())
    cited = set(n for gate in gates for n in gate["cited_theorems"])
    return dict(source=str(SOURCE.relative_to(ROOT)), byte_length=len(raw), sha256=DIGEST,
                rust_fence=span(39,822), project_theorems=names, gate_citations=gates,
                distinct_explicitly_cited=len(cited), source_templates=templates,
                individually_reviewed=len(details),
                tagged_claim_lines=[8,36,835], tasks=[span(831,833),span(834,835),span(836,837)],
                provenance=[span(4,8),span(841,841)])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    result = index()
    target = ROOT / "ledger/SHEET008_SOURCE_INDEX.json"
    data = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
    if args.write:
        target.write_text(data)
    else:
        assert target.read_text() == data
    print(f"{len(result['project_theorems'])} named project theorems, "
          f"{result['distinct_explicitly_cited']} distinct direct gate citations, "
          "7 gate rows, 3 receipt templates and 3 assigned tasks checked")
