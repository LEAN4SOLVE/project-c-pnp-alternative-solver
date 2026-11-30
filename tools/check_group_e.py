"""Verify Group E byte preservation, indices, proof handles and exact replay records."""
import csv
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
INDEX = ROOT / "ledger"
REVIEW = INDEX / "group-e"
SOURCE = "preserved/ASI_Answer_GroupE.md"


def indexed(name):
    return [entry for line in (INDEX / name).read_text().splitlines()
            if (entry := json.loads(line))["source"] == SOURCE]


def tsv(path):
    with path.open() as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def main():
    raw = (ROOT / SOURCE).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == "e8aeb03bdc56e9ac12b82eb6cf92e894d54495190baddbc04daddab8a8d3796e"
    [block] = indexed("ASI_LEAN_BLOCKS.jsonl")
    code = (ROOT / block["block"]).read_bytes()
    assert hashlib.sha256(code).hexdigest() == block["sha256"]
    assert code == b"".join(raw.splitlines(keepends=True)[block["first_line"]-1:block["last_line"]])
    claims = indexed("ASI_CLAIM_OCCURRENCES.jsonl")
    assert len(claims) == 49
    for occurrence in claims:
        assert raw[occurrence["start_byte"]:occurrence["end_byte"]].decode() == occurrence["verbatim"]
    reviewed = tsv(REVIEW / "claims.tsv")
    expected = {f"B-{i}" for i in range(141, 183)}
    assert len(reviewed) == 42 and {r["source_claim"] for r in reviewed} == expected == {r["claim"] for r in claims}
    offered = tsv(REVIEW / "offers.tsv")
    assert len(offered) == 15
    assert [r["source_name"] for r in offered] == [r["name"] for r in indexed("ASI_OFFERED_THEOREMS.jsonl")]
    text = (ROOT / "lean/ProjectC.lean").read_text()
    body = text.split("def claimLedger :", 1)[1].split("/-- Ledger ids", 1)[0]
    entries = [(int(i), status, re.findall(r"``([\w.]+)", names))
               for i, status, names in re.findall(r'⟨(\d+),\s*(\w+),\s*\[(.*?)\],\s*"', body, re.S)]
    ledger = {i: (status, names) for i, status, names in entries}
    assert len(ledger) == len(entries)
    for entry in [*reviewed, *offered]:
        assert ledger[int(entry["canonical_id"])] == (entry["status"], entry["lean_handles"].split()), entry
    answer_locations = {(r["question"], r["source_line"]) for r in indexed("ASI_ANSWER_LOCATIONS.jsonl")}
    answers = tsv(REVIEW / "answers.tsv")
    assert len(answers) == 74 and {(r["question"], int(r["answer_line"])) for r in answers} == answer_locations
    for entry in answers:
        assert all(int(i) in ledger for i in entry["related_review_rows"].split())
    actual = subprocess.check_output([sys.executable, "-I", REVIEW / "exact_replay.py"])
    assert actual == (REVIEW / "exact-results.txt").read_bytes()
    print("Group E verified: 49 occurrences, 42 claims, 15 offers, 74 answers, lossless text and code, exact replay.")


if __name__ == "__main__":
    main()
