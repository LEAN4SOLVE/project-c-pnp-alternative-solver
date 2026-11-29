"""Verify the received Layer 38 source, every indexed byte range, and the canonical port."""
import csv
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = "preserved/ASI_NP_Sheet_004.md"
raw = (ROOT / SOURCE).read_bytes()
assert hashlib.sha256(raw).hexdigest() == "871ab9398886ab26550a4ddf000ea72f28a8f67af92c9cc0c363ed65f44baf3c"
ledger = ROOT / "ledger"


def records(index):
    rows = map(json.loads, (ledger / (index + ".jsonl")).read_text().splitlines())
    return [row for row in rows if row["source"] == SOURCE]


claims = records("ASI_CLAIM_OCCURRENCES")
assert len(claims) == 43 and {int(r["claim"]) for r in claims} == {66, 85, 99, *range(102, 131)}
for row in claims:
    assert raw[row["start_byte"]:row["end_byte"]].decode() == row["verbatim"]

structure = json.loads((ledger / "SHEET004_SOURCE_INDEX.json").read_text())
assert structure["sections"][0]["start_byte"] == 0 and structure["sections"][-1]["end_byte"] == len(raw)
parts = structure["sections"]
assert all(a["end_byte"] == b["start_byte"] for a, b in zip(parts, parts[1:]))
assert [r["label"] for r in structure["answers"]] == [f"BA-Q{i}" for i in range(1, 11)]
for row in parts + structure["breakthroughs"] + structure["answers"]:
    chunk = raw[row["start_byte"]:row["end_byte"]]
    assert hashlib.sha256(chunk).hexdigest() == row["sha256"]
    assert chunk == b"".join(raw.splitlines(keepends=True)[row["first_line"]-1:row["last_line"]])

block, = records("ASI_LEAN_BLOCKS")
code = (ROOT / block["block"]).read_bytes()
assert code == b"".join(raw.splitlines(keepends=True)[block["first_line"]-1:block["last_line"]])
assert hashlib.sha256(code).hexdigest() == block["sha256"]
offers = records("ASI_OFFERED_THEOREMS")
assert [int(re.match(r"pnp_rh_qudit_thm(\d+)_", o["name"])[1]) for o in offers] == list(range(1, 21))
original = code.decode().split("noncomputable section", 1)[1].rstrip()

# Check both the unchanged proofs and the complete localized changes to thms 5 and 20.
edits = [
    ("dsimp [I_GUE]; linarith", "dsimp [I_GUE]; nlinarith [sq_nonneg ε]"),
    ("⟨h15.2.1, h15.2.2⟩", "⟨h15.2.1, h15.2.1 ▸ h15.2.2⟩"),
]
for before, after in edits:
    assert original.count(before) == 1
    original = original.replace(before, after)
canonical = (ROOT / "lean/ProjectC.lean").read_text()
assert "noncomputable section" + original in canonical

entries = canonical.split("def claimLedger :", 1)[1].split("/-- Ledger ids", 1)[0]
ids = list(map(int, re.findall(r"⟨(\d+),\s*\w+,\s*\[", entries)))
assert len(ids) == len(set(ids))
assert {4066, 4085, 4099, *range(4102, 4131), *range(4201, 4221), *range(4301, 4311), 4350} <= set(ids)
audit = list(csv.DictReader((ledger / "ASI_MATCH_AUDIT.tsv").read_text().splitlines(), delimiter="\t"))
matched = [r for r in audit if r["source"] == SOURCE]
assert len(matched) == 73
assert {r["item"] for r in matched if r["kind"] == "offered theorem"} == {o["name"] for o in offers}
print("Sheet 004 verified: 49,313 bytes, 43 tagged occurrences, 32 claim IDs, 10 BA answers, 20 exact statements, two proof-line repairs.")
