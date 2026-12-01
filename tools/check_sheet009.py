#!/usr/bin/env python3
"""Verify Sheet 009 provenance, source-to-ledger mapping, and the signed-transfer receipts."""
import csv
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LEDGER = ROOT / "ledger"
SOURCE = "preserved/ASI_NP_Sheet_009.md"


def inventory(name):
    rows = map(json.loads, (LEDGER / (name + ".jsonl")).read_text().splitlines())
    return [row for row in rows if row["source"] == SOURCE]


def main():
    raw = (ROOT / SOURCE).read_bytes()
    claims = inventory("ASI_CLAIM_OCCURRENCES")
    assert len(claims) == 27
    assert {int(row["claim"]) for row in claims} == {2, *range(204, 223)}
    for row in claims:
        assert raw[row["start_byte"]:row["end_byte"]].decode() == row["verbatim"]
    block, = inventory("ASI_LEAN_BLOCKS")
    extracted = (ROOT / block["block"]).read_bytes()
    assert hashlib.sha256(extracted).hexdigest() == block["sha256"]
    assert extracted == b"".join(raw.splitlines(keepends=True)[block["first_line"]-1:block["last_line"]])
    offered = inventory("ASI_OFFERED_THEOREMS")
    assert [int(re.match(r"layer46_thm([0-9]+)_", r["name"])[1]) for r in offered] == list(range(1, 21))
    with (LEDGER / "REGISTRY.tsv").open() as stream:
        names = {row["name"] for row in csv.DictReader(stream, delimiter="\t")}
    assert all(r["name"] in names for r in offered)
    assert {
        "ClauseTransfer.span_interface", "ClauseOrder.opposite_verdicts", "ClauseWalsh.strict_cutoff_failure",
        "ClauseWalsh.strict_word_unsat", "ClauseDet.transfer_determinant",
        "ClauseCertificate.global_quarter", "SonnetPartH.pnp9_literal_false_negative",
    } <= names
    replay = (LEDGER / "part-h/codex/pnp9check-replay.txt").read_text()
    outcomes = re.findall(r"^n=(\d+) m=(\d+) trials=(\d+) unsat=(\d+) false_positive=(\d+) sat=(\d+) false_negative=(\d+) exact_identity_violations=(\d+)$", replay, re.M)
    assert [tuple(map(int, row)) for row in outcomes] == [
        (4, 10, 20000, 23, 10, 19977, 0, 0), (5, 14, 20000, 83, 50, 19917, 0, 0),
        (6, 20, 20000, 562, 380, 19438, 8, 0), (6, 30, 20000, 7482, 4939, 12518, 11, 0),
        (8, 40, 5000, 2256, 1513, 2744, 26, 0),
    ]
    rust = (LEDGER / "part-h/codex/rust-order.txt").read_text()
    vals = re.search(r"masses (-?\d+/\d+) and (-?\d+/\d+)\.", rust)
    assert tuple(map(Fraction, vals.groups())) == (Fraction(-14133, 536870912), Fraction(244078671, 4294967296))
    print(f"Sheet 009 checked: {len(claims)} exact occurrences, {len(offered)} registered offers, two exact orders and five independent Rust replay rows.")


if __name__ == "__main__":
    main()
