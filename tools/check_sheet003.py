"""Check every Sheet 003 offer against its canonical type. Optionally emit the 40-offer version test."""
import argparse
import csv
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = "preserved/ASI_NP_Sheet_003.md"
START = re.compile(r"^theorem (pnp_theory_thm\d+_\w+)", re.M)
RENAMES = {"lam_rep": "lam", "λ_rep": "lam", "λ₁": "mu1", "λ₂": "mu2", "hλ": "hlam"}


def signatures(text):
    found = {}
    for match in START.finditer(text):
        end = text.index(":= by", match.end())
        name = match.group(1)
        if name in found:
            raise ValueError(f"Duplicate declaration {name}")
        signature = text[match.start():end]
        signature = re.sub(r"--[^\n]*", "", signature)
        for before, after in RENAMES.items():
            signature = signature.replace(before, after)
        found[name] = " ".join(signature.split())
    return found


def indexed(stem):
    return [row for line in (ROOT / "ledger" / (stem + ".jsonl")).read_text().splitlines()
            if (row := json.loads(line))["source"] == SOURCE]


def check(output=None):
    canonical = (ROOT / "lean/ProjectC.lean").read_text()
    blocks = indexed("ASI_LEAN_BLOCKS")
    assert len(blocks) == 1
    original = (ROOT / blocks[0]["block"]).read_text()
    offered = signatures(original)
    assert len(offered) == 20 and offered == signatures(canonical)
    assert set(offered) == {row["name"] for row in indexed("ASI_OFFERED_THEOREMS")}
    claims = indexed("ASI_CLAIM_OCCURRENCES")
    ids = {int(row["claim"]) for row in claims}
    assert len(claims) == 41 and ids == {9, 62, *range(73, 102)}
    ledger = canonical.split("def claimLedger :", 1)[1].split("/-- Ledger ids", 1)[0]
    # The two repeated early IDs get separate references for their Sheet 003 occurrences.
    expected = [1709, 1762, 1470, *range(1473, 1502), *range(1401, 1421)]
    with (ROOT / "ledger/claims_verbatim_003.tsv").open() as stream:
        tab = list(csv.reader(stream, delimiter="\t", quoting=csv.QUOTE_NONE))[1:]
    assert [(int(o), int(c), int(b), int(e), json.loads(v)) for o, c, b, e, v in tab] == [
        (c["occurrence"], int(c["claim"]), c["first_line"], c["last_line"], c["verbatim"]) for c in claims]
    for i in expected:
        assert len(re.findall(r"⟨" + str(i) + ",", ledger)) == 1
    if output:
        def section(start, stop):
            begin = canonical.index(start)
            return canonical[begin:canonical.index(stop, begin)].rstrip()
        elements = [
            "import Mathlib\n\nnoncomputable section\nopen Real Matrix",
            section("def Lbc (", "\n\n"),
            section("theorem Lbc_eq_logb_e ", "\n\n"),
            section("section SheetTwo", "/-! ## §33b"),
            "end SheetTwo",
            section("/-! # §91 ", "/-! # §92 "),
            "end",
        ]
        output.write_text("\n\n".join(elements) + "\n")
    print(f"{len(offered)} submitted signatures match, {len(ids)} distinct claims have ledger rows.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit-40", type=Path, metavar="OUTPUT")
    check(parser.parse_args().emit_40)
