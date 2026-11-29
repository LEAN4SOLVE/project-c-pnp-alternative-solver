"""Verify the declarations and ledger evidence in the nine recovered Sonnet source fragments."""
import argparse
import csv
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / "preserved/lean-work/sonnet-2026-11-29"
DECL = re.compile(r"^\s*(?:(?:private|protected|noncomputable) )?(theorem|lemma|def|abbrev|structure)\s+([\w.']+)", re.M)
ENTRY = re.compile(r'⟨(\d+),\s*(\w+),\s*\[(.*?)\],\s*"((?:[^"\\]|\\.)*)"⟩', re.S)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit-lean", type=Path, help="emit the original twenty proofs and type comparisons")
    args = parser.parse_args()
    canonical = (ROOT / "lean/ProjectC.lean").read_text()
    names = [n for _, n in DECL.findall(canonical)]
    fragments = sorted(ARCHIVE.glob("S*.lean"))
    assert len(fragments) == 9
    original_names = []
    for i, path in enumerate(fragments):
        content = path.read_text()
        decls = [n for _, n in DECL.findall(content)]
        original_names.extend(decls)
        assert all(names.count(n) == 1 for n in decls), path
        if i == 0:
            assert len(decls) == 20 and all(n.startswith("pnp_rh_qudit_thm") for n in decls)
            if args.emit_lean:
                probe = ["import ProjectC", "namespace Sonnet120Source", content,
                         "end", "end Sonnet120Source"]
                probe.extend(f"example : @Sonnet120Source.{n} = @_root_.{n} := rfl" for n in decls)
                args.emit_lean.write_text("\n".join(probe)+"\n")
        else:
            # Only the subheadings changed, so the registry generator retains the §120 authorship.
            assembled = content.strip().replace("/-! # §120 part", "/-! §120 part", 1)
            assert assembled in canonical, path
    assert len(set(original_names)) == len(original_names) == 116
    body = canonical.split("def claimLedger :",1)[1].split("/-- Ledger ids",1)[0]
    canon = {int(i): set(re.findall(r"``([\w.]+)", hs)) for i, _, hs, _ in ENTRY.findall(body)}
    received = []
    for f in sorted(ARCHIVE.glob("LEDGER*txt")):
        for i, _, hs, _ in ENTRY.findall(f.read_text()):
            original = set(re.findall(r"``([\w.]+)", hs))
            assert original <= canon[int(i)], (i, original - canon[int(i)])
            received.append(int(i))
    assert len(received) == len(set(received)) == 116
    registry = {r["name"] for r in csv.DictReader((ROOT/"ledger/REGISTRY.tsv").open(), delimiter="\t")}
    for path in fragments:
        assert all(n in registry for kind,n in DECL.findall(path.read_text()) if kind in ("theorem","lemma"))
    print("Sonnet recovery verified: nine source files, 116 declarations, all 116 received ledger IDs and their original handles.")


if __name__ == "__main__":
    main()
