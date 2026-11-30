"""Verify a Rust suite run against the working sources, generated files and Lean crosswalk."""
import argparse
import csv
import gzip
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "ledger/sheet008/rust-suite"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def rows(path):
    with path.open() as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", nargs="?", type=Path, default=DATA / "runs")
    run = parser.parse_args().run
    results = json.loads((run / "results.json").read_text())["programs"]
    proofs = {row["name"] for row in rows(ROOT / "ledger/REGISTRY.tsv")}
    declarations = rows(DATA / "duals.tsv")
    for row in declarations:
        for name in row["lean_handles"].split():
            if name not in proofs:
                raise ValueError(f"Unknown theorem {name}")
    sources = {row["rust_source"] for row in declarations}
    actual = {p.relative_to(ROOT).as_posix() for directory in ("rust", "preserved/extracted")
              for p in (ROOT / directory).glob("*.rs")}
    if sources != actual or {r["source"] for r in results} != actual or len(results) != len(actual):
        raise ValueError("Source, theorem crosswalk and run inventories differ")
    for row in results:
        name = row["source"]
        if sha((ROOT / name).read_bytes()) != row["source_sha256"]:
            raise ValueError(f"Source digest mismatch: {name}")
        key = name.replace("/", "_").removesuffix(".rs")
        output = gzip.decompress((run / row["log"]).read_bytes())
        for mode, record in row["modes"].items():
            expected = "library_compiled" if mode == "lib" else "passed"
            if name.endswith("ASI_NP_Sheet_008.block1.original.rs"):
                expected = "expected_source_counterexample"
                if b"left: 193" not in output or b"right: 137" not in output:
                    raise ValueError("Source counterexample did not reproduce")
            if record["status"] != expected or record["compile_exit"]:
                raise ValueError(f"Unexpected outcome: {name} {mode}")
        for rel, digest in row["generated"].items():
            data = gzip.decompress((run / (key + "__" + rel.replace("/", "_") + ".gz")).read_bytes())
            if sha(data) != digest:
                raise ValueError(f"Artifact digest mismatch: {rel}")
            if Path(rel).name in {"ResidualReceipts.lean", "residual-results.tsv", "tseitin-results.tsv"}:
                if (DATA / Path(rel).name).read_bytes() != data:
                    raise ValueError(f"Published output differs: {rel}")
    print(f"{len(results)} Rust sources, archived outputs and Lean crosswalk verified")


if __name__ == "__main__":
    main()
