"""Rebuild the Group G companion modules against the repository's pinned Lean project."""
import argparse
import ast
import csv
import hashlib
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MODULES = ("Offers", "Geometry", "Inference", "Rows", "Switch", "SwitchReplay",
           "SwitchCost", "Discovery", "Exchange", "OptimalFace", "SparseCost", "SparseSigns",
           "Separator", "SeparatorGap", "ActualHall", "Audit")


def check_sources():
    meta = json.loads((HERE / "source-index.json").read_text())
    source = (ROOT / meta["source"]).read_bytes()
    assert hashlib.sha256(source).hexdigest() == meta["sha256"]
    offered = source.split(b"```lean\n", 1)[1].split(b"```", 1)[0]
    assert offered == (HERE / "Offers.original.lean.txt").read_bytes()
    assert (HERE / "Offers.lean").read_bytes() == offered.replace(b"\n  decide\n", b"\n  simp\n", 1)
    cnf = [list(map(int, line.split()[:-1])) for line in
           (HERE.parent / "part-m" / "separator.cnf").read_text().splitlines()
           if line and line[0] not in "pc"]
    lean_source = (HERE / "Separator.lean").read_text().splitlines()
    actual = next(line for line in lean_source if line.startswith("def clauses :"))
    assert ast.literal_eval(actual.split(":=", 1)[1].strip()) == cnf
    moment_rows = (HERE / "separator-moments.tsv").read_text().splitlines()
    assert moment_rows[0] == "# scale 6"
    expected = {1: {}, 2: {}, 3: {}}
    for row in moment_rows[1:]:
        *scope, value = map(int, row.split())
        code = sum(v * 25**j for j, v in enumerate(scope))
        expected[len(scope)][code] = value
    for order in expected:
        tree = next(line for line in lean_source if line.startswith(f"def t{order} "))
        entries = {int(k): int(v) for k, v in re.findall(r"if n = (\d+) then \((-?\d+)\)", tree)}
        assert expected[order] == entries
    rows = next(line for line in lean_source if line.startswith("def rows :"))
    rows = ast.literal_eval(rows.split(":=", 1)[1].strip())
    masks = next(line for line in lean_source if line.startswith("def deletionModels :"))
    masks = ast.literal_eval(masks.split(":=", 1)[1].strip())
    records = (HERE / "omitted-rows.tsv").read_text().splitlines()[1:]
    assert len(rows) == len(records) == len(masks) == 12
    for row, m, record in zip(rows, masks, records):
        r, deleted, witness = record.split("\t")
        assert row == ast.literal_eval(r) and m == int(witness)
        assert ast.literal_eval(deleted) == [
            j for j, clause in enumerate(cnf) if all(abs(i) == 24 or i in row for i in clause)]

    panel = list(csv.DictReader((HERE.parent / "part-m" / "results" / "random.tsv").read_text().splitlines(), delimiter="\t"))
    assert len(panel) == 96 and sum(int(r["sat"]) for r in panel) == 72
    assert sum(int(r["decision_probe_calls"]) for r in panel) == 12120
    assert sum(int(r["split_nodes"]) for r in panel) == 108
    assert sum(int(r["plain_split_nodes"]) for r in panel) == 1911
    assert all(int(r["split_nodes"]) == 0 for r in panel if r["sat"] == "0")
    assert sum(r["sat"] == "0" and r["root"] != "Clear" for r in panel) == 22



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rust-only", action="store_true")
    args = parser.parse_args()
    check_sources()
    with tempfile.TemporaryDirectory() as out:
        folder = Path(out)
        if not args.rust_only:
            project = ROOT / "lean"
            def lake_env(*cmd):
                return subprocess.check_output(["lake", "env", *cmd], cwd=project, text=True).strip()
            paths = lake_env("printenv", "LEAN_PATH").split(os.pathsep)
            env = dict(os.environ, LEAN_PATH=os.pathsep.join(
                [out] + [str((project / p).resolve()) for p in paths if p]))
            lean = lake_env("which", "lean")
            for module in MODULES:
                print(f"Verifying {module}", flush=True)
                subprocess.run([lean, "-o", folder / (module + ".olean"), module + ".lean"],
                               check=True, cwd=HERE, env=env)
        subprocess.run([shutil.which("rustc") or "rustc", "--edition=2021", "--test", "-O",
                        HERE / "replay.rs", "-o", folder / "check"], check=True)
        subprocess.run([folder / "check", "--nocapture", "--test-threads=1"], check=True)


if __name__ == "__main__":
    main()
