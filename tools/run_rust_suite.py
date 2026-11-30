"""Compile all versioned Rust sources, exercise their entry points and preserve evidence."""
import argparse
import concurrent.futures
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
ORIGINAL = "preserved/extracted/ASI_NP_Sheet_008.block1.original.rs"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def run_one(path, compiler, output, workspace):
    source = path.relative_to(ROOT).as_posix()
    key = source.replace("/", "_").removesuffix(".rs")
    work = workspace / key
    work.mkdir()
    text = path.read_bytes()
    main = re.search(rb"^fn main\s*\(", text, re.M)
    tests = re.search(rb"^\s*#\[test\]", text, re.M)
    modes = (["main"] if main else []) + (["test"] if tests else [])
    record = {"source": source, "source_sha256": digest(text), "modes": {}}
    log = bytearray()
    for mode in modes or ["lib"]:
        binary = work / ("runner-" + mode)
        flags = ["--edition=2021", "-O", "--crate-name", "suite_entry"]
        if mode == "lib":
            flags.extend(["--crate-type", "lib"])
        elif mode == "test":
            flags.append("--test")
        build = subprocess.run([compiler, *flags, path, "-o", binary], cwd=work, capture_output=True)
        entry = {"compile_exit": build.returncode, "compiler_warnings": build.stderr.count(b"warning: ")}
        record["modes"][mode] = entry
        if build.returncode:
            log.extend(build.stderr)
            entry["status"] = "compile_failed"
            continue
        if mode == "lib":
            entry["status"] = "library_compiled"
            continue
        args = ["output"] if mode == "main" and path.name in {
            "harmonic_hessian_escape_test.rs", "project_c_empirical_monolith.rs"
        } else []
        proc = subprocess.run([binary, *args], cwd=work, env=dict(os.environ, RUST_BACKTRACE="0"),
                              capture_output=True)
        log.extend(f"[{mode}]\n".encode() + proc.stdout + proc.stderr)
        entry["exit"] = proc.returncode
        entry["status"] = "passed" if proc.returncode == 0 else "run_failed"
        if (source == ORIGINAL and proc.returncode == 101 and
                b"left: 193" in proc.stderr and b"right: 137" in proc.stderr):
            entry["status"] = "expected_source_counterexample"
    statuses = [m["status"] for m in record["modes"].values()]
    record["status"] = next((s for s in statuses if s.endswith("failed")), statuses[0])
    record["generated"] = {}
    for file in sorted(work.rglob("*")):
        if file.is_file() and not file.name.startswith("runner-"):
            rel = file.relative_to(work).as_posix()
            data = file.read_bytes()
            record["generated"][rel] = digest(data)
            artifact = key + "__" + rel.replace("/", "_") + ".gz"
            (output / artifact).write_bytes(gzip.compress(data, mtime=0))
    record["log"] = key + ".txt.gz"
    (output / record["log"]).write_bytes(gzip.compress(log, mtime=0))
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--rustc", default="rustc")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--only", nargs="+", help="selected source basenames")
    args = parser.parse_args()
    compiler = shutil.which(args.rustc)
    if compiler is None or args.jobs <= 0:
        parser.error("rustc and a positive job count are required")
    compiler = str(Path(compiler).resolve())
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    paths = sorted((ROOT / "rust").glob("*.rs")) + sorted((ROOT / "preserved/extracted").glob("*.rs"))
    if args.only:
        paths = [s for s in paths if s.name in args.only]
        if set(args.only) != {s.name for s in paths}:
            parser.error("unknown Rust source")
    version = subprocess.check_output([compiler, "-vV"], text=True)
    with tempfile.TemporaryDirectory(dir=output.parent) as tmp, concurrent.futures.ThreadPoolExecutor(args.jobs) as jobs:
        futures = [jobs.submit(run_one, s, compiler, output, Path(tmp)) for s in paths]
        records = []
        for future in concurrent.futures.as_completed(futures):
            row = future.result()
            records.append(row)
            print(row["source"], row["status"], flush=True)
    report = {"compiler": version, "programs": sorted(records, key=lambda r: r["source"])}
    (output / "results.json").write_text(json.dumps(report, indent=2) + "\n")
    if any(row["status"].endswith("failed") for row in records):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
