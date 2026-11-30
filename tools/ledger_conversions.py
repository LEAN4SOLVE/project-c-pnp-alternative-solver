"""Compare old unresolved ledger entries on the first-parent history and a selected result."""
import argparse
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FILE = "lean/ProjectC.lean"
OPEN = {"partlyProved", "openMatter"}
PROVED = {"proved", "provedRefined"}


def git(*args, missing=False):
    p = subprocess.run(["git", "-C", str(ROOT), *args], capture_output=True, text=True)
    if p.returncode and not missing:
        raise RuntimeError(p.stderr.strip())
    return p.stdout


def ledger(source):
    start = source.find("def claimLedger :")
    if start < 0:
        return {}
    end = source.find("/-- Ledger ids", start)
    body = source[start:end if end >= 0 else len(source)]
    return {int(i): status for i, status in re.findall(r"⟨(\d+),\s*(\w+),\s*\[", body)}


def changes(old, new):
    eligible = {i for i, state in old.items() if state in OPEN}
    converted = sorted(i for i in eligible if new.get(i) in PROVED)
    return converted, len(eligible)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("base", help="last peer commit before the work")
    ap.add_argument("target", nargs="?", help="verified result commit (default uses the working canonical file)")
    args = ap.parse_args()
    history, old = [], {}
    for commit in git("rev-list", "--first-parent", "--reverse", args.base).splitlines():
        source = git("show", f"{commit}:{FILE}", missing=True)
        if not source:
            continue
        new = ledger(source)
        ids, size = changes(old, new)
        if size:
            history.append((len(ids), size, commit[:8]))
        old = new
    selected = ledger(git("show", f"{args.target}:{FILE}") if args.target else (ROOT/FILE).read_text())
    ids, size = changes(old, selected)
    print(f"Selected result: {len(ids)}/{size} ({100*len(ids)/size:.2f}%). IDs: {', '.join(map(str,ids))}")
    peak = max(history,key=lambda row: row[0]/row[1])
    count = max(history,key=lambda row: row[0])
    print(f"Earlier largest proportion: {peak[0]}/{peak[1]} ({100*peak[0]/peak[1]:.2f}%) at {peak[2]}")
    print(f"Earlier largest raw count: {count[0]}/{count[1]} at {count[2]}")
    print("Unweighted old-row transitions from partial/open to proved/provedRefined, first parents only. New rows, refutations and repeated prose occurrences are excluded; distinct ledger IDs for the same claim remain distinct.")


if __name__ == "__main__":
    main()
