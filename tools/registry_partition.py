#!/usr/bin/env python3
"""Exact registry partition without pretending REGISTRY.tsv has a status column."""
from pathlib import Path
import csv, re, collections, json

root = Path(__file__).resolve().parents[1]
reg = root / "ledger" / "REGISTRY.tsv"
ret = root / "ledger" / "REGISTRY_RETIRED.tsv"
src = root / "lean" / "ProjectC.lean"

rows = list(csv.DictReader(reg.open(encoding="utf-8"), delimiter="\t"))
retired = list(csv.DictReader(ret.open(encoding="utf-8"), delimiter="\t"))
text = src.read_text(encoding="utf-8")
decl_names = set(re.findall(r"(?m)^(?:noncomputable )?(?:theorem|lemma|def|abbrev|structure|inductive|instance)\s+([A-Za-z_][A-Za-z0-9_.']*)", text))
ret_names = {r["retired_name"] for r in retired}

live, retired_hit, missing = [], [], []
for r in rows:
    name = r["name"]
    if name in ret_names:
        retired_hit.append(r)
    elif name in decl_names or name.split('.')[-1] in decl_names:
        live.append(r)
    else:
        missing.append(r)

by_author = collections.Counter(r["author"] for r in rows)
out = {
    "registry_rows_excluding_header": len(rows),
    "registry_lines_including_header": len(rows) + 1,
    "retired_file_rows": len(retired),
    "name_occurs_in_canonical_source": len(live),
    "name_listed_as_retired": len(retired_hit),
    "not_found_in_source_or_retired_file": len(missing),
    "author_counts": dict(by_author),
    "retired_names": [r["name"] for r in retired_hit],
    "missing_names": [r["name"] for r in missing],
}
classified = []
for r in rows:
    name = r["name"]
    if name in ret_names:
        status = "retired"
    elif "open_matter" in name:
        status = "open-matter"
    elif "Registry" in name or name.endswith("_size") or name.endswith("_nodup"):
        status = "meta"
    elif name in {x["name"] for x in live} or name.split('.')[-1] in decl_names:
        status = "live-or-alias"
    else:
        status = "registry-only"
    classified.append({**r, "computed_status": status})
out["computed_status_counts"] = dict(collections.Counter(r["computed_status"] for r in classified))
print(json.dumps(out, indent=2, ensure_ascii=False))
