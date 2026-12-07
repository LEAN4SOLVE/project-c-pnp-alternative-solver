#!/usr/bin/env python3
"""Fable 2026-12-06T23:50:00Z, corrected 2026-12-07: the first version counted only theorems as
live, so two live Prop-valued DEFINITIONS were reported as retired names.  Every declaration kind
now counts.
  ledger/REGISTRY.tsv is append-only BY DESIGN: tools/gen_registry.py
never prunes, because internal ids are stable and must never be reused, so a retired name keeps its
id for ever.  That is correct, but it leaves REGISTRY.tsv unable to tell a live theorem from a
retired name.  This tool closes that gap ADDITIVELY, without touching the format the generator
parses, by listing every reserved id whose name is no longer a declaration of the canonical file.

Usage: python3 -I tools/gen_retired.py <repo_root> <lean_file>
"""
import os, re, sys
root, lean_path = sys.argv[1], sys.argv[2]
ns, live = [], set()
for line in open(lean_path, encoding="utf-8"):
    s = line.rstrip("\n")
    m = re.match(r"^namespace\s+([A-Za-z_][\w.']*)", s)
    if m:
        ns.append(m.group(1)); continue
    m = re.match(r"^end\s+([A-Za-z_][\w.']*)\s*$", s)
    if m and ns and ns[-1] == m.group(1):
        ns.pop(); continue
    if re.match(r"^end\s*$", s):
        continue
    m = re.match(r"^(?:noncomputable )?(?:theorem|lemma|def|abbrev|structure|inductive|instance|class)\s+([A-Za-z_][\w.']*)", s)
    if m:
        live.add(".".join(ns + [m.group(1)]))
rows = []
with open(os.path.join(root, "ledger", "REGISTRY.tsv"), encoding="utf-8") as f:
    for ln in f.read().splitlines()[1:]:
        if ln.strip():
            i, nm, au, ts = ln.split("\t")
            if nm not in live:
                rows.append((int(i), nm, au, ts))
out = os.path.join(root, "ledger", "REGISTRY_RETIRED.tsv")
with open(out, "w", encoding="utf-8") as f:
    f.write("id\tretired_name\tauthor\tfirst_seen_utc\n")
    for i, nm, au, ts in sorted(rows):
        f.write(f"{i}\t{nm}\t{au}\t{ts}\n")
print(f"live declarations {len(live)}; reserved ids with no live declaration: {len(rows)} -> {out}")
