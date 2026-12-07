#!/usr/bin/env python3
"""Exact-restatement check for the canonical Lean file.  Fable 2026-12-07.

Two theorems with the SAME statement under different names inflate the inventory and are the first
thing a referee notices.  This finds them and requires each later twin to carry a
`-- DUPLICATE-BY-DESIGN of <name>: <reason>.` comment within four lines above it.  Exit 1 otherwise.

The statement is the body up to the FIRST `:= by` (or, for a term-mode proof, the last `:=`), which
is what makes `let`-bearing statements compare correctly: an earlier, cruder rule cut at the FIRST
`:=` and so wrongly grouped the two-flip and three-flip identities, and the two section-163
endpoints, as duplicates; a second rule cut at the LAST `:= by`, which can sit inside a proof
(`obtain ... := by`) and so MISSED a real pair.  The first `:= by` is the proof separator.

Usage: python3 -I tools/dup_check.py <lean_file>
"""
import re, sys, collections

path = sys.argv[1]
lines = open(path, encoding="utf-8").read().split("\n")
START = re.compile(r"^(?:noncomputable )?(?:theorem|lemma)\s+([A-Za-z_][\w.']*)")
ANY = re.compile(r"^(?:noncomputable )?(?:theorem|lemma|def|abbrev|structure|inductive|instance|class)\s")

ns, decls = [], []
i = 0
while i < len(lines):
    s = lines[i]
    m = re.match(r"^namespace\s+([A-Za-z_][\w.']*)", s)
    if m: ns.append(m.group(1)); i += 1; continue
    m = re.match(r"^end\s+([A-Za-z_][\w.']*)\s*$", s)
    if m and ns and ns[-1] == m.group(1): ns.pop(); i += 1; continue
    m = START.match(s)
    if m:
        body, k = [s], i + 1
        while k < len(lines) and not ANY.match(lines[k]) and not re.match(r"^(namespace|end|/-!|section|#|--)", lines[k]):
            body.append(lines[k]); k += 1
        decls.append({"name": ".".join(ns + [m.group(1)]), "short": m.group(1),
                      "line": i + 1, "body": "\n".join(body)})
        i = k; continue
    i += 1

def statement(d):
    b = d["body"]
    b = re.sub(r"^(?:noncomputable )?(?:theorem|lemma)\s+[A-Za-z_][\w.']*", "", b, count=1)
    if ":= by" in b: b = b[:b.index(":= by")]
    elif ":=" in b:  b = b[:b.rindex(":=")]
    return re.sub(r"\s+", " ", b).strip()

groups = collections.defaultdict(list)
for d in decls:
    st = statement(d)
    if len(st) > 40: groups[st].append(d)
dups = {k: v for k, v in groups.items() if len(v) > 1}
redundant = sum(len(v) - 1 for v in dups.values())

print(f"[dup] theorem declarations {len(decls)}; exact-restatement groups {len(dups)}; "
      f"redundant {redundant}; DISTINCT STATEMENTS {len(decls) - redundant}")

unmarked = []
for k, v in dups.items():
    v.sort(key=lambda d: d["line"])
    for d in v[1:]:
        above = "\n".join(lines[max(0, d["line"] - 5):d["line"] - 1])
        if "DUPLICATE-BY-DESIGN" not in above:
            unmarked.append((d["line"], d["name"], v[0]["name"]))
for k, v in dups.items():
    print(f"      {[d['name'] + '@' + str(d['line']) for d in v]}")
if unmarked:
    print(f"!!! {len(unmarked)} exact restatement(s) with no DUPLICATE-BY-DESIGN marker:")
    for l, n, o in unmarked: print(f"    line {l}: {n}  restates  {o}")
    sys.exit(1)
print("[dup] every exact restatement carries its marker: OK")
