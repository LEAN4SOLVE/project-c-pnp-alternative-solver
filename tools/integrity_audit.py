#!/usr/bin/env python3
"""Conference-grade integrity audit of the canonical Lean file.  Fable 2026-12-07.
Finds the things a referee finds: real `sorry`, stale self-descriptions, duplicate statements,
conjunction "theorems" whose proof is a tuple of named lemmas, declarations nothing uses, and
docstring verbs that claim more than the statement delivers.

Usage: python3 -I tools/integrity_audit.py <lean_file> [--section N]
"""
import re, sys, collections

# Windows consoles can default to cp1252 even when the source contains Mathlib's
# Unicode symbols.  The audit's findings must not depend on the terminal code
# page, so make diagnostic output UTF-8 before printing any statement text.
if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")

path = sys.argv[1]
src = open(path, encoding="utf-8").read()
lines = src.split("\n")

DECL = re.compile(r"^(?:noncomputable )?(theorem|lemma|def|abbrev|structure|inductive|instance)\s+([A-Za-z_][\w.']*)")

# ---- collect declarations with namespace, body, preceding docstring ----
ns, decls = [], []
i = 0
while i < len(lines):
    s = lines[i]
    m = re.match(r"^namespace\s+([A-Za-z_][\w.']*)", s)
    if m: ns.append(m.group(1)); i += 1; continue
    m = re.match(r"^end\s+([A-Za-z_][\w.']*)\s*$", s)
    if m and ns and ns[-1] == m.group(1): ns.pop(); i += 1; continue
    m = DECL.match(s)
    if m:
        kind, nm = m.group(1), m.group(2)
        # docstring immediately above
        doc, j = [], i - 1
        if j >= 0 and lines[j].rstrip().endswith("-/"):
            while j >= 0:
                doc.insert(0, lines[j])
                if lines[j].lstrip().startswith("/--"): break
                j -= 1
        body, k = [s], i + 1
        while k < len(lines) and not DECL.match(lines[k]) and not re.match(r"^(namespace|end|/-!|section|#)", lines[k]):
            body.append(lines[k]); k += 1
        decls.append({"kind": kind, "name": ".".join(ns + [nm]), "short": nm,
                      "line": i + 1, "doc": "\n".join(doc), "body": "\n".join(body)})
        i = k; continue
    i += 1

print(f"declarations parsed: {len(decls)}  "
      f"(theorems {sum(1 for d in decls if d['kind'] in ('theorem','lemma'))}, "
      f"defs/structures {sum(1 for d in decls if d['kind'] not in ('theorem','lemma'))})")

# ---- 1. real sorry ----
real_sorry = [d["name"] for d in decls if re.search(r"(^|\s):=\s*sorry\s*$|(^|\s)sorry\s*$", d["body"], re.M)]
print(f"\n[1] real `sorry` terms: {len(real_sorry)} {real_sorry}")

# ---- 2. conjunction theorems whose proof is a tuple of named lemmas ----
tuple_thms = []
for d in decls:
    if d["kind"] not in ("theorem", "lemma"): continue
    stmt, _, proof = d["body"].partition(":=")
    if stmt.count("∧") >= 2 and ("⟨" in proof or "refine ⟨" in d["body"]):
        tuple_thms.append((d["name"], d["line"], stmt.count("∧") + 1))
print(f"\n[2] conjunction bundles (>=3 conjuncts, proof is a tuple): {len(tuple_thms)}")
for n, l, c in tuple_thms: print(f"      line {l:6d}  {c} conjuncts  {n}")

# ---- 3. duplicate statements (same normalised statement, different names) ----
norm = lambda s: re.sub(r"\s+", " ", s.split(":=")[0].split(" : ", 1)[-1]).strip()
by_stmt = collections.defaultdict(list)
for d in decls:
    if d["kind"] in ("theorem", "lemma") and len(norm(d["body"])) > 30:
        by_stmt[norm(d["body"])].append(d["name"])
dups = {k: v for k, v in by_stmt.items() if len(v) > 1}
print(f"\n[3] duplicate statements under different names: {len(dups)}")
for k, v in list(dups.items())[:8]: print(f"      {v}  ::  {k[:90]}")

# ---- 4. declarations nothing in the file references ----
body_all = "\n".join(d["body"] for d in decls)
unused = []
for d in decls:
    if d["kind"] in ("theorem", "lemma"): continue
    uses = len(re.findall(r"(?<![\w.'])" + re.escape(d["short"]) + r"(?![\w'])", body_all))
    if uses <= 1 and "Registry" not in d["short"] and "claimLedger" not in d["short"]:
        unused.append((d["name"], d["line"]))
print(f"\n[4] definitions/structures referenced nowhere else: {len(unused)}")
for n, l in unused[:25]: print(f"      line {l:6d}  {n}")

# ---- 5. docstring verbs that outrun the statement ----
STRONG = ["IS FREE", "SETTLES", "RETIRED", "PROVES P", "SOLVES", "ESTABLISHES P", "COLLAPSES",
          "ANSWERED", "DELIVERED", "INCAPABLE", "IMPOSSIBLE", "EXACTLY CAPABLE"]
flagged = []
for d in decls:
    hits = [w for w in STRONG if w in d["doc"].upper()]
    if hits: flagged.append((d["name"], d["line"], hits))
print(f"\n[5] docstrings using strong claim words (each needs a scope sentence): {len(flagged)}")
for n, l, h in flagged: print(f"      line {l:6d}  {h}  {n}")

# ---- 6. self-describing prose in the file that can go stale ----
stale = []
for i, s in enumerate(lines, 1):
    for pat in [r"ONLY sorry", r"only `sorry`", r"\b(\d{3,4}) (?:registry )?(?:entries|theorems)\b",
                r"\b(\d{3}) sections\b", r"\b(\d{3,4}) definitions\b"]:
        if re.search(pat, s): stale.append((i, s.strip()[:150]))
print(f"\n[6] self-describing counts in prose (verify or make them theorems): {len(stale)}")
for l, s in stale[:20]: print(f"      line {l:6d}  {s}")
