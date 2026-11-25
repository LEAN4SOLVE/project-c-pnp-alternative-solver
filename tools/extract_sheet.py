#!/usr/bin/env python3
"""Extract every CLAIM span, the Lean block and the Rust block from the preserved sheet.

Usage: python3 -I tools/extract_sheet.py <repo_root>
Outputs (all regenerable, nothing hand-edited):
  ledger/claims_verbatim.tsv               one row per CLAIM occurrence (id, repeat tag, line, verbatim text)
  preserved/extracted/PvsNP_BeyondTM_Foundations.original.lean   Lean block, byte-for-byte
  preserved/extracted/beyond_tm_bitwave_sat.original.rs          Rust block, byte-for-byte
[Sonnet] authored 2026-11-24 (UTC), see git history for exact commit time.
[Fable] 2026-11-24 (UTC): TSV escaping made reversible (backslashes escaped first).
"""
import hashlib, os, re, sys

root = sys.argv[1]
SHEET = sys.argv[2] if len(sys.argv) > 2 else "001"   # [Sonnet 2026-11-25] sheet number: 001 (default) or 002
SUF = "" if SHEET == "001" else "_" + SHEET
sheet_path = os.path.join(root, "preserved", f"ASI_NP_Sheet_{SHEET}.md")
raw = open(sheet_path, "rb").read()
text = raw.decode("utf-8")

pat = re.compile(r"⟦CLAIM:(\d+)(\|REPEAT:\d+)?⟪(.*?)⟫:\1(\|REPEAT:\d+)?⟧", re.S)
rows = []
for m in pat.finditer(text):
    line = text.count("\n", 0, m.start()) + 1
    rows.append((int(m.group(1)), (m.group(2) or "").lstrip("|"), line, m.group(3)))

os.makedirs(os.path.join(root, "ledger"), exist_ok=True)
with open(os.path.join(root, "ledger", f"claims_verbatim{SUF}.tsv"), "w", encoding="utf-8") as f:
    f.write("id\trepeat_tag\tsheet_line\tverbatim_text(backslash->\\\\, newlines->\\n, tabs->\\t)\n")
    for i, rep, line, body in rows:
        # [Fable 2026-11-24] escape backslashes FIRST, so LaTeX like \text, \nabla, \neq survives the round trip
        esc = body.replace(chr(92), chr(92) * 2).replace(chr(10), chr(92) + 'n').replace(chr(9), chr(92) + 't')
        f.write(f"{i}\t{rep}\t{line}\t{esc}\n")

ids = sorted({r[0] for r in rows})
print("claim occurrences:", len(rows), "| distinct ids:", len(ids), "| min/max:", ids[0], ids[-1])
missing = [i for i in range(ids[0], ids[-1] + 1) if i not in ids]
print("gaps in id range:", missing)

def block(lang):
    # fences must start at column 0 (the inline snippet inside CLAIM 022 is indented and is not a deliverable)
    cands = re.findall(r"^```" + lang + r"\n(.*?)\n```$", text, re.S | re.M)
    cands = [c for c in cands if ("fn main" in c) or lang != "rust"]
    assert len(cands) == 1, (lang, len(cands))
    return cands[0] + "\n"

os.makedirs(os.path.join(root, "preserved", "extracted"), exist_ok=True)
lean = block("lean")
rust = block("rust")
LN = "PvsNP_BeyondTM_Foundations.original.lean" if SHEET == "001" else "OneUniverse_PvsNP_BitWave.original.lean"
RN = "beyond_tm_bitwave_sat.original.rs" if SHEET == "001" else "one_universe_poly_bitwave_engine.original.rs"
open(os.path.join(root, "preserved", "extracted", LN), "w", encoding="utf-8").write(lean)
open(os.path.join(root, "preserved", "extracted", RN), "w", encoding="utf-8").write(rust)
print("lean block lines:", lean.count("\n"), "| theorems:", len(re.findall(r"^theorem ", lean, re.M)))
print("rust block lines:", rust.count("\n"))
print("sheet sha256:", hashlib.sha256(raw).hexdigest(), "| bytes:", len(raw))
