"""Generate a Lean file checking each indexed ASI proposition or its recorded counterexample.

Run tools/extract_asi.py --check, then pass the generated file to lake env lean in lean/.
The check reuses the canonical definitions for the source's concrete clause evaluator.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
# Some source binders begin with the reserved lambda token on Lean 4.36.
RENAMES = {"λ_rep": "lam_rep", "λ₁": "mu1", "λ₂": "mu2", "hλ": "hlam"}


def statement(code, name):
    start = re.search(r"^theorem\s+" + re.escape(name) + r"\b", code, re.M)
    tail = re.sub(r"--[^\n]*", "", code[start.end():])
    depth, lets = 0, 0
    for token in re.finditer(r"[({⟨\[]|[)}⟩\]]|\blet\b|:=|^theorem\b", tail, re.M):
        symbol = token[0]
        if symbol in "([{⟨":
            depth += 1
        elif symbol in ")]}⟩":
            depth -= 1
        elif depth == 0 and symbol == "let":
            lets += 1
        elif depth == 0 and symbol == ":=":
            if not lets:
                header = tail[:token.start()].strip()
                for old, new in RENAMES.items():
                    header = re.sub(r"(?<!\w)" + old + r"(?!\w)", new, header)
                return header
            lets -= 1
        elif symbol == "theorem":
            break
    raise ValueError(f"Missing proof boundary for {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    rows = list(map(json.loads, (ROOT/"ledger/ASI_OFFERED_THEOREMS.jsonl").read_text().splitlines()))
    counts = Counter()
    chunks = ["import ProjectC", "noncomputable section", "open Real Matrix", "set_option linter.unusedVariables false"]
    for i, row in enumerate(rows, 1):
        name = row["name"]
        source = Path(row["source"]).name
        counts[source] += 1
        handle = name
        if source == "ASI_NP_Sheet_006.md" and name.startswith("pnp_unified_thm17_"):
            handle = "Sheet006." + name
        if source == "ASI_NP_Sheet_002.md" and name.startswith(("one_univ_pnp_thm14_", "one_univ_pnp_thm19_")):
            handle = "Sheet002." + name
        header = statement((ROOT/row["block"]).read_text(), name)
        group_e_scalar = source == "ASI_Answer_GroupE.md" and name.startswith("partE_thm2_")
        if group_e_scalar:
            header = header.replace("Y_{uv}", "Y_uv")
        depth = 0
        for pos, char in enumerate(header):
            if char in "([{⟨":
                depth += 1
            elif char in ")]}⟩":
                depth -= 1
            elif char == ":" and not depth:
                break
        else:
            raise ValueError(f"Missing result type for {name}")
        binders, result = header[:pos].strip(), header[pos+1:].strip()
        proposition = f"∀ {binders}, {result}" if binders else result
        chunks.append(f"-- {source}:{row['source_line']}")
        if group_e_scalar:
            chunks += [f"example : ¬ ({proposition}) := by", "  intro claim",
                       "  obtain ⟨e,u,v,uv,eu,ev,h₁,h₂,h₃,ne⟩ := GroupE.thm2_scalar_counterexample",
                       "  exact ne (claim e u v uv eu ev h₁ h₂ h₃)"]
        elif source == "ASI_Answer_GroupE.md" and name.startswith("partE_thm11_"):
            chunks += [f"example : ¬ ({proposition}) := by",
                       "  intro claim; exact GroupE.thm11_counterexample claim.1"]
        else:
            chunks.append(f"example : {proposition} := @{handle}")
    chunks.append("end")
    args.output.write_text("\n".join(chunks)+"\n")
    print(f"{len(rows)} source declarations from {len(counts)} transmissions")


if __name__ == "__main__":
    main()
