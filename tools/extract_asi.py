"""Index every preserved ASI transmission. Run from any directory with python3 -I.

Save new messages as preserved/ASI_*.md or .txt and rerun this command. Claim
records retain exact delimiters, repeat annotations and UTF-8 byte offsets.
The Lean theorem index points into exact fenced code, including proof bodies.
"""
import argparse
import bisect
import csv
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CLAIMS = re.compile(r"⟦CLAIM:(?P<id>(?:[A-Z]+-)?\d+)(?P<rep>\|REPEAT:\d+)?⟪(?:(?!⟦CLAIM:).)*?⟫:(?P<end>(?:[A-Z]+-)?\d+(?:\|REPEAT:\d+)?)⟧", re.S)
FENCE = re.compile(rb"^[ \t]*(`{3,}|~{3,})([^\r\n]*)")
DECL = re.compile(r"^\s*(?:(?:private|protected|noncomputable|unsafe)\s+)*(?:theorem|lemma)\s+(«[^»]+»|[^\s:({\[]+)")
LEGACY = {"ASI_NP_Sheet_001": "PvsNP_BeyondTM_Foundations.original.lean",
          "ASI_NP_Sheet_002": "OneUniverse_PvsNP_BitWave.original.lean"}


def lean_code_lines(lines):
    """Mask nested comments and ordinary strings before finding declarations."""
    depth, string = 0, False
    for line in lines:
        out, i = [], 0
        while i < len(line):
            pair = line[i:i+2]
            if depth:
                if pair == "/-":
                    depth += 1
                    i += 2
                elif pair == "-/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
                out.append(" ")
            elif string:
                if line[i] == "\\":
                    i += 2
                else:
                    string = line[i] != '"'
                    i += 1
                out.append(" ")
            elif pair == "--":
                break
            elif pair == "/-":
                depth = 1
                i += 2
                out.append(" ")
            else:
                string = line[i] == '"'
                out.append(" " if string else line[i])
                i += 1
        yield "".join(out)



def group_e_answers(source):
    """Prefer a specific answer line over its enclosing range heading."""
    candidates = {}
    in_answers = False
    for line_no, line in enumerate(source.splitlines(), 1):
        if line.startswith("# SECTION "):
            in_answers = line.startswith("# SECTION 3:")
        if not in_answers:
            continue
        match = re.match(r"^\s*\* (?:\*\*)?(`(?:PE|FQ|E)-\d{3}`(?:[,& –]+\s*`(?:PE|FQ|E)-\d{3}`)*)", line)
        if not match:
            continue
        prefix = match[1]
        tags = set(re.findall(r"`((?:PE|FQ|E)-\d{3})`", prefix))
        for kind, lo, same, hi in re.findall(r"`(PE|FQ|E)-(\d{3})`–`(PE|FQ|E)-(\d{3})`", prefix):
            if kind != same:
                raise ValueError(f"Cross-namespace range at line {line_no}")
            tags.update(f"{kind}-{i:03d}" for i in range(int(lo), int(hi) + 1))
        for tag in tags:
            score = (len(tags), line_no)
            if tag not in candidates or score < candidates[tag]:
                candidates[tag] = score
    expected = {f"{kind}-{i:03d}" for kind, count in (("PE",13),("E",41),("FQ",20))
                for i in range(1,count+1)}
    if candidates.keys() != expected:
        raise ValueError(f"Incomplete Group E answer index: {sorted(expected ^ candidates.keys())}")
    return [(tag, line) for tag, (_, line) in sorted(candidates.items(), key=lambda x: (x[1][1], x[0]))]


def extract(root, check):
    claims, blocks, theorems, answers = [], [], [], []
    outputs = {}
    for src in sorted((root / "preserved").glob("ASI_*")):
        if src.suffix not in {".md", ".txt"}:
            continue
        rel = src.relative_to(root).as_posix()
        data = src.read_bytes()
        source = data.decode("utf-8")
        offsets = [0]
        for char in source:
            offsets.append(offsets[-1] + len(char.encode("utf-8")))
        starts = [0, *(m.end() for m in re.finditer(b"\n", data))]
        matches = list(CLAIMS.finditer(source))
        if len(matches) != source.count("⟦CLAIM:"):
            raise ValueError(f"Unmatched claim delimiter in {rel}")
        for index, m in enumerate(matches, 1):
            tag = m["id"] + (m["rep"] or "")
            if m["end"] != tag:
                raise ValueError(f"Mismatched claim delimiters in {rel}: {tag}")
            lo, hi = offsets[m.start()], offsets[m.end()]
            claims.append(dict(source=rel, occurrence=index, claim=m["id"], repeat=(m["rep"] or "")[1:],
                               start_byte=lo, end_byte=hi, first_line=bisect.bisect_right(starts, lo),
                               last_line=bisect.bisect_right(starts, hi-1), verbatim=m[0]))
        joint_f = src.stem == "ASI_Group_F_and_Sheet_013_received"
        if joint_f:
            with (root / "ledger/group-f/answers.tsv").open() as entries:
                for answer in csv.DictReader(entries, delimiter="\t"):
                    if answer["answer_line"]:
                        answers.append(dict(question=answer["question"], source=rel,
                                            source_line=int(answer["answer_line"])))
        if src.stem == "ASI_Answer_GroupE":
            for tag, line_no in group_e_answers(source):
                answers.append(dict(question=tag, source=rel, source_line=line_no))
        elif src.stem.startswith("ASI_Answer_Group"):
            for line_no, line in enumerate(source.splitlines(), 1):
                heading = re.match(r"^### (`Q\d+`(?: & `Q\d+`)*)", line)
                frontier = re.match(r"^\s*\* \*\*`Q(\d+) \[(.*?)\]`:", line)
                numbers = re.findall(r"Q(\d+)", heading[1]) if heading else []
                if frontier:
                    numbers.append(frontier[1])
                for number in numbers:
                    answers.append(dict(question=f"Q{number}", source=rel, source_line=line_no))
        lines = data.splitlines(keepends=True)
        i = count = 0
        while i < len(lines):
            opener = FENCE.match(lines[i])
            if not opener:
                i += 1
                continue
            fence, language = opener.groups()
            end = i + 1
            while end < len(lines):
                closing = lines[end].strip()
                if len(closing) >= len(fence) and closing == fence[:1] * len(closing):
                    break
                end += 1
            cutoff = end == len(lines)
            if cutoff:
                if not (joint_f and count == 1 and language.strip() == b"lean"):
                    raise ValueError(f"Unclosed fence at {rel}:{i+1}")
                end = next(j for j in range(i+1, len(lines)) if lines[j].strip() == b"[cutoff]")
            if language.strip().split()[:1] in ([b"lean"], [b"lean4"]):
                count += 1
                name = LEGACY.get(src.stem) if count == 1 else None
                dest = Path("preserved/extracted") / (name or f"{src.stem}.block{count}.original.lean")
                if joint_f:
                    dest = Path("ledger/group-f") / ("GroupF.offered.lean.txt" if count == 1
                                                     else "Sheet013.offered.lean.partial.txt")
                code = b"".join(lines[i+1:end])
                if dest in outputs:
                    raise ValueError(f"Duplicate extract path {dest}")
                outputs[dest] = code
                blocks.append(dict(source=rel, first_line=i+2, last_line=end, block=str(dest),
                                   bytes=len(code), sha256=hashlib.sha256(code).hexdigest()))
                for lineno, clean in enumerate(lean_code_lines(code.decode().splitlines()), 1):
                    declaration = DECL.match(clean)
                    if declaration:
                        theorems.append(dict(source=rel, source_line=i+1+lineno, block=str(dest),
                                             block_line=lineno, name=declaration[1]))
                if cutoff:
                    blocks[-1]["truncated"] = True
                    assert theorems[-1]["name"].startswith("layer52_thm6_")
                    theorems[-1]["truncated"] = True
                    break
            i = end + 1
    for name, rows in (("ASI_CLAIM_OCCURRENCES", claims), ("ASI_LEAN_BLOCKS", blocks),
                       ("ASI_OFFERED_THEOREMS", theorems), ("ASI_ANSWER_LOCATIONS", answers)):
        outputs[Path("ledger") / (name + ".jsonl")] = "".join(
            json.dumps(row, ensure_ascii=False) + "\n" for row in rows).encode()
    for stem, label in (("ASI_Answer_GroupC", "C"), ("ASI_Answer_GroupE", "E"), ("ASI_NP_Sheet_004", "004"), ("ASI_NP_Sheet_006", "006"),
                        ("ASI_NP_Sheet_007", "007"), ("ASI_NP_Sheet_008", "008"), ("ASI_NP_Sheet_009", "009"),
                        ("ASI_NP_Sheet_010", "010"), ("ASI_Group_F_and_Sheet_013_received", "F")):
        selected = [row for row in claims if Path(row["source"]).stem == stem]
        if not selected:
            continue
        fields = ("occurrence", "claim", "repeat", "first_line", "last_line", "start_byte", "end_byte")
        lines = ["\t".join((*fields, "verbatim_json"))]
        for row in selected:
            lines.append("\t".join([str(row[k]) for k in fields] +
                                   [json.dumps(row["verbatim"], ensure_ascii=False)]))
        outputs[Path("ledger") / f"claims_verbatim_{label}.tsv"] = ("\n".join(lines) + "\n").encode()
    sheet = root / "preserved/ASI_NP_Sheet_004.md"
    if sheet.exists():
        raw = sheet.read_bytes()
        lines = raw.splitlines(keepends=True)
        offsets = [0]
        for line in lines:
            offsets.append(offsets[-1] + len(line))
        parts, questions, themes = [], [], []
        for i, line in enumerate(lines):
            for group, pattern in ((parts, rb"^# PART ([IV]+):"),
                                   (questions, rb"^\d+\. \*\*`(BA-Q\d+) "),
                                   (themes, rb"^### BREAKTHROUGH (\d+):")):
                match = re.match(pattern, line)
                if match:
                    group.append((match[1].decode(), i))
        def spans(starts, stop):
            rows = []
            for (name, start), (_, end) in zip(starts, starts[1:] + [("", stop)]):
                chunk = raw[offsets[start]:offsets[end]]
                rows.append(dict(label=name, first_line=start+1, last_line=end,
                                 start_byte=offsets[start], end_byte=offsets[end],
                                 sha256=hashlib.sha256(chunk).hexdigest()))
            return rows
        if [x[0] for x in parts] != ["I", "II", "III", "IV"] or len(themes) != 4 or len(questions) != 10:
            raise ValueError("Incomplete Layer 38 structure")
        structure = dict(source=sheet.relative_to(root).as_posix(),
                         sections=spans([("opening", 0)] + parts, len(lines)),
                         breakthroughs=spans(themes, parts[1][1]),
                         answers=spans(questions, parts[2][1]))
        outputs[Path("ledger/SHEET004_SOURCE_INDEX.json")] = (
            json.dumps(structure, indent=2, ensure_ascii=False) + "\n").encode()
    for path, value in outputs.items():
        dest = root / path
        if check:
            if not dest.exists() or dest.read_bytes() != value:
                raise ValueError(f"Stale extraction: {path}")
        else:
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(value)
    print(f"{len(claims)} claim occurrences, {len(blocks)} Lean blocks, {len(theorems)} offered theorem declarations")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    extract(ROOT, parser.parse_args().check)
