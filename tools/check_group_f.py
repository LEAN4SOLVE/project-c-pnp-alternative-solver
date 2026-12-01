"""Check the source, theorem scopes and ledger for the joint, truncated transmission."""
import argparse
import csv
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
RECEIVED = ROOT / "preserved/ASI_Group_F_and_Sheet_013_received.txt"
FOLDER = ROOT / "ledger/group-f"
TAG = re.compile(r"⟦CLAIM:(B-\d+)(?:\|REPEAT:(\d+))?⟪(.*?)⟫:(B-\d+)(?:\|REPEAT:(\d+))?⟧", re.S)


def inventory(data):
    text = data.decode("utf-8")

    def line(pos):
        return 1 + text.count("\n", 0, pos)

    tags = []
    for m in TAG.finditer(text):
        assert m[1] == m[4] and m[2] == m[5]
        tags.append(dict(claim=m[1], occurrence=int(m[2] or 1),
                         lines=[line(m.start()), line(m.end())], text=m[3]))
    assert len(tags) == text.count("⟦CLAIM:") == 30
    starts = [m.end() for m in re.finditer(r"(?m)^```lean\n", text)]
    assert len(starts) == 2
    stop1 = text.index("\n```", starts[0]) + 1
    stop2 = text.index("[cutoff]", starts[1])
    offers = []
    for m in re.finditer(r"(?m)^theorem ((?:groupF|layer52)_thm\w+)", text):
        status = "partial" if m[1].startswith("layer52_thm6_") else "complete"
        offers.append(dict(name=m[1], line=line(m.start()), status=status))
    assert sum(x["status"] == "complete" for x in offers) == 17 and len(offers) == 18
    blocks = [dict(first_line=line(a), last_line=line(b-1),
                   sha256=hashlib.sha256(text[a:b].encode()).hexdigest())
              for a, b in zip(starts, [stop1, stop2])]
    index = dict(source=RECEIVED.name, sha256=hashlib.sha256(data).hexdigest(), bytes=len(data),
                 blocks=blocks, claims=tags, offers=offers,
                 unreceived_layer52_numbers=list(range(7, 13)), cutoff_line=line(stop2))
    return {"source-index.json": json.dumps(index, ensure_ascii=False, indent=2) + "\n",
            "GroupF.offered.lean.txt": text[starts[0]:stop1],
            "Sheet013.offered.lean.partial.txt": text[starts[1]:stop2]}


def table(name):
    with (FOLDER / name).open() as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def check_review(index):
    verdicts = table("verdicts.tsv")
    ids = {int(r["canonical_id"]) for r in verdicts}
    claims = {13000 + int(r["claim"].split("-")[1]) for r in index["claims"]}
    assert len(claims) == 20 and claims == {i for i in ids if i < 13300}
    assert len(ids) == len(verdicts) == 46
    lean = (ROOT / "lean/ProjectC.lean").read_text()
    for row in verdicts:
        names = ", ".join("``" + name for name in row["lean_handles"].split())
        assert f'⟨{row["canonical_id"]}, {row["status"]}, [{names}],' in lean, row
    answers = table("answers.tsv")
    assert len({a["question"] for a in answers}) == len(answers) == 39
    assert {a["question"] for a in answers if not a["answer_line"]} == {
        "Fable-E-1", "Fable-E-2", "Fable-E-4", "Fable-E-5"}
    for row in answers:
        assert set(map(int, row["related_review_rows"].split())) <= ids
    assert {int(r["row"]) for r in table("offers.tsv")} == {
        *range(13301, 13313), *range(13321, 13327), 13408}
    for row in table("extensions.tsv"):
        source = (FOLDER / row["file"]).read_text()
        for name in row["declarations"].split():
            assert re.search(r"^theorem " + re.escape(name) + r"\b", source, re.M), name


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    artifacts = inventory(RECEIVED.read_bytes())
    for name, contents in artifacts.items():
        path = FOLDER / name
        if args.write:
            path.write_bytes(contents.encode())
        else:
            assert path.read_bytes() == contents.encode(), name
    index = json.loads(artifacts["source-index.json"])
    check_review(index)
    print(f"{index['bytes']} bytes, 30 claim occurrences, 20 distinct tags, 46 canonical rows, "
          "39 requested answer slots, 17 complete offers, one partial and six unreceived.")


if __name__ == "__main__":
    main()
