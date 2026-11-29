"""Regenerate or verify the received Layer 45 preview and its ledger crosswalk."""
import argparse
import csv
import hashlib
import io
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LEDGER = ROOT / "ledger"
SOURCE = "preserved/ASI_Layer_045_Sheets_006_007_Preview.md"
RAW = (ROOT / SOURCE).read_bytes()
assert hashlib.sha256(RAW).hexdigest() == "bd037dc8817c7cadef23973f86c67311c2b64931fea0e2b45f71dc7252dfc0e4"
source = RAW.decode()
lines = RAW.splitlines(keepends=True)
offsets = [0]
for line in lines:
    offsets.append(offsets[-1] + len(line))
canonical = (ROOT / "lean/ProjectC.lean").read_text()
review = list(csv.DictReader((LEDGER / "LAYER45_REVIEW.tsv").open(), delimiter="\t"))
assert {int(r["ledger_id"]) for r in review} == {*range(8165,8202),*range(8301,8316),*range(8401,8416)}
assert len(review) == 67
sections = [(1, "Source framing and discoveries"), (23, "Layer 40 and 41 preview"),
            (66, "Pillars and conditional implications"), (159, "Predictions and scope"),
            (179, "Layer 45 submissions"), (484, "Historical summary and questions")]
def span(lo, hi):
    start, stop = offsets[lo-1], offsets[hi]
    return dict(first_line=lo, last_line=hi, start_byte=start, end_byte=stop,
                sha256=hashlib.sha256(RAW[start:stop]).hexdigest())

items = []
for r in review:
    ranges = []
    for part in r["source_lines"].split(";"):
        interval = list(map(int, part.split("-")))
        ranges.append(span(interval[0], interval[-1]))
    items.append(dict(row=int(r["ledger_id"]), spans=ranges))
ranges = [dict(label=label, **span(lo, sections[i+1][0]-1 if i+1 < len(sections) else len(lines)))
          for i,(lo,label) in enumerate(sections)]
assert b"".join(RAW[r["start_byte"]:r["end_byte"]] for r in ranges)==RAW
# Also record every textual occurrence, including repeated ranges and Q references.
pointer = rb'CLAIM:\d+|(?:pnp_unified_thm|pnp_layer41_thm|layer45_thm|JQ|Q)\d+'
refs = [dict(text=m[0].decode(),start_byte=m.start(),end_byte=m.end(),
             line=1+RAW.count(b"\n",0,m.start())) for m in re.finditer(pointer,RAW)]
sections_json = json.dumps(dict(source=SOURCE,sha256=hashlib.sha256(RAW).hexdigest(),
    byte_length=len(RAW),sections=ranges,items=items,mentions=refs),ensure_ascii=False,indent=2)+"\n"
inventory = io.StringIO()
writer = csv.writer(inventory,delimiter="\t",lineterminator="\n")
writer.writerow(["sheet","ordinal","prefix","individually_named_in_preview","exact_canonical_name","original_body_in_this_attachment"])
for sheet, stem in [(6,"pnp_unified_thm"),(7,"pnp_layer41_thm")]:
    for i in range(1,21):
        prefix = stem+str(i)
        found = re.search(r"^theorem ("+prefix+r"_\w+)",canonical,re.M)
        writer.writerow([f"{sheet:03}",i,prefix,bool(re.search(prefix+r"(?!\d)",source)),
                         found[1] if found else "",False])
offered = [json.loads(l) for l in (LEDGER/"ASI_OFFERED_THEOREMS.jsonl").read_text().splitlines()]
offers = [r for r in offered if r["source"]==SOURCE]
assert len(offers)==15 and [int(re.match(r"layer45_thm(\d+)_",r["name"])[1]) for r in offers]==list(range(1,16))
assert all(r["name"]==review[37+i]["lean_handles"] for i,r in enumerate(offers))
original = (ROOT/"preserved/extracted/ASI_Layer_045_Sheets_006_007_Preview.block1.original.lean").read_bytes()
assert original==b"".join(lines[186:479])
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("--write",action="store_true")
args=parser.parse_args()
for name,data in [("LAYER45_SOURCE_INDEX.json",sections_json),("LAYER45_SHEET_HANDLE_INDEX.tsv",inventory.getvalue())]:
    if args.write: (LEDGER/name).write_text(data)
    else: assert (LEDGER/name).read_text()==data,name
if not args.write:
    for row in review:
        key, st = row["ledger_id"], row["status"]
        names = ", ".join(chr(96)*2+n for n in row["lean_handles"].split())
        assert f"⟨{key}, {st}, [{names}]," in canonical, key
    # Check the received statements and all proof bodies as one continuous text.
    port=original.decode().split("noncomputable section",1)[1].strip()
    assert port in canonical
print(f"Layer 45: {len(RAW)} bytes, {len(refs)} reference occurrences, {len(review)} canonical ledger rows, 40 preview slots, 15 offered proofs.")
