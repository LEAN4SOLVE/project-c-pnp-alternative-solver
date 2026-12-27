"""Independent verifier for the exported BJ degree-5 row certificate."""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
cert = json.loads((ROOT / "coordination" / "bj_deg5_certificate.json").read_text())
clauses = [
    [0,3,4], [0,5,6], [1,3,5], [1,4,6], [2,3,6], [2,4,5],
    [7,10,11], [7,12,13], [8,10,12], [8,11,13], [9,10,13], [9,11,12],
    [14,0,1], [15,7,8], [2,16,17], [9,18,19], [9,20,21],
    [16,18,20], [16,19,21], [17,18,21], [17,19,20],
]

target = {0, 1 << 14, 1 << 15}
acc = set()
seen = set()
for item in cert["selected_rows"]:
    rid = int(item["id"])
    gi = int(item["generator"])
    shift = int(item["shift"])
    assert rid not in seen, f"duplicate row id {rid}"
    seen.add(rid)
    assert 0 <= gi < len(clauses)
    assert shift.bit_count() <= 3
    a, b, c = clauses[gi]
    terms = [0, 1 << a, 1 << b, 1 << c,
             (1 << a) | (1 << b), (1 << b) | (1 << c), (1 << a) | (1 << c)]
    row = set()
    for t in terms:
        mon = shift | t
        if mon in row:
            row.remove(mon)
        else:
            row.add(mon)
    # XOR as symmetric difference in GF(2).
    acc ^= row

assert cert["degree"] == 5
assert cert["variable_count"] == 22
assert cert["generated_rows"] == 37674
assert acc == target, (sorted(acc), sorted(target))
print(f"certificate_rows={len(seen)} target_verified=true target={sorted(target)}")
