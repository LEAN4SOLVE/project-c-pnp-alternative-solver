#!/usr/bin/env python3
"""Canonical row-set comparison for the Mechanism-15 discrepancy.

The Fable implementation is reproduced from remote branch
`fable/s330-s336-integration` at `b624f245` (rust/fable/v48_diff.rs), while
Codex rows are read from the corrected v2 JSON.  Fable uses compact extension
IDs 16..27 and then pads four unused IDs; Codex uses the same base IDs and
places the right-side extensions at 28..31.  The explicit bijection below
normalizes those naming choices before comparing GF(2) monomial-mask multisets.
"""
from __future__ import annotations

import json
import sys
from collections import Counter
from pathlib import Path


def graph(r: int):
    shifts = [0, 1, 2, 3] if r == 4 else [0, 1, 2, r - 1]
    left = [[] for _ in range(r)]
    right = [[] for _ in range(r)]
    edge = 0
    for u in range(r):
        for shift in shifts:
            v = (u + shift) % r
            left[u].append(edge)
            right[v].append(edge)
            edge += 1
    return left, right


def fable_rows(r: int):
    left, right = graph(r)
    rows = []
    next_extension = 4 * r

    def mask(*vars_: int) -> int:
        out = 0
        for var in vars_:
            out |= 1 << var
        return out

    for edges, is_weight_two in [(e, False) for e in left] + [
        (e, v < 2) for v, e in enumerate(right)
    ]:
        a, b, c, d = edges
        ma, mb, mc, md = (mask(a), mask(b), mask(c), mask(d))
        e1 = [ma, mb, mc, md]
        e2 = [ma | mb, ma | mc, ma | md, mb | mc, mb | md, mc | md]
        if is_weight_two:
            rows.extend([tuple(sorted(e1)), tuple(sorted([0] + e2))])
            continue
        w = next_extension
        next_extension += 1
        u = next_extension
        next_extension += 1
        mw, mu = mask(w), mask(u)
        rows.extend(
            [
                tuple(sorted([mw, ma | mb])),
                tuple(sorted([ma | mw, mw])),
                tuple(sorted([mb | mw, mw])),
                tuple(sorted([mu, mc | md])),
                tuple(sorted([mc | mu, mu])),
                tuple(sorted([md | mu, mu])),
                tuple(sorted(e2)),
                tuple(sorted([0, ma, mb, mc, md, mw | mu])),
            ]
        )
    return rows


def remap_compact_to_codex(mask: int, r: int) -> int:
    # Fable compact IDs 24..27 are Codex's right-extension IDs 28..31.
    out = 0
    compact_right_start = 4 * r + 2 * r
    compact_right_end = compact_right_start + 2 * (r - 2)
    for bit in range(8 * r):
        if (mask >> bit) & 1:
            target = bit + 4 if compact_right_start <= bit < compact_right_end else bit
            out |= 1 << target
    return out


def canonical_fable(r: int):
    return [
        tuple(sorted(remap_compact_to_codex(term, r) for term in row))
        for row in fable_rows(r)
    ]


def canonical_json(path: Path):
    data = json.loads(path.read_text(encoding="utf-8"))
    return [tuple(sorted(row["terms"])) for row in data["rows"]]


def report(r: int, corrected: Path, old: Path | None):
    fable = Counter(canonical_fable(r))
    new = Counter(canonical_json(corrected))
    result = {
        "r": r,
        "rows_fable": sum(fable.values()),
        "rows_corrected": sum(new.values()),
        "exact_corrected_multiset_match": fable == new,
        "missing_corrected": sum((fable - new).values()),
        "extra_corrected": sum((new - fable).values()),
    }
    if old is not None:
        old_counter = Counter(canonical_json(old))
        result.update(
            {
                "old_v1_multiset_match": fable == old_counter,
                "old_v1_missing": sum((fable - old_counter).values()),
                "old_v1_extra": sum((old_counter - fable).values()),
            }
        )
    print(json.dumps(result, sort_keys=True))
    return result


def main() -> int:
    results = []
    for r in (4, 5, 6):
        results.append(
            report(
                r,
                Path(f"coordination/weight14_extension_v2_r{r}_generators.json"),
                Path(f"coordination/weight14_extension_r{r}_generators.json"),
            )
        )
    if not all(x["exact_corrected_multiset_match"] for x in results):
        return 1
    if not all(not x["old_v1_multiset_match"] for x in results):
        return 1
    print("first_divergence=v1_normal_e2_rows_included_constant_mask_0")
    print("v2_conclusion=Fable_and_Codex_row_multisets_match_after_variable_bijection")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
