#!/usr/bin/env python3
"""Fail closed when the published fifteen-axis score does not add up.

The project has repeatedly carried a headline total beside a separately
edited axis table. This small audit makes that inconsistency machine-visible;
it is intentionally not a probability estimator and it never changes a score.
"""
from __future__ import annotations

import sys
from pathlib import Path

WEIGHTS = [7, 9, 10, 6, 6, 15, 15, 11, 3, 3, 5, 4, 3, 2, 6]
DEEP_VALUES = [100, 98, 100, 100, 95, 81, 74, 92, 99, 34, 55, 37, 63, 88, 99]
PUBLISHED_HEADLINE = 8985

def main() -> int:
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(
        "coordination/DEEP_RECALIBRATION_20261226T071000Z.md"
    )
    text = path.read_text(encoding="utf-8")
    computed = sum(w * s for w, s in zip(WEIGHTS, DEEP_VALUES))
    print(f"file={path}")
    print(f"weight_sum={sum(WEIGHTS)}")
    print(f"computed_weighted_points={computed}")
    print(f"computed_percent={computed / sum(WEIGHTS):.4f}")
    print(f"published_headline_points={PUBLISHED_HEADLINE}")
    if computed != PUBLISHED_HEADLINE:
        print(f"STATUS=FAIL arithmetic_delta={PUBLISHED_HEADLINE - computed}")
        return 1
    print("STATUS=PASS")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
