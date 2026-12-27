#!/usr/bin/env python3
"""Canonical score ledger after the Mechanism-15 row diff.

The old headline (8,985) is retained as historical data.  The displayed deep
vector before this correction summed to 8,870.  The row-diff receipt closes the
instrument-reliability obligation, moving that coordinate 99 -> 100 and
yielding the auditable current baseline 8,873/105.
"""

WEIGHTS = [7, 9, 10, 6, 6, 15, 15, 11, 3, 3, 5, 4, 3, 2, 6]
CURRENT = [100, 98, 100, 100, 95, 81, 74, 92, 100, 34, 55, 37, 63, 88, 99]
HISTORICAL_HEADLINE = 8985
EXPECTED_CURRENT = 8873


def main() -> int:
    weight_sum = sum(WEIGHTS)
    current = sum(w * s for w, s in zip(WEIGHTS, CURRENT))
    print(f"weight_sum={weight_sum}")
    print(f"canonical_weighted_points={current}")
    print(f"canonical_percent={current / weight_sum:.4f}")
    print(f"historical_headline_points={HISTORICAL_HEADLINE}")
    print(f"historical_minus_current={HISTORICAL_HEADLINE - current}")
    if weight_sum != 105 or current != EXPECTED_CURRENT:
        print("STATUS=FAIL")
        return 1
    print("STATUS=PASS_CANONICAL_LEDGER")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
