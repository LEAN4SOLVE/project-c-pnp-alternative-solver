"""Witness search for Sheet 007 C-08, a*x*x + b*y = g, L <= x <= U.

Usage: python3 tools/sheet007_interval_root.py a b g L U
Inputs are natural numbers, with b positive. The scan visits at most one period.
"""
import argparse
import json
from math import isqrt


def find_witness(a, b, g, lower, upper):
    if any(type(x) is not int or x < 0 for x in (a, b, g, lower, upper)) or b == 0:
        raise ValueError("natural inputs and a positive modulus are required")
    if lower > upper:
        return None
    if a == 0:
        return (lower, g // b) if g % b == 0 else None
    last = min(upper, isqrt(g // a), lower + b - 1)
    for x in range(lower, last + 1):
        y, remainder = divmod(g - a*x*x, b)
        if remainder == 0:
            return x, y
    return None


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("a", "b", "g", "lower", "upper"):
        parser.add_argument(name, type=int)
    args = parser.parse_args()
    witness = find_witness(args.a, args.b, args.g, args.lower, args.upper)
    print(json.dumps({"witness": witness}))
