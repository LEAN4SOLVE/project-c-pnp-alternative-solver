"""Reconstruct and check a witness for the prescribed-start obstruction.

Each block uses three pairs of variables. A clause selects one member of each
pair. The eight supports are distinct. The sign of each selected variable is
the parity of the two other selections. This realizes the properties described
in messages 0025–0030 without assuming the original clause list is available.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import sqrt


def checker_block(offset):
    clauses = []
    for a, b, c in product(range(2), repeat=3):
        clauses.append((
            (offset + a, (-1) ** (b + c)),
            (offset + 2 + b, (-1) ** (a + c)),
            (offset + 4 + c, (-1) ** (a + b)),
        ))
    return clauses


def factors(clause, x):
    return [(1 - sign * x[i]) / 2 for i, sign in clause]


def energies(clauses, x):
    result = []
    for clause in clauses:
        a, b, c = factors(clause, x)
        result.append(a * b * c)
    return result


def verify_construction(clauses):
    supports = {tuple(sorted(i for i, _ in clause)) for clause in clauses}
    assert len(clauses) == len(supports) == 16
    # The all-positive assignment satisfies every clause.
    assert all(any(sign == 1 for _, sign in clause) for clause in clauses)
    origin = [Fraction(0)] * 12
    vertex = [Fraction(1)] * 12
    assert energies(clauses, origin) == [Fraction(1, 8)] * 16
    assert energies(clauses, vertex) == [Fraction(0)] * 16
    for offset, block in [(0, clauses[:8]), (6, clauses[8:])]:
        incidence = Counter(literal for clause in block for literal in clause)
        for i in range(offset, offset + 6):
            assert incidence[i, 1] == incidence[i, -1] == 2
        assert sum(energies(block, origin)) == 1


def step(mode, clauses, x, memory):
    h = 1 / (1 + sqrt(len(clauses)))
    values = energies(clauses, x)
    if mode == "G1":
        weights = [1.0] * len(clauses)
    elif mode == "G2":
        base = len(clauses) ** 8
        maximum = max(values)
        raw = [base ** (v - maximum) for v in values]
        total = sum(raw)
        weights = [w / total for w in raw]
    else:
        memory[:] = [min(len(x) ** 2, (1 - h * 0.3 * 0.1) * old + h * 0.3 * (v + 0.1))
                     for old, v in zip(memory, values)]
        scale = len(clauses) / sum(memory)
        weights = [w * scale for w in memory]

    gradient = [0.0] * len(x)
    for clause, weight in zip(clauses, weights):
        a, b, c = factors(clause, x)
        for (i, sign), cofactor in zip(clause, (b * c, a * c, a * b)):
            gradient[i] += weight * (-sign * 0.5) * cofactor
    return [min(1.0, max(-1.0, v - h * g)) for v, g in zip(x, gradient)]


def main():
    clauses = checker_block(0) + checker_block(6)
    verify_construction(clauses)
    starts = [[0.0] * 12]
    for i in range(12):
        for sign in (-1.0, 1.0):
            x = [0.0] * 12
            x[i] = sign
            starts.append(x)

    epochs = 128
    for mode in ("G1", "G2", "G3"):
        for start in starts:
            offset = 6 if any(start[:6]) else 0
            block = clauses[:8] if offset == 0 else clauses[8:]
            x = start
            memory = [1.0] * 16
            for _ in range(epochs):
                x = step(mode, clauses, x, memory)
                assert x[offset:offset + 6] == [0.0] * 6
                assert sum(energies(block, x)) == 1.0
                assert sum(energies(clauses, x)) >= 1.0
        print(f"{mode}: {len(starts)} starts, {epochs} epochs per start, all passed")


if __name__ == "__main__":
    main()
