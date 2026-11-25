"""Exact finite witnesses for Answer Group B. Run with python3 -I tools/check_group_b.py."""
from fractions import Fraction
from itertools import combinations, product
from math import prod


def energy(clauses, p):
    """p[i] is the probability that bit i is true."""
    return sum(prod(1 - p[i] if positive else p[i] for i, positive in clause) for clause in clauses)


def guards(n):
    clauses = [((0, True), (1, True), (2, True))]
    for i in range(n):
        for j, k in combinations((a for a in range(n) if a != i), 2):
            clauses.append(((i, False), (j, True), (k, True)))
    return clauses


def check_sparse_barrier():
    f = guards(5)
    assert len(f) == 31
    table = [(bits, energy(f, bits)) for bits in product((0, 1), repeat=5)]
    assert table[0][1] == 1 and table[-1][1] == 0
    assert min(sum(bits) for bits, e in table if e == 0) == 4
    assert min(e for bits, e in table if 1 <= sum(bits) <= 3) == 3
    for p in [Fraction(1, 2**k) for k in (3, 7, 12, 20)]:
        initial = energy(f, [p]*5)
        assert initial == (1-p)**2 * (1+29*p) and initial > 1
        outcomes = []
        for support in combinations(range(5), 3):
            for endpoint in product((0, 1), repeat=3):
                y = [p]*5
                for i, value in zip(support, endpoint):
                    y[i] = value
                outcomes.append(energy(f, y))
        best = min(outcomes)
        # On each three-free-coordinate face a multiaffine function attains its minimum at a corner.
        assert best >= (1-p)**2 and 0 < initial-best <= 29*p*(1-p)**2
        print(f"p={p}, E={initial}, best three-coordinate drop={initial-best}")


def check_degree_two():
    # An oriented eight-cycle with an opposite-vertex matching. Each edge variable
    # appears positively at one endpoint and negatively at the other.
    clauses = [((i, True), ((i-1) % 8, False), (8+i%4, i < 4)) for i in range(8)]
    assert len({frozenset(i for i, _ in c) for c in clauses}) == 8
    assert all(sum((i, s) in c for c in clauses) == 1 for i in range(12) for s in (False, True))
    assert energy(clauses, [1]*12) == 0
    origin = [Fraction(1, 2)]*12
    assert energy(clauses, origin) == 1
    for i in range(12):
        for p in (Fraction(1, 3), Fraction(5, 8)):
            y = origin.copy()
            y[i] = p
            assert energy(clauses, y) == 1
    print("Degree-two fixture: eight distinct supports, twelve balanced variables, satisfying corner and axis energy verified.")


if __name__ == "__main__":
    check_sparse_barrier()
    check_degree_two()
