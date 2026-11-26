"""Exact finite witnesses for Answer Group B. Run with python3 -I tools/check_group_b.py."""
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod


def energy(clauses, p):
    """p[i] is the probability that bit i is true."""
    return sum(prod(1 - p[i] if positive else p[i] for i, positive in clause) for clause in clauses)


def guards(n):
    clauses = [((0, True), (1, True), (2, True))]
    for i in range(n):
        for j, k in combinations((a for a in range(n) if a != i), 2):
            clauses.append(((i, False), (j, True), (k, True)))
    return clauses


def check_layered_radius():
    for h in range(5):
        clauses = [(1, 2, 3)]
        for layer in range(h):
            for lane in range(3):
                parent = 3 * layer + lane + 1
                row = 3 * (layer + 1)
                clauses.append((-parent, row + lane + 1, row + (lane + 1) % 3 + 1))
        variables = 3 * (h + 1)
        assert len(clauses) == 1 + 3 * h
        assert all(sum(abs(x) == i for clause in clauses for x in clause) <= 3
                   for i in range(1, variables + 1))
        masks = [(sum(1 << (i - 1) for i in c if i > 0),
                  sum(1 << (-i - 1) for i in c if i < 0)) for c in clauses]
        def violated(bits):
            return sum(bits & pos == 0 and bits & neg == neg for pos, neg in masks)
        assert violated(0) == 1
        assert min(bits.bit_count() for bits in range(1 << variables) if violated(bits) == 0) == h + 1
    print("Layered CNF: degree at most three and exact escape radius N/3 checked through 15 variables.")


def check_guard_radius():
    for n in range(4, 11):
        formula = guards(n)
        assert len(formula) == 1 + n * comb(n - 1, 2)
        for bits in product((0, 1), repeat=n):
            weight = sum(bits)
            violations = energy(formula, bits)
            assert violations == weight * comb(n - weight, 2) + int(not any(bits[:3]))
            if 1 <= weight <= n - 2:
                assert violations >= n - 2
            assert (violations == 0) == (weight >= n - 1)
    print("Guard escape radius n-1 checked against every assignment for n=4 through n=10.")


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


def check_pure_cover():
    # Variables 0 (positive) and 1 (negative) cover every clause. Both of the
    # remaining variables occur with both polarities.
    clauses = [((0, True), (2, True), (3, False)),
               ((1, False), (2, False), (3, True)),
               ((0, True), (1, False), (2, False))]
    cover = {0: 1, 1: 0}
    for p in product((0, Fraction(1, 3), 1), repeat=4):
        point = list(p)
        for _ in cover:
            current = energy(clauses, point)
            if current == 0:
                break
            drops = {}
            for i, wall in cover.items():
                neighbor = point.copy()
                neighbor[i] = wall
                drop = current - energy(clauses, neighbor)
                incident = [c for c in clauses if any(j == i for j, _ in c)]
                assert drop == energy(incident, point)
                drops[i] = drop
            i = max(drops, key=drops.get)
            assert len(cover)*drops[i] >= current and point[i] != cover[i]
            point[i] = cover[i]
        assert energy(clauses, point) == 0
    print("Pure-cover schedule: exact gains and two-pin completion checked at all 81 grid starts.")


if __name__ == "__main__":
    check_layered_radius()
    check_guard_radius()
    check_sparse_barrier()
    check_degree_two()
    check_pure_cover()
