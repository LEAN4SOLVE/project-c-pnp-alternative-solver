"""Check the three Layer 45 rounding/decision procedures against independent truth tables."""
import importlib.util
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import random


def load(name):
    spec = importlib.util.spec_from_file_location(name, Path(__file__).with_name(name + ".py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


packing = load("layer45_round")
affine = load("layer45_affine")


def violations(formula, assignment):
    return sum(not any(assignment[abs(lit)] == (lit > 0) for lit in c) for c in formula)


def satisfiable(formula, n):
    return any(violations(formula, dict(enumerate(row, 1))) == 0 for row in product((0, 1), repeat=n))


def random_formula(rng, n, m):
    return [tuple(i * rng.choice((-1, 1)) for i in rng.sample(range(1, n + 1), 3)) for _ in range(m)]


def check_packing(formula):
    result = packing.round_formula(formula)
    bad = violations(formula, result["assignment"])
    assert bad == result["violations"] and 8 * bad <= len(formula) - result["gain"]
    cover = set(result["backdoor"])
    assert all(cover.intersection(map(abs, c)) for c in formula)


def check_exact(formula, n):
    result = packing.solve_with_cover(formula, n)
    assert result["exact_status"] in ("satisfiable", "unsatisfiable")
    assert (result["exact_status"] == "satisfiable") == satisfiable(formula, n)
    if result["exact_status"] == "satisfiable":
        assert violations(formula, result["assignment"]) == 0


def check_affine(rng):
    n, r = rng.randrange(3, 9), rng.randrange(8)
    formula = random_formula(rng, n, rng.randrange(24))
    model = {v: [rng.randrange(2), [i for i in range(1, r + 1) if rng.randrange(2)]]
             for v in range(1, n + 1)}
    result = affine.affine_round(formula, model)
    total = 0
    for bits in product((0, 1), repeat=r):
        values = {v: s ^ (sum(bits[i-1] for i in support) % 2) for v, (s, support) in model.items()}
        total += violations(formula, values)
    assert result["initial_expected_violations_times_8"] * 2**r == total * 8
    assert result["violations"] == violations(formula, result["assignment"])
    assert result["violations"] * 2**r <= total


def check_pin_budget():
    rows = [r for r in product((-1, 1), repeat=3) if len(set(r)) == 2]

    def edge_sum(law):
        n = len(law)
        mean = [Fraction(sum(row[i] for row in law), n) for i in range(3)]
        return sum(abs(Fraction(sum(row[i] * row[j] for row in law), n) - mean[i] * mean[j])
                   for i, j in combinations(range(3), 2))

    one = {edge_sum([r for r in rows if r[i] == bit]) for i in range(3) for bit in (-1, 1)}
    two = {edge_sum([r for r in rows if (r[i], r[j]) == bits])
           for i, j in combinations(range(3), 2) for bits in product((-1, 1), repeat=2)}
    assert edge_sum(rows) == 1 and one == {Fraction(4, 9)} and two == {0}
    # Independent blocks add their edge sums. Track the best value for each pin count.
    costs = {0: Fraction(0)}
    for blocks in range(1, 65):
        next_costs = {}
        for pins, cost in costs.items():
            for extra, local in enumerate((1, Fraction(4, 9), 0)):
                total = pins + extra
                next_costs[total] = min(next_costs.get(total, blocks + 1), cost + local)
        costs = next_costs
        budget = min(pins for pins, cost in costs.items() if cost < Fraction(3 * blocks, 16))
        assert budget == (101 * blocks) // 64 + 1


def main():
    check_pin_budget()
    print("Exact pin thresholds checked through 64 blocks")
    signs = list(product((-1, 1), repeat=3))
    clauses = [tuple(i*s for i, s in zip(vs, sg)) for vs in combinations(range(1, 5), 3) for sg in signs]
    count = 0
    for length in range(4):
        for formula in product(clauses, repeat=length):
            check_packing(formula)
            count += 1
    rng = random.Random(45)
    for _ in range(2048):
        check_packing(random_formula(rng, 18, rng.randrange(70)))
    print(f"{count+2048} packing comparisons passed")

    signed = (-2, -1, 1, 2)
    binary = [()] + [(v,) for v in signed] + list(product(signed, repeat=2))
    count = 0
    for length in range(4):
        for formula in product(binary, repeat=length):
            result = packing.solve_binary(formula)
            assert (result is not None) == satisfiable(formula, 2)
            if result is not None:
                assert violations(formula, result) == 0
            count += 1
    triples = clauses[:8]
    for mask in range(256):
        check_exact([c for j, c in enumerate(triples) if mask & (1 << j)], 3)
    for _ in range(512):
        n = rng.randrange(3, 9)
        check_exact(random_formula(rng, n, rng.randrange(50)), n)
    assert packing.solve_with_cover(triples, 0)["exact_status"] == "unresolved"
    print(f"{count} binary and 768 ternary decision comparisons plus a budget check passed")

    for _ in range(1024):
        check_affine(rng)
    unusual = affine.affine_round([[], [1, -1], [1, 1], [-1]], {1: [0, [8, 8, 83]]})
    assert unusual["initial_expected_violations_times_8"] == 16 and unusual["violations"] == 2
    guarded = [(1, 2*s, 3*t) for s, t in product((-1, 1), repeat=2)]
    assert packing.round_formula(guarded)["gain"] == 0
    fixed_guard = affine.affine_round(guarded, {1: [1, []], 2: [0, [1]], 3: [0, [2]]})
    assert fixed_guard["initial_expected_violations_times_8"] == 0
    print("1024 affine truth-table comparisons and the repeated-variable and empty-clause check passed")


if __name__ == "__main__":
    main()
