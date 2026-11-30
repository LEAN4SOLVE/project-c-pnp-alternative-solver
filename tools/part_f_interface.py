"""Construct the projected XOR checks with provenance; check their dual coefficients exactly."""
from itertools import combinations
from random import Random


def parity(mask):
    return mask.bit_count() & 1


def projected_checks(rows, boundary):
    """Eliminate hidden variables first, then keep independent boundary checks."""
    hidden_pivots = {}
    visible_pivots = {}
    for i, (mask, bit) in enumerate(rows):
        origin = 1 << i
        while mask:
            hidden = mask & ~boundary
            pivot = (hidden or mask).bit_length()-1
            basis = hidden_pivots if hidden else visible_pivots
            if pivot not in basis:
                basis[pivot] = (mask, bit, origin)
                break
            other, rhs, used = basis[pivot]
            mask ^= other
            bit ^= rhs
            origin ^= used
        if not mask and bit:
            raise ValueError("inconsistent XOR backbone")
    return list(visible_pivots.values())


def combined(checks):
    result = [(0, 0, 0)]
    for mask, bit, origin in checks:
        result += [(a ^ mask, b ^ bit, c ^ origin) for a, b, c in result]
    return result


def certify(n, rows, clauses):
    """Clauses are (mask, forbidden bit pattern). Rows are (mask, parity)."""
    boundary = 0
    for mask, forbidden in clauses:
        assert forbidden & ~mask == 0
        boundary |= mask
    checks = projected_checks(rows, boundary)
    dual = combined(checks)
    assert len(checks) <= boundary.bit_count()
    # Every mixed inequality must be the product of its stated original parity rows.
    usage = [0]*len(rows)
    for mask, bit, origin in dual:
        whole = rhs = 0
        for i, (block, target) in enumerate(rows):
            if origin >> i & 1:
                whole ^= block
                rhs ^= target
                usage[i] += 1
        assert (mask, bit) == (whole, rhs) and not mask & ~boundary
    assert all(count == 0 or 2*count == len(dual) for count in usage)

    possible = {x & boundary for x in range(1 << n)
                if all(parity(x & mask) == bit for mask, bit in rows)}
    best = len(clauses)
    for y in {x & boundary for x in range(1 << n)}:
        wrong = sum(parity(y & mask) != bit for mask, bit, _ in dual)
        assert wrong == (0 if y in possible else len(dual)//2)
        assert (wrong == 0) == (y in possible)
        if y in possible:
            best = min(best, sum(y & mask == forbidden for mask, forbidden in clauses))
    return best > 0, len(checks), len(dual)


def main():
    # Three strict XOR triples force x,y,z equal; each ordinary clause alone is compatible.
    rows = [(1 << i | 0b11000, 0) for i in range(3)]
    clauses = [(7, 0), (7, 7)]
    assert all(not certify(5, rows, [clause])[0] for clause in clauses)
    assert certify(5, rows, clauses) == (True, 2, 4)
    print("mixed five-spin core: each of two clauses compatible; together UNSAT; projected rank 2, three nontrivial mixed cuts, unit certificate")
    rng = Random(185)
    yes = no = infeasible = 0
    for n in range(4, 9):
        triples = [sum(1 << i for i in t) for t in combinations(range(n), 3)]
        for _ in range(100):
            rows = [(rng.choice(triples), rng.randrange(2)) for _ in range(rng.randrange(1, n+2))]
            clauses = []
            for _ in range(rng.randrange(1, 11)):
                mask = rng.choice(triples)
                clauses.append((mask, rng.randrange(1 << n) & mask))
            backbone = [x for x in range(1 << n) if all(parity(x & m) == b for m, b in rows)]
            try:
                separated, _, _ = certify(n, rows, clauses)
            except ValueError:
                assert not backbone
                infeasible += 1
                continue
            assert backbone
            sat = any(all(x & m != b for m, b in clauses) for x in backbone)
            assert separated != sat
            yes += sat
            no += separated
    print(f"500 mixed systems: {yes} SAT, {no} separated UNSAT with consistent core, {infeasible} inconsistent cores detected; every emitted dual checked against row provenance and all boundary patterns")


if __name__ == "__main__":
    main()
