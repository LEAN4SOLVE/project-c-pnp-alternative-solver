"""Exact Boolean quadratic-system solver. Each squarefree monomial is its variable bitmask."""
from itertools import combinations
from random import Random


def eliminate(rows):
    """Echelon basis with provenance. Input and output are GF(2) bit vectors."""
    pivots = {}
    for index, row in enumerate(rows):
        origin = 1 << index
        while row:
            p = row.bit_length() - 1
            if p not in pivots:
                pivots[p] = (row, origin)
                break
            a, u = pivots[p]
            row ^= a
            origin ^= u
    return pivots


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def nullspace(n, rows):
    basis = eliminate(rows)
    result = []
    for i in range(n):
        if i in basis:
            continue
        x = 1 << i
        for pivot in sorted(basis):
            if (basis[pivot][0] & x).bit_count() % 2:
                x ^= 1 << pivot
        result.append(x)
    return result


def value(q, x):
    return sum(m & x == m for m in q) % 2


def gauss_sum(n, polynomial):
    q = set(polynomial)
    pairs = 0
    while (edge := next((m for m in q if m.bit_count() == 2), None)) is not None:
        i, j = bits(edge)
        left = [m ^ i for m in q if m != edge and m & i]
        right = [m ^ j for m in q if m != edge and m & j]
        q = {m for m in q if not m & edge}
        for a in left:
            for b in right:
                q.symmetric_difference_update([a | b])
        pairs += 1
    if any(q):  # A nonconstant linear term balances the sum.
        return 0
    return (-1 if 0 in q else 1) * (1 << (n-pairs))


def combine(rows, selector):
    out = set()
    for bit in bits(selector):
        out.symmetric_difference_update(rows[bit.bit_length()-1])
    return out


def spectrum_count(n, constraints, denominator=None):
    q = set()
    total = gauss_sum(n, q)
    for k in range(1, 1 << len(constraints)):
        q.symmetric_difference_update(constraints[(k & -k).bit_length()-1])
        total += gauss_sum(n, q)
    denominator = len(constraints) if denominator is None else denominator
    count, remainder = divmod(total, 1 << denominator)
    assert remainder == 0
    return count


def analyze(n, equations):
    # Remove identities/dependencies in equation space before the polar calculation.
    monomials = sorted(set().union(*equations)) if equations else []
    positions = {m:i for i,m in enumerate(monomials)}
    for m in monomials:
        if m.bit_count() > 2 or m >= 1 << n:
            raise ValueError("Expected a Boolean polynomial of degree at most two")
    echelon = eliminate(sum(1 << positions[m] for m in q) for q in equations)
    rows = [combine(equations, used) for _,used in echelon.values()]
    derivatives = []
    for q in rows:
        polar = [0]*n
        for m in q:
            if m.bit_count() == 2:
                i,j = bits(m)
                polar[i.bit_length()-1] ^= j
                polar[j.bit_length()-1] ^= i
        derivatives.extend(v for v in polar if v)
    radical = nullspace(n, derivatives)
    moves = [sum((value(q,r) ^ value(q,0)) << i for i,q in enumerate(rows)) for r in radical]
    checks = nullspace(len(rows), moves)
    residual = [combine(rows, v) for v in checks]
    return rows, radical, moves, residual


def pin(polys, bit, on):
    result = []
    for q in polys:
        out = {m for m in q if not m & bit}
        if on:
            out.symmetric_difference_update(m ^ bit for m in q if m & bit)
        result.append(out)
    return result


def solve(n, equations, witness=True):
    rows, radical, moves, residual = analyze(n, equations)
    count = spectrum_count(n, residual, len(rows))
    if not count or not witness:
        return count, None, len(residual)
    x = 0
    restricted = residual
    for i in range(n):
        bit = 1 << i
        zero = pin(restricted, bit, False)
        if spectrum_count(n, zero):
            restricted = zero
        else:
            x |= bit
            restricted = pin(restricted, bit, True)
    # The residual solution has a correctable full-system syndrome.
    syndrome = sum(value(q,x) << i for i,q in enumerate(rows))
    corrections = eliminate(moves)
    while syndrome:
        v, source = corrections[syndrome.bit_length()-1]
        syndrome ^= v
        for bit in bits(source):
            x ^= radical[bit.bit_length()-1]
    assert all(value(q,x) == 0 for q in equations)
    return count, x, len(residual)


def ring(m, target):
    # State z_m=z_0; one distinguished equation carries the target syndrome.
    eqs = []
    for i in range(m):
        q = {(1 << (2*i)) | (1 << (2*i+1))}
        for k in (i, (i+1)%m):
            q.symmetric_difference_update([1 << (2*m+k)])
        if i == 0 and target:
            q.add(0)
        eqs.append(q)
    return eqs


def product(left, right):
    out = set()
    for a in left:
        for b in right:
            out.symmetric_difference_update([a | b])
    return out


def encode_cnf(n, clauses):
    """Each clause gets one uniquely determined product bit. Literals are (index, sign)."""
    equations = []
    for j, clause in enumerate(clauses):
        false = [{1 << i, 0} if positive else {1 << i} for (i, positive) in clause]
        t = {1 << (n+j)}
        equations.extend((t ^ product(false[0], false[1]), product(t, false[2])))
    return equations


def shear(equations, i, j):
    """Substitute x_i <- x_i+x_j over GF(2). This transvection is its own inverse."""
    bit, other = 1 << i, 1 << j
    result = []
    for q in equations:
        new = set(q)
        for m in q:
            if m & bit:
                new.symmetric_difference_update([(m ^ bit) | other])
        result.append(new)
    return result


def main():
    rng = Random(187)
    trials = 0
    for n in range(1, 9):
        mons = [0] + [1 << i for i in range(n)] + [(1 << i) | (1 << j) for i,j in combinations(range(n),2)]
        for _ in range(80):
            eqs = [{m for m in mons if rng.randrange(6)==0} for _ in range(rng.randrange(8))]
            expected = sum(all(value(q,x)==0 for q in eqs) for x in range(1 << n))
            count, model, _ = solve(n, eqs)
            assert count == expected and (model is None) == (not count)
            trials += 1
    print(f"{trials} quadratic systems: exact counts and returned witnesses checked against enumeration")
    for _ in range(200):
        n = rng.randint(1, 6)
        clauses = [[(rng.randrange(n), bool(rng.randrange(2))) for _ in range(3)]
                   for _ in range(rng.randint(0, 6))]
        truth = lambda c, x: any(bool(x & (1 << i)) == sign for i, sign in c)
        expected = sum(all(truth(c, x) for c in clauses) for x in range(1 << n))
        actual, w, _ = solve(n + len(clauses), encode_cnf(n, clauses))
        assert actual == expected and (w is None) == (expected == 0)
        assert w is None or all(truth(c, w) for c in clauses)
    print("200 signed 3-CNFs, including repeated slots and empty formulas: counts and witnesses agree with direct SAT enumeration")
    for m in (2, 3, 5, 8):
        for charge in (0, 1):
            eqs = ring(m, charge)
            for _ in range(5*m):
                i, j = rng.sample(range(3*m), 2)
                eqs = shear(eqs, i, j)
            for _ in range(3*m):
                i, j = rng.sample(range(m), 2)
                eqs[i] ^= eqs[j]
            count, model, t = solve(3*m, eqs)
            assert t == 1 and model is not None and count == 4**m + (-1)**charge * 2**m
        print(f"hidden AND ring: {m} gates, both charges, exact count and t=1 after invertible wire and equation mixing")
    f = [{(1 << (2*i)) | (1 << (2*i+1))} for i in range(12)]
    assert len(analyze(24, f)[-1]) == 12
    print("independent product-zero controls: residual dimension 12 for 12 equations")
    for m in (2,4,8,16,32,64):
        for target in (0,1):
            count, model, t = solve(3*m, ring(m,target))
            assert t==1 and count==4**m+(-1)**target * 2**m
        print(f"connected AND ring: {m} disjoint input pairs, {3*m} wires, residual equations 1; both exact counts and witnesses agree")


if __name__ == "__main__":
    main()
