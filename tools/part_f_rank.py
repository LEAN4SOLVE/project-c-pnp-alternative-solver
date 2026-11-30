"""Exact search for the smallest linear control space making every listed AND gate affine.

A bit-vector encodes a linear form on all wires. A row is (form, right-hand side).
Repeated wires, self-products, internal controls and arbitrary affine backbones are allowed.
"""
from itertools import combinations, product
from random import Random


class AffineBasis:
    def __init__(self, rows=()):
        self.pivots = {}
        self.inconsistent = False
        for form, value in rows:
            self.add(form, value)

    def reduce(self, form, value=0):
        for pivot in sorted(self.pivots, reverse=True):
            if form & (1 << pivot):
                other, rhs = self.pivots[pivot]
                form ^= other
                value ^= rhs
        return form, value

    def add(self, form, value):
        form, value = self.reduce(form, value)
        if form:
            self.pivots[form.bit_length()-1] = (form, value)
        elif value:
            self.inconsistent = True

    def fork(self):
        result = AffineBasis()
        result.pivots = self.pivots.copy()
        result.inconsistent = self.inconsistent
        return result

    def model(self):
        if self.inconsistent:
            return None
        x = 0
        for pivot in sorted(self.pivots):
            form, rhs = self.pivots[pivot]
            if (x & form).bit_count() % 2 != rhs:
                x |= 1 << pivot
        return x


def minimum_controls(backbone, gates):
    """Iterative deepening. Every successful rank-r extension contains a factor of the first uncovered gate."""
    def visit(space, budget):
        for left, right, _ in gates:
            a, _ = space.reduce(left)
            b, _ = space.reduce(right)
            if a and b and a != b:
                if budget == 0:
                    return None
                for form in (a, b, a ^ b):
                    child = space.fork()
                    child.add(form, 0)
                    remaining = visit(child, budget-1)
                    if remaining is not None:
                        return [form, *remaining]
                return None
        return []

    for budget in range(len(gates)+1):
        result = visit(backbone, budget)
        if result is not None:
            return result
    raise AssertionError("fixing one factor per gate always suffices")


def solve(rows, gates):
    """Returns a model (None for UNSAT) and the minimum syntactic control rank on a consistent backbone."""
    base = AffineBasis(rows)
    if base.inconsistent:
        return None, None
    controls = minimum_controls(base, gates)
    for bits in product(range(2), repeat=len(controls)):
        fibre = base.fork()
        for form, bit in zip(controls, bits):
            fibre.add(form, bit)
        assert not fibre.inconsistent
        system = fibre.fork()
        for left, right, out in gates:
            a, av = fibre.reduce(left)
            b, bv = fibre.reduce(right)
            if a == 0:
                factor = right if av else 0
            elif b == 0:
                factor = left if bv else 0
            else:
                assert a == b
                factor = 0 if av != bv else left
            system.add(out ^ factor, 0)
        x = system.model()
        if x is not None:
            assert satisfies(x, rows, gates)
            return x, len(controls)
    return None, len(controls)


def solve_components(rows, gates):
    """Factor by variable incidence before searching for a control space in each component."""
    groups = []  # Each entry holds a variable support and its affine rows and gates.
    for mask, row, gate in [(r, (r, t), None) for r, t in rows] + [
            (a | b | c, None, (a, b, c)) for a, b, c in gates]:
        local_rows = [] if row is None else [row]
        local_gates = [] if gate is None else [gate]
        retained = []
        for support, old_rows, old_gates in groups:
            if mask & support:
                mask |= support
                local_rows.extend(old_rows)
                local_gates.extend(old_gates)
            else:
                retained.append((support, old_rows, old_gates))
        retained.append((mask, local_rows, local_gates))
        groups = retained

    model = 0
    ranks = []
    for _, local_rows, local_gates in groups:
        candidate, rank = solve(local_rows, local_gates)
        if candidate is None:
            return None, ranks
        model |= candidate
        ranks.append(rank)
    assert satisfies(model, rows, gates)
    return model, ranks


def satisfies(x, rows, gates):
    bit = lambda a: (x & a).bit_count() % 2
    return all(bit(row)==rhs for row, rhs in rows) and all(bit(out)==bit(a)*bit(b) for a,b,out in gates)


def all_subspaces(n):
    spaces = {frozenset([0])}
    for mask in range(1,1<<n):
        spaces |= {s | frozenset(t ^ mask for t in s) for s in spaces}
    return spaces


def direct_rank(n, rows, gates, spaces):
    # Enumerate all direction subspaces inside the backbone kernel and test all
    # parallelograms. This uses neither pivot selection nor the three-factor lemma.
    ker = {x for x in range(1<<n) if satisfies(x, [(a,0) for a,_ in rows], [])}
    def nonlinear(u,v,a,b):
        return (((u&a).bit_count()*(v&b).bit_count() + (u&b).bit_count()*(v&a).bit_count()) % 2) != 0
    largest = max(len(s) for s in spaces if s <= ker and
                  not any(nonlinear(u,v,a,b) for u in s for v in s for a,b,_ in gates))
    return (len(ker)//largest).bit_length()-1


def regressions():
    rng = Random(182)
    exact_ranks = sat = 0
    for n in range(2,9):
        spaces = all_subspaces(n) if n<=4 else None
        for _ in range(100):
            rows = [(rng.randrange(1,1<<n),rng.randrange(2)) for _ in range(rng.randrange(n+1))]
            gates = [(rng.randrange(1,1<<n),rng.randrange(1,1<<n),rng.randrange(1,1<<n))
                     for _ in range(rng.randrange(1,8))]
            x, rank = solve(rows,gates)
            assert (x is not None)==any(satisfies(y,rows,gates) for y in range(1<<n))
            assert (solve_components(rows,gates)[0] is not None) == (x is not None)
            sat += x is not None
            if rank is not None and spaces is not None:
                assert rank == direct_rank(n,rows,gates,spaces)
                exact_ranks += 1
    for m in (1, 8, 128):
        gates = [(1<<(3*i), 2<<(3*i), 4<<(3*i)) for i in range(m)]
        rows = [(4<<(3*i),1) for i in range(m)]
        model, ranks = solve_components(rows, gates)
        assert model is not None and ranks == [1]*m
    print("incidence factorization: 128 independent forced-product gates solved in 128 rank-one components; all 700 random decisions cross-checked")
    print(f"affine control search: 700 systems checked exhaustively, {sat} SAT; {exact_ranks} minimum ranks rechecked by all-subspace enumeration")
    for m in (2,8,32,128):
        bus = 1 << (3*m)
        rows = [(1<<i ^ 1<<(i+m) ^ bus,0) for i in range(m)]
        gates = [(1<<i,1<<(i+m),1<<(i+2*m)) for i in range(m)]
        x,r = solve(rows,gates)
        assert r==1 and x is not None
        x,r = solve(rows + [(bus,1),(1<<(2*m),1)],gates)
        assert r==0 and x is None
    print("shared XOR control: 2, 8, 32 and 128 disjoint AND input pairs, optimum rank one; pinning the control gives an affine contradiction on the negative control case")


def clique_encoding(n, edges, k):
    # One bit per slot/vertex. Odd parity together with pairwise exclusion means exactly one.
    slot = lambda i,v: 1 << (i*n+v)
    rows = [(sum(slot(i,v) for v in range(n)),1) for i in range(k)]
    gates = [(slot(i,v),slot(i,w),0) for i in range(k) for v,w in combinations(range(n),2)]
    for i,j in combinations(range(k),2):
        for v,w in product(range(n),repeat=2):
            if v==w or tuple(sorted((v,w))) not in edges:
                gates.append((slot(i,v),slot(j,w),0))
    return rows,gates


def subset_sum_encoding(weights, target):
    # A full adder over F2 has carry a*b + carry_in*(a+b).
    # The sum of all input weights bounds the maximum, so final overflow is impossible.
    width = max(1, sum(weights).bit_length(),target.bit_length())
    acc = [0]*width
    rows, gates = [], []
    wires = len(weights)
    def multiply(a,b):
        nonlocal wires
        if not a or not b: return 0
        if a==b: return a
        wires += 1
        out = 1 << (wires-1)
        gates.append((a,b,out))
        return out
    for i,weight in enumerate(weights):
        carry = 0
        new = []
        for j,a in enumerate(acc):
            b = (1<<i) if weight>>j & 1 else 0
            new.append(a ^ b ^ carry)
            carry = multiply(a,b) ^ multiply(carry,a ^ b)
        acc = new
    for j,form in enumerate(acc):
        rows.append((form,(target>>j)&1))
    return rows,gates


def reductions():
    edges = list(combinations(range(4),2))
    total = 0
    for mask in range(64):
        graph = {e for i,e in enumerate(edges) if mask>>i&1}
        for k in (2,3):
            rows,gates = clique_encoding(4,graph,k)
            model,_ = solve(rows,gates)
            expected = any(set(combinations(vs,2))<=graph for vs in combinations(range(4),k))
            assert (model is not None)==expected
            total += 1
    count = 0
    for weights in ((1,1,2),(2,3,5),(2,4,7),(3,5,6,9), (0,0,1)):
        sums = {sum(w*b for w,b in zip(weights,bits)) for bits in product(range(2),repeat=len(weights))}
        for target in range(sum(weights)+3):
            rows,gates = subset_sum_encoding(weights,target)
            model,_ = solve(rows,gates)
            assert (model is not None)==(target in sums)
            if model is not None: assert sum(w for i,w in enumerate(weights) if model>>i&1)==target
            count+=1
    print(f"standard decision reductions: {total} CLIQUE instances and {count} binary SUBSET SUM targets checked against direct enumeration")


if __name__ == "__main__":
    regressions()
    reductions()
