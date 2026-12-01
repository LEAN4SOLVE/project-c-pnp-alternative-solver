"""Replay the 24-bit strict-3-CNF separator with signed sets and all resolution partners.
No third-party dependencies. Gaussian consistency uses a homogeneous assignment extension.
"""
from collections import defaultdict, deque
from itertools import combinations, product
from hashlib import sha256
from random import Random
from recover import optimize


def graph_formula():
    # Six left and six right vertices; delete the first edge in the circulation.
    edges = [(i, 6 + (i + d) % 6, d) for i in range(6) for d in range(4)][1:]
    endpoint = [[] for _ in range(12)]
    baseline = set()
    for bit, (left, right, shift) in enumerate(edges, 1):
        endpoint[left].append(-bit)
        endpoint[right].append(bit)
        if shift >= 2:
            baseline.add(bit)
    pad = len(edges) + 1
    clauses = set()
    for row in endpoint:
        for lits in combinations(row, len(row)-1):
            if len(lits) == 3:
                clauses.add(frozenset(lits))
            else:
                for selector in (pad, -pad):
                    clauses.add(frozenset((*lits, selector)))
    false_clauses = [c for c in clauses if not any((abs(i) in baseline) == (i>0) for i in c)]
    assert len(false_clauses) == 1
    assert len(edges) == 23 and sum(map(len,endpoint)) == 46 and len(clauses) == 52
    return pad, clauses


def all_resolvents(initial):
    known = set(initial)
    pending = deque(initial)
    processed = defaultdict(list)
    while pending:
        clause = pending.popleft()
        for lit in clause:
            for other in processed[-lit]:
                resolvent = (clause | other) - {lit, -lit}
                if len(resolvent) <= 3 and not any(-i in resolvent for i in resolvent):
                    if resolvent not in known:
                        known.add(resolvent)
                        pending.append(resolvent)
        for lit in clause:
            processed[lit].append(clause)
    return known


def equation_model(closed):
    assert frozenset() not in closed
    forbidden = defaultdict(set)
    rows = []
    for c in closed:
        vs = tuple(sorted(map(abs,c)))
        if len(vs) == 1:
            rows.append((set(vs), vs[0] in c))
        if len(vs) == 3:
            forbidden[vs].add(tuple(-i in c for i in vs))
    for vs, bad in forbidden.items():
        for parity in (0,1):
            if all(x in bad for x in product((0,1),repeat=3) if sum(x)%2 == parity):
                rows.append((set(vs), 1-parity))
    originals = [(set(vs),bool(rhs)) for vs,rhs in rows]
    pivots = {}
    for vs,rhs in rows:
        while vs:
            pivot = max(vs)
            if pivot not in pivots:
                pivots[pivot] = (vs.copy(),rhs)
                break
            p,b = pivots[pivot]
            vs ^= p
            rhs ^= b
        else:
            assert not rhs
    model = set()
    for pivot,(vs,rhs) in sorted(pivots.items()):
        if bool(len(vs & model)%2) != bool(rhs):
            model.add(pivot)
    assert all(len(vs & model)%2 == rhs for vs,rhs in originals)
    return len(originals)


def main():
    n,f = graph_formula()
    pool_sizes,eq_sizes = [],[]
    for pin in [0, *range(1,n+1), *range(-n,0)]:
        facts = f | ({frozenset([pin])} if pin else set())
        closed = all_resolvents(facts)
        eq_sizes.append(equation_model(closed))
        pool_sizes.append(len(closed))
    canonical = '\n'.join(' '.join(map(str,t)) for t in sorted(tuple(sorted(c)) for c in f))
    print('strict CNF: 24 variables, 52 clauses; witnessed integral energy 1')
    print('sha256(signed clauses without terminal newline):', sha256(canonical.encode()).hexdigest())
    print('49/49 saturations clear including the unpinned root')
    print('closure size range:', min(pool_sizes), max(pool_sizes))
    print('decoded equation count range:', min(eq_sizes), max(eq_sizes))
    # Exercise recognition on plain CNF across sign changes and random renamings.
    for seed in range(100):
        rng = Random(seed)
        variables = list(range(1,n+1))
        rng.shuffle(variables)
        variables = [x if rng.getrandbits(1) else -x for x in variables]
        renamed = [frozenset(variables[abs(i)-1]*(1 if i>0 else -1) for i in c) for c in f]
        rng.shuffle(renamed)
        result = optimize(n,renamed)
        assert result and result['minimum_violated'] == 1 and len(result['certificate_rows']) == 12
    print('100/100 signed renamings recovered without a graph or padding annotation')
    # All simple graphs of degree 3 or 4 up to five vertices: both zero and
    # positive minima, primary coordinates only, independent CNF evaluation.
    total = sat = 0
    for v in (4,5):
        pairs=list(combinations(range(v),2))
        for mask in range(1<<len(pairs)):
            signed_rows=[set() for _ in range(v)]
            edge=0
            for i,(a,b) in enumerate(pairs):
                if mask>>i&1:
                    edge+=1
                    signed_rows[a].add(edge); signed_rows[b].add(-edge)
            if any(len(row) not in (3,4) for row in signed_rows):
                continue
            clauses=[frozenset(row-{i}) for row in signed_rows for i in row]
            got=optimize(edge,clauses)
            assert got is not None
            best=min(sum(all(bool(x>>(abs(i)-1)&1)!=(i>0) for i in c) for c in clauses)
                     for x in range(1<<edge))
            assert best==got['minimum_violated']
            total+=1; sat+=best==0
    assert optimize(3,[frozenset({1,2,3})]) is None
    print(f'{total} graph-free recognition/optimization checks, including {sat} SAT')
    for arity in range(1,5):
        full = (1<<arity)-1
        passing = []
        for op in range(1<<(1<<arity)):
            agrees = [a if op>>a&1 else full^a for a in range(full+1)]
            # Distinct agreement sets suffice; repetitions are included.
            sets = set(agrees)
            if all(x&y&z for x in sets for y in sets for z in sets):
                passing.append(op)
        projections = sorted(sum(((x>>i)&1)<<x for x in range(full+1)) for i in range(arity))
        assert passing == projections
        print(f'arity {arity}: {len(passing)} signed-OR preserving operations')
if __name__ == '__main__':
    main()
