"""Exact arithmetic checks for the pinned-reference counterexample and frontier witnesses."""
from fractions import Fraction
from itertools import combinations, product
from math import prod
from random import Random


def moment(label):
    return {0: 1, 1: Fraction(1, 16), 2: Fraction(-1, 5), 3: 0}[len(label)]


def spins(values, label):
    return prod(values[i] for i in label)


def pinned_reference():
    ids = range(6)
    masks = [frozenset(indices) for k in range(4) for indices in combinations(ids, k)]
    balanced = [x for x in product((-1, 1), repeat=6) if sum(x) == 0]
    assert len(balanced) == 20
    for pair in combinations(ids, 2):
        assert sum(spins(x, pair) for x in balanced) / Fraction(20) == moment(pair)
    atoms = 0
    for triple in combinations(ids, 3):
        marginals = {label: Fraction(0) for label in masks if label <= set(triple)}
        for xyz in product((-1, 1), repeat=3):
            values = dict(zip(triple, xyz))
            atom = sum(spins(values, label)*moment(label) for label in marginals)/8
            assert atom > 0
            for label in marginals:
                marginals[label] += atom*spins(values, label)
            atoms += 1
        assert all(moment(s) == value for s, value in marginals.items())
    cuts = 0
    for a in masks:
        for b in masks:
            c = a ^ b
            if len(c) <= 3:
                for u, v in product((-1, 1), repeat=2):
                    assert u*moment(a)+v*moment(b)-u*v*moment(c) <= 1
                    cuts += 1
    # Validity for unbounded integer weights follows by averaging over the 20 actual spins.
    def gram(i,j):
        if i == j:
            return 1
        return moment({j if i == 6 else i}) if 6 in (i,j) else moment({i,j})
    b = [1]*6+[-1]
    score = sum(b[i]*b[j]*gram(i,j) for i in range(7) for j in range(7))
    assert score == Fraction(1,4)
    print(f"Six-spin projection: 20 balanced assignments, {atoms} positive local atoms, {cuts} signed product inequalities; pinned seven-spin odd square {score} < 1.")


def frontier(rows, seen):
    left, right = set(), set()
    for i,row in enumerate(rows):
        (left if i in seen else right).update(row)
    return len(left & right)


def greedy(rows):
    seen = set()
    widths = []
    while len(seen)<len(rows):
        w,i = min((frontier(rows, seen|{i}),i) for i in range(len(rows)) if i not in seen)
        widths.append(w)
        seen.add(i)
    return widths


def frontiers():
    for k in range(1, 11):
        raw = [tuple(4*i+j for j in (0,1,g)) for i in range(k) for g in (2,3,2,3)]
        binary = [tuple(4*i+j for j in (0,1)) for i in range(k) for _ in range(2)]
        assert max(greedy(raw))==3 and max(greedy(binary))==2
    print("Guarded equality blocks, 1 through 10: greedy raw width 3, binary width 2 after consensus.")
    for n in range(3, 10):
        rows = list(combinations(range(n), 3))
        assert max(greedy(rows))>=n-3
    print("Complete strict triple supports, 3 through 9 spins: observed greedy frontier satisfies first-finish lower bound n-3.")


def support_checks():
    rng = Random(189)
    for n in (2, 3, 4, 6):
        masks = [s for s in range(1, 1 << n) if s.bit_count() <= 3]
        characters = [[(-1)**((s & x).bit_count()) for s in masks] for x in range(1 << n)]
        vectors = product((-1,0,1), repeat=len(masks)) if n <= 3 else (
            [rng.randrange(-4,5) for _ in masks] for _ in range(300))
        tested = 0
        for a in vectors:
            h = max(sum(c*b for c,b in zip(a,row)) for row in characters)
            sq = sum(c*c for c in a)
            assert h >= 0 and sq <= 161*h*h
            tested += 1
        print(f"Walsh support check n={n}: {tested} integer objectives")
        if n==3:
            # A simplex facet: choose coefficients opposite to one corner.
            a = [-1]*7
            scores = [sum(c*b for c,b in zip(a,row)) for row in characters]
            assert sorted(scores)==[-7]+[1]*7
            print("Three spins: unit facet offset, squared normal length 7; universal radius at most 1/sqrt(7).")


if __name__=='__main__':
    pinned_reference()
    frontiers()
    support_checks()
