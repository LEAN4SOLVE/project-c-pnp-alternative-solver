#!/usr/bin/env python3
"""Exact signed Fourier transfer over F2. Polynomial in explicit row size and 2^interface_rank."""
from collections import defaultdict
from fractions import Fraction
from random import Random


class Basis:
    def __init__(self, vectors=()):
        self.pivots = {}
        for vector in vectors:
            self.add(vector)

    def reduce(self, vector):
        for bit in sorted(self.pivots, reverse=True):
            if vector & (1 << bit):
                vector ^= self.pivots[bit]
        return vector

    def add(self, vector):
        vector = self.reduce(vector)
        if vector:
            self.pivots[vector.bit_length()-1] = vector

    def copy(self):
        other = Basis()
        other.pivots = self.pivots.copy()
        return other


def sparse_transfer(rows, prune=True, cutoff=None):
    future = [Basis()]
    for row in reversed(rows):
        basis = future[-1].copy()
        for frequency, coefficient in row.items():
            if coefficient:
                basis.add(frequency)
        future.append(basis)
    future.reverse()
    total_rank = len(future[0].pivots)
    past = Basis()
    state = {0: 1}
    width = 0
    peak = 1
    for i, row in enumerate(rows):
        out = defaultdict(int)
        suffix = future[i+1]
        for g, weight in row.items():
            if not weight:
                continue
            past.add(g)
            for s, value in state.items():
                t = g ^ s
                if cutoff is not None and t.bit_count() > cutoff:
                    continue
                if prune and suffix.reduce(t):
                    continue
                out[t] += value * weight
        state = {s: value for s, value in out.items() if value}
        interface = len(past.pivots) + len(suffix.pivots) - total_rank
        width = max(width, interface)
        peak = max(peak, len(state))
        if prune:
            assert len(state) <= 2**interface
    return state.get(0, 0), width, peak


def eval_row(row, a):
    return sum((-v if (s & a).bit_count() % 2 else v) for s, v in row.items())


def exhaustive(rows, n):
    from math import prod
    return sum(prod(eval_row(row, a) for row in rows) for a in range(2**n)) // 2**n


def clause(indices, forbidden):
    """Walsh expansion of eight times one minus a forbidden-pattern indicator."""
    row = defaultdict(int, {0: 8})
    for subset in range(8):
        mask = 0
        for j, index in enumerate(indices):
            if subset >> j & 1:
                mask ^= 1 << index
        row[mask] -= (-1)**((forbidden & subset).bit_count())
    return dict(row)


def strict_halves(n):
    """Forces n-1 zero bits, then either value of the last bit with one strict clause."""
    prior = [clause((0, 1, j), v) for j in range(2, n-1) for v in range(1, 8)]
    return prior + [clause((0, 1, n-1), 4)], prior + [clause((0, 1, n-1), 0)]


def scramble(mask, signs):
    image = 0
    while mask:
        bit = mask & -mask
        image ^= signs[bit.bit_length()-1]
        mask ^= bit
    return image


def chain(n, rng):
    signs = [1 << i for i in range(n)]
    for _ in range(12*n):
        i, j = rng.sample(range(n), 2)
        signs[i] ^= signs[j]
    # Equality projectors form a connected chain. The already prescribed edge
    # parities are independent; single boundary bits make the interface one-dimensional.
    rows = [{0: 1, signs[0]: 1}]
    rows += [{0: 1, signs[i] ^ signs[i+1]: 1} for i in range(n-1)]
    rows += [{0: 1, signs[-1]: 1}]
    return rows


def transfer_matrix(rows):
    """Build an integral determinant instance from factor supports and weights only."""
    suffix = [Basis()]
    for row in reversed(rows):
        basis = suffix[-1].copy()
        for mask, value in row.items():
            if value:
                basis.add(mask)
        suffix.append(basis)
    suffix.reverse()
    layer = {0: 0}
    edges = []
    size = 1
    for i, row in enumerate(rows):
        following = {}
        for left, source in layer.items():
            for mask, value in row.items():
                dest = left ^ mask
                if not value or suffix[i+1].reduce(dest):
                    continue
                if dest not in following:
                    following[dest] = size
                    size += 1
                edges.append((source, following[dest], value))
        layer = following
    if 0 not in layer:
        return [[0]]
    matrix = [[int(i == j) for j in range(size+1)] for i in range(size+1)]
    matrix[-1][-1] = 0
    matrix[layer[0]][-1] = 1
    matrix[-1][0] = -1
    for i, j, value in edges:
        matrix[i][j] -= value
    return matrix


def determinant(matrix):
    """Fraction-free Bareiss elimination with exact intermediate divisions."""
    a = [row[:] for row in matrix]
    n = len(a)
    sign = last = 1
    for k in range(n-1):
        pivot = next((j for j in range(k, n) if a[j][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            sign *= -1
        p = a[k][k]
        for i in range(k+1, n):
            for j in range(k+1, n):
                num = p*a[i][j] - a[i][k]*a[k][j]
                assert num % last == 0
                a[i][j] = num // last
        last = p
    return sign*a[-1][-1]


def main():
    rng = Random(63041)
    for case in range(420):
        n = rng.randrange(2, 9)
        rows = []
        for _ in range(rng.randrange(12)):
            freq = rng.sample(range(2**n), rng.randrange(1, 5))
            rows.append({g: rng.randrange(-4, 5) for g in freq})
        expected = exhaustive(rows, n)
        assert sparse_transfer(rows)[0] == expected == sparse_transfer(rows, False)[0]
        if case < 120:
            assert determinant(transfer_matrix(rows)) == expected
    print("120 signed transfer determinants checked independently by fraction-free elimination.")
    print("420 arbitrary signed systems: independent point evaluation, full Walsh and interface transfer agree.")
    for n in range(4, 10):
        l, r = strict_halves(n)
        rows = l + r[::-1]
        exact, width, _ = sparse_transfer(rows)
        projected = sparse_transfer(rows, False, n-1)[0]
        assert exact == 0
        assert Fraction(projected, 8**len(rows)) == Fraction(1, 4**n)
        assert all(len(set(i for i in range(n) if mask >> i & 1)) <= 3 for row in rows for mask in row)
        print(f"Strict 3-CNF n={n}, m={len(rows)}, cutoff={n-1}: literal density 1/{4**n}; exact 0; interface rank {width}.")
    for n in (16, 64, 256):
        rows = chain(n, rng)
        good, w, peak = sparse_transfer(rows)
        rows[-1] = {k: -v if k else v for k, v in rows[-1].items()}
        bad, _, _ = sparse_transfer(rows)
        assert (good, bad, w, peak) == (2, 0, 1, 2)
        print(f"Scrambled {n}-bit chain: peak 2 signed coefficients, rank {w}, agreeing endpoints {good}, conflicting {bad}.")
    for n in (8, 16, 32):
        rows = chain(n, rng)
        matrix = transfer_matrix(rows)
        assert determinant(matrix) == 2
        print(f"Dimension-{n} scrambled input compiled to an integer matrix of order {len(matrix)} with determinant 2.")
    for a in range(256):
        for b in range(256):
            signed = (1-2*a*a) + (4*a)*b - 2*b*b
            assert (signed == 1 if a == b else signed <= -1)
    print("65,536 equality completions: the signed three-coordinate factorization has unit decision margin.")
    # Check pair moments and the exactly reconstructible set of models independently.
    for case in range(160):
        n = rng.randrange(3, 9)
        rows = [clause(rng.sample(range(n), 3), rng.randrange(8)) for _ in range(rng.randrange(1, 30))]
        models = {a for a in range(2**n) if all(eval_row(row, a) for row in rows)}
        from itertools import combinations
        scopes = [sum(1 << i for i in scope) for scope in combinations(range(n), 3)]
        local = {k: {a & k for a in models} for k in scopes}
        assert models == {a for a in range(2**n) if all((a & k) in vals for k, vals in local.items())}
    print("160 strict 3-CNFs: complete model set recovered from zero/nonzero triple-pattern counts.")


if __name__ == "__main__":
    main()
