"""Exact minimum violations for distinct-variable width-three clauses using weighted binary decoding.

Input on stdin is a JSON list of signed DIMACS triples. --max-width limits the
base-two logarithm of the largest state table. A width-limit result is inconclusive.
"""
import argparse
from itertools import combinations
import json
import sys


def reduce_row(mask, label, basis):
    """Reduce by high pivots, carrying the same XOR operations on the label."""
    while mask:
        pivot = mask.bit_length() - 1
        if pivot not in basis:
            break
        row, tag = basis[pivot]
        mask ^= row
        label ^= tag
    return mask, label


def append_row(mask, label, basis):
    mask, label = reduce_row(mask, label, basis)
    if mask:
        basis[mask.bit_length() - 1] = mask, label
    return mask, label


def spectrum(clauses):
    variables = set()
    for clause in clauses:
        if (len(clause) != 3 or any(type(x) is not int or x == 0 for x in clause)
                or len({abs(x) for x in clause}) != 3):
            raise ValueError("Each clause needs three distinct, nonzero signed variable indices")
        variables.update(abs(x) for x in clause)
    labels = sorted(variables)
    position = {v: i for i, v in enumerate(labels)}
    coeff = {}
    for c in clauses:
        for size in (1, 2, 3):
            for slots in combinations(c, size):
                s = sum(1 << position[abs(x)] for x in slots)
                # The spin of a forbidden positive literal is -1.
                coeff[s] = coeff.get(s, 0) + (-1)**sum(x > 0 for x in slots)
    return labels, sorted(((s, c) for s, c in coeff.items() if c), key=lambda pair: pair[0])


def parity_check(rows):
    """A basis of all dependencies among the support rows, returned by columns."""
    pivots, checks = {}, []
    for i, row in enumerate(rows):
        rem, dependency = append_row(row, 1 << i, pivots)
        if not rem:
            checks.append(dependency)
    columns = [0] * len(rows)
    for j, dependency in enumerate(checks):
        while dependency:
            bit = dependency & -dependency
            columns[bit.bit_length() - 1] |= 1 << j
            dependency ^= bit
    return columns, len(pivots), len(checks)


def spans(columns, rank):
    """At each cut retain a suffix membership test and both span dimensions."""
    t = len(columns)
    suffix = [{} for _ in range(t + 1)]
    for i in reversed(range(t)):
        suffix[i] = suffix[i+1].copy()
        append_row(columns[i], 0, suffix[i])
    prefix, widths = {}, []
    for i in range(t+1):
        widths.append(len(prefix) + len(suffix[i]) - rank)
        if i != t:
            append_row(columns[i], 0, prefix)
    return suffix, widths


def least_error(columns, weights, target, suffix):
    costs = {0: 0}
    history = []
    peak = 1
    for i, (column, weight) in enumerate(zip(columns, weights)):
        following, parents = {}, {}
        for state, cost in costs.items():
            for error in (0, 1):
                dest = state ^ (column if error else 0)
                if reduce_row(target ^ dest, 0, suffix[i+1])[0]:
                    continue
                candidate = cost + (weight if error else 0)
                if dest not in following or candidate < following[dest]:
                    following[dest] = candidate
                    parents[dest] = state, error
        history.append(parents)
        costs = following
        peak = max(peak, len(costs))
    state, error_word = target, 0
    for i in reversed(range(len(history))):
        state, bit = history[i][state]
        error_word |= bit << i
    return costs[target], error_word, peak


def recover(rows, word, labels):
    basis = {}
    for i, row in enumerate(rows):
        rem, bit = append_row(row, (word >> i) & 1, basis)
        if rem == 0 and bit:
            raise ValueError("Inconsistent parity certificate")
    seed = 0
    for pivot, (mask, rhs) in sorted(basis.items()):
        value = rhs ^ ((mask & seed).bit_count() % 2)
        seed |= value << pivot
    return {v: 1 - ((seed >> i) & 1) for i, v in enumerate(labels)}


def solve(clauses, max_width=None):
    if max_width is not None and (type(max_width) is not int or max_width < 0):
        raise ValueError("The width budget must be a nonnegative integer")
    labels, terms = spectrum(clauses)
    rows = [s for s, _ in terms]
    weights = [abs(c) for _, c in terms]
    columns, dimension, redundancy = parity_check(rows)
    desired, syndrome = 0, 0
    for i, (_, coefficient) in enumerate(terms):
        if coefficient > 0:
            desired |= 1 << i
            syndrome ^= columns[i]
    result = dict(terms=len(rows), parity_rank=dimension, check_rank=redundancy)
    if not syndrome:
        cost, error, peak = 0, 0, 1
        result["method"] = "consistent-preferences"
    else:
        suffix, widths = spans(columns, redundancy)
        width = max(widths)
        result["width"] = width
        if max_width is not None and width > max_width:
            return dict(result, status="width-limit")
        cost, error, peak = least_error(columns, weights, syndrome, suffix)
        assert peak == 1 << width
        result["method"] = "syndrome-table"
    assignment = recover(rows, desired ^ error, labels)
    bad = sum(not any(assignment[abs(x)] == int(x>0) for x in clause) for clause in clauses)
    assert 8*bad == len(clauses)-sum(weights)+2*cost
    return dict(result, status="optimal", violations=bad, satisfiable=(bad == 0),
                assignment=assignment, error_weight=cost, peak_states=peak)


def decide(clauses, max_errors):
    """Search affordable sign corrections; report UNSAT only when the budget is exhausted.

    max_errors limits distinct sign corrections along a path. An odd dependency
    row must contain at least one correction, giving a complete branching rule.
    """
    if type(max_errors) is not int or max_errors < 0:
        raise ValueError("The error limit must be a nonnegative integer")
    labels, terms = spectrum(clauses)
    rows = [s for s, _ in terms]
    weights = [abs(c) for _, c in terms]
    budget = (sum(weights)-len(clauses)) // 2
    if budget < 0:
        return dict(status="unsatisfiable", budget=budget, visited=0)
    columns, _, rank = parity_check(rows)
    desired = sum(1 << i for i, (_, c) in enumerate(terms) if c > 0)
    syndrome = 0
    checks = [[] for _ in range(rank)]
    for i, col in enumerate(columns):
        if desired >> i & 1:
            syndrome ^= col
        bits = col
        while bits:
            bit = bits & -bits
            checks[bit.bit_length()-1].append(i)
            bits ^= bit
    visited = 0
    incomplete = False
    stack = [(syndrome, 0, budget, 0)]
    while stack:
        state, changed, left, depth = stack.pop()
        visited += 1
        if not state:
            assignment = recover(rows, desired ^ changed, labels)
            assert all(any(assignment[abs(x)] == int(x>0) for x in c) for c in clauses)
            return dict(status="satisfiable", assignment=assignment, budget=budget, visited=visited)
        # Every completion must flip an eligible index in this unsatisfied check.
        bit = state & -state
        candidates = [i for i in checks[bit.bit_length()-1]
                      if not (changed >> i & 1) and weights[i] <= left]
        if not candidates:
            continue
        if depth == max_errors:
            incomplete = True
            continue
        for i in candidates:
            stack.append((state ^ columns[i], changed | (1 << i), left-weights[i], depth+1))
    return dict(status="error-limit" if incomplete else "unsatisfiable", budget=budget, visited=visited)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--max-width", type=int)
    mode.add_argument("--decision-errors", type=int, help="decide SAT by branching on at most this many sign corrections")
    args = parser.parse_args()
    clauses = json.load(sys.stdin)
    result = (decide(clauses, args.decision_errors) if args.decision_errors is not None
              else solve(clauses, args.max_width))
    print(json.dumps(result, sort_keys=True))
