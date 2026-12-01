"""Decide a capacity core with arbitrary extra clauses, without a supplied partition."""
from collections import defaultdict, deque
from itertools import product
import json
import sys

from recover import read_dimacs


def partition(clauses):
    """Every extracted row is checked against actual input clauses."""
    remaining = set(clauses)
    occurrences = defaultdict(list)
    for clause in remaining:
        for i in clause:
            occurrences[i].append(clause)
    candidates = set()
    for signed, hits in occurrences.items():
        d = len(hits) + 1
        if d not in (3,4) or not all(len(c) == d-1 for c in hits):
            continue
        row = frozenset.union(*hits)
        if len(row) != d or any(-i in row for i in row):
            continue
        if all(row - {i} in remaining for i in row):
            candidates.add(tuple(sorted(row)))
    occupied = set()
    rows = []
    for candidate in sorted(candidates):
        row = frozenset(candidate)
        if row & occupied:
            continue
        required = {row - {i} for i in row}
        if required <= remaining:
            rows.append(row)
            remaining -= required
            occupied |= row
    return rows, remaining


def complete(rows, fixed):
    slots = []
    for row in rows:
        open_edges = set()
        already = 0
        for signed in row:
            v = abs(signed)
            if v in fixed:
                already += fixed[v] == (signed > 0)
            else:
                open_edges.add(v)
        need = max(0, 2-already)
        if len(open_edges) < need:
            return None
        slots.extend((row, sorted(open_edges)) for _ in range(need))
    used = {}
    for start in range(len(slots)):
        pred = {start: None}
        pending = deque([start])
        seen = set()
        last = None
        while pending and last is None:
            pos = pending.popleft()
            for edge in slots[pos][1]:
                if edge in seen:
                    continue
                seen.add(edge)
                if edge not in used:
                    last = pos,edge
                    break
                other = used[edge]
                if other not in pred:
                    pred[other] = (pos,edge)
                    pending.append(other)
        if last is None:
            return None
        while last is not None:
            pos,edge = last
            used[edge] = pos
            last = pred[pos]
    return dict(fixed) | {edge:edge in slots[pos][0] for edge,pos in used.items()}


def solve(clauses):
    rows, residual = partition(clauses)
    ports = sorted({abs(i) for c in residual for i in c})
    trials = 0
    for values in product((False,True),repeat=len(ports)):
        trials += 1
        fixed = dict(zip(ports,values))
        if any(not any(fixed[abs(i)] == (i>0) for i in c) for c in residual):
            continue
        model = complete(rows,fixed)
        if model is not None:
            assert all(any(model.get(abs(i),False) == (i>0) for i in c) for c in clauses)
            return dict(sat=True, true_bits=sorted(i for i,on in model.items() if on),
                        rows=len(rows), port_count=len(ports), assignments_tested=trials)
    return dict(sat=False, rows=len(rows), port_count=len(ports), assignments_tested=trials)


if __name__ == '__main__':
    _, cs = read_dimacs(sys.argv[1])
    print(json.dumps(solve(cs),indent=2))
