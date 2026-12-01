"""Recover a two-incoming-edge incidence formula, optimize it, and return a dual certificate."""
import argparse
from collections import defaultdict, deque
import json
from pathlib import Path


def recover(n, clauses):
    if len(set(clauses)) != len(clauses):
        return None
    if any(not 2 <= len(c) <= 3 or any(-i in c or not 1 <= abs(i) <= n for i in c)
           for c in clauses):
        return None
    for pad in [None, *sorted({abs(i) for c in clauses for i in c})]:
        if pad is None:
            core = set(clauses)
        else:
            pos = {c - {pad} for c in clauses if pad in c}
            neg = {c - {-pad} for c in clauses if -pad in c}
            if not pos or pos != neg or any(len(c) != 2 for c in pos):
                continue
            rest = {c for c in clauses if pad not in c and -pad not in c}
            if pos & rest:
                continue
            core = rest | pos
        # Signed literals at a vertex co-occur, and no clause crosses two vertices.
        neighbors = defaultdict(set)
        for c in core:
            for i in c:
                neighbors[i].update(c - {i})
        rows = []
        unseen = set(neighbors)
        while unseen:
            first = min(unseen)
            unseen.remove(first)
            group, stack = {first}, [first]
            while stack:
                new = neighbors[stack.pop()] & unseen
                unseen.difference_update(new)
                group.update(new)
                stack.extend(new)
            rows.append(frozenset(group))
        if not rows or any(len(row) not in (3, 4) for row in rows):
            continue
        if {row - {i} for row in rows for i in row} != core:
            continue
        vertex = {i: v for v, row in enumerate(rows) for i in row}
        if all(-i in vertex and vertex[-i] != v for i, v in vertex.items()):
            return rows, pad
    return None


def optimize(n, clauses):
    parsed = recover(n, clauses)
    if parsed is None:
        return None
    rows, pad = parsed
    matched = {}
    lost = []
    # Iterative augmenting paths keep large graphs independent of Python's stack limit.
    for second in (False, True):
        for v in range(len(rows)):
            start = (v, second)
            pred = {start: None}
            seen_edges = set()
            todo = deque([start])
            finish = None
            while todo and finish is None:
                slot = todo.popleft()
                for edge in sorted(map(abs, rows[slot[0]])):
                    if edge in seen_edges:
                        continue
                    seen_edges.add(edge)
                    if edge not in matched:
                        finish = slot, edge
                        break
                    other = matched[edge]
                    if other not in pred:
                        pred[other] = (slot, edge)
                        todo.append(other)
            if finish is None:
                assert second
                lost.append(v)
                continue
            while finish is not None:
                slot, edge = finish
                matched[edge] = slot
                finish = pred[slot]
    owner = {edge: slot[0] for edge, slot in matched.items()}
    for v, row in enumerate(rows):
        for signed in row:
            owner.setdefault(abs(signed), v)
    true_bits = {edge for edge, v in owner.items() if edge in rows[v]}
    cost = sum(not any((abs(i) in true_bits) == (i > 0) for i in c) for c in clauses)
    reached = set(lost)
    stack = list(lost)
    while stack:
        for edge in map(abs, rows[stack.pop()]):
            neighbor = matched[edge][0]
            if neighbor not in reached:
                reached.add(neighbor)
                stack.append(neighbor)
    supply = {abs(i) for v in reached for i in rows[v]}
    assert cost == len(lost) == 2*len(reached) - len(supply)
    return {'minimum_violated': cost, 'true_bits': sorted(true_bits), 'row_count': len(rows),
            'certificate_rows': [sorted(rows[v]) for v in sorted(reached)],
            'incident_variables': sorted(supply), 'padding_variable': pad}


def read_dimacs(path):
    n = m = None
    clauses, current = [], []
    for line in Path(path).read_text().splitlines():
        fields = line.split()
        if not fields or fields[0] == 'c':
            continue
        if fields[0] == 'p':
            assert fields[1] == 'cnf' and n is None
            n, m = map(int, fields[2:])
        else:
            for signed in map(int, fields):
                if signed:
                    current.append(signed)
                else:
                    clauses.append(frozenset(current))
                    current = []
    if current or len(clauses) != m:
        raise ValueError('incomplete DIMACS input')
    return n, clauses


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', help='DIMACS CNF file')
    args = parser.parse_args()
    result = optimize(*read_dimacs(args.input))
    print(json.dumps(result if result is not None else {'class': 'unrecognized'},indent=2))
