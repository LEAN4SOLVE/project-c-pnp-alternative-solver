"""Deterministic disjoint pair/triple parity rounding for clauses on three distinct variables.

Input is a JSON array of triples of signed, nonzero DIMACS integers.
Output includes a Boolean assignment, its violation count and the packing gain.
The guarantee is 8 * violations <= number_of_clauses - gain.
"""
from itertools import combinations, product
import json
import sys


def round_formula(clauses):
    supports = {}
    patterns = []
    variables = set()
    for clause in clauses:
        if len(clause) != 3 or any(type(v) is not int or v == 0 for v in clause):
            raise ValueError("Each clause must contain three nonzero signed integers")
        # A positive literal is false at zero, a negative literal at one.
        forbidden = {abs(v): int(v < 0) for v in clause}
        if len(forbidden) != 3:
            raise ValueError("The three variables in a clause must be distinct")
        key = tuple(sorted(forbidden))
        for subset in (*combinations(key, 2), key):
            counts = supports.setdefault(subset, [0, 0])
            counts[sum(forbidden[v] for v in subset) % 2] += 1
        patterns.append(forbidden)
        variables.update(key)

    def greedy(keys):
        packing, used, gain = [], set(), 0
        for key in sorted(keys, key=lambda k: (-abs(supports[k][0] - supports[k][1]), k)):
            if used.isdisjoint(key):
                even, odd = supports[key]
                packing.append(key)
                used.update(key)
                gain += abs(even - odd)
        return gain, packing, used

    triples = greedy(key for key in supports if len(key) == 3)
    mixed = greedy(supports)
    gain, chosen, used = max((triples, mixed), key=lambda result: result[0])
    blocks = []
    for key in chosen:
        even, odd = supports[key]
        parity = int(odd < even)
        rows = [r for r in product(range(2), repeat=len(key)) if sum(r) % 2 == parity]
        blocks.append((key, rows))
    blocks.extend(((v,), [(0,), (1,)]) for v in sorted(variables - used))

    where = {v: (block, slot) for block, (vs, _) in enumerate(blocks) for slot, v in enumerate(vs)}
    pieces = []
    incident = [[] for _ in blocks]
    for j, f in enumerate(patterns):
        groups = {}
        for v, bit in f.items():
            b, s = where[v]
            groups.setdefault(b, []).append((s, bit))
        pieces.append(groups)
        for b in groups:
            incident[b].append(j)

    fixed = {}

    def cost8(j):
        numerator, denominator = 8, 1
        for b, bits in pieces[j].items():
            rows = [fixed[b]] if b in fixed else blocks[b][1]
            matches = sum(all(row[s] == bit for s, bit in bits) for row in rows)
            numerator *= matches
            denominator *= len(rows)
        value, remainder = divmod(numerator, denominator)
        assert remainder == 0
        return value

    total = sum(cost8(j) for j in range(len(patterns)))
    assert total == len(patterns) - gain
    for b, (_, rows) in enumerate(blocks):
        previous = sum(cost8(j) for j in incident[b])
        options = []
        for row in rows:
            fixed[b] = row
            options.append((sum(cost8(j) for j in incident[b]), row))
        best, fixed[b] = min(options)
        assert best <= previous
        total += best - previous
    assignment = {v: fixed[b][s] for v, (b, s) in where.items()}
    violations = sum(all(assignment[v] == bit for v, bit in f.items()) for f in patterns)
    assert 8 * violations == total <= len(patterns) - gain
    return {"assignment": assignment, "violations": violations, "clauses": len(patterns),
            "gain": gain, "packing": sorted(chosen), "backdoor": sorted(triples[2])}


def solve_binary(clauses):
    """Return a model for a width-at-most-two CNF, or None for a contradiction."""
    graph = {}
    reverse = {}

    def edge(x, y):
        graph.setdefault(x, []).append(y)
        graph.setdefault(y, [])
        reverse.setdefault(y, []).append(x)
        reverse.setdefault(x, [])

    for c in clauses:
        if not c:
            return None
        if len(c) > 2:
            raise ValueError("Residual clause exceeds binary width")
        x, y = c[0], c[-1]
        edge(-x, y)
        edge(-y, x)
    seen = set()
    finish = []
    for root in graph:
        if root in seen:
            continue
        seen.add(root)
        stack = [(root, iter(graph[root]))]
        while stack:
            v, successors = stack[-1]
            w = next(successors, None)
            if w is None:
                finish.append(v)
                stack.pop()
            elif w not in seen:
                seen.add(w)
                stack.append((w, iter(graph[w])))
    component = {}
    for root in reversed(finish):
        if root in component:
            continue
        label = len(component)
        component[root] = label
        todo = [root]
        while todo:
            for w in reverse[todo.pop()]:
                if w not in component:
                    component[w] = label
                    todo.append(w)
    if any(component[x] == component[-x] for x in component):
        return None
    return {x: int(component[x] > component[-x]) for x in component if x > 0}


def solve_with_cover(clauses, limit):
    """Decide exactly when the cover fits the supplied enumeration budget."""
    result = round_formula(clauses)
    if result["violations"] == 0:
        result["exact_status"] = "satisfiable"
        return result
    cover = result["backdoor"]
    if len(cover) > limit:
        result["exact_status"] = "unresolved"
        return result
    for values in product(range(2), repeat=len(cover)):
        pinned = dict(zip(cover, values))
        residual = []
        for clause in clauses:
            if any(pinned.get(abs(x)) == int(x > 0) for x in clause):
                continue
            residual.append([x for x in clause if abs(x) not in pinned])
        extension = solve_binary(residual)
        if extension is not None:
            model = dict.fromkeys(result["assignment"], 0)
            model.update(pinned)
            model.update(extension)
            assert all(any(bool(model[abs(x)]) == (x > 0) for x in c) for c in clauses)
            result.update(assignment=model, violations=0, exact_status="satisfiable")
            return result
    result["exact_status"] = "unsatisfiable"
    return result


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cover-limit", type=int,
                        help="also decide SAT by enumerating covers of at most this many variables")
    args = parser.parse_args()
    clauses = json.load(sys.stdin)
    answer = round_formula(clauses) if args.cover_limit is None else solve_with_cover(clauses, args.cover_limit)
    print(json.dumps(answer, sort_keys=True))
