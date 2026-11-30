"""Construct and independently replay JQ97 clause-box certificates.

CLI: python3 tools/sheet007_clause_cover.py formula.json [--max-width W]
Input is {"variables": n, "clauses": [[1,-2,3], ...]}. Literals are signed
one-based DIMACS integers. Certificate references are zero-based. The pure
resolution layer accepts arbitrary CNF, including empty and tautological rows.
"""
import argparse
import json
from itertools import product
from pathlib import Path


def normalize(n, clauses):
    if type(n) is not int or n < 0:
        raise ValueError("variables must be a nonnegative integer")
    rows = []
    for row in clauses:
        row = tuple(row)
        if any(type(k) is not int or not 1 <= abs(k) <= n for k in row):
            raise ValueError("literal outside declared variables")
        rows.append(frozenset(row))
    return rows


def consistent(row):
    return all(-lit not in row for lit in row)


def forbidden_patterns(variables, rhs):
    """Signs of the four clauses excluding assignments of the wrong parity."""
    for bits in product((0, 1), repeat=3):
        if sum(bits) % 2 != rhs:
            yield frozenset(-k if bit else k for k, bit in zip(variables, bits))


def parity_answer(n, rows):
    """Return an odd-charge contradiction or a checked model of the original rows."""
    pool = set(rows)
    triples = sorted({tuple(sorted(abs(k) for k in row)) for row in pool
                      if len(row) == 3 and consistent(row)})
    basis, blocks = {}, []
    for variables in triples:
        for rhs in (0, 1):
            if not all(pattern in pool for pattern in forbidden_patterns(variables, rhs)):
                continue
            index = len(blocks)
            blocks.append([list(variables), rhs])
            mask = sum(1 << (k - 1) for k in variables)
            value, source = rhs, 1 << index
            while mask:
                pivot = mask.bit_length() - 1
                if pivot not in basis:
                    basis[pivot] = (mask, value, source)
                    break
                other, label, witness = basis[pivot]
                mask ^= other
                value ^= label
                source ^= witness
            if not mask and value:
                return {"status": "unsat", "kind": "parity",
                        "blocks": [row for i, row in enumerate(blocks) if source >> i & 1]}
    if blocks:
        # Every pivot row has only lower-indexed variables besides its pivot.
        assignment = 0
        for pivot in sorted(basis):
            mask, value, _ = basis[pivot]
            if value ^ ((mask & assignment).bit_count() % 2):
                assignment |= 1 << pivot
        bits = [bool(assignment >> i & 1) for i in range(n)]
        if all(any(bits[abs(k)-1] == (k > 0) for k in row) for row in rows):
            return {"status": "sat", "assignment": bits}
    return None


def check_parity(n, rows, blocks):
    if not isinstance(blocks, list):
        return False
    pool = set(rows)
    odd_variables, charge = set(), 0
    for block in blocks:
        if not isinstance(block, (list, tuple)) or len(block) != 2:
            return False
        variables, rhs = block
        if (type(rhs) is not int or rhs not in (0, 1)
                or not isinstance(variables, (list, tuple)) or len(variables) != 3
                or any(type(k) is not int or not 1 <= k <= n for k in variables)
                or len(set(variables)) != 3):
            return False
        if any(row not in pool for row in forbidden_patterns(variables, rhs)):
            return False
        odd_variables.symmetric_difference_update(variables)
        charge ^= rhs
    return not odd_variables and charge == 1


def check(n, clauses, answer):
    """Check an assignment or replay the referenced resolution DAG."""
    rows = normalize(n, clauses)
    if not isinstance(answer, dict):
        return False
    if answer.get("status") == "sat":
        bits = answer.get("assignment")
        return (isinstance(bits, list) and len(bits) == n
                and all(type(x) is bool for x in bits)
                and all(any(bits[abs(k)-1] == (k > 0) for k in row) for row in rows))
    if answer.get("status") == "unsat" and answer.get("kind") == "parity":
        return check_parity(n, rows, answer.get("blocks"))
    if answer.get("kind") is not None:
        return False
    if answer.get("status") != "unsat" or not isinstance(answer.get("steps"), list):
        return False
    for step in answer["steps"]:
        if not isinstance(step, (list, tuple)) or len(step) != 3 or any(type(x) is not int for x in step):
            return False
        i, j, p = step
        if not (0 <= i < len(rows) and 0 <= j < len(rows) and 1 <= p <= n):
            return False
        if p not in rows[i] or -p not in rows[j]:
            return False
        rows.append((rows[i] - {p}) | (rows[j] - {-p}))
    root = answer.get("root")
    return type(root) is int and 0 <= root < len(rows) and not rows[root]


def solve(n, clauses, order=None, max_width=None, use_parity=True):
    """Eliminate in the supplied order. A width cutoff may return unknown."""
    rows = normalize(n, clauses)
    order = list(range(1, n+1) if order is None else order)
    if (any(type(p) is not int for p in order) or sorted(order) != list(range(1, n+1))):
        raise ValueError("order must be a permutation of the declared variables")
    if max_width is not None and (type(max_width) is not int or max_width < 0):
        raise ValueError("max_width must be a nonnegative integer")
    if use_parity:
        proof = parity_answer(n, rows)
        if proof is not None:
            return proof
    active = {row: i for i, row in enumerate(rows) if consistent(row)}
    steps, history = [], []
    stats = {"max_width": 0, "pairs": 0, "pivots": 0}

    def refutation():
        return {"status": "unsat", "steps": steps, "root": active[frozenset()], "stats": stats}

    if frozenset() in active:
        return refutation()
    for p in order:
        pos = [(u, i) for u, i in active.items() if p in u]
        neg = [(v, j) for v, j in active.items() if -p in v]
        neighbors = {abs(k) for row, _ in pos + neg for k in row if abs(k) != p}
        width = len(neighbors)
        stats["max_width"] = max(stats["max_width"], width)
        if max_width is not None and width > max_width:
            return {"status": "unknown", "pivot": p, "stats": stats}
        stats["pivots"] += 1
        history.append((p, [u - {p} for u, _ in pos]))
        active = {row: i for row, i in active.items() if p not in row and -p not in row}
        for u, i in pos:
            for v, j in neg:
                stats["pairs"] += 1
                w = (u - {p}) | (v - {-p})
                if w in active or not consistent(w):
                    continue
                active[w] = len(rows) + len(steps)
                steps.append([i, j, p])
                if not w:
                    return refutation()
    bits = [False] * n
    for p, residuals in reversed(history):
        bits[p-1] = any(not any(bits[abs(k)-1] == (k > 0) for k in row) for row in residuals)
    return {"status": "sat", "assignment": bits, "stats": stats}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("formula", type=Path)
    parser.add_argument("--max-width", type=int)
    parser.add_argument("--verify", type=Path, help="replay a saved JSON answer")
    args = parser.parse_args()
    problem = json.loads(args.formula.read_text())
    n, clauses = problem["variables"], problem["clauses"]
    if args.verify:
        ok = check(n, clauses, json.loads(args.verify.read_text()))
        print(json.dumps({"verified": ok}))
        raise SystemExit(0 if ok else 1)
    answer = solve(n, clauses, order=problem.get("order"), max_width=args.max_width)
    if answer["status"] != "unknown" and not check(n, clauses, answer):
        raise RuntimeError("constructed certificate failed verification")
    print(json.dumps(answer))
