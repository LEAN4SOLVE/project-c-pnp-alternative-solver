"""Derandomize a supplied affine Boolean model for a CNF of width at most three.

Read JSON with keys "clauses" (signed DIMACS arrays) and "model". For instance,
{"clauses":[[1,2,3]],"model":{"1":[0,[1]],"2":[1,[1]],"3":[0,[2]]}}
sets x1=u1, x2=1 XOR u1, and x3=u2. Only polynomially many bit operations
are needed in the size of this explicit input, regardless of the number of seeds.
"""
import json
import sys


def cost_eighths(equations):
    """8 times the chance of satisfying at most three equations in fair seed bits."""
    basis = {}
    for mask, rhs in equations:
        while mask:
            pivot = mask.bit_length()
            if pivot not in basis:
                basis[pivot] = mask, rhs
                break
            other, bit = basis[pivot]
            mask ^= other
            rhs ^= bit
        else:
            if rhs:
                return 0
    return 8 >> len(basis)


def affine_round(clauses, model):
    variables = set()
    for clause in clauses:
        if len(clause) > 3 or any(type(x) is not int or not x for x in clause):
            raise ValueError("Use at most three nonzero signed variable numbers per clause")
        variables.update(abs(x) for x in clause)
    if not variables.issubset(model):
        raise ValueError("Every variable used by a clause needs an affine model")
    labels = set()
    for v in variables:
        offset, seed = model[v]
        if type(offset) is not int or offset not in (0, 1):
            raise ValueError("An affine offset is 0 or 1")
        if any(type(x) is not int or x <= 0 for x in seed):
            raise ValueError("Seed indices must be positive integers")
        labels.update(seed)
    labels = sorted(labels)
    position = {x: i for i, x in enumerate(labels)}
    rows = {}
    for v in variables:
        offset, seed = model[v]
        mask = 0
        for x in seed:
            mask ^= 1 << position[x]
        rows[v] = mask, offset

    # Violation asks that *all* literals take their forbidden values.
    systems = [[(rows[abs(x)][0], rows[abs(x)][1] ^ int(x < 0)) for x in clause]
               for clause in clauses]

    def expected(free, value):
        return sum(cost_eighths((mask & free, rhs ^ ((mask & value).bit_count() % 2))
                                for mask, rhs in system) for system in systems)

    free = (1 << len(labels)) - 1
    value = 0
    initial = current = expected(free, value)
    for bit in range(len(labels)):
        position_bit = 1 << bit
        free ^= position_bit
        zero = expected(free, value)
        one = expected(free, value | position_bit)
        assert zero + one == 2 * current
        if one < zero:
            value |= position_bit
        current = min(zero, one)
    assignment = {v: offset ^ ((value & mask).bit_count() % 2) for v, (mask, offset) in rows.items()}
    bad = sum(all(assignment[abs(x)] == int(x < 0) for x in c) for c in clauses)
    assert 8 * bad == current <= initial
    return {"assignment": assignment, "violations": bad, "initial_expected_violations_times_8": initial,
            "seed": {label: (value >> bit) & 1 for bit, label in enumerate(labels)}}


if __name__ == "__main__":
    data = json.load(sys.stdin)
    print(json.dumps(affine_round(data["clauses"], {int(k): v for k, v in data["model"].items()}),
                     sort_keys=True))
