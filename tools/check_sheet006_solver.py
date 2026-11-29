"""Compare the syndrome solver to exhaustive weighted Max-3-SAT and known families."""
from itertools import combinations, product
from pathlib import Path
import importlib.util
import random

module = importlib.util.spec_from_file_location("solver", Path(__file__).with_name("sheet006_syndrome.py"))
solver = importlib.util.module_from_spec(module)
module.loader.exec_module(solver)


def bad(clauses, a):
    return sum(not any(a[abs(x)] == (x > 0) for x in c) for c in clauses)


def brute(clauses):
    labels = sorted({abs(x) for c in clauses for x in c})
    return min(bad(clauses, dict(zip(labels, a))) for a in product((0, 1), repeat=len(labels)))


def check(f):
    got = solver.solve(f)
    assert got["status"] == "optimal" and got["violations"] == brute(f) == bad(f, got["assignment"])
    limited = solver.decide(f, 1)
    if limited["status"] == "satisfiable":
        assert got["satisfiable"] and not bad(f, limited["assignment"])
    elif limited["status"] == "unsatisfiable":
        assert not got["satisfiable"]
    else:
        assert limited["status"] == "error-limit"
    if len(f) <= 8 and len({abs(x) for c in f for x in c}) <= 4:
        full = solver.decide(f, got["terms"])
        assert full["status"] == ("satisfiable" if got["satisfiable"] else "unsatisfiable")
    if got["method"] == "syndrome-table":
        assert got["peak_states"] == 2**got["width"]


def xor_clause(i, j, k, target):
    return [tuple(-v if bit else v for v, bit in zip((i,j,k), pattern))
            for pattern in product((0,1), repeat=3) if sum(pattern) % 2 != target]


def cycles(count):
    # A common hub appears in every constraint. Each four-cycle contributes
    # one independent contradiction and uses fresh non-hub vertices.
    clauses = []
    for block in range(count):
        start = 2 + 4*block
        for i in range(4):
            clauses.extend(xor_clause(1, start+i, start+(i+1)%4, int(i == 0)))
    return clauses


def cut_rank_masks(masks):
    basis = {}
    for mask in masks:
        solver.append_row(mask, 0, basis)
    return len(basis)


def check_width_duality():
    # This checks the paper identity on full column orders and the pair-graph lower
    # bound on all orders of the six K4 edges. The general argument is in the review.
    from itertools import permutations
    masks = [sum(1 << i for i in edge) for edge in combinations(range(4), 2)]
    for order in permutations(masks):
        columns, _, checks = solver.parity_check(order)
        _, actual = solver.spans(columns, checks)
        primal = [cut_rank_masks(order[:i])+cut_rank_masks(order[i:])-3 for i in range(len(order)+1)]
        assert actual == primal and max(actual) >= 2
    rng = random.Random(142006)
    for n in range(3,10):
        family = list(combinations(range(1,n+1),3))
        _, terms = solver.spectrum(family)
        for _ in range(8):
            rng.shuffle(terms)
            masks = [s for s,_ in terms]
            columns, rank, checks = solver.parity_check(masks)
            _, actual = solver.spans(columns, checks)
            primal = [cut_rank_masks(masks[:i])+cut_rank_masks(masks[i:])-rank for i in range(len(masks)+1)]
            assert actual == primal and max(actual) >= n-2


def main():
    triples = list(product((-1, 1), repeat=3))
    signed = [tuple(s*i for i, s in enumerate(row,1)) for row in triples]
    for mask in range(256):
        check([c for i,c in enumerate(signed) if mask >> i & 1])
    multi = [tuple(v*s for v,s in zip(triple, row))
             for triple in combinations(range(1,5),3) for row in triples]
    for length in range(3):
        for f in product(multi, repeat=length):
            check(f)
    rng = random.Random(6006)
    for _ in range(640):
        n = rng.randint(3,9)
        f = [tuple(v*rng.choice((-1,1)) for v in rng.sample(range(1,n+1),3))
             for _ in range(rng.randrange(1,23))]
        check(f)
    for n in (1,2,5,64,256):
        decision = solver.decide(cycles(n), 0)
        assert decision["status"] == "unsatisfiable" and decision["visited"] == 1
        result = solver.solve(cycles(n), max_width=1)
        assert (result["violations"], result["check_rank"], result["peak_states"]) == (n,n,2)
    assert solver.solve(cycles(3), max_width=0)["status"] == "width-limit"
    for n in range(4,13):
        f = list(combinations(range(1,n+1),3))
        pre = solver.solve(f, max_width=0)
        assert pre["status"] == "width-limit" and pre["width"] >= n-2
    # Intact parity blocks yield a zero error budget even for dense supports.
    for n in range(4,10):
        dense = list(combinations(range(1,n+1),3))
        clauses = [c for triple in dense for c in xor_clause(*triple,0)]
        assert solver.decide(clauses,0)["status"] == "satisfiable"
        clauses.extend(xor_clause(*dense[0],1))
        assert solver.decide(clauses,0)["status"] == "unsatisfiable"
    for n in (5,9,18):
        triples = list(combinations(range(1,n+1),3))
        frustrated = [c for i,triple in enumerate(triples) for c in xor_clause(*triple,int(i==0))]
        decision = solver.decide(frustrated,0)
        assert decision == dict(status="unsatisfiable",budget=0,visited=1)
        limited = solver.solve(frustrated,max_width=0)
        assert limited["status"] == "width-limit" and limited["width"] > 0
    check_width_duality()
    print("1953 exhaustive/random optimum comparisons; 5 connected cycle families through 256 cycles; 9 dense width checks; 776 rank-duality order checks; bounded-error decisions, dense parity and budget refusal passed.")


if __name__ == "__main__":
    main()
