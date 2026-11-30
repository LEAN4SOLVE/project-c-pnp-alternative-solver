"""Exact verifiers and a mixed affine-core/ordinary-clause solver. Standard Python 3."""
from fractions import Fraction
from itertools import combinations, product
from math import prod


def parity(mask):
    return mask.bit_count() % 2


def eliminate(rows):
    """Return a model and rank, or the indices of equations XORing to 0=1."""
    basis = {}
    for index, (mask, rhs) in enumerate(rows):
        proof = 1 << index
        while mask:
            pivot = mask.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = (mask, rhs, proof)
                break
            old_mask, old_rhs, dependency = basis[pivot]
            mask ^= old_mask
            rhs ^= old_rhs
            proof ^= dependency
        else:
            if rhs:
                return None, proof, None
    solution = 0
    for pivot, (mask, rhs, _) in sorted(basis.items()):
        if parity(solution & mask) != rhs:
            solution |= 1 << pivot
    return solution, None, len(basis)


def verify_conflict(rows, proof):
    if proof is None or proof >> len(rows):
        return False
    total = rhs = 0
    for index, (mask, bit) in enumerate(rows):
        if proof & (1 << index):
            total ^= mask
            rhs ^= bit
    return total == 0 and rhs == 1


def solve_mixed(core, clauses):
    """Clauses give (variable, forbidden bit) pairs. Try one true literal per clause."""
    conflicts = []
    for chosen in product(*clauses):
        rows = core + [(1 << i, 1-bad) for i, bad in chosen]
        x, proof, _ = eliminate(rows)
        if x is not None:
            return x, []
        assert verify_conflict(rows, proof)
        conflicts.append(proof)
    return None, conflicts


def clause_false(x, clause):
    return all(((x >> i) & 1) == bad for i, bad in clause)


def check_mixed():
    triples = list(combinations(range(4), 3))
    masks = [sum(1 << i for i in triple) for triple in triples]
    ordinary = [tuple(zip(triple, bits)) for triple in triples for bits in product(range(2), repeat=3)]
    cases = unsat = 0
    for choice in product(range(4), repeat=4):
        core = [(mask,b) for mask,selected in zip(masks,choice) for b in range(2) if selected & (1 << b)]
        models = [x for x in range(16) if all(parity(x & row)==b for row,b in core)]
        for j, clause in enumerate(ordinary):
            for clauses in ([clause], [clause, ordinary[(7*j+9) % 32]]):
                x, proofs = solve_mixed(core, clauses)
                good = [a for a in models if all(not clause_false(a,c) for c in clauses)]
                assert (x in good) if good else (x is None and len(proofs)==3**len(clauses))
                cases += 1
                unsat += (x is None)
    print(f"mixed Gaussian search: {cases} instances, {unsat} refutations checked, {cases-unsat} witnesses checked")


def affine_count(n, rows):
    x, _, rank = eliminate(rows)
    return 0 if x is None else 1 << (n-rank)


def violation_sum(n, rows, clauses):
    """Sum of clause violations over all models of the affine rows, counting overlaps."""
    return sum(affine_count(n, rows + [(1 << i,b) for i,b in forbidden]) for forbidden in clauses)


def round_affine_mean(n, core, clauses):
    """Complete the assignment whenever average violations on the affine core are below one."""
    rows = list(core)
    if violation_sum(n, rows, clauses) >= affine_count(n, rows):
        return None
    for i in range(n):
        for bit in range(2):
            child = rows + [(1 << i,bit)]
            if violation_sum(n, child, clauses) < affine_count(n, child):
                rows = child
                break
        else:
            raise AssertionError("the two child sums and cardinalities must add to the parent")
    x, _, _ = eliminate(rows)
    return x


def check_rounding():
    import random
    rng = random.Random(5006)
    succeeded = 0
    for _ in range(500):
        n = rng.randrange(3,9)
        core = [(rng.randrange(1,1<<n),rng.randrange(2)) for _ in range(rng.randrange(n+1))]
        clauses = [list(zip(rng.sample(range(n),3), [rng.randrange(2) for _ in range(3)]))
                   for _ in range(rng.randrange(1,15))]
        models = [x for x in range(1<<n) if all(parity(x&m)==b for m,b in core)]
        total = sum(clause_false(x,c) for x in models for c in clauses)
        assert len(models)==affine_count(n,core) and total==violation_sum(n,core,clauses)
        x = round_affine_mean(n,core,clauses)
        assert (x is not None)==(total<len(models))
        if x is not None:
            assert x in models and not any(clause_false(x,c) for c in clauses)
            succeeded += 1
    print(f"affine conditional expectation: all 500 exact averages checked, {succeeded} promise cases rounded")


def check_seed():
    states = list(product([-1,1], repeat=4))
    triples = list(combinations(range(4),3))
    atoms = list(product([-1,1], repeat=3))
    weights = {0:2, 13:1, 19:1, 29:1, 14:3, 22:3, 30:3}
    lower = [0]*16
    upper = [0]*16
    a_cost = Fraction()
    for j,triple in enumerate(triples):
        for k,atom in enumerate(atoms):
            row = 8*j + k
            contributes = prod(atom)==-1 or row==7
            coeff = 10*contributes-weights.get(row,0)
            lo, hi = [], []
            for i,x in enumerate(states):
                q = [x[v]*a for v,a in zip(triple,atom)]
                cubic = prod(q)
                base = prod(1+v for v in q)-cubic
                lower[i] += coeff*base
                upper[i] += coeff*cubic
                lo.append(base)
                hi.append(cubic)
            prob = (sum(Fraction(a,10) for a,x in zip(lo,states) if x.count(1) in (1,2))+hi[-1])/8
            assert prob == (0 if prod(atom)<0 else Fraction(1 if atom==(1,1,1) else 3,10))
            if contributes:
                a_cost += prob
    assert (min(lower),min(upper),a_cost)==(144,-136,Fraction(1,10))
    print("separate global low/triple projections: dual minima 144 and -136; exact primal = dual = 1/10")
    for size in range(4,11):
        trip = triples+[(0,1,i) for i in range(4,size)]
        energies = [sum(prod(x[i] for i in t)!=1 for t in trip)+(x[:3]==(1,1,1))
                    for x in product([-1,1],repeat=size)]
        assert min(energies)==1
    print("connected mixed family: integral minimum 1 for 4..10 spins")


def check_walsh():
    def char(a,k):
        return (-1)**parity(a & k)
    for forbidden in range(256):
        coefficients = [sum(char(a,k) for a in range(8) if forbidden >> a & 1) for k in range(8)]
        for atom in range(8):
            assert sum(char(atom,k)*v for k,v in enumerate(coefficients))==8*((forbidden >> atom)&1)
    print("Walsh inversion: 256 forbidden sets × 8 vertices, all exact")


def mask_index():
    """ASCII atom bits indicate negative spins. A character is a product over its mask."""
    rows = ["forbidden_mask_hex\tallowed_atoms\taffine_dimension\tforced_nonconstant_characters"]
    for forbidden in range(256):
        allowed = [a for a in range(8) if not forbidden >> a & 1]
        if not allowed:
            rows.append("ff\t0\tempty\tno normalized table")
            continue
        characters = []
        for k in range(1,8):
            values = {(-1)**parity(a & k) for a in allowed}
            if len(values)==1:
                characters.append(f"{k}:{values.pop():+d}")
        available = 1+len(characters)
        assert available in (1,2,4,8)
        dimension = 3-(available.bit_length()-1)
        rows.append(f"{forbidden:02x}\t{len(allowed)}\t{dimension}\t{','.join(characters) or 'none'}")
    return "\n".join(rows)+"\n"


if __name__ == "__main__":
    import sys
    from pathlib import Path
    path = Path(__file__).with_name("local-masks.tsv")
    if sys.argv[1:] == ["--write-masks"]:
        path.write_text(mask_index())
    assert path.read_text() == mask_index()
    check_walsh()
    check_mixed()
    check_rounding()
    check_seed()
