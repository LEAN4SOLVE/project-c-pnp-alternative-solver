"""Cross-check the Sheet 007 box certificate builder against enumeration."""
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
from random import Random
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from sheet007_clause_cover import check, solve
from sheet007_interval_root import find_witness


def brute(n, clauses):
    return any(all(any(bits[abs(k)-1] == (k > 0) for k in row) for row in clauses)
               for bits in product((False, True), repeat=n))


def exercise(n, rows, order=None):
    answer = solve(n, rows, order=order)
    assert (answer["status"] == "sat") == brute(n, rows)
    assert check(n, rows, answer)


def chain(length):
    # Distribute each short clause over both signs of distinct padding variables.
    a, b = length+1, length+2
    rows = [[1], *[[-i, i+1] for i in range(1, length)], [-length]]
    return [row + [s*k for s, k in zip(signs, (a, b))]
            for row in rows for signs in product((1,-1), repeat=3-len(row))]


if __name__ == "__main__":
    clauses = [list(c) for k in range(3) for c in combinations((1,-1,2,-2), k)]
    for mask in range(1 << len(clauses)):
        exercise(2, [c for i,c in enumerate(clauses) if (mask >> i) & 1])
    exercise(0, []); exercise(0, [[]])
    signed_triples = [[sign*k for k, sign in enumerate(signs, 1)]
                      for signs in product((-1, 1), repeat=3)]
    grid = list(product((-1, 0, 1), repeat=3))
    for mask in range(256):
        rows = [row for i, row in enumerate(signed_triples) if (mask >> i) & 1]
        exercise(3, rows)
        covered = all(any(all(x[abs(lit)-1] * lit <= 0 for lit in row) for row in rows) for x in grid)
        assert covered != brute(3, rows)
    # The rational endpoint 15/128 is attained on the common boundary at zero.
    for factors in product((Fraction(1), Fraction(3,2), Fraction(2)), repeat=3):
        a, d, t = factors
        bound = a*d*t/8 - (t*t+3)/512
        assert bound >= Fraction(15,128) > Fraction(23,256)
    for mu in (Fraction(1,64), Fraction(1,16), Fraction(3,32), Fraction(1,8), Fraction(1,4), Fraction(2), Fraction(17)):
        left, right = Fraction(1,8)-1/(64*mu), Fraction(1,4)-7/(256*mu)
        threshold = min(left,right)
        assert threshold == (right if mu < Fraction(3,32) else left)
        assert (threshold > Fraction(1,16)) == (mu > Fraction(1,4))
        for a, d, t in product((Fraction(1), Fraction(3,2), Fraction(2)), repeat=3):
            assert a*d*t/8 - (t*t+3)/(256*mu) >= threshold
    print("256 exact-three formulas checked on the complete {-1,0,1} grid.")
    rng = Random(703)
    for _ in range(400):
        n = rng.randrange(1,8)
        rows = [[rng.choice((-1,1))*rng.randint(1,n) for _ in range(rng.randint(1,4))]
                for _ in range(rng.randrange(30))]
        order = rng.sample(range(1,n+1), n)
        exercise(n, rows, order)
    rows = chain(256)
    proof = solve(258, rows, max_width=4)
    assert proof["status"] == "unsat" and check(258, rows, proof)
    assert solve(258, rows, max_width=1)["status"] == "unknown"
    for drop in range(len(chain(3))):
        small = chain(3)
        exercise(5, small[:drop]+small[drop+1:])
        assert brute(5, small[:drop]+small[drop+1:])
    # A trivalent circular ladder. Each edge has two endpoints. One odd vertex
    # charge therefore yields a short direct proof for every circumference.
    for length in (3, 4, 10, 64):
        edges = [(side*length+i,side*length+(i+1)%length) for side in (0,1) for i in range(length)]
        edges += [(i,i+length) for i in range(length)]
        rows_xor = []
        for vertex in range(2*length):
            indices = [i+1 for i, edge in enumerate(edges) if vertex in edge]
            for bits in product((False,True), repeat=3):
                if (sum(bits) % 2) != (vertex == 0):
                    rows_xor.append([(-k if bit else k) for k, bit in zip(indices,bits)])
        xor = solve(len(edges),rows_xor,max_width=0)
        assert xor["kind"] == "parity" and len(xor["blocks"]) == 2*length
        assert check(len(edges),rows_xor,xor)
        assert not check(len(edges),rows_xor[1:],xor)
        assert not check(len(edges),rows_xor,{**xor,"blocks":xor["blocks"][:-1]})
        # Flipping the charge at vertex zero changes parity of the total.
        even_rows = [[-row[0], *row[1:]] if i < 4 else row for i, row in enumerate(rows_xor)]
        even = solve(len(edges), even_rows, max_width=0)
        assert even["status"] == "sat" and check(len(edges), even_rows, even)
    print("Parity replay: odd and even charges at four graph sizes; largest 192 variables, 512 clauses, 128 blocks.")
    cases = 0
    for a, b, g, low, high in product(range(4), range(1,8), range(18), range(5), range(6)):
        wanted = next(((x,y) for x in range(low,high+1) for y in range(g+1) if a*x*x+b*y == g), None)
        assert find_witness(a,b,g,low,high) == wanted
        cases += 1
    assert find_witness(1, 4, 2, 0, 100) is None
    assert find_witness(1, 2**140, 49, 7, 10**80) == (7,0)
    print(f"Closed-interval Diophantine solver: {cases} exhaustive comparisons and two boundary cases.")
    for bad in ({"status":"unsat","root":-1,"steps":[]},
                {"status":"unsat","root":1,"steps":[[0,0,1]]},
                {"status":"unsat","root":2,"steps":[[0,2,1]]},
                {"status":"sat","assignment":[1]}):
        assert not check(1, [[1]], bad)
    print(f"{1 << len(clauses)} exhaustive formulas; 400 seeded formulas; 256-link family: "
          f"{len(rows)} exact-3 clauses, {len(proof['steps'])} proof steps, {proof['stats']}")
