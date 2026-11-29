"""Regression checks for Sheet 007 rational exponential intervals and fixed-spin certificates."""
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from pathlib import Path
from random import Random
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from sheet007_fixed_spin import exp_negative, gradients, model, solve


def dec(q):
    return Decimal(q.numerator)/Decimal(q.denominator)


def check():
    count = 0
    with localcontext() as ctx:
        ctx.prec = 150
        for bits in (5, 12, 32, 64):
            for n in range(0, 613, 7):
                a = Q(n, 13)
                lo, hi = exp_negative(a, bits)
                assert dec(lo) <= (-dec(a)).exp() <= dec(hi)
                count += 1

    # Independently evaluate mixed-sign gradients, including overlapping pairs and triples.
    rng = Random(7007)
    enclosed = 0
    with localcontext() as ctx:
        ctx.prec = 150
        for beta in (Q(1,10), Q(16), Q(16000)):
            for _ in range(12):
                clauses = [[i if rng.getrandbits(1) else -i for i in rng.sample(range(1,8),3)] for _ in range(10)]
                spin = [Q(rng.randrange(-8,9),8) for _ in range(7)]
                rows, keys = model(clauses, spin)
                residuals = {k: Q(rng.randrange(-8,9),16) for k in keys}
                bounds = gradients(rows, residuals, beta, Q(2), 48)
                scores = [e + sum(c*residuals[k] for k,c in row.items()) for e,row in rows]
                weights = [(dec(beta)*dec(score-max(scores))).exp() for score in scores]
                total = sum(weights)
                for k in keys:
                    value = 4*dec(residuals[k]) + sum(w*dec(row.get(k,Q(0))) for w,(_,row) in zip(weights,rows))/total
                    lo, hi = bounds[k]
                    # Decimal rounds the independent reference, including at exact rational endpoints.
                    assert dec(lo)-Decimal('1e-140') <= value <= dec(hi)+Decimal('1e-140')
                    enclosed += 1

    # The exact unrestricted auxiliary minimizer on a single clause is -c/(2 mu).
    one = [[1, 2, 3]]
    for z in (-1, Q(-1,3), 0, Q(3,4), 1):
        spins = [Q(1,3), Q(1,2), Q(z)]
        rows, keys = model(one, spins)
        c = rows[0][1]
        answer = solve(one, spins, beta=11, epsilon=Q(1,10**12))
        found = {k: Q(answer['residuals'][','.join(map(str,k))]) for k in keys}
        true_gap = 2*sum((found[k]+c[k]/4)**2 for k in keys)
        assert answer['certified'] and true_gap <= Q(answer['error_upper']) <= Q(1,10**12)
    # The parity trap has an optimal inner triple residual even though its spins are suboptimal.
    parity = [[1,2,3],[1,-2,-3],[-1,2,-3],[-1,-2,3]]
    rows, keys = model(parity, [Q(0)]*3)
    exact = dict.fromkeys(keys, Q(0))
    exact[(1,2,3)] = Q(1,32)
    assert all(lo == hi == 0 for lo,hi in gradients(rows, exact, Q(20), Q(2), 50).values())
    assert not solve(one,[0,0,0],beta=12,epsilon=Q(1,10**12),max_steps=0)['certified']
    maximum = 0
    for m in (2,5,16,40):
        cs = [[1,2,i+3] if i%2 else [-2,1,-(i+3)] for i in range(m)]
        x = [Q(1,5),Q(-1,3)] + [Q((i%7)-3,3) for i in range(m)]
        result = solve(cs,x,beta=16*(m-1).bit_length(),epsilon=Q(1,10**8))
        assert result['certified'] and Q(result['error_upper']) <= Q(1,10**8)
        maximum = max(maximum,result['steps'])
    print(f"{count} exponential enclosures; five analytic minima; exact parity stationary witness; budget exhaustion; four shared-coordinate instances through 40 clauses ({maximum} updates maximum); {enclosed} independent gradient enclosures.")


if __name__ == '__main__':
    check()
