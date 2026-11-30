"""Optimize the Sheet 007 auxiliary residuals at fixed rational spins, with a rational error bound.

Read JSON on stdin. Required fields are clauses (signed 1-based integer triples) and spins
(rational strings or integers). Optional fields are beta, mu, epsilon, max_steps.
The output residuals are in sorted variable order, with a triple's first pair as its parent.
"""
import json
from fractions import Fraction as Q
import sys


def down(x, bits):
    return Q((x * (1 << bits)).__floor__(), 1 << bits)


def up(x, bits):
    return -down(-x, bits)


def exp_negative(a, bits):
    """Enclose exp(-a) with rational endpoints, for a >= 0 and bits >= 1."""
    if a < 0 or bits < 1:
        raise ValueError("a must be nonnegative and bits must be positive")
    if a == 0:
        return Q(1), Q(1)
    if a >= bits:
        # e > 2, so exp(-bits) < 2**(-bits).
        return Q(0), Q(1, 1 << bits)
    x, halvings = a, 0
    while x > Q(1, 2):
        x /= 2
        halvings += 1
    working_bits = bits + halvings + 4
    tolerance = Q(1, 1 << working_bits)
    partial, term, n = Q(1), Q(1), 0
    while True:
        n += 1
        term *= -x / n
        adjacent = partial + term
        if abs(term) <= tolerance:
            lo, hi = sorted((partial, adjacent))
            break
        partial = adjacent
    for _ in range(halvings):
        lo, hi = max(Q(0), down(lo*lo, working_bits)), min(Q(1), up(hi*hi, working_bits))
    return down(lo, bits), up(hi, bits)


def model(clauses, spins):
    rows, active = [], set()
    for clause in clauses:
        if (len(clause) != 3 or any(type(lit) is not int or not 1 <= abs(lit) <= len(spins) for lit in clause)
                or len({abs(lit) for lit in clause}) != 3):
            raise ValueError("every clause needs three distinct signed variable indices")
        lit = sorted(clause, key=abs)
        i, j, k = map(abs, lit)
        a, b, c = (1 if v > 0 else -1 for v in lit)
        x, y, z = (spins[h-1] for h in (i, j, k))
        energy = (1-a*x)*(1-b*y)*(1-c*z)/8
        row = {(i, j): Q(a*b, 8)*(1-c*z), (j, k): Q(b*c, 8),
               (i, k): Q(a*c, 8), (i, j, k): Q(-a*b*c, 8)}
        active.update(row)
        rows.append((energy, row))
    return rows, sorted(active)


def gradients(rows, residuals, beta, mu, bits):
    scores = [e + sum(c*residuals[k] for k, c in row.items()) for e, row in rows]
    peak = max(scores)
    weights = [exp_negative(beta*(peak-v), bits) for v in scores]
    total_lo, total_hi = (sum(w[i] for w in weights) for i in (0, 1))
    # At least one shifted exponential is exactly one.
    endpoints = {k: [Q(0), Q(0)] for k in residuals}
    for (_, row), (lo, hi) in zip(rows, weights):
        for k, c in row.items():
            endpoints[k][0] += min(c*lo, c*hi)
            endpoints[k][1] += max(c*lo, c*hi)
    result = {}
    for k, (lo, hi) in endpoints.items():
        ends = (lo/total_lo, lo/total_hi, hi/total_lo, hi/total_hi)
        penalty = 2*mu*residuals[k]
        result[k] = (penalty + min(ends), penalty + max(ends))
    return result


def solve(clauses, spins, beta, mu=2, epsilon=Q(1, 10**8), max_steps=1000):
    if any(isinstance(x, float) for x in [*spins, beta, mu, epsilon]):
        raise ValueError("use rational strings or integers for all numeric inputs")
    spins = list(map(Q, spins))
    beta, mu, epsilon = map(Q, (beta, mu, epsilon))
    if (not clauses or any(abs(x) > 1 for x in spins) or min(beta, mu, epsilon) <= 0
            or type(max_steps) is not int or max_steps < 0):
        raise ValueError("a nonempty formula, box spins, positive beta, mu and epsilon, and a nonnegative budget are required")
    rows, keys = model(clauses, spins)
    residuals = dict.fromkeys(keys, Q(0))
    precision_scale = ((len(rows) + len(keys) + 1) / epsilon).__ceil__()
    bits = max(24, precision_scale.bit_length()) + 8
    lipschitz = 2*mu + 7*beta/64
    for step in range(max_steps+1):
        grad = gradients(rows, residuals, beta, mu, bits)
        error = sum(max(abs(lo), abs(hi))**2 for lo,hi in grad.values())/(4*mu)
        if error <= epsilon or step == max_steps:
            return dict(certified=error <= epsilon, steps=step, error_upper=str(error),
                        residuals={",".join(map(str,k)): str(v) for k,v in residuals.items()})
        updated = {k: down(residuals[k]-(lo+hi)/(2*lipschitz), bits) for k,(lo,hi) in grad.items()}
        if updated == residuals:
            bits *= 2
        residuals = updated


if __name__ == "__main__":
    data = json.load(sys.stdin)
    data.setdefault("beta", 16*max(1, (len(data["clauses"])-1).bit_length()))
    print(json.dumps(solve(**data), sort_keys=True))
