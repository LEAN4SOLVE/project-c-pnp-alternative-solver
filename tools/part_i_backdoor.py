"""Replay the D-9 resolution bound and D-10 density padding on exact finite inputs."""
from fractions import Fraction
from itertools import combinations, product
from random import Random

from sheet007_clause_cover import check, consistent, normalize, solve


def resolution_with_backdoor(n, clauses, backdoor):
    """Run ordinary resolution with the backdoor variables eliminated last."""
    rows = normalize(n, clauses)
    core = set(backdoor)
    outside = [v for v in range(1, n + 1) if v not in core]
    if any(len({abs(lit) for lit in row} - core) > 2 for row in rows if consistent(row)):
        raise ValueError("a clause has more than two variables outside the given backdoor")
    answer = solve(n, clauses, order=outside + sorted(core), use_parity=False)
    assert check(n, clauses, answer)
    max_distinct = 3 ** len(core) * (1 + 2 * len(outside) ** 2)
    if answer["status"] == "unsat":
        derived = set()
        for i, j, pivot in answer["steps"]:
            conclusion = (rows[i] - {pivot}) | (rows[j] - {-pivot})
            assert consistent(conclusion) and conclusion not in derived
            assert len({abs(k) for k in conclusion} - core) <= 2
            derived.add(conclusion)
            rows.append(conclusion)
        assert len(derived) <= max_distinct
    return answer


def model_count(n, clauses):
    return sum(all(any(bool(word >> (abs(lit) - 1) & 1) == (lit > 0) for lit in row)
                   for row in clauses) for word in range(1 << n))


def main():
    rng = Random(12019)
    total = unsat = longest = padded = 0
    for n in (3, 5, 7, 9):
        core = set(range(1, 1 + max(1, n // 3)))
        pool = [tuple(sign * v for sign, v in zip(signs, scope))
                for scope in combinations(range(1, n + 1), 3) if core.intersection(scope)
                for signs in product((-1, 1), repeat=3)]
        formulas = ([[row for i, row in enumerate(pool) if mask >> i & 1]
                     for mask in range(256)] if n == 3 else
                    [rng.sample(pool, rng.randrange(1, min(len(pool), 10 * n))) for _ in range(80)])
        for clauses in formulas:
            count = model_count(n, clauses)
            answer = resolution_with_backdoor(n, clauses, core)
            assert (answer["status"] == "sat") == bool(count)
            total += 1
            if not count:
                unsat += 1
                longest = max(longest, len(answer["steps"]))
            if n <= 5:
                attached = clauses + [(n+1, n+2, n+3)]
                actual = model_count(n+3, attached)
                assert actual == 7 * count
                for err in (Fraction(-999,1000), Fraction(0), Fraction(999,1000)):
                    approx_density = (actual + err) / (1 << (n+3))
                    assert round(approx_density * (1 << (n+3)) / 7) == count
                padded += 1
    repair = [(1,3,4),(1,3,-4),(1,-3,4),(1,-3,-4),(-1,2,5),(-1,2,-5)]
    q = Fraction(1,128)
    probabilities = [q,q,Fraction(0),Fraction(0),Fraction(0)]
    energy = Fraction(0)
    models = []
    bad_at_zero = [row for row in repair if all(lit>0 for lit in row)]
    assert bad_at_zero == [(1,3,4)]
    for x in range(32):
        bits = [bool(x >> j & 1) for j in range(5)]
        cost = sum(not any(bits[abs(lit)-1] == (lit>0) for lit in row) for row in repair)
        mass = Fraction(1)
        for bit, p in zip(bits, probabilities):
            mass *= p if bit else 1-p
        energy += mass*cost
        if cost==0:
            models.append(x)
    assert min(x.bit_count() for x in models)==2 and all(x & 2 for x in models)
    assert energy==1-q*q and 1-(1-2*q)**2 < Fraction(4,81)
    print(f"Six-clause repair control: energy {energy}, minimum spin margin {1-2*q}, one sign violation, nearest model distance two; all models need variable 2 outside the failed clause.")
    print(f"{total} strict SAT instances: ordered resolution agreed with enumeration, {unsat} refutations replayed, longest {longest} derived lines.")
    print(f"{padded} direct strict-clause padding counts: sevenfold exactly; both near-unit count errors recover the original integer.")


if __name__ == "__main__":
    main()
