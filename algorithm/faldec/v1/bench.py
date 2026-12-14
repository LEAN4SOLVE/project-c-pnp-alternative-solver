import itertools, random, subprocess
def sat_brute(n, cl):
    for a in range(1<<n):
        if all(len({((a>>v)&1)^s for v,s in c})==2 for c in cl): return a
    return None
def to_dimacs(n, cl):
    s = f"{n} {len(cl)}\n"
    for c in cl: s += " ".join(str(((-1)**s_sign)*(v+1)) for v,s_sign in c) + "\n"
    return s
def run(n, cl):
    r = subprocess.run(["./faldec"], input=to_dimacs(n, cl), capture_output=True, text=True, timeout=30)
    return r.stdout.strip()
random.seed(42)
tests, sat_agree, unsat_agree, undec, wrong = 0, 0, 0, 0, 0
for _ in range(2000):
    n = random.randint(6, 14); m = random.randint(n - 2, 2 * n + 2)
    cl = [[(v, random.randint(0, 1)) for v in random.sample(range(n), 3)] for _ in range(m)]
    a = sat_brute(n, cl)
    out = run(n, cl); tests += 1
    if out.startswith("SAT"):
        witness = [1 if int(x) > 0 else 0 for x in out.split()[1:]]
        if len(witness) != n: wrong += 1; continue
        if all(len({((a_bit:=((sum(1<<i for i,b in enumerate(witness) if b)>>v)&1)^s) for v,s in c})==2 for c in cl):
            if a is None: wrong += 1
            else: sat_agree += 1
        else: wrong += 1
    elif out == "UNSAT":
        if a is None: unsat_agree += 1
        else: wrong += 1
    else: undec += 1
print(f"n=6..14 random NAE-3: tests={tests} SAT-agree={sat_agree} UNSAT-agree={unsat_agree} UNDECIDED={undec} WRONG={wrong}")
# Specific instances
for name, n, cl in [
    ("K5^3", 5, [[(v, 0) for v in c] for c in itertools.combinations(range(5), 3)]),
    ("Fano", 7, [[(0, 0),(1, 0),(2, 0)],[(0, 0),(3, 0),(4, 0)],[(0, 0),(5, 0),(6, 0)],[(1, 0),(3, 0),(5, 0)],[(1, 0),(4, 0),(6, 0)],[(2, 0),(3, 0),(6, 0)],[(2, 0),(4, 0),(5, 0)]]),
    ("fanoSwap", 7, [[(0, 0),(2, 0),(3, 0)],[(0, 0),(1, 0),(4, 0)],[(0, 0),(5, 0),(6, 0)],[(1, 0),(3, 0),(5, 0)],[(1, 0),(4, 0),(6, 0)],[(2, 0),(3, 0),(6, 0)],[(2, 0),(4, 0),(5, 0)]]),
]:
    out = run(n, cl); brute = sat_brute(n, cl)
    print(f"  {name}: faldec={out[:40]!r}  brute={'SAT' if brute is not None else 'UNSAT'}")
