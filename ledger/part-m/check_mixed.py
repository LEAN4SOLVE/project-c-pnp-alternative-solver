from itertools import combinations, product
from random import Random
from mixed import partition, solve


def complete_graph(n):
    rows = [set() for _ in range(n)]
    for e,(a,b) in enumerate(combinations(range(n),2),1):
        rows[a].add(e)
        rows[b].add(-e)
    return {frozenset(row-{i}) for row in rows for i in row}


def brute(n,f):
    return any(all(any((x>>(abs(i)-1)&1)==(i>0) for i in c) for c in f)
               for x in range(1<<n))


for v in (4,5):
    n = v*(v-1)//2
    core = complete_graph(v)
    count = sat = max_width = 0
    for seed in range(180):
        rng = Random((v<<16)+seed)
        r = seed%7
        extras = {frozenset(i*rng.choice([-1,1]) for i in rng.sample(range(1,n+1),3)) for _ in range(r)}
        f = core | extras
        out = solve(f)
        assert out['sat'] == brute(n,f) and out['port_count'] <= 3*r
        max_width = max(max_width,out['port_count'])
        count += 1
        sat += out['sat']
    print(f'K{v} with 0..6 unmarked extra clauses: {count} comparisons, {sat} SAT, max residual bits {max_width}')

for n in range(3,9):
    for seed in range(50):
        rng = Random((n<<16)+seed)
        f = {frozenset(i*rng.choice([-1,1]) for i in rng.sample(range(1,n+1),3))
             for _ in range(4*n)}
        assert solve(f)['sat'] == brute(n,f)
print('300 arbitrary strict 3-CNF controls agree with exhaustive truth tables')

base = complete_graph(5)
cores = {frozenset((1 if i>0 else -1)*(abs(i)+10*j) for i in c) for j in range(3) for c in base}
ports = (1,11,21)
signed = [frozenset(i*s for i,s in zip(ports,signs)) for signs in product((-1,1),repeat=3)]
for mask in range(256):
    extras = {c for i,c in enumerate(signed) if mask>>i&1}
    result = solve(cores | extras)
    assert result['sat'] == (mask != 255) and result['port_count'] <= 3
print('256/256 cross-core formulas on three designated ports preserve SAT')
