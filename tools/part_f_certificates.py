"""Exact Part F certificates. Run with Python 3.10 or later, no third-party packages."""
from collections import Counter
from itertools import combinations, product
from operator import xor
from functools import reduce
from random import Random


def exact_cover(universe, triples):
    def visit(remaining):
        if not remaining:
            return True
        u = min(remaining, key=lambda x: sum(x in t and t <= remaining for t in triples))
        return any(visit(remaining-t) for t in triples if u in t and t <= remaining)
    return visit(frozenset(universe))


def linearize(n, triples):
    result = []
    for j, triple in enumerate(triples):
        cells = [[n+6*j+2*i+h for h in range(2)] for i in range(3)]
        result.extend(frozenset([v,*cells[i]]) for i,v in enumerate(sorted(triple)))
        result.extend(frozenset(cells[i][h] for i in range(3)) for h in range(2))
    return n+6*len(triples), result


def x3c_checks():
    n = 6
    triples = [frozenset(t) for t in combinations(range(n),3)]
    count = detected = yes = 0
    for k in range(4):
        for rows in combinations(triples,k):
            m, expanded = linearize(n,rows)
            assert all(len(a & b)<=1 for a,b in combinations(expanded,2))
            # A feeder contains only one public vertex and two consecutive private vertices.
            marked = expanded + [frozenset((i,m+i,m+(i+1)%m)) for i in range(m)]
            assert all(len(a & b)<=1 for a,b in combinations(marked,2))
            original = exact_cover(range(n),rows)
            assert original==exact_cover(range(m),expanded)
            count += 1
            yes += original
            detected += any(len(a & b)==2 for a,b in combinations(rows,2))
    print(f"X3C: {count} inputs, {yes} exact covers exist, {detected} original lists trigger product cuts; all linearized lists pass")


def circulant(n):
    """Construct the seven bounded-width proof trees with multiplicities; leaves are row numbers."""
    atom = [1<<i for i in range(n)]
    rows = [atom[i]^atom[(i+1)%n]^atom[(i+2)%n] for i in range(n)]
    def leaf(i):
        return rows[i%n],Counter([i%n])
    def join(x,y):
        val=x[0]^y[0]
        assert val.bit_count()<=3
        return val,x[1]+y[1]
    def path(s,length):
        current=(0,Counter())
        for j in range(length):
            t=s+3*j
            current=join(current,join(leaf(t),leaf(t+1)))
        assert current[0]==atom[s%n]^atom[(s+3*length)%n]
        return current
    k=n//3
    if n%3==1:
        p01=path(1,k)
        p12=path(2,k)
        p02=join(leaf(1),join(leaf(n-1),path(3,k-1)))
        singles=[join(leaf(0),p) for p in [p12,p02,p01]]
    else:
        assert n%3==2
        p01,p12,p02=path(0,k+1),path(1,k+1),path(2,k)
        singles=[join(leaf(n-1),path(1,k)),join(leaf(0),p02),join(leaf(1),path(3,k))]
    proofs=singles+[p01,p02,p12,leaf(0)]
    assert [mask for mask,_ in proofs]==[1,2,4,3,5,6,7]
    assert all(max(used.values())==1 for _,used in proofs)
    assert sum((used for _,used in proofs),Counter())==Counter({i:4 for i in range(n)})


def hidden_port():
    masks=[0,1,1,2,4,8,16,32]*2+[0]*8
    signs=[-1,1,-1,1,1,1,1,1]*2+[1]*8
    stars={0:1,7:1,25:-1,42:1,52:1}
    def moment(t):
        mask=reduce(xor,(masks[i] for i in t),0)
        sign=(-1)**sum(signs[i]==-1 for i in t)
        return sign*stars.get(mask,0)
    def atom8(t,pattern):
        return sum(moment(set(s))*((-1)**sum(pattern[t.index(i)] for i in s))
                   for k in range(4) for s in combinations(t,k))
    blocks=[tuple(8*g+i for i in t) for g in range(3)
            for t in [(1,3,4),(2,5,6),(3,5,7),(4,6,7),(0,1,2)]]
    assert all(moment(t)==1 for t in blocks)
    ports=(0,8,16)
    assert moment(ports)==1 and atom8(ports,[0,0,0])==0
    for t in combinations(range(24),3):
        entries=[atom8(t,bits) for bits in product(range(2),repeat=3)]
        assert min(entries)>=0 and sum(entries)==8
    vals={frozenset(t):moment(t) for k in range(4) for t in combinations(range(24),k)}
    count=0
    # Generate every triangle by its union, which has size at most four.
    # On each union enumerate disjoint membership regions A-only, B-only, both.
    for size in range(1,5):
        for union in combinations(range(24),size):
            for labels in product(range(3), repeat=size):
                a=frozenset(x for x,l in zip(union,labels) if l!=1)
                b=frozenset(x for x,l in zip(union,labels) if l!=0)
                c=a^b
                if not (a and b and c) or max(len(a),len(b),len(c))>3: continue
                if not tuple(sorted(a))<tuple(sorted(b))<tuple(sorted(c)): continue
                for i,j in product((-1,1),repeat=2):
                    assert i*vals[a]+j*vals[b]-i*j*vals[c]<=1
                    count+=1
    # All single and pair entries reproduced by one distribution on 64 latent configurations.
    for t,value in vals.items():
        if len(t)<=2:
            avg=sum((-1)**sum((masks[i]&x).bit_count()+(signs[i]<0) for i in t) for x in range(64))
            assert avg==64*value
    # All 16 listed cubic scores simultaneously agree with the all-positive assignment.
    assert sum(1 for t in blocks+[ports] if moment(t)==1)==16
    print(f"hidden port: 24 spins, 61 clauses, 2024 normalized local tables, {count} signed product inequalities; fractional energy 0, Boolean optimum 1")



def seeded_live_counterexample():
    """Trial 20 of pelp xor 8 9 4 40 5, checked without an LP solver."""
    blocks = [
        ((1, 3, 5), 1), ((3, 2, 0), -1), ((1, 4, 0), 1),
        ((1, 5, 4), -1), ((3, 1, 7), 1), ((1, 3, 0), -1),
        ((1, 7, 3), 1), ((5, 6, 2), -1), ((5, 6, 7), 1),
    ]
    clauses = [((7, 3, 5), (-1, -1, -1)), ((6, 1, 0), (1, -1, -1)),
               ((5, 7, 4), (-1, -1, 1)), ((1, 7, 4), (1, -1, -1))]
    for variables, target in blocks:
        clauses.extend((variables, signs) for signs in product((-1, 1), repeat=3)
                       if signs[0]*signs[1]*signs[2] != target)

    live = {sum(1 << i for i in subset) for variables, _ in clauses
            for size in (1, 2, 3) for subset in combinations(variables, size)}
    coordinates = sorted(live | {(1 << i) | (1 << j) for i,j in combinations(range(8),2)})
    values = [0,0,-1,0,-1,-1,1,0,0,-1,0,-1,-1,0,0,1,-1,-1,0,-1,1,-1,0,1,
              0,-1,1,0,0,-1,0,-1,-1,0,-1,0,-1,1,-1,0,1,0,-1,1,1,-1,0,1]
    assert len(coordinates) == len(values)
    moment = dict(zip(coordinates, values))
    moment[0] = 1

    def scaled_atom(variables, signs):
        total = 0
        for selected in product((False, True), repeat=3):
            mask, sign = 0, 1
            for i, variable in enumerate(variables):
                if selected[i]:
                    mask |= 1 << variable
                    sign *= signs[i]
            total += sign*moment[mask]
        return total

    tested = 0
    for variables in {tuple(sorted(variables)) for variables,_ in clauses}:
        atoms = [scaled_atom(variables, signs) for signs in product((-1,1),repeat=3)]
        assert min(atoms) >= 0 and sum(atoms) == 8
        tested += len(atoms)
    for a,b in combinations(sorted(live),2):
        c = a ^ b
        if c not in live or c <= b:
            continue
        for i,j in product((-1,1),repeat=2):
            assert i*moment[a] + j*moment[b] - i*j*moment[c] <= 1
            tested += 1
    assert tested == 412 and all(scaled_atom(v,s)==0 for v,s in clauses)
    integer_minimum = min(sum(all(x[i]==target for i,target in zip(v,s)) for v,s in clauses)
                          for x in product((-1,1),repeat=8))
    assert integer_minimum == 1
    print("fresh XOR seed 5, trial 20: exact live-product minimum 0, integer minimum 1; 48 signed integer coordinates and all 412 local/product rows checked")



def compact_hidden_port():
    """Share both negative ports' entire star system and multiply the two ports."""
    # Variables u,v,w,a,a',b,c,d,e,f. u and v both use phase -1; w uses +1.
    masks = [0, 0, 0, 1, 1, 2, 4, 8, 16, 32]
    phases = [-1,-1,1,1,-1,1,1,1,1,1]
    stars = {0:1, 7:1, 25:-1, 42:1, 52:1}
    def moment(support):
        image, sign = 0, 1
        for i, mask in enumerate(masks):
            if support >> i & 1:
                image ^= mask
                sign *= phases[i]
        return sign*stars.get(image,0)
    blocks = [(3,5,6),(4,7,8),(5,7,9),(6,8,9),(0,3,4),(1,3,4),(2,0,1)]
    supports = [sum(1 << i for i in b) for b in blocks]
    assert all(moment(t)==1 for t in supports)
    assert min(sum((x & t).bit_count()%2 for t in supports) + ((x & 7)==0)
               for x in range(1 << 10))==1
    short = {s for s in range(1 << 10) if 0 < s.bit_count() <= 3}
    products = 0
    for a,b in combinations(sorted(short),2):
        c = a ^ b
        if c not in short or c <= b:
            continue
        for i,j in product((-1,1),repeat=2):
            assert i*moment(a)+j*moment(b)-i*j*moment(c)<=1
            products += 1
    for t in (s for s in short if s.bit_count()==3):
        sub = [s for s in range(t+1) if s & ~t == 0]
        atoms = [sum((-1)**((z & s).bit_count())*moment(s) for s in sub) for z in sub]
        assert min(atoms)>=0 and sum(atoms)==8
        if t==7:
            assert atoms[0]==0
    for t in (s for s in short if s.bit_count()<=2):
        expected = 0
        for assignment in range(64):
            sign = 1
            for i in range(10):
                if t>>i & 1:
                    sign *= phases[i]*(-1)**((assignment & masks[i]).bit_count())
            expected += sign
        assert expected==64*moment(t)
    assert products==7140
    print("compact hidden port: 10 distinct spins, seven three-spin parity blocks plus one ordinary clause (29 clauses), 1024 assignments, 120 local tables, 7140 signed product rows; fractional minimum 0, Boolean minimum 1")


if __name__=="__main__":
    compact_hidden_port()
    seeded_live_counterexample()
    x3c_checks()
    for n in range(4,161):
        if n%3: circulant(n)
    print("circulant duals: all nonmultiples of three from 4 through 160, maximum intermediate width 3, exactly four uses of each row")
    hidden_port()
