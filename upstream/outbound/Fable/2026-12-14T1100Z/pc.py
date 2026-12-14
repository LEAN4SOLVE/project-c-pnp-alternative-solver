import itertools, random
# Polynomials over GF(2), multilinear, as frozenset of monomials (frozenset of vars). Encode as int bitmask over monomial index.
def make_space(n, D):
    mons=[frozenset(c) for d in range(D+2) for c in itertools.combinations(range(n),d)]
    idx={m:i for i,m in enumerate(mons)}; return mons, idx
def clause_poly(c, idx):  # 1 + e1 + e2 (=0 iff NAE); signed version not needed (unsigned)
    a,b,d=c; ms=[frozenset(),frozenset([a]),frozenset([b]),frozenset([d]),frozenset([a,b]),frozenset([b,d]),frozenset([a,d])]
    r=0
    for m in ms: r^=1<<idx[m]
    return r
def deg_mask(mons, D):
    return sum(1<<i for i,m in enumerate(mons) if len(m)>D)
def reduce(basis, r):
    while r:
        h=r.bit_length()-1
        if h in basis: r^=basis[h]
        else: return r
    return 0
def add(basis, r):
    r=reduce(basis,r)
    if r: basis[r.bit_length()-1]=r; return True
    return False
def mulvar(r, v, mons, idx):
    out=0
    while r:
        i=r.bit_length()-1; r^=1<<i
        out^=1<<idx[mons[i]|{v}]
    return out
def refutes(n, C, D, dynamic):
    mons, idx = make_space(n, D)
    high = deg_mask(mons, D)
    basis={}
    for c in C: add(basis, clause_poly(c, idx))
    if not dynamic:  # static Macaulay: multiply ORIGINAL clause polys by monomials keeping degree <= D
        for c in C:
            p=clause_poly(c,idx)
            for d in range(1, D-1):
                for mon in itertools.combinations(range(n),d):
                    q=p
                    for v in mon: q=mulvar(q,v,mons,idx)
                    if q & high == 0: add(basis,q)
    else:
        changed=True
        while changed:
            changed=False
            vecs=list(basis.values())
            for v in range(n):
                # subspace W_v = {p in span : x_v p has no monomial of degree > D}; compute via elimination on (high part of x_v p | p)
                shift=len(mons)
                rows={}
                for p in vecs:
                    hp = mulvar(p,v,mons,idx) & high
                    r = (hp << shift) | p
                    # reduce on high part only
                    while r >> shift:
                        h=r.bit_length()-1
                        if h in rows: r^=rows[h]
                        else: rows[h]=r; r=0; break
                    if r: 
                        q = mulvar(r & ((1<<shift)-1), v, mons, idx)
                        if add(basis,q): changed=True
    one = 1<<idx[frozenset()]
    return reduce(basis, one)==0
def sat(n,C): return any(all(len({(a>>x)&1 for x in c})==2 for c in C) for a in range(1<<n))
F=[(0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,4,6),(2,3,6),(2,4,5)]
K5=list(itertools.combinations(range(5),3))
for name,n,C in [("Fano",7,F),("K5^3",5,K5)]:
    print(name, {f"{'dyn' if dy else 'sta'}{D}": refutes(n,C,D,dy) for D in (2,3,4,5) for dy in (False,True)})
random.seed(11); n=8; res={}
cnt=0
for _ in range(6000):
    m=random.choice([12,14,16])
    C=[tuple(random.sample(range(n),3)) for _ in range(m)]
    if sat(n,C): continue
    cnt+=1
    for D in (2,3):
        for dy in (False,True):
            res[(D,dy)]=res.get((D,dy),0)+refutes(n,C,D,dy)
    if cnt>=60: break
print("random UNSAT n=8:",cnt, {f"{'dyn' if dy else 'sta'}{D}":v for (D,dy),v in sorted(res.items())})
