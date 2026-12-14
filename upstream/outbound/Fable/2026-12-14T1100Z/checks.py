import itertools
def sols(n,C,signed=False):
    out=[]
    for a in range(1<<n):
        ok=True
        for c in C:
            vals={((a>>v)&1)^s for v,s in c} if signed else {(a>>v)&1 for v in c}
            if len(vals)<2: ok=False;break
        if ok: out.append(a)
    return out
# 1. Codex's S08 counterexample instance: 073 145 250 312 426 567 608 781 834
C9=[tuple(int(ch) for ch in w) for w in "073 145 250 312 426 567 608 781 834".split()]
deg=[sum(v in c for c in C9) for v in range(9)]
pairs=[frozenset(p) for c in C9 for p in itertools.combinations(c,2)]
print("S08 instance: proper",all(len(set(c))==3 for c in C9),"linear",len(set(pairs))==len(pairs),"degrees",set(deg),"#sol",len(sols(9,C9)))
# 2. Two-Fano twist: Fano minus line {a,b,c}, restore lines {a_i,b_i,c_{pi(i)}}
F=[(0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,4,6),(2,3,6),(2,4,5)]
def wired(perm):
    r=len(perm); C=[]
    for i in range(r):
        off=7*i
        C+= [tuple(v+off for v in l) for l in F[1:]]   # remove line (0,1,2)
    for i in range(r):
        C.append((0+7*i,1+7*i,2+7*perm[i]))
    return 7*r,C
for perm in [(0,1),(1,0),(0,1,2),(1,0,2),(1,2,0)]:
    n,C=wired(perm)
    pr=[frozenset(p) for c in C for p in itertools.combinations(c,2)]
    print("wiring",perm,"#sol",len(sols(n,C)),"linear",len(set(pr))==len(pr),"3-regular",{sum(v in c for c in C) for v in range(n)})
# 3. forced blanks: Fano + (0,x,y),(1,y,z),(2,z,x), x,y,z = 7,8,9 ; balanced partial signing: each clause all-zero or has both + and -
FB=F+[(0,7,8),(1,8,9),(2,9,7)]
forced=set(range(10))
for s in itertools.product((-1,0,1),repeat=10):
    if all(all(s[v]==0 for v in c) or ({s[v] for v in c}>={1,-1}) for c in FB):
        for v in range(10):
            if s[v]!=0: forced.discard(v)
print("forced-blank sites:",sorted(forced),"| original Fano+extras SAT?",len(sols(10,FB))>0)
# 4. degree-2 vs degree-3 elimination: NAE-expressibility (quantifier-free, signed NAE clauses of any arity) of projections
def nae_closure(n,S):
    S=set(S); clauses=[]
    for k in range(2,n+1):
        for vs in itertools.combinations(range(n),k):
            for sg in itertools.product((0,1),repeat=k):
                if all(len({((a>>v)&1)^g for v,g in zip(vs,sg)})==2 for a in S): clauses.append((vs,sg))
    return {a for a in range(1<<n) if all(len({((a>>v)&1)^g for v,g in zip(vs,sg)})==2 for vs,sg in clauses)}
# degree 2: vars a,b,c,d (0..3), x eliminated
S2=[a for a in range(16) if any(len({x,a&1,(a>>1)&1})==2 and len({x,(a>>2)&1,(a>>3)&1})==2 for x in (0,1))]
print("deg-2 projection |S|",len(S2),"NAE-closure size",len(nae_closure(4,S2)))
S3=[a for a in range(64) if any(all(len({x,(a>>(2*i))&1,(a>>(2*i+1))&1})==2 for i in range(3)) for x in (0,1))]
cl=nae_closure(6,S3)
print("deg-3 projection |S|",len(S3),"NAE-closure size",len(cl),"extra points",sorted(cl-set(S3))[:6])
