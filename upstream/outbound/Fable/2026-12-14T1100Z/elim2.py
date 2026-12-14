import itertools, random
exec(open('/home/claude/exp7/elim.py').read().split('def eliminate')[0])   # sat, poly_nae, lin_refutes
def elim_var(C, v):
    occ=[c for c in C if any(u==v for u,_ in c)]; rest=[c for c in C if not any(u==v for u,_ in c)]
    # literal for v in clause: (v,s); NAE(x^s, A) == NAE(x, A^s) ; normalise so x appears positively
    As=[[(u,w^s) for u,w in c if u!=v] for c in occ for s in [next(s for u,s in c if u==v)]]
    new=[]
    for i,j in itertools.combinations(range(len(As)),2):
        cl=As[i]+[(u,w^1) for u,w in As[j]]
        d={}
        bad=False
        for u,w in cl:
            if u in d and d[u]!=w: bad=True; break   # x and not-x in same clause: always NAE-satisfied -> drop clause
            d[u]=w
        if bad: continue
        new.append(sorted(d.items()))
    return rest+new
random.seed(5); n=8
# soundness of general elimination
mis=0
for _ in range(300):
    C=[[(v,0) for v in random.sample(range(n),3)] for _ in range(random.randint(8,16))]
    v=random.randrange(n); E=elim_var(C,v)
    mis+= (sat(n,C)!=sat(n,E))
print("general elimination soundness mismatches:",mis,"/300")
tot=r0=r1=r2=0
for _ in range(4000):
    C=[[(v,0) for v in random.sample(range(n),3)] for _ in range(random.choice([12,14,16]))]
    if sat(n,C): continue
    tot+=1; r0+=lin_refutes(C)
    degs={v:sum(any(u==v for u,_ in c) for c in C) for v in range(n)}
    v=max(degs,key=degs.get); E=elim_var(C,v); r1+=lin_refutes(E)
    w=max((u for u in degs if u!=v),key=degs.get); r2+=lin_refutes(elim_var(E,w))
    if tot>=60: break
print(f"UNSAT {tot}: linearization refutes  original {r0}, after eliminating 1 max-degree var {r1}, after 2 {r2}")
# Codex mod-4 determinant: signed triples, 2m = n-1, pin one site
def det2(M):
    M=[r[:] for r in M]; k=len(M); d=1
    for c in range(k):
        p=next((r for r in range(c,k) if M[r][c]),None)
        if p is None: return 0
        M[c],M[p]=M[p],M[c]
        for r in range(c+1,k):
            if M[r][c]: M[r]=[x^y for x,y in zip(M[r],M[c])]
    return d
ok=bad=0
for _ in range(3000):
    n=random.choice([5,7,9]); m=(n-1)//2
    C=[[(v,random.randint(0,1)) for v in random.sample(range(n),3)] for _ in range(m)]
    S=sum(1 for a in range(1<<n) if all(len({((a>>v)&1)^s for v,s in c})==2 for c in C))
    p=random.randrange(n); rest=[v for v in range(n) if v!=p]
    A=[[0]*len(rest) for _ in rest]
    for c in C:
        for (u,_),(w,_) in itertools.combinations(c,2):
            if u!=p and w!=p:
                i,j=rest.index(u),rest.index(w); A[i][j]^=1; A[j][i]^=1
    if S%4==(2*det2(A))%4: ok+=1
    else: bad+=1
print("Codex mod-4 det formula: agree",ok,"disagree",bad)
