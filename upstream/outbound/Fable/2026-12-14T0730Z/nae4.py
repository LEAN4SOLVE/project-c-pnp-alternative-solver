import itertools, random
def refutes(n, clauses, k):
    # monomials of degree 1..k-1 as columns; NAE_k = sum_{j=1}^{k-1} e_j = 1 over GF(2)
    mons={}
    for d in range(1,k):
        for c in itertools.combinations(range(n),d): mons[c]=len(mons)
    rows=[]
    for cl in clauses:
        r=0
        for d in range(1,k):
            for c in itertools.combinations(sorted(cl),d): r^=1<<mons[c]
        rows.append(r | (1<<len(mons)))
    # gaussian elimination
    piv=[]
    basis={}
    for r in rows:
        for col in range(len(mons)):
            if (r>>col)&1:
                if col in basis: r^=basis[col]
                else: basis[col]=r; break
        else:
            if r: return True
    return False
def sat(n,clauses):
    return any(all(0<sum((a>>v)&1 for v in c)<len(c) for c in clauses) for a in range(1<<n))
K74=list(itertools.combinations(range(7),4))
print("K7^(4): sat",sat(7,K74)," full-linearization refutes:",refutes(7,K74,4))
K53=list(itertools.combinations(range(5),3))
print("K5^(3): sat",sat(5,K53)," deg-2 refutes:",refutes(5,K53,3))
random.seed(1); n=8; tot=ref=bad=0
allq=list(itertools.combinations(range(n),4))
for _ in range(400):
    cl=random.sample(allq,random.randint(30,60))
    s=sat(n,cl); r=refutes(n,cl,4)
    if not s: tot+=1; ref+=r
    elif r: bad+=1
print(f"random NAE-4, n=8: UNSAT {tot}, refuted by full linearization {ref}, unsound {bad}")
