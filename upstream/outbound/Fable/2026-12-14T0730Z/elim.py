import itertools, random
# clause = list of (var, sign) literals, NAE over literal values (lit value = x_v xor sign)
def sat(n, C):
    return any(all(len({((a>>v)&1)^s for v,s in c})==2 for c in C) for a in range(1<<n))
def poly_nae(c):
    # NAE_k(y) = sum_{j=1}^{k-1} e_j(y), y_i = x_{v_i} + s_i ; expand to monomials (frozensets of vars), GF(2)
    k=len(c); P=set()
    for j in range(1,k):
        for sub in itertools.combinations(c,j):
            # product of (x_v + s): expand
            terms={frozenset()}
            for v,s in sub:
                new=set()
                for t in terms:
                    for m in ([t|{v}] + ([t] if s else [])):
                        m=frozenset(m)
                        new ^= {m}
                terms=new
            P ^= terms
    return P
def lin_refutes(C):
    mons={}; rows=[]
    for c in C:
        P=poly_nae(c); rhs=1
        if frozenset() in P: rhs^=1; P=P-{frozenset()}
        r=0
        for m in P:
            if m not in mons: mons[m]=len(mons)
            r^=1<<mons[m]
        rows.append((r,rhs))
    basis={}
    for r,b in rows:
        while r:
            col=r.bit_length()-1
            if col in basis: br,bb=basis[col]; r^=br; b^=bb
            else: basis[col]=(r,b); break
        else:
            if b: return True
    return False
def eliminate(C):
    # repeatedly eliminate a variable of degree exactly 2 (literal-sign aware): NAE(x^s,A) & NAE(x^t,B) -> NAE(A u flip(B)) if s==t else NAE(A u B)
    C=[list(c) for c in C]
    changed=True
    while changed:
        changed=False
        deg={}
        for i,c in enumerate(C):
            for v,s in c: deg.setdefault(v,[]).append((i,s))
        for v,occ in deg.items():
            if len(occ)==1:  # pure peeling: clause always satisfiable via v
                C.pop(occ[0][0]); changed=True; break
            if len(occ)==2 and occ[0][0]!=occ[1][0]:
                (i,s),(j,t)=occ
                A=[l for l in C[i] if l[0]!=v]; B=[l for l in C[j] if l[0]!=v]
                Bn=[(u,w^1) for u,w in B] if s==t else B
                new=A+Bn
                if len({u for u,_ in new})<len(new): continue  # repeated variable: skip (keep simple)
                C=[c for k,c in enumerate(C) if k not in (i,j)]+[new]; changed=True; break
    return C
random.seed(7); stats={}
for n,m in [(9,13),(10,14),(10,15),(11,16)]:
    tot=r3=r_el=did=0
    for _ in range(3000):
        C=[[(v,0) for v in random.sample(range(n),3)] for _ in range(m)]
        if sat(n,C): continue
        tot+=1; r3+=lin_refutes(C)
        E=eliminate(C)
        if len(E)!=len(C): did+=1
        r_el+=lin_refutes(E)
    print(f"n={n} m={m}: UNSAT {tot}  NAE-3 linearization refutes {r3}  after degree-<=2 elimination (applied on {did}) refutes {r_el}")
