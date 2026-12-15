import itertools, random
from fractions import Fraction
# ---------- instances ----------
def sat(n, cl):
    for a in range(1<<n):
        if all(len({((a>>v)&1)^s for v,s in c})==2 for c in cl): return a
    return None
def degs(n, cl):
    d=[0]*n
    for c in cl:
        for v,_ in c: d[v]+=1
    return d
# ---------- SOS degree 2 (exact, via rational LDL on pair matrix) ----------
def pair_matrix(n, cl):
    A=[[0]*n for _ in range(n)]
    for c in cl:
        for i in range(len(c)):
            for j in range(len(c)):
                if i!=j:
                    u,su=c[i]; v,sv=c[j]
                    A[u][v]+= (-1 if (su^sv) else 1)
    return A
def psd_int(B,n):
    M=[[Fraction(x) for x in row] for row in B]
    for i in range(n):
        p=M[i][i]
        if p<0: return False
        if p==0:
            if any(M[i][j]!=0 for j in range(n)): return False
            continue
        for j in range(i+1,n):
            f=M[j][i]/p
            for kk in range(i+1,n): M[j][kk]-=f*M[i][kk]
        for j in range(n): M[i][j]=Fraction(0); M[j][i]=Fraction(0)
    return True
def sos2_refutes(n, cl, use_parity=True):
    A=pair_matrix(n,cl); k=len(cl)
    mus=range(0,7) if (use_parity and n%2==1) else [0]
    for mu in mus:
        for D in range(0, 4*n+10):
            if D*n >= 2*k+mu: break
            B=[[A[u][v]+(D if u==v else 0)-mu for v in range(n)] for u in range(n)]
            if psd_int(B,n): return (D,mu)
    return None
# ---------- dynamic GF(2) polynomial calculus ----------
def nae_poly(c):
    k=len(c); poly={frozenset()}
    for j in range(1,k):
        for sub in itertools.combinations(c,j):
            terms={frozenset()}
            for v,s in sub:
                new=set()
                for t in terms:
                    for m in ([t|{v}] + ([t] if s else [])):
                        m=frozenset(m); new^={m}
                terms=new
            poly^=terms
    return poly
def pc_refutes(n, cl, D):
    basis={}
    def red(p):
        p=set(p)
        while p:
            lead=max(p,key=lambda m:(len(m),sorted(m)))
            if lead in basis: p^=basis[lead]
            else: return p
        return p
    def add(p):
        r=red(p)
        if not r: return False
        if r=={frozenset()}: return True
        basis[max(r,key=lambda m:(len(m),sorted(m)))]=r
        return "one" if False else None
    done=set()
    for c in cl:
        p=nae_poly(c)
        if max((len(m) for m in p),default=0)>D: continue
        r=red(p)
        if not r: continue
        if r=={frozenset()}: return True
        basis[max(r,key=lambda m:(len(m),sorted(m)))]=r
    changed=True; steps=0
    while changed and steps<400:
        changed=False; steps+=1
        for p in list(basis.values()):
            for v in range(n):
                q={m|{v} for m in p}
                q={m for m in q if sum(1 for x in q if x==m)%2==1}
                q=set(); 
                for m in p:
                    mm=m|{v}
                    q^={mm}
                if max((len(m) for m in q),default=0)>D: continue
                r=red(q)
                if not r: continue
                if r=={frozenset()}: return True
                lead=max(r,key=lambda m:(len(m),sorted(m)))
                if lead not in basis: basis[lead]=r; changed=True
    return False
def min_pc_degree(n, cl, dmax=5):
    for D in range(2,dmax+1):
        if pc_refutes(n,cl,D): return D
    return None
# ---------- battery ----------
def unsigned(cl): return [[(v,0) for v in c] for c in cl]
Fano=unsigned([(0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,4,6),(2,3,6),(2,4,5)])
K53=unsigned(list(itertools.combinations(range(5),3)))
pts=[(i,j) for i in range(3) for j in range(3)]; idx={p:i for i,p in enumerate(pts)}
ag=[]
for a in range(3):
    ag.append(tuple(idx[(a,j)] for j in range(3))); ag.append(tuple(idx[(i,a)] for i in range(3)))
for b in range(3):
    ag.append(tuple(idx[(i,(i+b)%3)] for i in range(3))); ag.append(tuple(idx[(i,(-i+b)%3)] for i in range(3)))
AG23=unsigned(ag)
sts13=unsigned([tuple((v+i)%13 for v in b) for b in [(0,1,4),(0,2,8)] for i in range(13)])
bat=[("Fano",7,Fano),("K5^3",5,K53),("AG(2,3) 4-reg",9,AG23),("STS(13)",13,sts13)]
print(f"{'instance':16} {'n':>3} {'k':>3} {'maxdeg':>6} {'SOS2':>12} {'PCdeg':>6}  verdict")
for name,n,cl in bat:
    md=max(degs(n,cl)); s=sos2_refutes(n,cl); p=min_pc_degree(n,cl)
    print(f"{name:16} {n:3} {len(cl):3} {md:6} {str(s):>12} {str(p):>6}  {'UNSAT' if sat(n,cl) is None else 'SAT'}")
