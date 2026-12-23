import itertools
from fractions import Fraction
print("=== 1. ASI Phase 2: whole-block complementation deletes crossing clauses ===")
# Codex's counterexample: B={x}, x=y=z=0, u=v=1. NAE(x,y,z) violated; NAE(x,u,v) satisfied.
def nae(*bits): return len(set(bits))==2
x,y,z,u,v = 0,0,0,1,1
print(f"  before flip: NAE(x,y,z)={nae(x,y,z)}  NAE(x,u,v)={nae(x,u,v)}")
xf = 1-x
print(f"  after flip B={{x}}: NAE(x,y,z)={nae(xf,y,z)}  NAE(x,u,v)={nae(xf,u,v)}")
print(f"  => repairing one crossing clause BREAKS another: {nae(xf,y,z) and not nae(xf,u,v)}")
print("  VERDICT: deleting ALL crossing clauses is UNSOUND.  Codex is right.")

print("\n=== 2. ASI Group AH thm7 arithmetic ===")
def K(S):
    r,m = S//3, S%3
    return 3*r*r+2*r+1 if m==0 else (3*r*r+4*r+1 if m==1 else 3*r*r+6*r+3)
for r in range(0,5):
    lhs = K(3*r+3)-K(3*r+2)
    print(f"  r={r}: K({3*r+3})-K({3*r+2}) = {K(3*r+3)}-{K(3*r+2)} = {lhs};  ASI claims 2r+2={2*r+2};  Codex claims 2r+3={2*r+3}")
print("  VERDICT: Codex's 2r+3 is correct; the ASI's thm7 as displayed is FALSE.")

print("\n=== 3. ASI Phase 4A: does GF(3) pair-agreement refute Fano / AG(2,3)? ===")
def gf3_refutes(n, clauses):
    pid={}
    def pair(a,b):
        k=(min(a,b),max(a,b))
        if k not in pid: pid[k]=len(pid)
        return pid[k]
    rows=[]
    for (a,b,c) in clauses:
        rows.append((pair(a,b),pair(b,c),pair(a,c)))
    nc=len(pid)
    M=[]
    for (p0,p1,p2) in rows:
        row=[0]*(nc+1)
        for p in (p0,p1,p2): row[p]=(row[p]+1)%3
        row[nc]=1
        M.append(row)
    # gaussian elimination mod 3
    piv=0
    for col in range(nc):
        if piv>=len(M): break
        r=next((r for r in range(piv,len(M)) if M[r][col]), None)
        if r is None: continue
        M[piv],M[r]=M[r],M[piv]
        if M[piv][col]==2: M[piv]=[(x*2)%3 for x in M[piv]]
        for rr in range(len(M)):
            if rr!=piv and M[rr][col]:
                f=M[rr][col]
                M[rr]=[(M[rr][j]-f*M[piv][j])%3 for j in range(nc+1)]
        piv+=1
    return any(all(row[j]==0 for j in range(nc)) and row[nc]!=0 for row in M)
Fano=[(0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,4,6),(2,3,6),(2,4,5)]
pts=[(i,j) for i in range(3) for j in range(3)]; idx={p:i for i,p in enumerate(pts)}
ag=[]
for a in range(3):
    ag.append(tuple(idx[(a,j)] for j in range(3))); ag.append(tuple(idx[(i,a)] for i in range(3)))
for b in range(3):
    ag.append(tuple(idx[(i,(i+b)%3)] for i in range(3))); ag.append(tuple(idx[(i,(-i+b)%3)] for i in range(3)))
print(f"  Fano:    GF(3) pair phase refutes? {gf3_refutes(7,Fano)}   (ASI claims True)")
print(f"  AG(2,3): GF(3) pair phase refutes? {gf3_refutes(9,ag)}   (ASI claims True)")
print("  VERDICT: Codex is right - every pair is private in a Steiner system, so rows are independent.")

print("\n=== 4. ASI Phase 3: dropped signed 4-clause ===")
# NAE(x,a,b) AND NAE(x,c,d) with a=b=0, c=d=1 : no x works
a,b,c,d = 0,0,1,1
sols=[xx for xx in (0,1) if nae(xx,a,b) and nae(xx,c,d)]
print(f"  a=b=0, c=d=1: values of x satisfying both = {sols}")
print(f"  eliminated 4-clause NAE(a,b,!c,!d) = NAE({a},{b},{1-c},{1-d}) = {nae(a,b,1-c,1-d)}")
print("  VERDICT: the 4-clause correctly records the obstruction; DISCARDING it falsely accepts.  Codex is right.")
