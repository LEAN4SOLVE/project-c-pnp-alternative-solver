import itertools
from math import comb
# 1. NAE_k == sum_{j=1}^{k-1} e_j mod 2, all k<=8
ok=all(((sum(x)>0 and sum(x)<k)) == (sum(comb(sum(x),j) for j in range(1,k))%2==1)
       for k in range(1,9) for x in itertools.product([0,1],repeat=k))
print("NAE_k = e1+..+e_{k-1} mod2 for k<=8:",ok)
# 2. Fano one-endpoint swaps
F=[(0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,4,6),(2,3,6),(2,4,5)]
def sat(C,n=7):
    return [a for a in range(1<<n) if all(len({(a>>v)&1 for v in c})==2 for c in C)]
print("Fano sols:",len(sat(F)))
res=[]
for i,j in itertools.permutations(range(7),2):
    for p in range(3):
        for q in range(3):
            a,b=list(F[i]),list(F[j]); u,w=a[p],b[q]
            if u==w or w in a or u in b: continue
            a[p],b[q]=w,u
            G=[tuple(sorted(c)) for c in F]; G[i]=tuple(sorted(a)); G[j]=tuple(sorted(b))
            res.append((i,j,p,q,len(sat(G)),G))
print("valid swaps:",len(res),"SAT after swap:",sum(1 for r in res if r[4]>0))
r=next(r for r in res if r[4]>0); print("example:",r[:5],r[5])
deg=lambda C:sorted(sum(v in c for c in C) for v in range(7))
print("degrees",deg(F),deg(r[5]))
# 3. private monomial: degree-2 linearization of Fano consistent?  each clause owns its 3 pairs
pairs=[frozenset(p) for c in F for p in itertools.combinations(c,2)]
print("Fano pairs distinct:",len(set(pairs))==len(pairs))
