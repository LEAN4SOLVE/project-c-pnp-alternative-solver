"""Independent Walsh-coordinate HiGHS replay of the n=12 seed-5 product experiment."""
from itertools import combinations, product
from functools import lru_cache
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, vstack
import numpy as np


def instances(n, m, count, seed):
    state = seed | 1
    mask = (1<<64)-1
    def draw(k):
        nonlocal state
        state ^= (state<<13)&mask
        state ^= state>>7
        state ^= (state<<17)&mask
        return state%k
    for _ in range(count):
        clauses = []
        for _ in range(m):
            var = []
            while len(var)<3:
                i=draw(n)
                if i not in var:
                    var.append(i)
            # Signs of the forbidden spin atom are opposite to the literal polarities.
            clauses.append(dict(zip(var, [(-1 if draw(2)==0 else 1) for _ in var])))
        yield clauses


def compile_lp(n, clauses):
    triples = {sum(1<<i for i in c) for c in clauses}
    live = {sub for t in triples for sub in subsets(t)}
    coords = sorted(live | {1<<i | 1<<j for i,j in combinations(range(n),2)})
    index = {t:i for i,t in enumerate(coords)}
    cost = np.zeros(len(coords))
    for c in clauses:
        for k in range(1,4):
            for terms in combinations(c,k):
                t=sum(1<<i for i in terms)
                cost[index[t]]+=np.prod([c[i] for i in terms])/8
    def matrix(rows):
        r,c,values,b = [],[],[],[]
        for terms,bound in rows:
            for t,v in terms:
                r.append(len(b)); c.append(index[t]); values.append(v)
            b.append(bound)
        return coo_matrix((values,(r,c)), shape=(len(b),len(coords))).tocsr(), np.array(b)
    def local():
        for t in triples:
            for negative in (0,*subsets(t)):
                yield [(s, -(1-2*((s&negative).bit_count()%2))) for s in subsets(t)], 1
    def triangles(keys):
        for a,b in combinations(sorted(keys),2):
            c=a^b
            if b<c and c in keys:
                for i,j in product([-1,1],repeat=2):
                    yield [(a,i),(b,j),(c,-i*j)],1
    def pentagons():
        for support in combinations(range(n),5):
            for tail in product((-1,1),repeat=4):
                signs=(1,*tail)
                yield [(1<<support[i]|1<<support[j],-signs[i]*signs[j])
                       for i,j in combinations(range(5),2)],2
    return (cost,len(clauses)/8,matrix(local()),matrix(triangles({t for t in coords if t.bit_count()==2})),
            matrix(triangles(live)),matrix(pentagons()))


@lru_cache(None)
def subsets(t):
    result=[]
    u=t
    while u:
        result.append(u)
        u=(u-1)&t
    return tuple(result)


def main():
    n=12
    records=[]
    print("trial integer local triangle triangle+pentagonal product joint")
    for trial,clauses in enumerate(instances(n,52,30,5),1):
        pats=[(sum(1<<i for i in c),sum(1<<i for i,s in c.items() if s==1)) for c in clauses]
        z=min(sum(x&m==s for m,s in pats) for x in range(1<<n))
        if z==0: continue
        obj,offset,loc,tri,prod,pent=compile_lp(n,clauses)
        values=[]
        for level in ([loc],[loc,tri],[loc,tri,pent],[loc,prod],[loc,tri,pent,prod]):
            res=linprog(obj, A_ub=vstack([a for a,b in level]), b_ub=np.concatenate([b for a,b in level]),
                        bounds=(-1,1), method="highs")
            assert res.success,res.message
            values.append(offset+res.fun)
        records.append(values)
        print(trial,z,*[f"{v:.8f}" for v in values],flush=True)
    totals=np.array(records)
    assert (len(records),sum(totals[:,2]>=.25-1e-8),sum(totals[:,3]>=.25-1e-8))==(8,2,8)
    print("certified",*(totals>=.25-1e-8).sum(axis=0))
    print("mean",*(f"{x:.6f}" for x in totals.mean(axis=0)))


if __name__=="__main__":
    main()
