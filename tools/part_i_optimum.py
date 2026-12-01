"""Independent full-table LP checks and an exact G17 replay for Sheet 010."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
from random import Random
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from part_i_support import decode, decode_components

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

SIGNS = tuple(product((-1, 1), repeat=3))


def g17():
    triples = tuple(combinations(range(4), 3))
    for s in (Q(0), Q(1,128), Q(3,4), Q(1)):
        weights = {a: (1-s if a==(1,1,1) else s/3 if np.prod(a)==1 else 0) for a in SIGNS}
        mean = sum(w*a[0] for a, w in weights.items())
        pair = sum(w*a[0]*a[1] for a, w in weights.items())
        third = sum(w*a[0]*a[1]*a[2] for a,w in weights.items())
        assert sum(weights.values()) == 1
        assert mean == pair == 1-4*s/3 and third == 1
        cost = len(triples)*sum(w for a,w in weights.items() if np.prod(a)==-1) + weights[(1,1,1)]
        assert cost == 1-s
        assert max(abs(pair-mean**2), abs(third-mean**3)) <= 4*s
        print(f"G17 s={s}: max residual {max(abs(pair-mean**2),abs(third-mean**3))}, energy {cost}")
    def cost(x):
        return sum(x[i]*x[j]*x[k]==-1 for i,j,k in triples) + int(x[:3]==(1,1,1))
    assert min(map(cost,product((-1,1),repeat=4))) == 1
    print("G17 Boolean minimum 1, base LP minimum 0, endpoint certificate s=1.")


class Tables:
    def __init__(self,n):
        self.n=n
        self.keys=[key for size in (1,2,3) for key in combinations(range(n),size)]
        self.ix={key:i for i,key in enumerate(self.keys)}
        triples=list(combinations(range(n),3))
        self.atoms=[(t,a) for t in triples for a in SIGNS]
        rows, cols, vals=[],[],[]
        for r,(t,a) in enumerate(self.atoms):
            for size in (1,2,3):
                for axes in combinations(range(3),size):
                    rows.append(r)
                    cols.append(self.ix[tuple(t[j] for j in axes)])
                    vals.append(-int(np.prod([a[j] for j in axes])))
        self.rows=coo_matrix((vals,(rows,cols)),shape=(len(self.atoms),len(self.keys))).tocsr()
        self.pairs=[self.ix[t] for t in combinations(range(n),2)]

    def solve(self,c,constant,extra=None):
        from scipy.sparse import vstack
        a=self.rows
        b=np.ones(a.shape[0])
        if extra is not None:
            cut=np.zeros(len(self.keys))
            cut[self.pairs]=-2
            a=vstack([a,cut])
            b=np.r_[b,self.n-extra]
        sol=linprog(c,A_ub=a,b_ub=b,bounds=(None,None),method="highs")
        assert sol.success,sol.message
        return sol.fun+constant,sol.x


def cliques():
    for n in (5,7,9):
        lp=Tables(n)
        c=np.zeros(len(lp.keys)); c[lp.pairs]=0.5
        constant=len(lp.pairs)/2
        raw=lp.solve(c,constant)[0]
        weak=lp.solve(c,constant,0)[0]
        odd=lp.solve(c,constant,1)[0]
        truth=((n-1)//2)**2
        assert abs(weak-truth+0.25)<1e-8 and abs(odd-truth)<1e-8
        y=np.zeros(len(lp.keys)); y[lp.pairs]=-1/(n-1)
        assert max(lp.rows@y)<=1+1e-10 and abs(c@y+constant-weak)<1e-8
        print(f"Full {n}-spin LP: base={raw:g}, square={weak:g}, odd square={odd:g}, Boolean={truth}.")


def balanced_true_hull():
    for n in (5,7,35,65,129):
        k=(n-1)//2
        def moment(r):
            return sum(Q((-1)**j*comb(k,j)*comb(n-k,r-j),comb(n,r))
                       for j in range(r+1))
        x,p,t=map(moment,(1,2,3))
        assert (x,p,t)==(Q(1,n),Q(-1,n),Q(-3,n*(n-2)))
        residual=max(abs(p-x*x),abs(t-x**3))
        assert x>0 and (n*(n-1)//2-k*k)==k*(k+1)
        if n>=35:
            assert residual<Q(1,32)
        print(f"True hull n={n}: positive mean {x}, max residual {residual}, optimum {k*k}, mode cost {n*(n-1)//2}.")

def optimal_face(lp,c,y):
    # Freeze the attained objective. Repeatedly maximize the total mass of all
    # still-unseen atoms. In exact arithmetic each productive call enlarges support.
    value=c@y
    present=1-lp.rows@y>1e-7
    calls=0
    while not present.all():
        unseen=~present
        objective=np.asarray(lp.rows[unseen].sum(axis=0)).ravel()
        best=linprog(objective,A_ub=lp.rows,b_ub=np.ones(len(lp.atoms)),
                     A_eq=c.reshape(1,-1),b_eq=[value],bounds=(None,None),method='highs')
        assert best.success,best.message
        calls+=1
        new=1-lp.rows@best.x>1e-7
        if not (new & unseen).any():
            break
        present |= new
    scopes={}
    for (scope,a), keep in zip(lp.atoms,present):
        allowed=scopes.setdefault(scope,set())
        if keep:
            allowed.add(tuple(int(v==1) for v in a))
    witness,b,holes=decode(lp.n,list(scopes.items()))
    structured,jobs=decode_components(lp.n,list(scopes.items()))
    assert (structured is None)==(witness is None)
    return structured,b,holes,calls,jobs

def random_formulas():
    rng=Random(10037)
    stats=dict(total=0,near=0,supported=0,gaps=0,miss=0)
    viable=0; max_calls=0; max_pins=0
    pin_free=0
    job_counts=dict(pairs=0,affine=0,pins=0)
    for n in (4,5):
        lp=Tables(n)
        vertices=list(product((-1,1),repeat=n))
        for _ in range(35):
            chosen=rng.sample(range(len(lp.atoms)),rng.randrange(9,min(34,len(lp.atoms))))
            cnf=[lp.atoms[i] for i in chosen]
            c=-np.asarray(lp.rows[chosen].sum(axis=0)).ravel()/8
            value,y=lp.solve(c,len(chosen)/8)
            def viol(x):
                return sum(tuple(x[i] for i in t)==a for t,a in cnf)
            truth=min(map(viol,vertices))
            mode=tuple(1 if y[lp.ix[(i,)]]>=0 else -1 for i in range(n))
            mass=(1-lp.rows@y)/8
            support=min(mass[j] for j,(t,a) in enumerate(lp.atoms) if tuple(mode[i] for i in t)==a)
            res=max(abs(y[i]-np.prod([y[lp.ix[(j,)]] for j in t])) for i,t in enumerate(lp.keys) if len(t)>1)
            assert support+1e-8>=1/8-res/2
            if support>1e-8:
                assert abs(viol(mode)-value)<1e-7
                stats['supported']+=1
            if res<0.25-1e-8:
                assert abs(value-truth)<1e-7
                stats['near']+=1
            witness,b,holes,calls,jobs=optimal_face(lp,c,y)
            pin_free+=int(all(style!="pins" for style,_ in jobs))
            for style,_ in jobs:
                job_counts[style]+=1
            assert (witness is not None)==(abs(value-truth)<1e-7)
            if witness is not None:
                assert viol(tuple(2*v-1 for v in witness))==truth
                viable+=1
            max_calls=max(max_calls,calls); max_pins=max(max_pins,b)
            stats['total']+=1
            stats['gaps']+=int(value<truth-1e-7)
            stats['miss']+=int(viol(mode)>truth)
    print("Seed 10037, nonredundant strict clauses, full LP:",stats)
    print(f"Maximal faces: {viable} integral-optimum witnesses; {70-viable} infeasible supports; at most {max_calls} auxiliary LPs and {max_pins} pins on this sample.")

    print(f"Component decoder agreed on all 70: {pin_free} instances settled without reaching the pin search; component jobs {job_counts}.")

def zero_face_distance(lp, forbidden, center, all_scopes):
    """Minimum expected Hamming distance on the specified zero-energy face."""
    selected = {lp.atoms[i][0] for i in forbidden}
    keep = [i for i, (scope, _) in enumerate(lp.atoms)
            if all_scopes or scope in selected]
    # Explicit spin bounds also cover any variable absent from imposed scopes.
    objective = np.zeros(len(lp.keys))
    for i, sign in enumerate(center):
        objective[lp.ix[(i,)]] = -sign / 2
    result = linprog(objective, A_ub=lp.rows[keep], b_ub=np.ones(len(keep)),
                     A_eq=lp.rows[forbidden], b_eq=np.ones(len(forbidden)),
                     bounds=(-1,1), method="highs")
    if result.status == 2:
        return float("inf")
    assert result.success, result.message
    return result.fun + lp.n/2


def one_flip_gap():
    # Positive x,y,z clause and three implications xi -> w, all three padded
    # to strict width using the same free bit. The clauses use four scopes.
    lp = Tables(5)
    used = [((0,1,2),(-1,-1,-1))]
    used += [((i,3,4),(1,-1,sign)) for i in range(3) for sign in (-1,1)]
    forbidden = [lp.atoms.index(a) for a in used]
    center = (-1,)*5
    price = zero_face_distance(lp, forbidden, center, False)
    full = zero_face_distance(lp, forbidden, center, True)
    distances = [sum(a != b for a, b in zip(center, vertex))
                 for vertex in product((-1,1), repeat=5)
                 if all(tuple(vertex[i] for i in scope) != pattern for scope, pattern in used)]
    assert min(distances) == 2
    assert abs(price-4/3) < 1e-8
    print(f"One-flip star: clause-scope optimum {price:.9f}, all-triples optimum {full:.9f}, exact true distance 2.")
    rng = Random(109430)
    checked = within = 0
    for n in (4,5,6):
        t = Tables(n)
        vertices = list(product((-1,1), repeat=n))
        for _ in range(18):
            indices = rng.sample(range(len(t.atoms)), rng.randrange(5, min(len(t.atoms),30)))
            models = [v for v in vertices if all(
                tuple(v[j] for j in t.atoms[i][0]) != t.atoms[i][1] for i in indices)]
            for candidate in rng.sample(vertices,4):
                dist = min((sum(a!=b for a,b in zip(candidate,v)) for v in models),
                           default=n+1)
                for all_scopes in (False, True):
                    price = zero_face_distance(t, indices, candidate, all_scopes)
                    # Radius one is exact even when compared with strict 4/3.
                    assert (dist<=1) == (price<4/3-1e-7)
                    if dist<=1:
                        assert abs(price-dist)<1e-7
                    within += int(dist<=1)
                    checked += 1
    print(f"Zero-energy distance LP: {checked} formula/centre/domain comparisons, {within} within one flip; all met the 4/3 gap.")


if __name__=="__main__":
    one_flip_gap()
    g17()
    cliques()
    balanced_true_hull()
    random_formulas()
