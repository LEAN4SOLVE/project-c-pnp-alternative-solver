"""Compare a GF(2) criterion against actual distributions supported on Boolean models."""
from itertools import combinations,product
from random import Random
from scipy.optimize import linprog
import numpy as np


def reduce_row(word,basis):
    for bit,row in sorted(basis.items(),reverse=True):
        if word>>bit & 1:
            word ^= row
    return word


def uniform_possible(n,clauses):
    # Bit zero is the RHS, other bits are variables. A zero left side
    # with RHS one detects inconsistency. Short rows forbid uniformity.
    basis={}
    for scope,forbidden in clauses:
        row=(sum(1<<(i+1) for i in scope)) | (1 ^ forbidden.bit_count()%2)
        row=reduce_row(row,basis)
        if row==1:
            return False
        if row:
            basis[row.bit_length()-1]=row
    for r in (1,2):
        for s in combinations(range(n),r):
            query=sum(1<<(i+1) for i in s)
            if reduce_row(query,basis)<=1:
                return False
    return True


def minimum_bias(n,clauses):
    assignments=[x for x in range(1<<n)
                 if all(sum(((x>>v)&1)<<j for j,v in enumerate(scope))!=bad
                        for scope,bad in clauses)]
    if not assignments:
        return None
    masks=[sum(1<<i for i in s) for r in (1,2) for s in combinations(range(n),r)]
    # Minimize the largest absolute character expectation on the genuine model set.
    chars=np.array([[(-1)**((x&m).bit_count()) for x in assignments] for m in masks])
    rhs=np.zeros(2*len(masks))
    constraints=np.column_stack((np.vstack((chars,-chars)),-np.ones(len(rhs))))
    eq=[np.r_[np.ones(len(assignments)),0.0]]
    objective=np.r_[np.zeros(len(assignments)),1.0]
    lp=linprog(objective,A_ub=constraints,b_ub=rhs,A_eq=eq,b_eq=[1],
               bounds=(0,None),method="highs")
    assert lp.success,lp.message
    return lp.fun

def main():
    rng=Random(100241)
    results={True:0,False:0}
    nonuniform=0
    least=None
    for n in (3,4,5,6):
        if n==3:
            cases=[[((0,1,2),j) for j in range(8) if mask & 1<<j] for mask in range(256)]
        else:
            pool=list(product(combinations(range(n),3), range(8)))
            cases=[rng.sample(pool,rng.randrange(0,22)) for _ in range(140)]
        for clauses in cases:
            yes=uniform_possible(n,clauses)
            bias=minimum_bias(n,clauses)
            assert (bias is not None and bias<1e-8)==yes,(n,clauses)
            if bias is not None and not yes:
                assert bias+1e-8 >= 1/(6*len(clauses)+1),(n,clauses,bias)
                nonuniform+=1
                least=bias if least is None else min(least,bias)
            results[yes]+=1
    print(f"676 model-supported unbiased pair-law feasibility tests: {results[True]} yes, {results[False]} no.")
    print("Exact Gaussian decision versus independent LP on enumerated genuine satisfying assignments.")
    print(f"{nonuniform} feasible formulas without an exact law. Every computed minimax bias meets 1/(6M+1); smallest observed bias {least:.9f}.")
if __name__=='__main__':
    main()
