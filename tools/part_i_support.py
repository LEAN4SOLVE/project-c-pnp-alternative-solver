"""Decode a ternary table support using its binary projections and remaining forbidden triples."""
from graphlib import TopologicalSorter
from itertools import combinations, product
from random import Random

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components

BITS = tuple(product((0, 1), repeat=3))


def split_supports(tables):
    binary, holes = set(), set()
    for scope, allowed in tables:
        projections = {}
        for i, j in combinations(range(3), 2):
            seen = {(w[i], w[j]) for w in allowed}
            projections[i,j] = seen
            for a,b in product((0,1),repeat=2):
                if (a,b) not in seen:
                    binary.add(((scope[i],1-a),(scope[j],1-b)))
        for w in BITS:
            if w not in allowed and all((w[i],w[j]) in seen for (i,j),seen in projections.items()):
                holes.add(tuple((v,1-b) for v,b in zip(scope,w)))
    return sorted(binary), sorted(holes)


def transversal(scopes, budget):
    if not scopes:
        return ()
    if budget == 0:
        return None
    for v in scopes[0]:
        tail = transversal([s for s in scopes if v not in s],budget-1)
        if tail is not None:
            return (v,)+tail
    return None


def two_sat(n, clauses):
    edges = []
    for clause in clauses:
        if not clause:
            return None
        if len(clause)>2:
            raise ValueError("wide residual")
        x=2*clause[0][0]+clause[0][1]
        y=2*clause[-1][0]+clause[-1][1]
        edges.extend(((x^1,y),(y^1,x)))
    rows=[x for x,_ in edges]
    cols=[y for _,y in edges]
    g=coo_matrix((np.ones(len(edges)),(rows,cols)),shape=(2*n,2*n)).tocsr()
    count,comp=connected_components(g,directed=True,connection='strong')
    if any(comp[2*i]==comp[2*i+1] for i in range(n)):
        return None
    order=TopologicalSorter()
    for j in range(count):
        order.add(j)
    for x,y in edges:
        if comp[x]!=comp[y]:
            order.add(comp[y],comp[x])
    rank={j:k for k,j in enumerate(order.static_order())}
    return tuple(int(rank[comp[2*i+1]]>rank[comp[2*i]]) for i in range(n))


def decode_clauses(n, binary, holes):
    scopes=sorted({tuple(v for v,_ in clause) for clause in holes})
    # Iterative deepening also finds the minimum transversal size. Empty support
    # and contradictory binary clauses are handled by the SCC solver.
    for b in range(n+1):
        pins=transversal(scopes,b)
        if pins is not None:
            break
    for values in product((0,1),repeat=len(pins)):
        fixed=dict(zip(pins,values))
        short=[]
        for clause in binary+holes:
            if any(fixed.get(v)==val for v,val in clause):
                continue
            short.append([(v,val) for v,val in clause if v not in fixed])
        short.extend([[(v,val)] for v,val in fixed.items()])
        witness=two_sat(n,short)
        if witness is not None:
            return witness, b
    return None, b


def decode(n, tables):
    binary, holes = split_supports(tables)
    witness, b = decode_clauses(n, binary, holes)
    if witness is not None:
        assert all(tuple(witness[i] for i in s) in allowed for s, allowed in tables)
    return witness, b, len(holes)


def robust_hole_center(n, clauses):
    """Satisfy every binary constraint and at least two literals of each ternary hole."""
    requirements = []
    for clause in clauses:
        if len(clause) <= 2:
            requirements.append(clause)
        else:
            requirements.extend(combinations(clause, 2))
    return two_sat(n, requirements)


def affine_component(n, clauses):
    """Recognize affine allowed relations on each scope and solve their joint equations."""
    by_scope = {}
    for clause in clauses:
        scope = tuple(sorted(v for v, _ in clause))
        positions = {v: i for i, v in enumerate(scope)}
        forbidden = sum((1 - val) << positions[v] for v, val in clause)
        by_scope.setdefault(scope, set()).add(forbidden)
    basis = {}
    for scope, forbidden in by_scope.items():
        universe = range(1 << len(scope))
        allowed = [w for w in universe if w not in forbidden]
        if not allowed:
            return True, None
        equations = []
        for mask in range(1, 1 << len(scope)):
            rhs = (mask & allowed[0]).bit_count() % 2
            if all((mask & w).bit_count() % 2 == rhs for w in allowed):
                equations.append((mask, rhs))
        if any(all((mask & w).bit_count() % 2 == rhs for mask, rhs in equations)
               for w in forbidden):
            return False, None
        for mask, rhs in equations:
            coeff = sum(1 << v for j, v in enumerate(scope) if mask & (1 << j))
            while coeff:
                pivot = coeff.bit_length() - 1
                if pivot not in basis:
                    basis[pivot] = coeff, rhs
                    break
                row, bit = basis[pivot]
                coeff ^= row
                rhs ^= bit
            else:
                if rhs:
                    return True, None
    chosen = 0
    for pivot, (row, rhs) in sorted(basis.items()):
        if (row & chosen).bit_count() % 2 != rhs:
            chosen |= 1 << pivot
    return True, tuple((chosen >> j) & 1 for j in range(n))


def decode_components(n, tables):
    """Try Horn renaming and affine scope tables on each residual component, then use hole pins."""
    binary, holes = split_supports(tables)
    clauses = binary + holes
    neighbors = [set() for _ in range(n)]
    for clause in clauses:
        anchor = clause[0][0]
        for v, _ in clause:
            neighbors[anchor].add(v)
            neighbors[v].add(anchor)
    components = []
    owner = {}
    for start in range(n):
        if start in owner or not neighbors[start]:
            continue
        vertices = []
        todo = [start]
        owner[start] = len(components)
        while todo:
            v = todo.pop()
            vertices.append(v)
            for w in neighbors[v]:
                if w not in owner:
                    owner[w] = len(components)
                    todo.append(w)
        components.append((sorted(vertices), []))
    for clause in clauses:
        components[owner[clause[0][0]]][1].append(clause)
    assignment = [0] * n
    jobs = []
    for vertices, group in components:
        local = {v: i for i, v in enumerate(vertices)}
        compact = [tuple((local[v], bit) for v, bit in c) for c in group]
        part = robust_hole_center(len(vertices), compact)
        recognized = part is not None
        if recognized:
            jobs.append(("pairs", 0))
        else:
            recognized, part = affine_component(len(vertices), compact)
            if recognized:
                jobs.append(("affine", 0))
        if not recognized:
            pairs = [c for c in compact if len(c) <= 2]
            triples = [c for c in compact if len(c) == 3]
            part, b = decode_clauses(len(vertices), pairs, triples)
            jobs.append(("pins", b))
        if part is None:
            return None, jobs
        for i, v in enumerate(vertices):
            assignment[v] = part[i]
    assert all(tuple(assignment[i] for i in scope) in allowed for scope, allowed in tables)
    return tuple(assignment), jobs


def replay():
    rng=Random(205)
    cases=0
    for mask in range(256):
        allowed={a for i,a in enumerate(BITS) if mask & (1<<i)}
        x,_,_=decode(3,[((0,1,2),allowed)])
        assert (x is not None)==bool(allowed)
        efficient,_=decode_components(3,[((0,1,2),allowed)])
        assert (efficient is not None)==bool(allowed)
        cases+=1
    counts=[0,0]
    for n in (4,5,6,7):
        scopes=list(combinations(range(n),3))
        for _ in range(100):
            tables=[(s,{a for a in BITS if rng.randrange(3)!=0})
                    for s in rng.sample(scopes,rng.randint(1,min(12,len(scopes))))]
            yes=any(all(tuple(x[i] for i in s) in allowed for s,allowed in tables)
                    for x in product((0,1),repeat=n))
            z,_,_=decode(n,tables)
            assert (z is not None)==yes
            efficient,_=decode_components(n,tables)
            assert (efficient is not None)==yes
            counts[int(yes)]+=1
            cases+=1
    print(f"{cases} exact support-CSP comparisons: all 256 one-table masks; 400 overlap instances, {counts[1]} satisfiable, {counts[0]} infeasible.")
    for n in (4,6,8,10):
        scopes=list(combinations(range(n),3))
        tables=[(s,set(BITS)-{(0,0,0)}) for s in scopes]
        x,b,h=decode(n,tables)
        assert x is not None and b==n-2 and h==len(scopes)
        print(f"Complete positive formula n={n}: {h} genuine ternary holes, minimum hitting size {b}, satisfiable.")
    for n in (5,12,35):
        scopes=list(combinations(range(n),3))
        # Flip a fixed subset of all variables, producing mixed literal signs.
        mask=tuple(rng.randrange(2) for _ in range(n))
        tables=[(s,set(BITS)-{tuple(mask[i] for i in s)}) for s in scopes]
        z,jobs=decode_components(n,tables)
        assert z is not None and jobs==[("pairs",0)]
        print(f"Connected hidden-polarity positive family n={n}: {len(scopes)} holes; hitting size {n-2}; one pair-clause solve, zero pins.")
    # Each component is a four-clause even parity constraint. Its clause
    # representation cannot be renamed Horn. The affine test needs no pins.
    even={w for w in BITS if sum(w)%2==0}
    tables=[(tuple(range(3*i,3*i+3)), even) for i in range(80)]
    z,jobs=decode_components(240,tables)
    assert z is not None and jobs==[("affine",0)]*80
    print("80 disconnected parity tables: 80 affine solves, no pins, global hitting size 80.")
    nae=set(BITS)-{(0,0,0),(1,1,1)}
    tables=[(scope,nae) for scope,_ in tables]
    z,jobs=decode_components(240,tables)
    assert z is not None and jobs==[("pins",1)]*80
    print("80 disconnected NAE tables: 80 one-pin jobs (sum of 3^b terms 240), global hitting size 80.")
    test_radius_centers()


def test_radius_centers():
    rng=Random(12013)
    count=0
    for n in (3,4,5,6):
        words=list(product((0,1),repeat=n))
        pool=[tuple((v,bit) for v,bit in zip(scope,pattern))
              for scope in combinations(range(n),3) for pattern in BITS]
        formulas=([[c for i,c in enumerate(pool) if mask & (1<<i)] for mask in range(256)]
                  if n==3 else [rng.sample(pool,rng.randrange(0,26)) for _ in range(80)])
        for formula in formulas:
            models={x for x in words if all(any(x[v]==value for v,value in c) for c in formula)}
            centers={x for x in models if all(x[:v]+(1-x[v],)+x[v+1:] in models for v in range(n))}
            result=robust_hole_center(n,formula)
            assert (result is not None)==bool(centers)
            assert result is None or result in centers
            count+=1
    print(f"{count} strict formulas: pair-clause SCC solver agrees with enumerating every radius-one solution ball.")
if __name__=='__main__':
    replay()
