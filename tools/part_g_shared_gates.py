"""Decide a connected incidence system with explicit sparse ANF charges on shared input bits."""
from random import Random
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from part_g_quadratic import value, gauss_sum


def solve_network(n, edges, charges):
    if not charges:
        raise ValueError("Expected at least one graph vertex")
    graph = [[] for _ in charges]
    for i, (a,b) in enumerate(edges):
        if not (0 <= a < len(graph) and 0 <= b < len(graph)):
            raise ValueError("Edge endpoint out of range")
        graph[a].append((b,i))
        graph[b].append((a,i))
    parents = {0: None}
    order = [0]
    for v in order:
        for w, edge in graph[v]:
            if w not in parents:
                parents[w] = (v,edge)
                order.append(w)
    if len(order) != len(graph):
        raise ValueError("Expected one connected component")
    aggregate = set()
    for terms in charges:
        if any(m < 0 or m.bit_length()>n for m in terms):
            raise ValueError("Invalid input support")
        aggregate ^= terms
    # The empty assignment already works when the total constant coefficient is zero.
    if 0 not in aggregate:
        x = 0
    elif len(aggregate)==1:
        return None, 0
    else:
        x = min((m for m in aggregate if m), key=lambda m: (m.bit_count(),m))
    pending = [value(q,x) for q in charges]
    edge_bits = 0
    for child in reversed(order[1:]):
        if pending[child]:
            parent,edge = parents[child]
            edge_bits |= 1 << edge
            pending[parent] ^= 1
    assert not pending[0]
    count = None
    if all(term.bit_count()<=2 for term in aggregate):
        legal_inputs = ((1<<n) + gauss_sum(n,aggregate))//2
        count = legal_inputs << (len(edges)+1-len(graph))
    return (x,edge_bits),count


def verify(edges,charges,x,z):
    residual = [value(q,x) for q in charges]
    for i, (a,b) in enumerate(edges):
        if z>>i & 1:
            residual[a]^=1
            residual[b]^=1
    return not any(residual)


def main():
    rng=Random(190)
    by_degree = {1:0,2:0,3:0,5:0}
    for d in by_degree:
        for _ in range(120):
            n=rng.randint(1,6)
            v=rng.randint(1,5)
            edges=[(rng.randrange(i),i) for i in range(1,v)]
            edges += [(rng.randrange(v),rng.randrange(v)) for _ in range(rng.randrange(3))]
            terms=[m for m in range(1<<n) if m.bit_count()<=d]
            charges=[{m for m in terms if rng.randrange(5)==0} for _ in range(v)]
            answer,count=solve_network(n,edges,charges)
            brute=sum(verify(edges,charges,x,z) for x in range(1<<n) for z in range(1<<len(edges)))
            assert (answer is not None)==bool(brute)
            if answer is not None:
                assert answer[0].bit_count()<=d and verify(edges,charges,*answer)
            assert count is None or count==brute
            by_degree[d]+=1
    print(f"Shared-input connected ANF networks, exhaustive assignments and edge repairs: {by_degree}; all decisions and applicable counts agree.")
    for n in (64,512,2048):
        v = 2*n
        edges=[(i,(i+1)%v) for i in range(v)]+[(i,(i+13)%v) for i in range(v)]
        # Adjacent vertices share nonlinear terms, including high-degree ones. Reinserting
        # each term twice cancels it exactly in the graph-wide syndrome.
        charges=[set() for _ in range(v)]
        for j in range(v):
            term=sum(1<<i for i in rng.sample(range(n), min(n,9)))
            charges[j].add(term)
            charges[(j+1)%v].add(term)
        charges[0].add(0)
        assert solve_network(n,edges,charges)==(None,0)
        charges[-1].add((1<<n)-1)
        (x,z),count=solve_network(n,edges,charges)
        assert x.bit_count()==n and count is None and verify(edges,charges,x,z)
        print(f"n={n}, vertices={v}, edges={len(edges)}: constant-odd obstruction and one degree-{n} aggregate term distinguished; full model verified.")


if __name__=='__main__':
    main()
