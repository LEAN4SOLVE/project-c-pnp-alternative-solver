"""Exact width-five elimination search for the deterministic first donor merge.

The K7-subgraph claim is false after the first Fano edge is deleted. This
source checks the first merged primal graph has clique number six and no
elimination order of width five; an order of width six is exhibited. The
all-k lower bound in the companion note uses K7 *minor* preservation instead.
"""

from functools import lru_cache
from itertools import combinations

EDGES = [
    (0, 3, 4), (0, 5, 6), (1, 3, 5), (1, 4, 6), (2, 3, 6), (2, 4, 5),
    (0, 9, 10), (0, 11, 12), (7, 9, 11), (7, 10, 12),
    (8, 9, 12), (8, 10, 11), (1, 2, 8),
]
N = 13
adj = [0] * N
for edge in EDGES:
    for a, b in combinations(edge, 2):
        adj[a] |= 1 << b
        adj[b] |= 1 << a


@lru_cache(None)
def elimination_order(alive: int, graph: tuple[int, ...], bound: int):
    """Return a feasible order, or None after exploring every candidate."""
    if alive == 0:
        return ()
    candidates = [v for v in range(N) if alive & (1 << v)]
    candidates.sort(key=lambda v: (graph[v] & alive).bit_count())
    for v in candidates:
        neighbours = graph[v] & alive
        if neighbours.bit_count() > bound:
            continue
        next_graph = list(graph)
        for u in candidates:
            if neighbours & (1 << u):
                next_graph[u] = (
                    next_graph[u] | (neighbours & ~(1 << u))
                ) & ~(1 << v)
        next_graph[v] = 0
        tail = elimination_order(
            alive & ~(1 << v), tuple(next_graph), bound
        )
        if tail is not None:
            return (v,) + tail
    return None


def is_clique(vertices: tuple[int, ...]) -> bool:
    return all(adj[a] & (1 << b) for a, b in combinations(vertices, 2))


if __name__ == "__main__":
    k7 = any(is_clique(vertices) for vertices in combinations(range(N), 7))
    k6 = any(is_clique(vertices) for vertices in combinations(range(N), 6))
    width5 = elimination_order((1 << N) - 1, tuple(adj), 5)
    width6 = elimination_order((1 << N) - 1, tuple(adj), 6)
    print(f"n={N} clauses={len(EDGES)} K7_subgraph={k7} K6_subgraph={k6}")
    print(f"width5_order_exists={width5 is not None} width6_order={width6}")
    print(f"exhaustive_states={elimination_order.cache_info().currsize}")
    assert not k7 and k6 and width5 is None and width6 is not None
    print("exact_primal_treewidth=6 PASS; K7_subgraph_claim=false")
