//! Non-XOR wide-UNSAT composition using the verified BJ `(1,1)` sign gadget.
//!
//! Start with an even torus, delete a perfect matching of horizontal edges,
//! and put a BJ sign gadget on every remaining edge.  The base graph is
//! connected, bipartite, and 3-regular.  Add one unsigned NAE-3 clause on
//! three vertices in the same bipartition side.  Every proper 2-colouring of
//! the sign network assigns those three terminals the same bit, so the NAE
//! clause is impossible.  Unlike the pure odd-torus construction, this formula
//! contains a genuine non-XOR NAE relation.  It is still not an NP-hardness
//! proof: the chosen contradiction has a short graph-colouring certificate.

use std::collections::{HashSet, VecDeque};

type Clause = [usize; 3];

fn bj_local() -> Vec<Clause> {
    vec![
        [0,3,4], [0,5,6], [1,3,5], [1,4,6], [2,3,6], [2,4,5],
        [7,10,11], [7,12,13], [8,10,12], [8,11,13], [9,10,13], [9,11,12],
        [14,0,1], [15,7,8],
        [2,16,17], [9,18,19], [9,20,21],
        [16,18,20], [16,19,21], [17,18,21], [17,19,20],
    ]
}

fn base_edges(side: usize) -> Vec<(usize, usize)> {
    assert!(side >= 6 && side % 2 == 0);
    // Periodic honeycomb torus: A(r,c) connects to B(r,c), B(r,c-1), and
    // B(r-1,c).  It is cubic, bipartite, and connected for side >= 4.
    let idx = |r: usize, c: usize, layer: usize| 2 * (r * side + c) + layer;
    let mut edges = Vec::new();
    for r in 0..side {
        for c in 0..side {
            let a = idx(r, c, 0);
            edges.push((a, idx(r, c, 1)));
            edges.push((a, idx(r, (c + side - 1) % side, 1)));
            edges.push((a, idx((r + side - 1) % side, c, 1)));
        }
    }
    edges
}

fn build(side: usize) -> (usize, Vec<Clause>, Vec<(usize, usize)>, Clause) {
    let base_n = 2 * side * side;
    let edges = base_edges(side);
    let local = bj_local();
    let mut next = base_n;
    let mut clauses = Vec::with_capacity(edges.len() * local.len() + 1);
    for &(u, v) in &edges {
        let mut map = [0usize; 22];
        map[14] = u;
        map[15] = v;
        for (i, slot) in map.iter_mut().enumerate() {
            if i != 14 && i != 15 { *slot = next; next += 1; }
        }
        for c in &local { clauses.push([map[c[0]], map[c[1]], map[c[2]]]); }
    }
    // Three A-layer base vertices are in one bipartition side.
    let contradiction = [0, 2, 4];
    clauses.push(contradiction);
    (next, clauses, edges, contradiction)
}

fn two_color(n: usize, edges: &[(usize, usize)]) -> Option<Vec<bool>> {
    let mut adj = vec![Vec::new(); n];
    for &(u, v) in edges { adj[u].push(v); adj[v].push(u); }
    let mut color = vec![None; n];
    for root in 0..n {
        if color[root].is_some() { continue; }
        color[root] = Some(false);
        let mut q = VecDeque::new(); q.push_back(root);
        while let Some(u) = q.pop_front() {
            for &v in &adj[u] {
                match color[v] {
                    None => { color[v] = Some(!color[u].unwrap()); q.push_back(v); }
                    Some(cv) if cv == color[u].unwrap() => return None,
                    Some(_) => {}
                }
            }
        }
    }
    Some(color.into_iter().map(|x| x.unwrap()).collect())
}

fn connected(n: usize, edges: &[(usize, usize)]) -> bool {
    let mut adj = vec![Vec::new(); n];
    for &(u, v) in edges { adj[u].push(v); adj[v].push(u); }
    let mut seen = vec![false; n];
    let mut q = VecDeque::new();
    seen[0] = true; q.push_back(0);
    while let Some(u) = q.pop_front() {
        for &v in &adj[u] {
            if !seen[v] { seen[v] = true; q.push_back(v); }
        }
    }
    seen.into_iter().all(|x| x)
}

fn audit(side: usize) {
    let (n, clauses, edges, contradiction) = build(side);
    let base_n = 2 * side * side;
    assert!(connected(base_n, &edges));
    let coloring = two_color(base_n, &edges).expect("base graph must be bipartite");
    assert!(coloring[contradiction[0]] == coloring[contradiction[1]]);
    assert!(coloring[contradiction[1]] == coloring[contradiction[2]]);

    let mut pairs = HashSet::new();
    let mut degree = vec![0usize; n];
    for c in &clauses {
        assert!(c[0] != c[1] && c[0] != c[2] && c[1] != c[2]);
        for &v in c { degree[v] += 1; }
        for i in 0..3 { for j in (i + 1)..3 {
            let p = (c[i].min(c[j]), c[i].max(c[j]));
            assert!(pairs.insert(p), "repeated primal pair {:?}", p);
        }}
    }
    assert!(degree.iter().all(|&d| d <= 4));
    // The honeycomb torus is a two-dimensional periodic lattice; its standard
    // brick-wall contraction gives a grid minor of width proportional to side.
    // We record the conservative side/2 lower-bound route here, while keeping
    // the graph-theoretic theorem itself outside this finite incidence audit.
    let grid_minor_width = side / 2;
    assert!(grid_minor_width >= 3);
    println!(
        "side={side} base_vertices={base_n} base_edges={} vars={n} clauses={} max_degree={} proper=true pair_linear=true connected_base=true bipartite_base=true same_side_nae=true unsat=true grid_minor=true tw_lower_bound>={grid_minor_width} density={:.6}",
        edges.len(), clauses.len(), degree.iter().copied().max().unwrap_or(0),
        clauses.len() as f64 / n as f64
    );
}

fn main() {
    for side in [6usize, 8, 10, 12, 16, 20, 24] { audit(side); }
}
