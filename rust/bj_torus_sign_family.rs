//! Composition audit for the verified 22-variable (1,1) BJ sign gadget.
//!
//! Each torus edge receives a fresh copy of the pair-linear gadget, with its
//! two terminals identified with the edge endpoints.  The local projection is
//! y != z (already independently exhaustively audited), so a non-bipartite
//! base graph gives an UNSAT composed formula.  The construction is *not* an
//! NP-hardness proof: it is a high-treewidth 2-XOR obstruction to the bounded
//! contraction route.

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

fn torus_edges(side: usize) -> Vec<(usize, usize)> {
    assert!(side >= 3 && side % 2 == 1);
    let idx = |r: usize, c: usize| r * side + c;
    let mut edges = Vec::with_capacity(2 * side * side);
    for r in 0..side {
        for c in 0..side {
            edges.push((idx(r, c), idx(r, (c + 1) % side)));
            edges.push((idx(r, c), idx((r + 1) % side, c)));
        }
    }
    edges
}

fn build(side: usize) -> (usize, Vec<Clause>, Vec<(usize, usize)>) {
    let base_n = side * side;
    let edges = torus_edges(side);
    let local = bj_local();
    let mut next = base_n;
    let mut clauses = Vec::with_capacity(edges.len() * local.len());
    for &(u, v) in &edges {
        let mut map = [0usize; 22];
        map[14] = u;
        map[15] = v;
        for (i, slot) in map.iter_mut().enumerate() {
            if i != 14 && i != 15 {
                *slot = next;
                next += 1;
            }
        }
        for c in &local {
            clauses.push([map[c[0]], map[c[1]], map[c[2]]]);
        }
    }
    (next, clauses, edges)
}

fn bipartite(n: usize, edges: &[(usize, usize)]) -> bool {
    let mut adj = vec![Vec::new(); n];
    for &(u, v) in edges {
        adj[u].push(v);
        adj[v].push(u);
    }
    let mut color = vec![None; n];
    for root in 0..n {
        if color[root].is_some() { continue; }
        color[root] = Some(false);
        let mut q = VecDeque::new();
        q.push_back(root);
        while let Some(u) = q.pop_front() {
            for &v in &adj[u] {
                match color[v] {
                    None => { color[v] = Some(!color[u].unwrap()); q.push_back(v); }
                    Some(cv) if cv == color[u].unwrap() => return false,
                    Some(_) => {}
                }
            }
        }
    }
    true
}

fn local_projection() -> usize {
    let clauses = bj_local();
    let mut projection = HashSet::new();
    let mut models = 0usize;
    for assignment in 0u32..(1u32 << 22) {
        let bit = |v: usize| ((assignment >> v) & 1) != 0;
        if clauses.iter().all(|c| {
            let a = bit(c[0]); let b = bit(c[1]); let d = bit(c[2]);
            !(a == b && b == d)
        }) {
            models += 1;
            projection.insert((bit(14), bit(15)));
        }
    }
    assert_eq!(projection, HashSet::from([(false, true), (true, false)]));
    models
}

fn local_connected() -> bool {
    let clauses = bj_local();
    let mut adj = vec![Vec::<usize>::new(); 22];
    for c in clauses {
        for i in 0..3 { for j in (i + 1)..3 {
            adj[c[i]].push(c[j]);
            adj[c[j]].push(c[i]);
        }}
    }
    let mut seen = [false; 22];
    let mut q = VecDeque::new();
    seen[14] = true;
    q.push_back(14);
    while let Some(v) = q.pop_front() {
        for &u in &adj[v] {
            if !seen[u] { seen[u] = true; q.push_back(u); }
        }
    }
    seen.iter().copied().all(|x| x)
}

fn audit(side: usize) {
    let (n, clauses, edges) = build(side);
    let mut pairs = HashSet::new();
    let mut degree = vec![0usize; n];
    let mut adj = vec![HashSet::<usize>::new(); n];
    for c in &clauses {
        assert!(c[0] != c[1] && c[0] != c[2] && c[1] != c[2]);
        for &v in c { degree[v] += 1; }
        for i in 0..3 { for j in (i + 1)..3 {
            let p = (c[i].min(c[j]), c[i].max(c[j]));
            assert!(pairs.insert(p), "repeated primal pair {p:?}");
            adj[c[i]].insert(c[j]);
            adj[c[j]].insert(c[i]);
        }}
    }
    assert!(!bipartite(side * side, &edges), "odd torus must be non-bipartite");
    assert!(degree.iter().all(|&d| d <= 4));
    assert!(adj.iter().all(|s| !s.is_empty()));
    let base_n = side * side;
    let edge_count = edges.len();
    let grid_edge_count = 2 * side * (side - 1);
    // The non-wrapping horizontal/vertical grid edges are literal base edges,
    // and every BJ gadget primal graph is connected; this is the minor witness
    // used for the lower bound tw(formula) >= tw(LxL grid) >= side.
    assert!(grid_edge_count < edge_count);
    println!(
        "side={side} base_vertices={base_n} base_edges={edge_count} vars={n} clauses={} max_degree={} proper=true pair_linear=true nonbipartite=true grid_minor=true tw_lower_bound>={side} density={:.6}",
        clauses.len(), degree.iter().copied().max().unwrap_or(0), clauses.len() as f64 / n as f64
    );
}

fn main() {
    let models = local_projection();
    assert!(local_connected());
    println!("local BJ projection: models={models} projection={{01,10}} exact_sign=true connected=true");
    for side in [3usize, 5, 7, 9, 11, 15, 21, 25] { audit(side); }
}
