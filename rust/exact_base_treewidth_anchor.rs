//! Exact small-base treewidth anchor for the BJ torus family.
//!
//! This enumerates every elimination order for n <= 9 and computes fill edges
//! exactly.  It is deliberately a finite anchor; it does not infer an
//! asymptotic treewidth law for the composed formula.

fn popcount(x: u16) -> usize { x.count_ones() as usize }

fn width_for_order(n: usize, initial: &[u16], order: &[usize]) -> usize {
    let mut adj = initial.to_vec();
    let mut remaining = if n == 16 { u16::MAX } else { (1u16 << n) - 1 };
    let mut width = 0usize;
    for &v in order {
        let bit = 1u16 << v;
        let nbrs = adj[v] & (remaining ^ bit);
        width = width.max(popcount(nbrs));
        let mut xs = nbrs;
        while xs != 0 {
            let a = xs.trailing_zeros() as usize;
            xs &= xs - 1;
            let mut ys = xs;
            while ys != 0 {
                let b = ys.trailing_zeros() as usize;
                ys &= ys - 1;
                adj[a] |= 1u16 << b;
                adj[b] |= 1u16 << a;
            }
        }
        remaining &= !bit;
    }
    width
}

fn search(n: usize, initial: &[u16], used: u16, order: &mut Vec<usize>, best: &mut usize) {
    if order.len() == n {
        *best = (*best).min(width_for_order(n, initial, order));
        return;
    }
    for v in 0..n {
        let bit = 1u16 << v;
        if used & bit == 0 {
            order.push(v);
            search(n, initial, used | bit, order, best);
            order.pop();
        }
    }
}

fn graph_from_edges(n: usize, edges: &[(usize, usize)]) -> Vec<u16> {
    let mut adj = vec![0u16; n];
    for &(u, v) in edges {
        adj[u] |= 1u16 << v;
        adj[v] |= 1u16 << u;
    }
    adj
}

fn torus(side: usize) -> Vec<(usize, usize)> {
    let idx = |r: usize, c: usize| r * side + c;
    let mut e = Vec::new();
    let mut seen = std::collections::HashSet::new();
    for r in 0..side { for c in 0..side {
        let u = idx(r, c);
        let h = idx(r, (c + 1) % side);
        let v = idx((r + 1) % side, c);
        let hp = (u.min(h), u.max(h));
        let vp = (u.min(v), u.max(v));
        if seen.insert(hp) { e.push(hp); }
        if seen.insert(vp) { e.push(vp); }
    }}
    e
}

fn exact(n: usize, edges: &[(usize, usize)]) -> usize {
    let adj = graph_from_edges(n, edges);
    let mut best = n;
    search(n, &adj, 0, &mut Vec::new(), &mut best);
    best
}

fn main() {
    let fano = [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(1,6),
        (2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)];
    let ag = {
        let clauses = [[0,1,2],[3,4,5],[6,7,8],[0,3,6],[1,4,7],[2,5,8],
            [0,4,8],[1,5,6],[2,3,7],[0,5,7],[1,3,8],[2,4,6]];
        let mut e = Vec::new();
        for c in clauses { for i in 0..3 { for j in (i+1)..3 { e.push((c[i], c[j])); } } }
        e
    };
    let torus3 = torus(3);
    assert_eq!(exact(7, &fano), 6);
    assert_eq!(exact(9, &ag), 8);
    let tw = exact(9, &torus3);
    println!("exact base anchors: Fano_tw=6 AG23_tw=8 torus3_tw={tw} torus3_edges={}", torus3.len());
    assert_eq!(tw, 5);
}
