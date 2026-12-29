//! Uniform explicit generator for the Fano-donor critical family.
//!
//! The semantic criticality step is proved in `CodexHajosCriticalityV2.lean`.
//! This executable independently checks each generated edge list for the
//! structural class conditions, connectedness, the unique degree-2 root,
//! and the exact n=m=7+6k recurrence. It deliberately does not infer
//! criticality from a finite sweep.

use std::collections::{BTreeSet, VecDeque};

type Edge = [usize; 3];
const FANO: [Edge; 7] = [
    [0, 1, 2],
    [0, 3, 4],
    [0, 5, 6],
    [1, 3, 5],
    [1, 4, 6],
    [2, 3, 6],
    [2, 4, 5],
];

fn degrees(edges: &[Edge], n: usize) -> Vec<usize> {
    let mut d = vec![0; n];
    for e in edges {
        for &v in e {
            d[v] += 1;
        }
    }
    d
}

fn class_ok(edges: &[Edge], n: usize) -> bool {
    let mut pairs = BTreeSet::new();
    let mut triples = BTreeSet::new();
    for &e in edges {
        let mut t = e;
        t.sort_unstable();
        if t[0] == t[1] || t[1] == t[2] || t[2] >= n || !triples.insert(t) {
            return false;
        }
        for p in [(t[0], t[1]), (t[0], t[2]), (t[1], t[2])] {
            if !pairs.insert(p) {
                return false;
            }
        }
    }
    degrees(edges, n).into_iter().max().unwrap_or(0) <= 4 && 3 * edges.len() <= 4 * n
}

fn connected(edges: &[Edge], n: usize) -> bool {
    let mut adjacent = vec![Vec::new(); n];
    for e in edges {
        for &u in e {
            for &v in e {
                if u != v {
                    adjacent[u].push(v);
                }
            }
        }
    }
    let mut seen = vec![false; n];
    let mut queue = VecDeque::new();
    queue.push_back(0);
    seen[0] = true;
    while let Some(u) = queue.pop_front() {
        for &v in &adjacent[u] {
            if !seen[v] {
                seen[v] = true;
                queue.push_back(v);
            }
        }
    }
    seen.into_iter().all(|x| x)
}

fn step(edges: &[Edge], n: usize, k: usize) -> Vec<Edge> {
    let d = degrees(edges, n);
    let root = if k == 0 {
        0
    } else {
        let roots = d
            .iter()
            .enumerate()
            .filter(|(_, &v)| v == 2)
            .map(|(i, _)| i)
            .collect::<Vec<_>>();
        assert_eq!(roots.len(), 1);
        roots[0]
    };
    let chosen = edges
        .iter()
        .position(|e| e.contains(&root))
        .expect("root has an edge");
    let freed = edges[chosen]
        .iter()
        .copied()
        .filter(|&v| v != root)
        .collect::<Vec<_>>();
    let map = |v: usize| if v == 0 { root } else { n + v - 1 };
    let mut out = edges
        .iter()
        .enumerate()
        .filter(|(i, _)| *i != chosen)
        .map(|(_, e)| *e)
        .collect::<Vec<_>>();
    out.extend(
        FANO.iter()
            .enumerate()
            .filter(|(i, _)| *i != 0)
            .map(|(_, e)| {
                let mut t = [map(e[0]), map(e[1]), map(e[2])];
                t.sort_unstable();
                t
            }),
    );
    let mut replacement = [freed[0], freed[1], map(2)];
    replacement.sort_unstable();
    out.push(replacement);
    out
}

fn main() {
    let mut edges = FANO.to_vec();
    for k in 0..=64 {
        let n = 7 + 6 * k;
        assert_eq!(edges.len(), n);
        assert!(class_ok(&edges, n));
        assert!(connected(&edges, n));
        let d = degrees(&edges, n);
        let n2 = d.iter().filter(|&&v| v == 2).count();
        let n3 = d.iter().filter(|&&v| v == 3).count();
        let n4 = d.iter().filter(|&&v| v == 4).count();
        assert_eq!(2 * n2 + 3 * n3 + 4 * n4, 3 * edges.len());
        if k == 0 {
            assert_eq!((n2, n3, n4), (0, 7, 0));
        } else {
            assert_eq!((n2, n3, n4), (1, n - 2, 1));
        }
        if k <= 3 || k == 64 {
            let maxdeg = d.iter().copied().max().unwrap_or(0);
            println!("k={k} n={n} m={} deg2={n2} deg3={n3} deg4={n4} proper_linear=true maxdeg={maxdeg} density_ok=true connected=true",edges.len());
        }
        if k < 64 {
            edges = step(&edges, n, k);
        }
    }
    println!("structural_scan=65/65 PASS; semantic_criticality=Lean_theorem_not_finite_scan");
}
