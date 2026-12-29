//! An exact, STRICT-CLASS 1-WL counterexample at n=14.
//!
//! UNSAT: two disjoint Fano planes. SAT: the cyclic triple system
//! {i,i+1,i+3} on Z/14Z. Both are proper-linear, 3-regular, and have
//! n=m=14. Exact colour refinement uses one shared dictionary for both
//! incidence graphs: no hash collisions or graph-specific colour labels.

use std::collections::{BTreeMap, BTreeSet};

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

fn two_fanos() -> Vec<Edge> {
    FANO.iter()
        .copied()
        .chain(FANO.iter().map(|e| [e[0] + 7, e[1] + 7, e[2] + 7]))
        .collect()
}

fn cyclic14() -> Vec<Edge> {
    (0..14)
        .map(|i| {
            let mut e = [i, (i + 1) % 14, (i + 3) % 14];
            e.sort_unstable();
            e
        })
        .collect()
}

fn audit(edges: &[Edge]) -> (usize, bool, bool, usize) {
    let mut degree = [0usize; 14];
    let mut seen_edges = BTreeSet::new();
    let mut seen_pairs = BTreeSet::new();
    let mut proper_linear = true;
    for &e in edges {
        proper_linear &= e[0] < 14 && e[1] < 14 && e[2] < 14;
        proper_linear &= e[0] != e[1] && e[0] != e[2] && e[1] != e[2];
        let mut sorted = e;
        sorted.sort_unstable();
        proper_linear &= seen_edges.insert(sorted);
        for v in e {
            degree[v] += 1;
        }
        for pair in [
            (sorted[0], sorted[1]),
            (sorted[0], sorted[2]),
            (sorted[1], sorted[2]),
        ] {
            proper_linear &= seen_pairs.insert(pair);
        }
    }
    let solutions = (0..(1usize << 14))
        .filter(|&mask| {
            edges.iter().all(|e| {
                let a = (mask >> e[0]) & 1;
                let b = (mask >> e[1]) & 1;
                let c = (mask >> e[2]) & 1;
                !(a == b && b == c)
            })
        })
        .count();
    (
        degree.into_iter().max().unwrap_or(0),
        proper_linear,
        degree.into_iter().all(|d| d == 3),
        solutions,
    )
}

fn incidence(edges: &[Edge]) -> Vec<Vec<usize>> {
    let mut nbr = vec![Vec::new(); 14 + edges.len()];
    for (j, e) in edges.iter().enumerate() {
        for &v in e {
            nbr[v].push(14 + j);
            nbr[14 + j].push(v);
        }
    }
    nbr
}

fn hist(colors: &[usize]) -> BTreeMap<usize, usize> {
    let mut out = BTreeMap::new();
    for &c in colors {
        *out.entry(c).or_insert(0) += 1;
    }
    out
}

fn wl1_equal(a: &[Edge], b: &[Edge]) -> bool {
    let graphs = [incidence(a), incidence(b)];
    let mut colors = [Vec::new(), Vec::new()];
    for i in 0..2 {
        colors[i] = (0..graphs[i].len())
            .map(|v| if v < 14 { 0 } else { 1 })
            .collect();
    }
    for round in 0..=60 {
        if hist(&colors[0]) != hist(&colors[1]) {
            println!("wl1_round={round} hist_equal=false");
            return false;
        }
        let mut sigs = BTreeSet::new();
        let mut per_graph = [Vec::new(), Vec::new()];
        for i in 0..2 {
            for v in 0..graphs[i].len() {
                let mut adjacent = graphs[i][v]
                    .iter()
                    .map(|&u| colors[i][u])
                    .collect::<Vec<_>>();
                adjacent.sort_unstable();
                let sig = (colors[i][v], adjacent);
                sigs.insert(sig.clone());
                per_graph[i].push(sig);
            }
        }
        let dictionary = sigs
            .into_iter()
            .enumerate()
            .map(|(id, sig)| (sig, id))
            .collect::<BTreeMap<_, _>>();
        let next = [
            per_graph[0]
                .iter()
                .map(|sig| dictionary[sig])
                .collect::<Vec<_>>(),
            per_graph[1]
                .iter()
                .map(|sig| dictionary[sig])
                .collect::<Vec<_>>(),
        ];
        if next == colors {
            println!("wl1_stable_round={round} hist_equal=true");
            return true;
        }
        colors = next;
    }
    panic!("refinement did not stabilize within 60 rounds");
}

fn main() {
    let unsat = two_fanos();
    let sat = cyclic14();
    let au = audit(&unsat);
    let asat = audit(&sat);
    println!(
        "two_fanos: n=14 m={} max_degree={} proper_linear={} three_regular={} solutions={}",
        unsat.len(),
        au.0,
        au.1,
        au.2,
        au.3
    );
    println!(
        "cyclic14: n=14 m={} max_degree={} proper_linear={} three_regular={} solutions={}",
        sat.len(),
        asat.0,
        asat.1,
        asat.2,
        asat.3
    );
    let equal = wl1_equal(&unsat, &sat);
    println!(
        "strict_class_pair=true wl1_equal={equal} verdicts_differ={}",
        au.3 == 0 && asat.3 > 0
    );
    assert!(au.1 && au.2 && au.0 == 3 && au.3 == 0);
    assert!(asat.1 && asat.2 && asat.0 == 3 && asat.3 == 72);
    assert!(3 * unsat.len() <= 4 * 14 && 3 * sat.len() <= 4 * 14);
    assert!(equal);
}
