//! Fail-closed audit of the §449 / v138 WL pair against the actual class.
//! The class requires proper, pair-linear triples, maximum degree ≤4, and
//! 3m ≤4n. Checking only the last two conditions admitted the SAT twin.

use std::collections::HashSet;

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
const TWIN: [Edge; 7] = [
    [0, 3, 6],
    [1, 5, 6],
    [0, 2, 3],
    [1, 2, 4],
    [0, 4, 5],
    [2, 5, 6],
    [1, 3, 4],
];

#[derive(Debug)]
struct ClassAudit {
    proper: bool,
    pair_linear: bool,
    max_degree: usize,
    density_ok: bool,
    repeated_pairs: Vec<((usize, usize), usize)>,
    solutions: usize,
}

fn audit(edges: &[Edge], n: usize) -> ClassAudit {
    let mut degree = vec![0; n];
    let mut pair_count = vec![vec![0; n]; n];
    let mut distinct_edges = HashSet::new();
    let mut proper = true;
    for &edge in edges {
        let mut t = edge;
        t.sort_unstable();
        proper &= t[0] < t[1] && t[1] < t[2] && t[2] < n && distinct_edges.insert(t);
        for v in edge {
            degree[v] += 1;
        }
        for (a, b) in [(t[0], t[1]), (t[0], t[2]), (t[1], t[2])] {
            pair_count[a][b] += 1;
        }
    }
    let repeated_pairs = (0..n)
        .flat_map(|a| (a + 1..n).map(move |b| (a, b)))
        .filter_map(|(a, b)| (pair_count[a][b] > 1).then_some(((a, b), pair_count[a][b])))
        .collect::<Vec<_>>();
    let solutions = (0..(1usize << n))
        .filter(|&mask| {
            edges.iter().all(|edge| {
                let x = (mask >> edge[0]) & 1;
                let y = (mask >> edge[1]) & 1;
                let z = (mask >> edge[2]) & 1;
                !(x == y && y == z)
            })
        })
        .count();
    ClassAudit {
        proper,
        pair_linear: repeated_pairs.is_empty(),
        max_degree: degree.into_iter().max().unwrap_or(0),
        density_ok: 3 * edges.len() <= 4 * n,
        repeated_pairs,
        solutions,
    }
}

fn main() {
    let fano = audit(&FANO, 7);
    let twin = audit(&TWIN, 7);
    println!("FANO {fano:?}");
    println!("TWIN {twin:?}");
    assert!(fano.proper && fano.pair_linear && fano.max_degree <= 4 && fano.density_ok);
    assert_eq!(fano.solutions, 0);
    assert!(twin.proper && twin.max_degree <= 4 && twin.density_ok);
    assert!(!twin.pair_linear);
    assert!(twin.repeated_pairs.contains(&((0, 3), 2)));
    assert_eq!(twin.solutions, 18);
    println!("strict_target_pair_valid=false");
    println!("cause=twin repeats pair (0,3) in two edges");
}
