//! A verifiable width-six primal tree decomposition for the Fano-donor chain.
//! Each merge attaches a four-vertex cross bag and a seven-vertex donor bag.

use std::collections::VecDeque;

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
    for edge in edges {
        for &v in edge {
            d[v] += 1;
        }
    }
    d
}

fn verify(edges: &[Edge], n: usize, bags: &[Vec<usize>], links: &[(usize, usize)]) {
    assert_eq!(links.len() + 1, bags.len());
    assert!(bags.iter().all(|bag| bag.len() <= 7));
    let mut graph = vec![Vec::new(); bags.len()];
    for &(a, b) in links {
        assert!(a < bags.len() && b < bags.len());
        graph[a].push(b);
        graph[b].push(a);
    }
    let mut seen = vec![false; bags.len()];
    let mut q = VecDeque::from([0]);
    seen[0] = true;
    while let Some(a) = q.pop_front() {
        for &b in &graph[a] {
            if !seen[b] {
                seen[b] = true;
                q.push_back(b);
            }
        }
    }
    assert!(seen.into_iter().all(|x| x));
    for edge in edges {
        assert!(bags.iter().any(|bag| edge.iter().all(|v| bag.contains(v))));
    }
    for v in 0..n {
        let starts = bags.iter().position(|bag| bag.contains(&v));
        let start = starts.expect("each vertex must occur in a bag");
        let total = bags.iter().filter(|bag| bag.contains(&v)).count();
        let mut seen = vec![false; bags.len()];
        let mut q = VecDeque::from([start]);
        seen[start] = true;
        let mut reached = 0;
        while let Some(a) = q.pop_front() {
            reached += 1;
            for &b in &graph[a] {
                if bags[b].contains(&v) && !seen[b] {
                    seen[b] = true;
                    q.push_back(b);
                }
            }
        }
        assert_eq!(reached, total, "running-intersection failure at vertex {v}");
    }
}

fn step(
    edges: &mut Vec<Edge>,
    n: usize,
    k: usize,
    bags: &mut Vec<Vec<usize>>,
    links: &mut Vec<(usize, usize)>,
) {
    let d = degrees(edges, n);
    let root = if k == 0 {
        0
    } else {
        let roots = (0..n).filter(|&v| d[v] == 2).collect::<Vec<_>>();
        assert_eq!(roots.len(), 1);
        roots[0]
    };
    let chosen = edges.iter().position(|e| e.contains(&root)).unwrap();
    let old = edges[chosen];
    let freed = old
        .iter()
        .copied()
        .filter(|&v| v != root)
        .collect::<Vec<_>>();
    let host_bag = bags
        .iter()
        .position(|bag| old.iter().all(|v| bag.contains(v)))
        .expect("host edge must have a covering bag");
    let donor = |v: usize| if v == 0 { root } else { n + v - 1 };
    let cross_bag = bags.len();
    bags.push(vec![root, freed[0], freed[1], donor(2)]);
    links.push((host_bag, cross_bag));
    let donor_bag = bags.len();
    bags.push((0..7).map(donor).collect());
    links.push((cross_bag, donor_bag));
    edges.remove(chosen);
    for edge in FANO.iter().skip(1) {
        edges.push([donor(edge[0]), donor(edge[1]), donor(edge[2])]);
    }
    edges.push([freed[0], freed[1], donor(2)]);
}

fn main() {
    let mut edges = FANO.to_vec();
    let mut bags = vec![(0..7).collect::<Vec<_>>()];
    let mut links = Vec::new();
    for k in 0..=64 {
        let n = 7 + 6 * k;
        assert_eq!(edges.len(), n);
        assert_eq!(bags.len(), 1 + 2 * k);
        verify(&edges, n, &bags, &links);
        if k <= 3 || k == 64 {
            println!(
                "k={k} n={n} edges={} bags={} max_bag={} treewidth_upper=6 valid=true",
                edges.len(),
                bags.len(),
                bags.iter().map(Vec::len).max().unwrap()
            );
        }
        if k < 64 {
            step(&mut edges, n, k, &mut bags, &mut links);
        }
    }
    println!("decomposition_scan=65/65 PASS width_le_6=true");
}
