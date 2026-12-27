//! Exact primal-graph degeneracy gate for Target 3.
//!
//! This is deliberately a lower-bound instrument, not a treewidth estimator:
//! degeneracy <= treewidth, so a degeneracy value above an exact-contraction
//! budget is a sound reason to return `UnsupportedWidth`.  The implementation
//! uses a stale-entry binary heap and reports the honest O((n+m) log n) class;
//! it does not claim the stronger linear-time bound proposed in Fable §364.

use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashSet};

fn primal_adjacency(n: usize, clauses: &[[usize; 3]]) -> Vec<HashSet<usize>> {
    let mut graph = vec![HashSet::new(); n];
    for clause in clauses {
        assert!(clause[0] < n && clause[1] < n && clause[2] < n);
        assert!(clause[0] != clause[1] && clause[0] != clause[2] && clause[1] != clause[2]);
        for i in 0..3 {
            for j in (i + 1)..3 {
                graph[clause[i]].insert(clause[j]);
                graph[clause[j]].insert(clause[i]);
            }
        }
    }
    graph
}

fn degeneracy(n: usize, clauses: &[[usize; 3]]) -> usize {
    let mut graph = primal_adjacency(n, clauses);
    let mut heap = BinaryHeap::new();
    for (v, nbrs) in graph.iter().enumerate() {
        heap.push(Reverse((nbrs.len(), v)));
    }
    let mut removed = vec![false; n];
    let mut answer = 0usize;
    for _ in 0..n {
        let (degree, v) = loop {
            let Some(Reverse((degree, v))) = heap.pop() else { break (0, 0) };
            if !removed[v] && degree == graph[v].len() { break (degree, v); }
        };
        if removed[v] { continue; }
        answer = answer.max(degree);
        removed[v] = true;
        let neighbours: Vec<usize> = graph[v].iter().copied().filter(|u| !removed[*u]).collect();
        for u in neighbours {
            graph[u].remove(&v);
            heap.push(Reverse((graph[u].len(), u)));
        }
        graph[v].clear();
    }
    answer
}

fn degeneracy_naive(n: usize, clauses: &[[usize; 3]]) -> usize {
    let mut graph = primal_adjacency(n, clauses);
    let mut answer = 0usize;
    for _ in 0..n {
        let Some(v) = (0..n).filter(|v| !graph[*v].is_empty() || graph.iter().any(|g| g.contains(v)))
            .min_by_key(|v| graph[*v].len()) else { break };
        answer = answer.max(graph[v].len());
        let neighbours: Vec<usize> = graph[v].iter().copied().collect();
        graph[v].clear();
        for u in neighbours { graph[u].remove(&v); }
    }
    answer
}

fn main() {
    let fano = [[0,1,2],[0,3,4],[0,5,6],[1,3,5],[1,4,6],[2,3,6],[2,4,5]];
    let fano_minus_one = [[0,1,2],[0,3,4],[0,5,6],[1,3,5],[1,4,6],[2,3,6]];
    let ag23 = [
        [0,1,2],[3,4,5],[6,7,8],[0,3,6],[1,4,7],[2,5,8],
        [0,4,8],[1,5,6],[2,3,7],[0,5,7],[1,3,8],[2,4,6],
    ];
    let mut wide = Vec::new();
    for i in 1..14 { for j in (i + 1)..14 { wide.push([0, i, j]); } }
    assert_eq!(degeneracy(7, &fano), 6);
    assert_eq!(degeneracy(7, &fano_minus_one), 4);
    assert_eq!(degeneracy(9, &ag23), 8);
    assert_eq!(degeneracy(14, &wide), 13);
    let mut seed = 0x5EED_1234_5678_9ABCu64;
    for _trial in 0..64 {
        seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
        let n = 5 + (seed % 6) as usize;
        let m = 1 + ((seed >> 8) % 20) as usize;
        let mut clauses = Vec::with_capacity(m);
        for _ in 0..m {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            let a = (seed % n as u64) as usize;
            let mut b = ((seed >> 8) % n as u64) as usize;
            while b == a { b = (b + 1) % n; }
            let mut c = ((seed >> 16) % n as u64) as usize;
            while c == a || c == b { c = (c + 1) % n; }
            clauses.push([a, b, c]);
        }
        assert_eq!(degeneracy(n, &clauses), degeneracy_naive(n, &clauses));
    }
    println!("degeneracy gate anchors: Fano=6 Fano-minus-one=4 AG23=8 wide-control=13");
    println!("degeneracy heap cross-checks: 64 deterministic clause systems matched naive elimination");
    println!("gate semantics: d > budget is a lower-bound certificate, not an UNSAT verdict");
}
