//! Exact audit of the corrected `(1,1)` sign gadget from ASI Group BJ.
//! Credit: Jonathan Patrick Winslow.
//!
//! Construction: two punctured-Fano equality cores, one degree-one terminal
//! clause on each core, and the existing split-Fano sign bridge between the
//! two remaining core terminals.  The full 22-variable/21-clause incidence
//! list is checked for properness, pair-linearity, connectedness, occurrence
//! cap four, and exact terminal projection by exhaustive Boolean enumeration.

use std::collections::{HashSet, VecDeque};

type Clause = [usize; 3];

fn nae(a: bool, b: bool, c: bool) -> bool { !(a == b && b == c) }

fn punctured(offset: usize) -> Vec<Clause> {
    let t0 = offset; let t1 = offset + 1; let t2 = offset + 2;
    let p = offset + 3; let q = offset + 4; let r = offset + 5; let s = offset + 6;
    vec![
        [t0, p, q], [t0, r, s], [t1, p, r],
        [t1, q, s], [t2, p, s], [t2, q, r],
    ]
}

fn sign_bridge(y: usize, z: usize, base: usize) -> Vec<Clause> {
    let fano = [[0,1,2],[0,3,4],[0,5,6],[1,3,5],[1,4,6],[2,3,6],[2,4,5]];
    fano.iter().enumerate().map(|(line, c)| {
        let map = |p: usize| if p == 0 { if line == 0 { y } else { z } } else { base + p - 1 };
        [map(c[0]), map(c[1]), map(c[2])]
    }).collect()
}

fn build() -> (usize, Vec<Clause>) {
    let mut clauses = punctured(0);
    clauses.extend(punctured(7));
    // y=14, z=15; a0=0,a1=1; b0=7,b1=8.
    clauses.push([14, 0, 1]);
    clauses.push([15, 7, 8]);
    // a2=2, b2=9; six private bridge variables 16..21.
    clauses.extend(sign_bridge(2, 9, 16));
    (22, clauses)
}

fn main() {
    let (n, clauses) = build();
    assert_eq!(n, 22);
    assert_eq!(clauses.len(), 21);

    let mut pair_set = HashSet::new();
    let mut deg = vec![0usize; n];
    let mut adjacency = vec![Vec::<usize>::new(); n];
    let mut proper = true;
    let mut linear = true;
    for c in &clauses {
        if c[0] == c[1] || c[0] == c[2] || c[1] == c[2] { proper = false; }
        for &v in c { deg[v] += 1; }
        for i in 0..3 { for j in (i+1)..3 {
            let pair = (c[i].min(c[j]), c[i].max(c[j]));
            if !pair_set.insert(pair) { linear = false; }
            adjacency[c[i]].push(c[j]); adjacency[c[j]].push(c[i]);
        }}
    }
    let mut seen = vec![false; n]; let mut q = VecDeque::new(); seen[0] = true; q.push_back(0);
    while let Some(v) = q.pop_front() { for &w in &adjacency[v] { if !seen[w] { seen[w] = true; q.push_back(w); } } }
    let connected = seen.iter().all(|&x| x);
    let max_degree = *deg.iter().max().unwrap_or(&0);

    let mut projections = HashSet::<(bool,bool)>::new();
    let mut models = 0u64;
    for assignment in 0u64..(1u64 << n) {
        let b = |v: usize| ((assignment >> v) & 1) != 0;
        if clauses.iter().all(|c| nae(b(c[0]), b(c[1]), b(c[2]))) {
            models += 1;
            projections.insert((b(14), b(15)));
        }
    }
    let expected: HashSet<(bool,bool)> = [(false,true),(true,false)].iter().copied().collect();
    println!("vars={} clauses={} proper={} linear={} connected={} max_degree={} models={} projection={:?} exact_sign={}",
        n, clauses.len(), proper, linear, connected, max_degree, models, projections,
        projections == expected);
    assert!(proper && linear && connected && max_degree <= 4 && projections == expected);
}
