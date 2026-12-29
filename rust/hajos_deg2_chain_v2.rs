//! Tests the degree-2-root route in the Fano-donor chain.
//! The first Hajós merge creates one degree-2 vertex and one degree-4 vertex.
//! Identifying a degree-2 host vertex with a degree-3 Fano vertex gives degree
//! 3, potentially keeping the degree profile from accumulating irregularity.

use std::collections::BTreeSet;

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
const HOST13: [Edge; 13] = [
    [0, 3, 4],
    [0, 5, 6],
    [1, 3, 5],
    [1, 4, 6],
    [2, 3, 6],
    [2, 4, 5],
    [0, 9, 10],
    [0, 11, 12],
    [7, 9, 11],
    [7, 10, 12],
    [8, 9, 12],
    [8, 10, 11],
    [2, 7, 8],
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

fn proper(edges: &[Edge], mask: usize, skip: Option<usize>) -> bool {
    edges.iter().enumerate().all(|(j, e)| {
        if skip == Some(j) {
            return true;
        }
        let a = (mask >> e[0]) & 1;
        let b = (mask >> e[1]) & 1;
        let c = (mask >> e[2]) & 1;
        !(a == b && b == c)
    })
}

fn sat(edges: &[Edge], n: usize, skip: Option<usize>) -> bool {
    (0..(1usize << n)).any(|m| proper(edges, m, skip))
}

fn critical(edges: &[Edge], n: usize) -> bool {
    !sat(edges, n, None) && (0..edges.len()).all(|j| sat(edges, n, Some(j)))
}

fn merge(
    host: &[Edge],
    n: usize,
    ehi: usize,
    ui: usize,
    edi: usize,
    vi: usize,
    omit: usize,
) -> Vec<Edge> {
    let u = host[ehi][ui];
    let v = FANO[edi][vi] + n;
    let ha = host[ehi]
        .into_iter()
        .filter(|&x| x != u)
        .collect::<Vec<_>>();
    let db = FANO[edi]
        .into_iter()
        .map(|x| x + n)
        .filter(|&x| x != v)
        .collect::<Vec<_>>();
    let pool = [ha[0], ha[1], db[0], db[1]];
    let new = pool
        .into_iter()
        .enumerate()
        .filter(|(j, _)| *j != omit)
        .map(|(_, x)| x)
        .collect::<Vec<_>>();
    let map = |x| if x == v { u } else { x };
    let mut result = host
        .iter()
        .enumerate()
        .filter(|(j, _)| *j != ehi)
        .map(|(_, e)| *e)
        .collect::<Vec<_>>();
    result.extend(
        FANO.iter()
            .enumerate()
            .filter(|(j, _)| *j != edi)
            .map(|(_, e)| {
                let mut t = [map(e[0] + n), map(e[1] + n), map(e[2] + n)];
                t.sort_unstable();
                t
            }),
    );
    let mut t = [map(new[0]), map(new[1]), map(new[2])];
    t.sort_unstable();
    result.push(t);
    result
}

fn hist(degree: &[usize]) -> [usize; 5] {
    let mut h = [0; 5];
    for &d in degree {
        if d < 5 {
            h[d] += 1;
        }
    }
    h
}

fn compact(edges: &[Edge]) -> Vec<Edge> {
    let mut used = edges
        .iter()
        .flat_map(|e| e.iter().copied())
        .collect::<Vec<_>>();
    used.sort_unstable();
    used.dedup();
    edges
        .iter()
        .map(|e| {
            let mut t = [
                used.binary_search(&e[0]).unwrap(),
                used.binary_search(&e[1]).unwrap(),
                used.binary_search(&e[2]).unwrap(),
            ];
            t.sort_unstable();
            t
        })
        .collect()
}

fn third_step(host: &[Edge]) {
    let host = compact(host);
    let n = host.iter().flatten().copied().max().unwrap() + 1;
    assert_eq!(n, 19);
    assert!(class_ok(&host, n));
    let d = degrees(&host, n);
    assert_eq!(hist(&d), [0, 0, 1, 17, 1]);
    println!(
        "host19 compact: n={n} m={} degree_hist={:?}",
        host.len(),
        hist(&d)
    );
    let mut tested = 0;
    for ehi in 0..host.len() {
        for ui in 0..3 {
            if d[host[ehi][ui]] != 2 {
                continue;
            }
            for edi in 0..FANO.len() {
                for vi in 0..3 {
                    for omit in [2, 3] {
                        tested += 1;
                        let m = merge(&host, n, ehi, ui, edi, vi, omit);
                        if !class_ok(&m, n + 7) {
                            continue;
                        }
                        if critical(&m, n + 7) {
                            let support = degrees(&m, n + 7).into_iter().filter(|&x| x > 0).count();
                            println!("third_step: tested={tested} host_edge={ehi} host_pos={ui} donor_edge={edi} donor_pos={vi} omit={omit} support={support} m={} degree_hist={:?} critical=true",m.len(),hist(&degrees(&m,n+7)));
                            assert_eq!(support, 25);
                            assert_eq!(hist(&degrees(&compact(&m), 25)), [0, 0, 1, 23, 1]);
                            println!("third_step_edges_compact={:?}", compact(&m));
                            return;
                        }
                    }
                }
            }
        }
    }
    println!("third_step: tested={tested} no critical merge found");
}

fn main() {
    assert!(class_ok(&HOST13, 13));
    assert!(critical(&HOST13, 13));
    let d = degrees(&HOST13, 13);
    println!(
        "host13: m={} degree_hist={:?} critical=true",
        HOST13.len(),
        hist(&d)
    );
    let mut tested = 0;
    let mut valid = 0;
    let mut critical_count = 0;
    for ehi in 0..HOST13.len() {
        for ui in 0..3 {
            if d[HOST13[ehi][ui]] != 2 {
                continue;
            }
            for edi in 0..FANO.len() {
                for vi in 0..3 {
                    for omit in [2, 3] {
                        tested += 1;
                        let m = merge(&HOST13, 13, ehi, ui, edi, vi, omit);
                        if !class_ok(&m, 20) {
                            continue;
                        }
                        valid += 1;
                        if critical(&m, 20) {
                            critical_count += 1;
                            println!("degree2_donor_omission: tested={tested} class_valid={valid} critical={critical_count}");
                            println!("first_valid_degree2_merge: host_edge={ehi} host_pos={ui} donor_edge={edi} donor_pos={vi} omit={omit} n_support={} m={} degree_hist={:?} critical=true",degrees(&m,20).iter().filter(|&&x|x>0).count(),m.len(),hist(&degrees(&m,20)));
                            println!("edges={m:?}");
                            assert_eq!(degrees(&m, 20).iter().filter(|&&x| x > 0).count(), 19);
                            third_step(&m);
                            return;
                        }
                    }
                }
            }
        }
    }
    println!(
        "degree2_donor_omission: tested={tested} class_valid={valid} critical={critical_count}"
    );
}
