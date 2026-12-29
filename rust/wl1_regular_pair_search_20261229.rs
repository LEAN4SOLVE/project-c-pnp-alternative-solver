//! Deterministic-seed search for opposite-verdict, 3-regular, 3-uniform,
//! pair-linear systems below the known n=14 strict-class 1-WL pair.
//! A null result is a sample report, NOT a minimality certificate.

type Edge = [usize; 3];

fn next(seed: &mut u64) -> u64 {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    *seed
}

fn candidate(n: usize, seed: &mut u64) -> Option<Vec<Edge>> {
    let mut stubs = Vec::with_capacity(3 * n);
    for v in 0..n {
        stubs.extend([v, v, v]);
    }
    for i in (1..stubs.len()).rev() {
        let j = (next(seed) as usize) % (i + 1);
        stubs.swap(i, j);
    }
    let mut pair_seen = vec![false; n * n];
    let mut edges = Vec::with_capacity(n);
    for t in stubs.chunks_exact(3) {
        let mut e = [t[0], t[1], t[2]];
        e.sort_unstable();
        if e[0] == e[1] || e[1] == e[2] {
            return None;
        }
        for (a, b) in [(e[0], e[1]), (e[0], e[2]), (e[1], e[2])] {
            if pair_seen[a * n + b] {
                return None;
            }
            pair_seen[a * n + b] = true;
        }
        edges.push(e);
    }
    edges.sort_unstable();
    Some(edges)
}

fn count_colourings(edges: &[Edge], n: usize) -> usize {
    (0..(1usize << n))
        .filter(|&mask| {
            edges.iter().all(|e| {
                let a = (mask >> e[0]) & 1;
                let b = (mask >> e[1]) & 1;
                let c = (mask >> e[2]) & 1;
                !(a == b && b == c)
            })
        })
        .count()
}

fn main() {
    let mut seed = 0x2430_4611_2026_1229_u64;
    for n in 7..14 {
        let mut accepted = 0usize;
        let mut sat = None;
        let mut unsat = None;
        for _ in 0..2_000_000 {
            let Some(edges) = candidate(n, &mut seed) else {
                continue;
            };
            accepted += 1;
            if count_colourings(&edges, n) == 0 {
                if unsat.is_none() {
                    unsat = Some(edges);
                }
            } else if sat.is_none() {
                sat = Some(edges);
            }
            if sat.is_some() && unsat.is_some() {
                println!("n={n} accepted={accepted} opposite_pair=true");
                println!("unsat_edges={:?}", unsat.unwrap());
                println!("sat_edges={:?}", sat.unwrap());
                return;
            }
            if accepted >= 100_000 {
                break;
            }
        }
        println!(
            "n={n} accepted={accepted} sat_seen={} unsat_seen={} opposite_pair=false",
            sat.is_some(),
            unsat.is_some()
        );
    }
    println!("no_pair_found_below_14_in_sample=true; minimality_not_established=true");
}
