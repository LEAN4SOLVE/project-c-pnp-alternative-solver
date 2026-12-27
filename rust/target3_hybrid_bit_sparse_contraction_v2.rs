//! Target-3 exact decision contraction with dense 1-bit and sparse support factors.
//! Credit: Jonathan Patrick Winslow.
//!
//! This is an audited v2 of the ASI BL sketch.  It sorts every factor scope,
//! constructs the NAE truth table from the actual clause order, handles empty
//! residual factors explicitly, and anchors every small benchmark against
//! exhaustive Boolean enumeration.

use std::collections::BTreeSet;
use std::time::Instant;

#[derive(Clone, Debug)]
enum BoolFactor {
    Dense { scope: Vec<usize>, bits: Vec<u64> },
    Sparse { scope: Vec<usize>, support: Vec<u64> },
}

impl BoolFactor {
    fn scope(&self) -> &[usize] {
        match self {
            Self::Dense { scope, .. } | Self::Sparse { scope, .. } => scope,
        }
    }

    fn byte_size(&self) -> usize {
        match self {
            Self::Dense { bits, .. } => bits.len() * 8,
            Self::Sparse { support, .. } => support.len() * 8,
        }
    }

    fn eval_union(&self, union_assignment: u64, positions: &[usize]) -> bool {
        let mut local = 0u64;
        for (i, &position) in positions.iter().enumerate() {
            if ((union_assignment >> position) & 1) != 0 {
                local |= 1u64 << i;
            }
        }
        match self {
            Self::Dense { bits, .. } => {
                ((bits[(local >> 6) as usize] >> (local & 63)) & 1) != 0
            }
            Self::Sparse { support, .. } => support.binary_search(&local).is_ok(),
        }
    }

    fn nae3(clause: [usize; 3]) -> Self {
        let mut scope = clause.to_vec();
        scope.sort_unstable();
        let mut bits = vec![0u64];
        for local in 0u64..8 {
            let value = |variable: usize| {
                let position = scope.iter().position(|&x| x == variable).unwrap();
                ((local >> position) & 1) != 0
            };
            let a = value(clause[0]);
            let b = value(clause[1]);
            let c = value(clause[2]);
            if !(a == b && b == c) {
                bits[0] |= 1u64 << local;
            }
        }
        Self::Dense { scope, bits }
    }
}

#[derive(Default, Debug)]
struct Stats {
    projected_assignments: u64,
    peak_bytes: usize,
    max_width: usize,
    dense_buckets: usize,
    sparse_buckets: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SolveError {
    /// The exact table backend was deliberately not asked to allocate a table
    /// wider than this.  This is an explicit fallback signal, never UNSAT.
    WidthLimit { width: usize, limit: usize },
}

const EXACT_WIDTH_LIMIT: usize = 20;

fn decide_exact(n: usize, clauses: &[[usize; 3]]) -> (Result<bool, SolveError>, Stats) {
    let mut factors: Vec<BoolFactor> = clauses.iter().copied().map(BoolFactor::nae3).collect();
    let mut eliminated = vec![false; n];
    let mut stats = Stats::default();

    for _ in 0..n {
        let mut best: Option<(usize, usize)> = None;
        for v in 0..n {
            if eliminated[v] { continue; }
            let mut neighbours = BTreeSet::new();
            for factor in &factors {
                if factor.scope().contains(&v) {
                    for &u in factor.scope() {
                        if u != v { neighbours.insert(u); }
                    }
                }
            }
            let candidate = (neighbours.len(), v);
            if best.is_none_or(|(degree, old_v)| candidate < (degree, old_v)) {
                best = Some(candidate);
            }
        }
        let Some((_, v)) = best else { break };
        eliminated[v] = true;

        let mut bucket = Vec::new();
        let mut rest = Vec::new();
        for factor in factors.drain(..) {
            if factor.scope().contains(&v) { bucket.push(factor); } else { rest.push(factor); }
        }
        factors = rest;
        if bucket.is_empty() { continue; }

        let mut union = BTreeSet::new();
        for factor in &bucket {
            for &u in factor.scope() {
                if u != v { union.insert(u); }
            }
        }
        let union_scope: Vec<usize> = union.into_iter().collect();
        let width = union_scope.len();
        stats.max_width = stats.max_width.max(width);
        if width > EXACT_WIDTH_LIMIT {
            return (Err(SolveError::WidthLimit { width, limit: EXACT_WIDTH_LIMIT }), stats);
        }
        let out_count = 1u64 << width;
        let full_scope: Vec<usize> = union_scope.iter().copied().chain([v]).collect();
        let positions: Vec<Vec<usize>> = bucket.iter().map(|factor| {
            factor.scope().iter().map(|u| full_scope.iter().position(|x| x == u).unwrap()).collect()
        }).collect();

        let mut support = Vec::new();
        for out_assignment in 0..out_count {
            stats.projected_assignments += 1;
            let sat = [false, true].iter().copied().any(|value| {
                let assignment = out_assignment | ((value as u64) << width);
                bucket.iter().enumerate().all(|(i, factor)| factor.eval_union(assignment, &positions[i]))
            });
            if sat { support.push(out_assignment); }
        }
        if support.is_empty() { return (Ok(false), stats); }

        let next = if width <= 12 {
            stats.dense_buckets += 1;
            let mut bits = vec![0u64; ((out_count + 63) / 64) as usize];
            for x in support { bits[(x >> 6) as usize] |= 1u64 << (x & 63); }
            BoolFactor::Dense { scope: union_scope, bits }
        } else {
            stats.sparse_buckets += 1;
            BoolFactor::Sparse { scope: union_scope, support }
        };
        factors.push(next);
        let bytes: usize = factors.iter().map(BoolFactor::byte_size).sum();
        stats.peak_bytes = stats.peak_bytes.max(bytes);
    }
    (Ok(true), stats)
}

fn brute(n: usize, clauses: &[[usize; 3]]) -> bool {
    (0u64..(1u64 << n)).any(|assignment| {
        clauses.iter().all(|c| {
            let a = (assignment >> c[0]) & 1;
            let b = (assignment >> c[1]) & 1;
            let d = (assignment >> c[2]) & 1;
            !(a == b && b == d)
        })
    })
}

fn check(name: &str, n: usize, clauses: &[[usize; 3]]) {
    let started = Instant::now();
    let (sat, stats) = decide_exact(n, clauses);
    let expected = brute(n, clauses);
    assert_eq!(sat, Ok(expected), "ground-truth mismatch for {name}");
    println!("{name}: n={n} result={sat:?} expected={expected} stats={stats:?} elapsed_us={}", started.elapsed().as_micros());
}

fn next_u64(state: &mut u64) -> u64 {
    *state = state.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
    *state
}

fn random_anchor_suite() {
    // Deterministic, dependency-free cross-checks.  The brute-force oracle is
    // independent of the factor evaluator and covers clause-order permutations.
    let mut seed = 0xC0DE_CAFE_1234_5678u64;
    for trial in 0..32 {
        let n = 8 + (next_u64(&mut seed) % 3) as usize;
        let m = 1 + (next_u64(&mut seed) % 20) as usize;
        let mut clauses = Vec::with_capacity(m);
        for _ in 0..m {
            let a = (next_u64(&mut seed) % n as u64) as usize;
            let mut b = (next_u64(&mut seed) % n as u64) as usize;
            while b == a { b = (b + 1) % n; }
            let mut c = (next_u64(&mut seed) % n as u64) as usize;
            while c == a || c == b { c = (c + 1) % n; }
            clauses.push([c, a, b]);
        }
        check(&format!("random-anchor-{trial}"), n, &clauses);
    }
}

fn main() {
    let fano = [[0,1,2],[0,3,4],[0,5,6],[1,3,5],[1,4,6],[2,3,6],[2,4,5]];
    let fano_minus_one = [[0,1,2],[0,3,4],[0,5,6],[1,3,5],[1,4,6],[2,3,6]];
    let ag23 = [
        [0,1,2],[3,4,5],[6,7,8],[0,3,6],[1,4,7],[2,5,8],
        [0,4,8],[1,5,6],[2,3,7],[0,5,7],[1,3,8],[2,4,6],
    ];
    println!("=== Target 3 hybrid exact decision solver v2 ===");
    check("Fano", 7, &fano);
    check("Fano-minus-one", 7, &fano_minus_one);
    check("AG(2,3)", 9, &ag23);
    random_anchor_suite();

    // A deliberately wide satisfiable control.  The clauses [0,i,j] for
    // 1 <= i < j <= 13 make the primal graph on {1,...,13} a clique, so the
    // first nontrivial bucket has width > 12 and exercises the sparse-support
    // representation rather than the dense 1-bit table path.
    let mut wide_control = Vec::new();
    for i in 1..14 {
        for j in (i + 1)..14 {
            wide_control.push([0, i, j]);
        }
    }
    check("wide-sparse-control", 14, &wide_control);

    // The width guard must never turn an unsupported width into UNSAT.
    let mut too_wide = Vec::new();
    for i in 1..23 {
        for j in (i + 1)..23 {
            too_wide.push([0, i, j]);
        }
    }
    let (result, stats) = decide_exact(23, &too_wide);
    assert!(matches!(result, Err(SolveError::WidthLimit { .. })));
    println!("width-guard: result={result:?} stats={stats:?}");
}
