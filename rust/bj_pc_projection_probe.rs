//! GF(2) polynomial-calculus projection probe for the concrete 22-variable BJ
//! sign gadget.  It is an anchored experiment: force a forbidden terminal
//! pattern (0,0), and an allowed pattern (0,1), then run the same degree-bounded
//! sparse Macaulay reducer with a finished-basis e0 audit.

use std::collections::HashMap;
use std::time::Instant;

fn xor_rows(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut i = 0; let mut j = 0; let mut out = Vec::with_capacity(a.len() + b.len());
    while i < a.len() || j < b.len() {
        match (a.get(i), b.get(j)) {
            (Some(&x), Some(&y)) if x < y => { out.push(x); i += 1; }
            (Some(&x), Some(&y)) if y < x => { out.push(y); j += 1; }
            (Some(_), Some(_)) => { i += 1; j += 1; }
            (Some(&x), None) => { out.push(x); i += 1; }
            (None, Some(&y)) => { out.push(y); j += 1; }
            (None, None) => {}
        }
    }
    out
}

fn monomials(n: usize, d: usize) -> (Vec<u32>, HashMap<u32, usize>) {
    let mut out = Vec::new();
    fn rec(n: usize, left: usize, start: usize, mask: u32, out: &mut Vec<u32>) {
        if left == 0 { out.push(mask); return; }
        for v in start..=n-left { rec(n, left-1, v+1, mask | (1u32 << v), out); }
    }
    for k in 0..=d { rec(n, k, 0, 0, &mut out); }
    let index = out.iter().enumerate().map(|(i, &m)| (m, i)).collect();
    (out, index)
}

fn bj_clauses() -> Vec<[usize; 3]> {
    vec![
        [0,3,4], [0,5,6], [1,3,5], [1,4,6], [2,3,6], [2,4,5],
        [7,10,11], [7,12,13], [8,10,12], [8,11,13], [9,10,13], [9,11,12],
        [14,0,1], [15,7,8],
        [2,16,17], [9,18,19], [9,20,21],
        [16,18,20], [16,19,21], [17,18,21], [17,19,20],
    ]
}

fn nae_terms(c: [usize; 3]) -> Vec<u32> {
    let a = 1u32 << c[0]; let b = 1u32 << c[1]; let d = 1u32 << c[2];
    vec![0, a, b, d, a|b, b|d, a|d]
}

fn force_false(v: usize) -> Vec<u32> { vec![1u32 << v] }
fn force_true(v: usize) -> Vec<u32> { vec![0, 1u32 << v] }

fn reduce_row(mut row: Vec<u32>, basis: &HashMap<usize, Vec<u32>>, index: &HashMap<u32, usize>) -> Option<Vec<u32>> {
    loop {
        let Some(&lead_mask) = row.last() else { return None; };
        let lead = index[&lead_mask];
        if let Some(old) = basis.get(&lead) { row = xor_rows(&row, old); }
        else { return Some(row); }
    }
}

fn run(pattern: (bool, bool), degree: usize) -> (bool, usize, usize, usize) {
    let n = 22;
    let (mons, index) = monomials(n, degree);
    let clauses = bj_clauses();
    let mut generators: Vec<Vec<u32>> = clauses.into_iter().map(nae_terms).collect();
    generators.push(if pattern.0 { force_true(14) } else { force_false(14) });
    generators.push(if pattern.1 { force_true(15) } else { force_false(15) });
    let mut basis: HashMap<usize, Vec<u32>> = HashMap::new();
    let mut pivots = 0usize;
    let mut generated = 0usize;
    let mut incremental_constant_rows = 0usize;
    for generator in generators {
        let max_shift_degree = degree.saturating_sub(2);
        for &shift in mons.iter().filter(|m| m.count_ones() as usize <= max_shift_degree) {
            let mut row = generator.iter().map(|&t| shift | t).collect::<Vec<_>>();
            row.sort_unstable();
            let mut parity = Vec::new();
            for m in row { if parity.last() == Some(&m) { parity.pop(); } else { parity.push(m); } }
            generated += 1;
            let Some(row) = reduce_row(parity, &basis, &index) else { continue; };
            if row.len() == 1 && row[0] == 0 { incremental_constant_rows += 1; }
            let lead = index[row.last().unwrap()];
            basis.insert(lead, row);
            pivots += 1;
        }
    }
    let target = vec![0u32];
    let target_reduces = reduce_row(target, &basis, &index).is_none();
    (target_reduces, pivots, generated, incremental_constant_rows)
}

fn derive_sign_relation(degree: usize) -> (bool, usize, usize) {
    let n = 22;
    let (mons, index) = monomials(n, degree);
    let mut basis: HashMap<usize, Vec<u32>> = HashMap::new();
    let mut pivots = 0usize;
    let mut generated = 0usize;
    for generator in bj_clauses().into_iter().map(nae_terms) {
        let max_shift_degree = degree.saturating_sub(2);
        for &shift in mons.iter().filter(|m| m.count_ones() as usize <= max_shift_degree) {
            let mut row = generator.iter().map(|&t| shift | t).collect::<Vec<_>>();
            row.sort_unstable();
            let mut parity = Vec::new();
            for m in row { if parity.last() == Some(&m) { parity.pop(); } else { parity.push(m); } }
            generated += 1;
            let Some(row) = reduce_row(parity, &basis, &index) else { continue; };
            let lead = index[row.last().unwrap()];
            basis.insert(lead, row);
            pivots += 1;
        }
    }
    let target = vec![0u32, 1u32 << 14, 1u32 << 15];
    (reduce_row(target, &basis, &index).is_none(), pivots, generated)
}

fn main() {
    let degree = 6usize;
    println!("BJ PC projection probe: n=22 degree={degree}");
    for pattern in [(false, false), (false, true)] {
        let started = Instant::now();
        let (refutes, pivots, generated, constants) = run(pattern, degree);
        println!("pattern={:?} refutes={} pivots={} generated_rows={} incremental_constants={} elapsed_ms={}", pattern, refutes, pivots, generated, constants, started.elapsed().as_millis());
    }
    for d in [4usize, 5, 6] {
        let started = Instant::now();
        let (derived, pivots, generated) = derive_sign_relation(d);
        println!("target_relation degree={} derived={} pivots={} generated_rows={} elapsed_ms={}", d, derived, pivots, generated, started.elapsed().as_millis());
    }
}
