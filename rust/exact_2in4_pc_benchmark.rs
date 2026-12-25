//! Exact 2-in-4 / 1-in-4 bipartite benchmark.
//!
//! This is an independent sparse GF(2) polynomial-calculus checker.  It does
//! not assume the ASI handoff's predicted degree.  It generates the concrete
//! clauses, builds the degree-d shifted equations, and reports the first d at
//! which 1 enters the row span.

use std::collections::HashMap;
use std::time::Instant;

fn monomials(n: usize, d: usize) -> (Vec<u32>, HashMap<u32, usize>) {
    let mut out = Vec::new();
    fn rec(n: usize, left: usize, start: usize, mask: u32, out: &mut Vec<u32>) {
        if left == 0 { out.push(mask); return; }
        for i in start..=n-left {
            rec(n, left-1, i+1, mask | (1u32 << i), out);
        }
    }
    for k in 0..=d.min(n) { rec(n, k, 0, 0, &mut out); }
    let map = out.iter().enumerate().map(|(i, &m)| (m, i)).collect();
    (out, map)
}

fn xor_sorted(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0usize, 0usize);
    while i < a.len() || j < b.len() {
        match (a.get(i), b.get(j)) {
            (Some(&x), Some(&y)) if x < y => { out.push(x); i += 1; }
            (Some(&x), Some(&y)) if y < x => { out.push(y); j += 1; }
            (Some(_), Some(_)) => { i += 1; j += 1; }
            (Some(&x), None) => { out.push(x); i += 1; }
            (None, Some(&y)) => { out.push(y); j += 1; }
            (None, None) => break,
        }
    }
    out
}

#[derive(Clone, Copy)] struct Clause { vars: [usize; 4], rhs: u8 }

fn build(r: usize) -> (usize, Vec<Clause>) {
    let n = 4*r;
    let mut cs = Vec::new();
    for u in 0..r {
        cs.push(Clause { vars: [4*u,4*u+1,4*u+2,4*u+3], rhs: 2 });
    }
    for v in 0..r {
        let mut e = [0usize; 4];
        for s in 0..4 { let u = (v + r - s) % r; e[s] = 4*u+s; }
        cs.push(Clause { vars: e, rhs: if v >= r-2 { 1 } else { 2 } });
    }
    (n, cs)
}

fn check_degree(n: usize, cs: &[Clause], d: usize) -> (bool, usize, usize) {
    let (mons, idx) = monomials(n,d);
    let mut basis: HashMap<usize, Vec<u32>> = HashMap::new();
    let mut pivots = 0usize;
    let mut rows = 0usize;
    let mut insert = |mut row: Vec<u32>, basis: &mut HashMap<usize, Vec<u32>>, pivots: &mut usize| -> bool {
        loop {
            if row.is_empty() { return false; }
            let lead_mask = *row.last().unwrap();
            let lead = idx[&lead_mask];
            if lead == 0 && row.len() == 1 { return true; }
            if let Some(old) = basis.get(&lead).cloned() {
                row = xor_sorted(&row, &old);
            } else {
                basis.insert(lead, row);
                *pivots += 1;
                return false;
            }
        }
    };
    for c in cs {
        let vars: [u32;4] = c.vars.map(|v| 1u32 << v);
        let pairs: [u32;6] = [
            vars[0]|vars[1], vars[0]|vars[2], vars[0]|vars[3],
            vars[1]|vars[2], vars[1]|vars[3], vars[2]|vars[3]];
        // sum(vars) = rhs mod 2
        for &sh in &mons {
            if sh.count_ones() as usize + 1 > d { continue; }
            let mut terms = Vec::with_capacity(5);
            if c.rhs % 2 == 1 { terms.push(sh); }
            for &v in &vars { terms.push(sh|v); }
            terms.sort_unstable();
            terms = terms.into_iter().fold(Vec::new(), |mut a,x| {
                if a.last() == Some(&x) { a.pop(); } else { a.push(x); } a
            });
            rows += 1;
            if insert(terms, &mut basis, &mut pivots) { return (true,pivots,rows); }
        }
        // pair_sum = C(rhs,2) mod 2
        let target = if c.rhs == 2 { 1 } else { 0 };
        for &sh in &mons {
            if sh.count_ones() as usize + 2 > d { continue; }
            let mut terms = Vec::with_capacity(7);
            if target == 1 { terms.push(sh); }
            for &p in &pairs { terms.push(sh|p); }
            terms.sort_unstable();
            terms = terms.into_iter().fold(Vec::new(), |mut a,x| {
                if a.last() == Some(&x) { a.pop(); } else { a.push(x); } a
            });
            rows += 1;
            if insert(terms, &mut basis, &mut pivots) { return (true,pivots,rows); }
        }
    }
    (false,pivots,rows)
}

fn main() {
    println!("exact 2-in-4 / 1-in-4 sparse GF(2) PC benchmark");
    for r in [4usize,5,6,8] {
        let (n, cs) = build(r);
        println!("r={} n={} clauses={} (left all 2-in-4; two right 1-in-4)", r,n,cs.len());
        for d in 1..=5 {
            let t = Instant::now();
            let (unsat,pivots,rows) = check_degree(n,&cs,d);
            println!("  d={} gf2_unsat={} pivots={} rows={} ms={}",d,unsat,pivots,rows,t.elapsed().as_millis());
            if unsat { break; }
        }
    }
}
