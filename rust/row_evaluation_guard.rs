//! Independent row-evaluation guard for the exact-2-in-4 PC generator.
//!
//! For every generated shifted row and a deterministic sample of Boolean
//! assignments, compare the XOR-polynomial row evaluation with
//! `eval(shift) * eval(clause-polynomial)` over GF(2).  This checks the
//! generator's squarefree union/parity construction without using either the
//! dense or sparse elimination engine.

#[derive(Clone, Copy)]
struct Clause { vars: [usize; 4], rhs: u8 }

fn build(r: usize) -> (usize, Vec<Clause>) {
    let n = 4 * r;
    let mut cs = Vec::new();
    for u in 0..r {
        cs.push(Clause { vars: [4*u, 4*u+1, 4*u+2, 4*u+3], rhs: 2 });
    }
    for v in 0..r {
        let mut e = [0usize; 4];
        for s in 0..4 { let u = (v + r - s) % r; e[s] = 4*u+s; }
        cs.push(Clause { vars: e, rhs: if v >= r-2 { 1 } else { 2 } });
    }
    (n, cs)
}

fn monomials(n: usize, d: usize) -> Vec<u32> {
    let mut out = Vec::new();
    fn rec(n: usize, left: usize, start: usize, mask: u32, out: &mut Vec<u32>) {
        if left == 0 { out.push(mask); return; }
        for i in start..=n-left { rec(n, left-1, i+1, mask | (1u32 << i), out); }
    }
    for k in 0..=d.min(n) { rec(n, k, 0, 0, &mut out); }
    out
}

fn eval_monomial(mask: u32, assignment: u32) -> u8 {
    ((mask & assignment) == mask) as u8
}

fn eval_row(row: &[u32], assignment: u32) -> u8 {
    row.iter().fold(0u8, |acc, &m| acc ^ eval_monomial(m, assignment))
}

fn eval_clause(c: Clause, assignment: u32, quadratic: bool) -> u8 {
    let vars = c.vars.map(|v| 1u32 << v);
    let mut value = if quadratic { (c.rhs == 2) as u8 } else { (c.rhs % 2) };
    if quadratic {
        for i in 0..4 { for j in (i+1)..4 {
            value ^= eval_monomial(vars[i] | vars[j], assignment);
        }}
    } else {
        for &v in &vars { value ^= eval_monomial(v, assignment); }
    }
    value
}

fn build_row(sh: u32, c: Clause, quadratic: bool) -> Vec<u32> {
    let vars = c.vars.map(|v| 1u32 << v);
    let mut terms = Vec::new();
    if quadratic {
        if c.rhs == 2 { terms.push(sh); }
        for i in 0..4 { for j in (i+1)..4 { terms.push(sh | vars[i] | vars[j]); }}
    } else {
        if c.rhs % 2 == 1 { terms.push(sh); }
        for &v in &vars { terms.push(sh | v); }
    }
    terms.sort_unstable();
    terms.into_iter().fold(Vec::new(), |mut parity, term| {
        if parity.last() == Some(&term) { parity.pop(); } else { parity.push(term); }
        parity
    })
}

fn main() {
    let mut checked_rows = 0usize;
    let mut checked_points = 0usize;
    let mut mismatches = 0usize;
    for r in [4usize, 5, 6, 8] {
        let (n, clauses) = build(r);
        let shifts = monomials(n, 3);
        // A fixed LFSR stream gives reproducible, non-adaptive points.
        let mut state = 0x9e3779b9u32 ^ (r as u32);
        for c in clauses.iter().copied() {
            for quadratic in [false, true] {
                for &sh in &shifts {
                    let degree = sh.count_ones() as usize + if quadratic { 2 } else { 1 };
                    if degree > 4 { continue; }
                    let row = build_row(sh, c, quadratic);
                    checked_rows += 1;
                    for _ in 0..128 {
                        state ^= state << 13; state ^= state >> 17; state ^= state << 5;
                        let assignment = if n == 32 { state } else { state & ((1u32 << n) - 1) };
                        let lhs = eval_row(&row, assignment);
                        let rhs = eval_monomial(sh, assignment) & eval_clause(c, assignment, quadratic);
                        checked_points += 1;
                        if lhs != rhs {
                            mismatches += 1;
                            println!("mismatch r={} quadratic={} shift={:#x} assignment={:#x} lhs={} rhs={}", r, quadratic, sh, assignment, lhs, rhs);
                            break;
                        }
                    }
                }
            }
        }
        println!("r={} rows_checked_so_far={} points_checked_so_far={} mismatches={}", r, checked_rows, checked_points, mismatches);
    }
    println!("ROW_EVAL_GUARD rows={} points={} mismatches={} exact={}", checked_rows, checked_points, mismatches, mismatches == 0);
    assert_eq!(mismatches, 0);
}
