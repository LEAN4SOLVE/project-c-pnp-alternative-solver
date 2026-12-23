// faldec v7 - minimum GF(2) polynomial-calculus degree on the structured UNSAT family.
// Lean frame: Fable §309.  §309 proves discovery at fixed degree is polynomial (linear algebra),
// so the open question is whether a CONSTANT degree suffices.  This binary measures the minimum
// degree directly on a growing hard family, which is the only way to probe that empirically.
//
// Axiom per NAE-3 clause (a,b,c): the violation indicator [a=b=c] = (1+a+b)(1+b+c)
//   = 1 + a + b + c + ab + ac + bc  over GF(2), multilinear.  Verified at all 8 assignments.
// Degree-d Macaulay: rows = { m * P_t : |m| <= d-2 }, columns = multilinear monomials of degree
// <= d.  Refutation exists iff the constant monomial 1 lies in the row span.
use std::io::Write;

/// Index all multilinear monomials (as bitmasks) of degree <= d over n variables.
fn monomials(n: usize, d: usize) -> (Vec<u32>, std::collections::HashMap<u32, usize>) {
    let mut v = Vec::new();
    for m in 0u32..(1u32 << n) {
        if (m.count_ones() as usize) <= d { v.push(m); }
    }
    v.sort_by_key(|m| (m.count_ones(), *m));
    let mut idx = std::collections::HashMap::new();
    for (i, m) in v.iter().enumerate() { idx.insert(*m, i); }
    (v, idx)
}

/// Gaussian elimination over GF(2) on bitset rows; returns true if `target` is in the span.
fn in_span(rows: Vec<Vec<u64>>, target: Vec<u64>, ncols: usize) -> bool {
    let words = (ncols + 63) / 64;
    let mut basis: Vec<(usize, Vec<u64>)> = Vec::new();   // (pivot column, row)
    for mut r in rows {
        for (p, b) in basis.iter() {
            if (r[p >> 6] >> (p & 63)) & 1 == 1 {
                for w in 0..words { r[w] ^= b[w]; }
            }
        }
        // find new pivot
        let mut piv = None;
        'outer: for w in 0..words {
            if r[w] != 0 {
                for bit in 0..64 {
                    if (r[w] >> bit) & 1 == 1 { piv = Some(w * 64 + bit); break 'outer; }
                }
            }
        }
        if let Some(p) = piv { basis.push((p, r)); basis.sort_by_key(|x| x.0); }
    }
    let mut t = target;
    for (p, b) in basis.iter() {
        if (t[p >> 6] >> (p & 63)) & 1 == 1 {
            for w in 0..words { t[w] ^= b[w]; }
        }
    }
    t.iter().all(|&x| x == 0)
}

/// Does degree-d Macaulay over GF(2) refute this 3-uniform NAE instance?
fn refutes_at_degree(n: usize, cls: &[[usize; 3]], d: usize) -> bool {
    let (mons, idx) = monomials(n, d);
    let ncols = mons.len();
    let words = (ncols + 63) / 64;
    let mut rows: Vec<Vec<u64>> = Vec::new();
    for cl in cls {
        let (a, b, c) = (1u32 << cl[0], 1u32 << cl[1], 1u32 << cl[2]);
        let terms = [0u32, a, b, c, a | b, a | c, b | c];
        for &m in mons.iter() {
            if (m.count_ones() as usize) + 2 > d { continue; }
            let mut row = vec![0u64; words];
            for &t in terms.iter() {
                let prod = m | t;
                if (prod.count_ones() as usize) <= d {
                    let j = idx[&prod];
                    row[j >> 6] ^= 1u64 << (j & 63);
                }
            }
            if row.iter().any(|&x| x != 0) { rows.push(row); }
        }
    }
    let mut tgt = vec![0u64; words];
    let j = idx[&0u32];
    tgt[j >> 6] |= 1u64 << (j & 63);
    in_span(rows, tgt, ncols)
}

fn fano() -> Vec<[usize; 3]> {
    vec![[0,1,2],[0,3,4],[0,5,6],[1,3,5],[1,4,6],[2,3,6],[2,4,5]]
}
fn ag23() -> Vec<[usize; 3]> {
    vec![[0,1,2],[3,4,5],[6,7,8],[0,3,6],[1,4,7],[2,5,8],
         [0,4,8],[1,5,6],[2,3,7],[0,5,7],[1,3,8],[2,4,6]]
}
/// Chain of t Fanos, consecutive copies sharing exactly one point.  n = 7 + 6*(t-1).
fn fano_chain(t: usize) -> (usize, Vec<[usize; 3]>) {
    let mut cls = Vec::new();
    for i in 0..t {
        let base = if i == 0 { 0 } else { 6 * i };   // share point `6*i` with previous copy
        for l in fano() { cls.push([l[0] + base, l[1] + base, l[2] + base]); }
    }
    (7 + 6 * (t - 1), cls)
}

fn min_degree(name: &str, n: usize, cls: &[[usize; 3]], dmax: usize) {
    print!("  {:<22} n={:>2}  m={:>2}   ", name, n, cls.len());
    std::io::stdout().flush().ok();
    for d in 2..=dmax {
        if refutes_at_degree(n, cls, d) {
            println!("min GF(2) Macaulay degree = {}", d);
            return;
        }
        print!("d={} no  ", d);
        std::io::stdout().flush().ok();
    }
    println!("none up to d={}", dmax);
}

fn main() {
    println!("faldec v7 - minimum GF(2) polynomial-calculus degree (Lean frame: §309)\n");
    println!("  §309: discovery at fixed degree is polynomial.  The open question is whether a");
    println!("        CONSTANT degree suffices.  So: does the needed degree grow with the family?\n");
    min_degree("Fano (t=1 chain)", 7, &fano(), 6);
    min_degree("AG(2,3) / STS(9)", 9, &ag23(), 5);
    let (n2, c2) = fano_chain(2);
    min_degree("Fano chain t=2", n2, &c2, 5);
    let (n3, c3) = fano_chain(3);
    min_degree("Fano chain t=3", n3, &c3, 4);
    println!("\nReading.  If the minimum degree stays flat as the chain grows, constant-degree");
    println!("completeness survives on this family and §309's target is live.  If it climbs with t,");
    println!("single-characteristic GF(2) is out and only the cooperative system (§298) remains.");
}
