// faldec v12 - minimum Macaulay degree across MANY characteristics on the same instances.
// Lean frame: Fable §309, §311, §312, §313.
//
// KEY ALGEBRAIC FACT, derived here and proved in §313: over EVERY characteristic the NAE-3
// violation indicator is the SAME polynomial
//      [a=b=c]  =  1 - a - b - c + ab + ac + bc
// because the cubic term always cancels: [a=b][b=c] = (1-a-b+2ab)(1-b-c+2bc) and the abc
// coefficient is -2-2+4 = 0 identically.  Over GF(2), -1 = 1; over GF(3), -1 = 2.  So the ONLY
// thing that varies with p is the linear algebra, never the encoding.  The comparison is exact.
use std::collections::HashMap;
use std::io::Write;

fn monomials(n: usize, d: usize) -> (Vec<u32>, HashMap<u32, usize>) {
    let mut v: Vec<u32> = (0u32..(1u32 << n)).filter(|m| (m.count_ones() as usize) <= d).collect();
    v.sort_by_key(|m| (m.count_ones(), *m));
    let idx = v.iter().enumerate().map(|(i, m)| (*m, i)).collect();
    (v, idx)
}

fn in_span_gfp(mut rows: Vec<Vec<u16>>, p: u16, ncols: usize, const_col: usize) -> bool {
    let inv: Vec<u16> = (0..p).map(|a| {
        if a == 0 { 0 } else { (1..p).find(|b| (a * *b) % p == 1).unwrap() }
    }).collect();
    let mut pivots: Vec<Option<usize>> = vec![None; ncols];
    let mut basis: Vec<Vec<u16>> = Vec::new();
    for r in rows.drain(..) {
        let mut r = r;
        for c in 0..ncols {
            if r[c] == 0 { continue; }
            if let Some(bi) = pivots[c] {
                let f = r[c];
                for j in c..ncols {
                    r[j] = (r[j] + (p - 1) * f % p * basis[bi][j]) % p;
                }
            } else {
                let f = inv[r[c] as usize];
                for j in c..ncols { r[j] = r[j] * f % p; }
                pivots[c] = Some(basis.len());
                basis.push(r);
                break;
            }
        }
    }
    let mut t = vec![0u16; ncols]; t[const_col] = 1;
    for c in 0..ncols {
        if t[c] == 0 { continue; }
        match pivots[c] {
            Some(bi) => {
                let f = t[c];
                for j in c..ncols { t[j] = (t[j] + (p - 1) * f % p * basis[bi][j]) % p; }
            }
            None => return false,
        }
    }
    t.iter().all(|&x| x == 0)
}

fn refutes(n: usize, cls: &[[usize; 3]], d: usize, p: u16) -> bool {
    let (mons, idx) = monomials(n, d);
    let ncols = mons.len();
    let minus1 = p - 1;                              // -1 mod p
    let mut rows: Vec<Vec<u16>> = Vec::new();
    for cl in cls {
        let (a, b, c) = (1u32 << cl[0], 1u32 << cl[1], 1u32 << cl[2]);
        let terms: [(u32, u16); 7] =
            [(0, 1), (a, minus1), (b, minus1), (c, minus1), (a|b, 1), (a|c, 1), (b|c, 1)];
        for &m in mons.iter() {
            if (m.count_ones() as usize) + 2 > d { continue; }
            let mut row = vec![0u16; ncols];
            for &(t, co) in terms.iter() {
                let prod = m | t;
                if (prod.count_ones() as usize) <= d { let j = idx[&prod]; row[j] = (row[j] + co) % p; }
            }
            if row.iter().any(|&x| x != 0) { rows.push(row); }
        }
    }
    in_span_gfp(rows, p, ncols, idx[&0u32])
}

fn min_degree(n: usize, cls: &[[usize;3]], p: u16, dmax: usize) -> Option<usize> {
    (2..=dmax).find(|&d| refutes(n, cls, d, p))
}

fn fano() -> Vec<[usize;3]> { vec![[0,1,2],[0,3,4],[0,5,6],[1,3,5],[1,4,6],[2,3,6],[2,4,5]] }
fn ag23() -> Vec<[usize;3]> { vec![[0,1,2],[3,4,5],[6,7,8],[0,3,6],[1,4,7],[2,5,8],
                                   [0,4,8],[1,5,6],[2,3,7],[0,5,7],[1,3,8],[2,4,6]] }
fn k5t() -> Vec<[usize;3]> {
    let mut v=Vec::new(); for a in 0..5 { for b in a+1..5 { for c in b+1..5 { v.push([a,b,c]); } } } v }
fn k6t() -> Vec<[usize;3]> {
    let mut v=Vec::new(); for a in 0..6 { for b in a+1..6 { for c in b+1..6 { v.push([a,b,c]); } } } v }
/// Fano with one line deleted, plus a forced triangle -- a minimally-UNSAT variant probe.
fn fano_minus_plus() -> Vec<[usize;3]> {
    let mut v = fano(); v.remove(6); v.push([2,4,5]); v }

fn main() {
    println!("faldec v12 - minimum Macaulay degree across characteristics (Lean frame: §313)\n");
    println!("  Indicator is the SAME polynomial in every characteristic:");
    println!("      [a=b=c] = 1 - a - b - c + ab + ac + bc      (cubic term cancels identically)");
    println!("  So only the linear algebra varies with p.  The comparison is exact.\n");
    let primes: [u16; 6] = [2, 3, 5, 7, 11, 13];
    print!("  instance              n   m  ");
    for p in primes { print!("GF({:<2})  ", p); }
    println!(" min over p   char-dependent?");
    print!("  -------------------  --  --  ");
    for _ in primes { print!("------  "); }
    println!(" ----------   ---------------");
    let cases: Vec<(&str, usize, Vec<[usize;3]>, usize)> = vec![
        ("K5 all triples",   5, k5t(), 5),
        ("K6 all triples",   6, k6t(), 5),
        ("Fano plane",       7, fano(), 7),
        ("Fano minus+dup",   7, fano_minus_plus(), 7),
        ("AG(2,3) / STS(9)", 9, ag23(), 6),
    ];
    for (name, n, cls, dmax) in cases {
        print!("  {:<19}  {:>2}  {:>2}  ", name, n, cls.len());
        std::io::stdout().flush().ok();
        let mut ds = Vec::new();
        for p in primes {
            let d = min_degree(n, &cls, p, dmax);
            match d { Some(x) => print!("{:>4}    ", x), None => print!("  >{}    ", dmax) }
            std::io::stdout().flush().ok();
            ds.push(d);
        }
        let best = ds.iter().filter_map(|x| *x).min();
        let dep = if ds.iter().collect::<std::collections::HashSet<_>>().len() > 1 { "YES" } else { "no" };
        match best { Some(b) => print!(" {:>10}   {:>15}", b, dep), None => print!(" {:>10}   {:>15}", "none", dep) }
        println!();
    }
    println!("\nReading.  If the minimum over p is strictly below GF(2)'s value, a portfolio over");
    println!("characteristics already beats any single one WITHOUT exchange -- and the §298 exchange");
    println!("gain sits on top of that.  If the degree keeps falling as p grows, that is a trend; if");
    println!("it bottoms out at a fixed value, that value is a candidate for the constant in §309.");
}
