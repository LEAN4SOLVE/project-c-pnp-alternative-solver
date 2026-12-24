// faldec v11 - minimum Macaulay degree over GF(2) AND GF(3) on the same instances.
// Lean frame: Fable §309, §311.  §311 proves exchange is not simulable at bounded degree because
// a degree-one axiom in one characteristic costs a cubic term in the other.  This binary asks the
// empirical companion question: on the SAME instance, do the two characteristics need DIFFERENT
// degrees?  If they do, the cooperative thesis has numbers behind it on known hard instances.
//
// NAE-3 violation indicator [a=b=c] on Boolean values, derived and verified at all 8 assignments:
//   over GF(2):  1 + a + b + c + ab + ac + bc
//   over GF(3):  1 + 2a + 2b + 2c + ab + ac + bc      (the abc term cancels: 3abc = 0)
// Same monomial support, different linear coefficients.  Both degree two, so the comparison is fair.
use std::collections::HashMap;
use std::io::Write;

/// Multilinear monomials of degree <= d over n variables, indexed.
fn monomials(n: usize, d: usize) -> (Vec<u32>, HashMap<u32, usize>) {
    let mut v: Vec<u32> = (0u32..(1u32 << n)).filter(|m| (m.count_ones() as usize) <= d).collect();
    v.sort_by_key(|m| (m.count_ones(), *m));
    let idx = v.iter().enumerate().map(|(i, m)| (*m, i)).collect();
    (v, idx)
}

/// Gaussian elimination over GF(p); returns true if the constant vector e_0 is in the row span.
fn in_span_gfp(mut rows: Vec<Vec<u8>>, p: u8, ncols: usize, const_col: usize) -> bool {
    let inv: Vec<u8> = (0..p).map(|a| {
        if a == 0 { 0 } else { (1..p).find(|b| (a as u16 * *b as u16) % p as u16 == 1).unwrap() }
    }).collect();
    let mut pivots: Vec<Option<usize>> = vec![None; ncols];   // col -> row index in `basis`
    let mut basis: Vec<Vec<u8>> = Vec::new();
    for r in rows.drain(..) {
        let mut r = r;
        for c in 0..ncols {
            if r[c] == 0 { continue; }
            if let Some(bi) = pivots[c] {
                let f = r[c];
                for j in c..ncols {
                    r[j] = ((r[j] as u16 + (p as u16 - 1) * (f as u16) % p as u16
                        * basis[bi][j] as u16) % p as u16) as u8;
                }
            } else {
                let f = inv[r[c] as usize];
                for j in c..ncols { r[j] = ((r[j] as u16 * f as u16) % p as u16) as u8; }
                pivots[c] = Some(basis.len());
                basis.push(r);
                break;
            }
        }
    }
    // reduce the constant vector against the echelon basis
    let mut t = vec![0u8; ncols]; t[const_col] = 1;
    for c in 0..ncols {
        if t[c] == 0 { continue; }
        match pivots[c] {
            Some(bi) => {
                let f = t[c];
                for j in c..ncols {
                    t[j] = ((t[j] as u16 + (p as u16 - 1) * (f as u16) % p as u16
                        * basis[bi][j] as u16) % p as u16) as u8;
                }
            }
            None => return false,
        }
    }
    t.iter().all(|&x| x == 0)
}

/// Does degree-d Macaulay over GF(p) refute this instance?
fn refutes(n: usize, cls: &[[usize; 3]], d: usize, p: u8) -> bool {
    let (mons, idx) = monomials(n, d);
    let ncols = mons.len();
    let lin: u8 = if p == 2 { 1 } else { 2 };        // linear coefficient: 1 over GF(2), 2 over GF(3)
    let mut rows: Vec<Vec<u8>> = Vec::new();
    for cl in cls {
        let (a, b, c) = (1u32 << cl[0], 1u32 << cl[1], 1u32 << cl[2]);
        let terms: [(u32, u8); 7] =
            [(0, 1), (a, lin), (b, lin), (c, lin), (a | b, 1), (a | c, 1), (b | c, 1)];
        for &m in mons.iter() {
            if (m.count_ones() as usize) + 2 > d { continue; }
            let mut row = vec![0u8; ncols];
            for &(t, co) in terms.iter() {
                let prod = m | t;
                if (prod.count_ones() as usize) <= d {
                    let j = idx[&prod];
                    row[j] = ((row[j] as u16 + co as u16) % p as u16) as u8;
                }
            }
            if row.iter().any(|&x| x != 0) { rows.push(row); }
        }
    }
    in_span_gfp(rows, p, ncols, idx[&0u32])
}

fn min_degree(n: usize, cls: &[[usize; 3]], p: u8, dmax: usize) -> Option<usize> {
    (2..=dmax).find(|&d| refutes(n, cls, d, p))
}

fn fano() -> Vec<[usize; 3]> {
    vec![[0,1,2],[0,3,4],[0,5,6],[1,3,5],[1,4,6],[2,3,6],[2,4,5]]
}
fn ag23() -> Vec<[usize; 3]> {
    vec![[0,1,2],[3,4,5],[6,7,8],[0,3,6],[1,4,7],[2,5,8],
         [0,4,8],[1,5,6],[2,3,7],[0,5,7],[1,3,8],[2,4,6]]
}
fn k5triple() -> Vec<[usize; 3]> {
    let mut v = Vec::new();
    for a in 0..5 { for b in (a+1)..5 { for c in (b+1)..5 { v.push([a,b,c]); } } }
    v
}

fn main() {
    println!("faldec v11 - minimum Macaulay degree over GF(2) vs GF(3) (Lean frame: §309, §311)\n");
    println!("  Axiom [a=b=c]:  GF(2)  1 + a + b + c + ab + ac + bc");
    println!("                  GF(3)  1 + 2a + 2b + 2c + ab + ac + bc   (abc cancels, 3abc = 0)");
    println!("  Same monomial support, both degree two -- so the comparison is fair.\n");
    println!("  instance              n   m    min deg GF(2)   min deg GF(3)   differ?");
    println!("  -------------------  --  --   -------------   -------------   -------");
    let cases: Vec<(&str, usize, Vec<[usize;3]>, usize)> = vec![
        ("K5 triple (all triples)", 5, k5triple(), 5),
        ("Fano plane", 7, fano(), 7),
        ("AG(2,3) / STS(9)", 9, ag23(), 6),
    ];
    for (name, n, cls, dmax) in cases {
        print!("  {:<19}  {:>2}  {:>2}   ", name, n, cls.len());
        std::io::stdout().flush().ok();
        let g2 = min_degree(n, &cls, 2, dmax);
        let g3 = min_degree(n, &cls, 3, dmax);
        let f = |o: Option<usize>| match o { Some(d) => format!("{}", d), None => format!(">{}", dmax) };
        let differ = if g2 != g3 { "YES" } else { "no" };
        println!("{:>13}   {:>13}   {:>7}", f(g2), f(g3), differ);
        std::io::stdout().flush().ok();
    }
    println!("\nReading.  A difference between the two columns on the SAME instance is direct");
    println!("evidence that the characteristics see different structure -- which is the mechanism");
    println!("§298 measured and §311 explains.  Equality would mean the cooperative gain has to");
    println!("come from somewhere other than raw degree on these instances.");
}
