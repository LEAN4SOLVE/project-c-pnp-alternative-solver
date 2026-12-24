// faldec v13 - DYNAMIC polynomial calculus degree, vs static Macaulay, across characteristics.
// Lean frame: Fable §287 (dynamic PC soundness), §309, §313.
//
// v11 and v12 measured STATIC Macaulay: span{ m * P_t : deg(m*P_t) <= d }.  Dynamic PC is strictly
// stronger at the same degree bound, because it may multiply a DERIVED polynomial by a variable --
// and a derived polynomial can have lower degree than the m*P_t combination that produced it, so
// its product can stay inside the bound where no static row does.  §287 formalizes the dynamic
// system, so the dynamic number is the one that matters.  This binary measures both and reports
// the gap.
use std::collections::HashMap;
use std::io::Write;

fn monomials(n: usize, d: usize) -> (Vec<u32>, HashMap<u32, usize>) {
    let mut v: Vec<u32> = (0u32..(1u32 << n)).filter(|m| (m.count_ones() as usize) <= d).collect();
    v.sort_by_key(|m| (m.count_ones(), *m));
    let idx = v.iter().enumerate().map(|(i, m)| (*m, i)).collect();
    (v, idx)
}

struct Span { p: u16, ncols: usize, pivots: Vec<Option<usize>>, basis: Vec<Vec<u16>>, inv: Vec<u16> }

impl Span {
    fn new(p: u16, ncols: usize) -> Self {
        let inv: Vec<u16> = (0..p).map(|a|
            if a == 0 { 0 } else { (1..p).find(|b| (a * *b) % p == 1).unwrap() }).collect();
        Span { p, ncols, pivots: vec![None; ncols], basis: Vec::new(), inv }
    }
    fn reduce(&self, r: &mut Vec<u16>) {
        for c in 0..self.ncols {
            if r[c] == 0 { continue; }
            if let Some(bi) = self.pivots[c] {
                let f = r[c];
                for j in c..self.ncols {
                    r[j] = (r[j] + (self.p - 1) * f % self.p * self.basis[bi][j]) % self.p;
                }
            }
        }
    }
    /// Insert a row; returns true if it enlarged the span.
    fn insert(&mut self, mut r: Vec<u16>) -> bool {
        self.reduce(&mut r);
        for c in 0..self.ncols {
            if r[c] != 0 {
                let f = self.inv[r[c] as usize];
                for j in c..self.ncols { r[j] = r[j] * f % self.p; }
                self.pivots[c] = Some(self.basis.len());
                self.basis.push(r);
                return true;
            }
        }
        false
    }
    fn contains_const(&self, const_col: usize) -> bool {
        let mut t = vec![0u16; self.ncols]; t[const_col] = 1;
        self.reduce(&mut t);
        t.iter().all(|&x| x == 0)
    }
}

/// Static Macaulay rows at degree d.
fn static_rows(n: usize, cls: &[[usize;3]], d: usize, p: u16,
               mons: &[u32], idx: &HashMap<u32,usize>) -> Vec<Vec<u16>> {
    let ncols = mons.len(); let m1 = p - 1;
    let mut rows = Vec::new();
    for cl in cls {
        let (a,b,c) = (1u32<<cl[0], 1u32<<cl[1], 1u32<<cl[2]);
        let terms: [(u32,u16);7] = [(0,1),(a,m1),(b,m1),(c,m1),(a|b,1),(a|c,1),(b|c,1)];
        for &m in mons {
            if (m.count_ones() as usize) + 2 > d { continue; }
            let mut row = vec![0u16; ncols];
            for &(t,co) in terms.iter() {
                let pr = m | t;
                if (pr.count_ones() as usize) <= d { let j = idx[&pr]; row[j] = (row[j]+co) % p; }
            }
            if row.iter().any(|&x| x != 0) { rows.push(row); }
        }
    }
    rows
}

fn static_refutes(n: usize, cls: &[[usize;3]], d: usize, p: u16) -> bool {
    let (mons, idx) = monomials(n, d);
    let mut s = Span::new(p, mons.len());
    for r in static_rows(n, cls, d, p, &mons, &idx) { s.insert(r); }
    s.contains_const(idx[&0u32])
}

/// Dynamic PC: seed with the axioms only (multiplier 1), then close under multiplication of
/// DERIVED basis elements by single variables, keeping anything within the degree bound.
fn dynamic_refutes(n: usize, cls: &[[usize;3]], d: usize, p: u16) -> bool {
    let (mons, idx) = monomials(n, d);
    let ncols = mons.len(); let m1 = p - 1;
    let mut s = Span::new(p, ncols);
    for cl in cls {
        let (a,b,c) = (1u32<<cl[0], 1u32<<cl[1], 1u32<<cl[2]);
        let terms: [(u32,u16);7] = [(0,1),(a,m1),(b,m1),(c,m1),(a|b,1),(a|c,1),(b|c,1)];
        let mut row = vec![0u16; ncols];
        for &(t,co) in terms.iter() { let j = idx[&t]; row[j] = (row[j]+co) % p; }
        s.insert(row);
    }
    loop {
        let before = s.basis.len();
        let snapshot: Vec<Vec<u16>> = s.basis.clone();
        for v in snapshot.iter() {
            for xi in 0..n {
                let bit = 1u32 << xi;
                let mut prod = vec![0u16; ncols];
                let mut ok = true;
                for (j, &coef) in v.iter().enumerate() {
                    if coef == 0 { continue; }
                    let pm = mons[j] | bit;
                    if (pm.count_ones() as usize) > d { ok = false; break; }
                    let k = idx[&pm];
                    prod[k] = (prod[k] + coef) % p;
                }
                if ok && prod.iter().any(|&x| x != 0) { s.insert(prod); }
            }
        }
        if s.basis.len() == before { break; }
        if s.contains_const(idx[&0u32]) { return true; }
    }
    s.contains_const(idx[&0u32])
}

fn mind(n: usize, cls: &[[usize;3]], p: u16, dmax: usize, dyn_: bool) -> Option<usize> {
    (2..=dmax).find(|&d| if dyn_ { dynamic_refutes(n,cls,d,p) } else { static_refutes(n,cls,d,p) })
}

fn fano() -> Vec<[usize;3]> { vec![[0,1,2],[0,3,4],[0,5,6],[1,3,5],[1,4,6],[2,3,6],[2,4,5]] }
fn ag23() -> Vec<[usize;3]> { vec![[0,1,2],[3,4,5],[6,7,8],[0,3,6],[1,4,7],[2,5,8],
                                   [0,4,8],[1,5,6],[2,3,7],[0,5,7],[1,3,8],[2,4,6]] }
fn kt(k: usize) -> Vec<[usize;3]> {
    let mut v=Vec::new(); for a in 0..k { for b in a+1..k { for c in b+1..k { v.push([a,b,c]); } } } v }

fn main() {
    println!("faldec v13 - DYNAMIC PC degree vs STATIC Macaulay (Lean frame: §287, §309, §313)\n");
    println!("  instance            n   m   GF(2) stat/dyn   GF(3) stat/dyn   best dyn   dyn wins?");
    println!("  -----------------  --  --   --------------   --------------   --------   ---------");
    let cases: Vec<(&str, usize, Vec<[usize;3]>, usize)> = vec![
        ("K5 all triples",   5, kt(5), 5),
        ("K6 all triples",   6, kt(6), 5),
        ("Fano plane",       7, fano(), 7),
        ("AG(2,3) / STS(9)", 9, ag23(), 6),
    ];
    for (name, n, cls, dmax) in cases {
        print!("  {:<17}  {:>2}  {:>2}   ", name, n, cls.len());
        std::io::stdout().flush().ok();
        let f = |o: Option<usize>, dm: usize| match o { Some(d)=>format!("{}",d), None=>format!(">{}",dm) };
        let s2 = mind(n,&cls,2,dmax,false); let d2 = mind(n,&cls,2,dmax,true);
        let s3 = mind(n,&cls,3,dmax,false); let d3 = mind(n,&cls,3,dmax,true);
        let bestdyn = [d2,d3].iter().filter_map(|x| *x).min();
        let wins = (s2 != d2) || (s3 != d3);
        println!("{:>6} / {:<6}   {:>6} / {:<6}   {:>8}   {:>9}",
            f(s2,dmax), f(d2,dmax), f(s3,dmax), f(d3,dmax),
            f(bestdyn,dmax), if wins {"YES"} else {"no"});
        std::io::stdout().flush().ok();
    }
    println!("\nReading.  `dyn wins?` YES means static Macaulay understated the system §287 actually");
    println!("formalizes, and the project's degree figures should be the dynamic column.  `best dyn`");
    println!("is the honest degree a cooperative system over {{2,3}} would need on that instance.");
}
