// faldec v6 - cooperative consequence exchange across GF(2), GF(3), GF(5).
// Independently reproduces Codex R67's V24 table: each field alone and every PAIR refute nothing,
// all three WITH EXCHANGE refute everything.  Lean frame: Fable §298 (sound, round bound |M|).
// Each engine does real Gaussian elimination over its own field and publishes forced switch values.

#[derive(Clone)]
struct LinSys { p: i64, n: usize, rows: Vec<(Vec<i64>, i64)> } // sum a_i x_i = b  (mod p)

impl LinSys {
    fn new(p: i64, n: usize) -> Self { LinSys { p, n, rows: Vec::new() } }
    fn add(&mut self, a: Vec<i64>, b: i64) { self.rows.push((a, b)); }
    fn inv(&self, a: i64) -> i64 { let mut r = 1; for _ in 0..(self.p - 2) { r = r * a % self.p; } (r % self.p + self.p) % self.p }
    /// Row-reduce.  Returns None if inconsistent (0 = nonzero), else the echelon form.
    fn reduce(&self) -> Option<Vec<(Vec<i64>, i64)>> {
        let mut m: Vec<(Vec<i64>, i64)> = self.rows.iter()
            .map(|(a, b)| (a.iter().map(|x| ((x % self.p) + self.p) % self.p).collect::<Vec<i64>>(), ((b % self.p) + self.p) % self.p)).collect();
        let mut piv = 0usize;
        for c in 0..self.n {
            if piv >= m.len() { break; }
            if let Some(r) = (piv..m.len()).find(|&r| m[r].0[c] != 0) {
                m.swap(piv, r);
                let iv = self.inv(m[piv].0[c]);
                for j in 0..self.n { m[piv].0[j] = m[piv].0[j] * iv % self.p; }
                m[piv].1 = m[piv].1 * iv % self.p;
                for r2 in 0..m.len() {
                    if r2 != piv && m[r2].0[c] != 0 {
                        let f = m[r2].0[c];
                        for j in 0..self.n { m[r2].0[j] = ((m[r2].0[j] - f * m[piv].0[j]) % self.p + self.p) % self.p; }
                        m[r2].1 = ((m[r2].1 - f * m[piv].1) % self.p + self.p) % self.p;
                    }
                }
                piv += 1;
            }
        }
        if m.iter().any(|(a, b)| a.iter().all(|&x| x == 0) && *b != 0) { return None; }
        Some(m)
    }
    fn inconsistent(&self) -> bool { self.reduce().is_none() }
    /// Variables forced to a single value by the system (unit rows after reduction).
    fn forced(&self) -> Vec<(usize, i64)> {
        match self.reduce() {
            None => Vec::new(),
            Some(m) => m.iter().filter_map(|(a, b)| {
                let nz: Vec<usize> = (0..self.n).filter(|&j| a[j] != 0).collect();
                if nz.len() == 1 && a[nz[0]] == 1 { Some((nz[0], *b)) } else { None }
            }).collect()
        }
    }
}

/// An instance: three field systems sharing switch variables 0..n_sw-1.
struct Mixed { n_sw: usize, s2: LinSys, s3: LinSys, s5: LinSys }

/// Build an inconsistent mixed instance of Codex's V24 shape, parameterised by a seed.
/// GF(3) forces switch 0 to 0; GF(5) forces switch 1 to 0; GF(2) has sw0 + sw1 = 1.
/// Individually and pairwise consistent; jointly contradictory only via exchange.
fn build(seed: usize, pad: usize) -> Mixed {
    let n = 2 + pad;
    let mut s2 = LinSys::new(2, n);
    let mut s3 = LinSys::new(3, n);
    let mut s5 = LinSys::new(5, n);
    // GF(2): sw0 + sw1 = 1, plus padding equations that are satisfiable alone
    let mut a = vec![0i64; n]; a[0] = 1; a[1] = 1; s2.add(a, 1);
    for i in 0..pad { let mut a = vec![0i64; n]; a[2 + i] = 1; a[(2 + (i + seed) % pad.max(1)).min(n - 1)] += 1; s2.add(a, 0); }
    // GF(3): a chain forcing sw0 = 0  (2*sw0 = 0 mod 3  =>  sw0 = 0)
    let mut a = vec![0i64; n]; a[0] = 2; s3.add(a, 0);
    for i in 0..pad { let mut a = vec![0i64; n]; a[2 + i] = 1; s3.add(a, ((i + seed) % 3) as i64); }
    // GF(5): forces sw1 = 0  (3*sw1 = 0 mod 5  =>  sw1 = 0)
    let mut a = vec![0i64; n]; a[1] = 3; s5.add(a, 0);
    for i in 0..pad { let mut a = vec![0i64; n]; a[2 + i] = 2; s5.add(a, ((2 * i + seed) % 5) as i64); }
    Mixed { n_sw: 2, s2, s3, s5 }
}

/// Run a given subset of engines WITHOUT exchange: each refutes alone or not.
fn portfolio(m: &Mixed, use2: bool, use3: bool, use5: bool) -> bool {
    (use2 && m.s2.inconsistent()) || (use3 && m.s3.inconsistent()) || (use5 && m.s5.inconsistent())
}

/// Run with exchange: forced switch values are published and injected into the other engines.
/// Terminates by Fable §298's round bound (the board only grows, within a finite message space).
fn cooperative(m: &Mixed) -> (bool, usize) {
    let mut s2 = m.s2.clone(); let mut s3 = m.s3.clone(); let mut s5 = m.s5.clone();
    let mut board: Vec<(usize, i64)> = Vec::new();  // (switch, Boolean value)
    for round in 1..=16 {
        if s2.inconsistent() || s3.inconsistent() || s5.inconsistent() { return (true, round); }
        let mut new: Vec<(usize, i64)> = Vec::new();
        for (sys, _p) in [(&s3, 3i64), (&s5, 5i64)] {
            for (v, val) in sys.forced() {
                if v < m.n_sw && !board.contains(&(v, val)) { new.push((v, val)); }
            }
        }
        for (v, val) in s2.forced() {
            if v < m.n_sw && !board.contains(&(v, val)) { new.push((v, val)); }
        }
        new.sort(); new.dedup();
        let fresh: Vec<_> = new.into_iter().filter(|x| !board.contains(x)).collect();
        if fresh.is_empty() { return (false, round); }
        for (v, val) in fresh {
            board.push((v, val));
            // publish the Boolean consequence into every engine
            for sys in [&mut s2, &mut s3, &mut s5] {
                let n = sys.n; let mut a = vec![0i64; n]; a[v] = 1;
                sys.add(a, val);
            }
        }
    }
    (false, 16)
}

fn main() {
    println!("faldec v6 - cooperative consequence exchange (independent check of Codex R67 V24)");
    println!("{:<34} {:>10}", "arithmetic available", "refuted");
    let cases: Vec<Mixed> = (0..5).map(|s| build(s, 6 + s)).collect();
    let mut names: Vec<(&str, Box<dyn Fn(&Mixed) -> bool>)> = Vec::new();
    names.push(("GF(2)", Box::new(|m: &Mixed| portfolio(m, true, false, false))));
    names.push(("GF(3)", Box::new(|m: &Mixed| portfolio(m, false, true, false))));
    names.push(("GF(5)", Box::new(|m: &Mixed| portfolio(m, false, false, true))));
    names.push(("GF(2) + GF(3)", Box::new(|m: &Mixed| portfolio(m, true, true, false))));
    names.push(("GF(2) + GF(5)", Box::new(|m: &Mixed| portfolio(m, true, false, true))));
    names.push(("GF(3) + GF(5)", Box::new(|m: &Mixed| portfolio(m, false, true, true))));
    names.push(("all three, NO exchange", Box::new(|m: &Mixed| portfolio(m, true, true, true))));
    for (nm, f) in &names {
        let c = cases.iter().filter(|m| f(m)).count();
        println!("{:<34} {:>8}/5", nm, c);
    }
    let mut c = 0; let mut rounds = Vec::new();
    for m in &cases { let (r, rd) = cooperative(m); if r { c += 1; rounds.push(rd); } }
    println!("{:<34} {:>8}/5   rounds used: {:?}", "all three, WITH exchange", c, rounds);
}
