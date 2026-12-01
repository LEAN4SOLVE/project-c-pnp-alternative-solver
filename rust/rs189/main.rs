// rs189 -- Fable 2026-12-01T00:50:00Z.  Project C, Sheet 010 / Path PNP-10, scaling test.
//
// QUESTION.  rs188 showed that at n = 16 projected gradient descent on the multilinear energy
// finds a box point with E < 1 on almost every satisfiable instance.  n = 16 is too small to
// separate anything.  The question that decides whether the "Ultimate Root" of CLAIM 239 is a
// route or a restatement is: does descent on the CONTINUOUS energy do anything that discrete
// local search on the SAME formula does not, and does it keep doing it as n grows?
//
// This run gives both solvers the SAME total step budget on the SAME random 3-CNF at the
// threshold density alpha = 4.26, for n up to 4096, and reports
//   PGD : best energy reached by multi-start projected gradient descent on E over the box,
//         and its violated-clause count after sign rounding;
//   WLK : best violated-clause count reached by multi-start WalkSAT on the vertices.
// No ground truth is used (exhaustive MAX-SAT is out of reach past n ~ 28), so nothing here is
// a claim about satisfiability; the comparison between the two columns is the measurement.

const RESTARTS: usize = 8;
const STEPS: usize = 1500;
const ETA: f64 = 0.10;
const INSTANCES: usize = 20;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545F4914F6CDD1D)
    }
    fn below(&mut self, k: usize) -> usize { (self.next() % (k as u64)) as usize }
    fn unit(&mut self) -> f64 { (self.next() >> 11) as f64 / ((1u64 << 53) as f64) }
}

struct Clause { v: [usize; 3], q: [f64; 3] }

fn gen(n: usize, m: usize, rng: &mut Rng) -> Vec<Clause> {
    let mut cs = Vec::with_capacity(m);
    for _ in 0..m {
        let a = rng.below(n);
        let mut b = rng.below(n); while b == a { b = rng.below(n); }
        let mut c = rng.below(n); while c == a || c == b { c = rng.below(n); }
        let q = [if rng.next() & 1 == 0 { 1.0 } else { -1.0 },
                 if rng.next() & 1 == 0 { 1.0 } else { -1.0 },
                 if rng.next() & 1 == 0 { 1.0 } else { -1.0 }];
        cs.push(Clause { v: [a, b, c], q });
    }
    cs
}

#[inline] fn defect(q: f64, x: f64) -> f64 { (1.0 - q * x) * 0.5 }

fn energy(cs: &[Clause], x: &[f64]) -> f64 {
    let mut e = 0.0;
    for cl in cs {
        e += defect(cl.q[0], x[cl.v[0]]) * defect(cl.q[1], x[cl.v[1]]) * defect(cl.q[2], x[cl.v[2]]);
    }
    e
}

fn sign_violations(cs: &[Clause], x: &[f64]) -> usize {
    let mut bad = 0;
    for cl in cs {
        let mut sat = false;
        for k in 0..3 {
            let s = if x[cl.v[k]] > 0.0 { 1.0 } else { -1.0 };
            if cl.q[k] * s == 1.0 { sat = true; break; }
        }
        if !sat { bad += 1 }
    }
    bad
}

fn pgd(cs: &[Clause], n: usize, rng: &mut Rng) -> (f64, usize) {
    let mut beste = f64::INFINITY;
    let mut bestv = cs.len();
    let mut x = vec![0.0f64; n];
    let mut g = vec![0.0f64; n];
    for _ in 0..RESTARTS {
        for i in 0..n { x[i] = 2.0 * rng.unit() - 1.0; }
        for _ in 0..STEPS {
            for i in 0..n { g[i] = 0.0 }
            for cl in cs {
                let d0 = defect(cl.q[0], x[cl.v[0]]);
                let d1 = defect(cl.q[1], x[cl.v[1]]);
                let d2 = defect(cl.q[2], x[cl.v[2]]);
                g[cl.v[0]] += -0.5 * cl.q[0] * d1 * d2;
                g[cl.v[1]] += -0.5 * cl.q[1] * d0 * d2;
                g[cl.v[2]] += -0.5 * cl.q[2] * d0 * d1;
            }
            for i in 0..n {
                let mut xi = x[i] - ETA * g[i];
                if xi > 1.0 { xi = 1.0 } if xi < -1.0 { xi = -1.0 }
                x[i] = xi;
            }
        }
        let e = energy(cs, &x);
        if e < beste { beste = e; bestv = sign_violations(cs, &x); }
    }
    (beste, bestv)
}

/// WalkSAT on the vertices, same restart count, STEPS * n flips per restart so that both
/// solvers touch the formula the same number of times.
fn walksat(cs: &[Clause], n: usize, rng: &mut Rng) -> usize {
    let mut best = cs.len();
    let mut a = vec![false; n];
    // clause lists per variable
    let mut occ: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (j, cl) in cs.iter().enumerate() { for k in 0..3 { occ[cl.v[k]].push(j) } }
    let sat_of = |a: &Vec<bool>, cl: &Clause| -> bool {
        for k in 0..3 {
            let s = if a[cl.v[k]] { 1.0 } else { -1.0 };
            if cl.q[k] * s == 1.0 { return true }
        }
        false
    };
    for _ in 0..RESTARTS {
        for i in 0..n { a[i] = rng.next() & 1 == 0 }
        let mut unsat: Vec<usize> = (0..cs.len()).filter(|&j| !sat_of(&a, &cs[j])).collect();
        if unsat.len() < best { best = unsat.len() }
        for _ in 0..(STEPS * n) {
            if unsat.is_empty() { break }
            let pick = unsat[rng.below(unsat.len())];
            // choose the variable in that clause whose flip breaks fewest clauses, 50% noise
            let cl = &cs[pick];
            let var = if rng.unit() < 0.5 {
                cl.v[rng.below(3)]
            } else {
                let mut bestvar = cl.v[0];
                let mut bestbreak = usize::MAX;
                for k in 0..3 {
                    let v = cl.v[k];
                    a[v] = !a[v];
                    let brk = occ[v].iter().filter(|&&j| !sat_of(&a, &cs[j])).count();
                    a[v] = !a[v];
                    if brk < bestbreak { bestbreak = brk; bestvar = v }
                }
                bestvar
            };
            a[var] = !a[var];
            unsat = occ[var].iter().cloned().filter(|&j| !sat_of(&a, &cs[j]))
                .chain(unsat.iter().cloned().filter(|&j| !occ[var].contains(&j)))
                .collect();
            unsat.sort_unstable(); unsat.dedup();
            if unsat.len() < best { best = unsat.len(); if best == 0 { return 0 } }
        }
    }
    best
}

fn main() {
    println!("rs189  Fable 2026-12-01T00:50:00Z  alpha=4.26  restarts={} pgd_steps={} eta={} instances={}",
             RESTARTS, STEPS, ETA, INSTANCES);
    println!("   n     m   PGD_meanE  PGD_minE  PGD_E<1  PGD_signviol  WLK_meanviol  WLK_zero");
    let mut rng = Rng(0xDEADBEEF12345677);
    for &n in &[16usize, 32, 64, 128, 256, 512, 1024] {
        let m = (4.26 * n as f64).round() as usize;
        let mut se = 0.0; let mut mine = f64::INFINITY; let mut below = 0usize;
        let mut sv = 0usize; let mut swv = 0usize; let mut wzero = 0usize;
        for _ in 0..INSTANCES {
            let cs = gen(n, m, &mut rng);
            let (e, v) = pgd(&cs, n, &mut rng);
            se += e; if e < mine { mine = e } if e < 1.0 { below += 1 }
            sv += v;
            let w = walksat(&cs, n, &mut rng);
            swv += w; if w == 0 { wzero += 1 }
        }
        println!("{:>4} {:>5} {:>11.2} {:>9.3} {:>8} {:>13.2} {:>13.2} {:>9}",
                 n, m, se / INSTANCES as f64, mine, below,
                 sv as f64 / INSTANCES as f64,
                 swv as f64 / INSTANCES as f64, wzero);
    }
    println!("# PGD_E<1     : instances where projected gradient descent reached energy below 1");
    println!("# PGD_signviol: clauses left violated by the sign rounding of PGD's best point");
    println!("# WLK_zero    : instances WalkSAT solved outright (0 violated clauses)");
}
