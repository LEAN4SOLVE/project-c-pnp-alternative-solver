// rs188 -- Fable 2026-12-01T00:40:00Z.  Project C, Sheet 010 / Path PNP-10.
//
// QUESTION.  headline_gap_one (and CLAIM 239's "Ultimate Root") says a distinct-variable 3-CNF
// is satisfiable exactly when some point of the box [-1,1]^n has multilinear energy E(x) < 1.
// The identity is proved.  The only thing it leaves is: HOW HARD IS IT TO FIND THAT POINT?
// This run measures that directly.  For random 3-CNF at several clause densities it computes
//   (a) the exact MAX-SAT optimum by exhaustive search over all 2^n assignments, and
//   (b) the best energy reached by projected gradient descent on E over the box, multi-start,
// and reports how often (b) gets below 1 when (a) says it can, plus the number of clauses that
// the SIGN rounding of the best point leaves violated (section 194.5c bounds this by 7 once
// E < 1, and by 8/(1+eta)^3 with coordinate margin eta, section 195.4a).
//
// No floating-point claim is made about the exact optimum: (a) is integer counting.  (b) is
// f64 and is reported as a measurement of a numerical method, not as a proof of anything.

const N: usize = 16;
const RESTARTS: usize = 10;
const STEPS: usize = 1000;
const ETA: f64 = 0.10;
const INSTANCES: usize = 50;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        // xorshift64*
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545F4914F6CDD1D)
    }
    fn below(&mut self, k: usize) -> usize { (self.next() % (k as u64)) as usize }
    fn unit(&mut self) -> f64 { (self.next() >> 11) as f64 / ((1u64 << 53) as f64) }
}

#[derive(Clone)]
struct Clause { v: [usize; 3], q: [f64; 3] }

fn gen_formula(m: usize, rng: &mut Rng) -> Vec<Clause> {
    let mut cs = Vec::with_capacity(m);
    for _ in 0..m {
        // three DISTINCT variables, as ClauseSystem.Distinct requires
        let a = rng.below(N);
        let mut b = rng.below(N);
        while b == a { b = rng.below(N); }
        let mut c = rng.below(N);
        while c == a || c == b { c = rng.below(N); }
        let q = [if rng.next() & 1 == 0 { 1.0 } else { -1.0 },
                 if rng.next() & 1 == 0 { 1.0 } else { -1.0 },
                 if rng.next() & 1 == 0 { 1.0 } else { -1.0 }];
        cs.push(Clause { v: [a, b, c], q });
    }
    cs
}

/// exact MAX-SAT optimum: minimum number of violated clauses over all 2^N assignments
fn exact_opt(cs: &[Clause]) -> usize {
    let mut best = cs.len();
    for mask in 0u32..(1u32 << N) {
        let mut bad = 0usize;
        for cl in cs {
            let mut sat = false;
            for k in 0..3 {
                let bit = (mask >> cl.v[k]) & 1 == 1;       // true  -> spin +1
                let spin = if bit { 1.0 } else { -1.0 };
                if cl.q[k] * spin > 0.0 { sat = true; break; }
            }
            if !sat { bad += 1; }
        }
        if bad < best { best = bad; if best == 0 { break; } }
    }
    best
}

#[inline]
fn defect(q: f64, x: f64) -> f64 { (1.0 - q * x) * 0.5 }

fn energy(cs: &[Clause], x: &[f64; N]) -> f64 {
    let mut e = 0.0;
    for cl in cs {
        e += defect(cl.q[0], x[cl.v[0]]) * defect(cl.q[1], x[cl.v[1]]) * defect(cl.q[2], x[cl.v[2]]);
    }
    e
}

/// violated clauses under the SIGN rounding of x (signVertex: +1 iff x_i > 0)
fn sign_violations(cs: &[Clause], x: &[f64; N]) -> usize {
    let mut bad = 0;
    for cl in cs {
        let mut sat = false;
        for k in 0..3 {
            let s = if x[cl.v[k]] > 0.0 { 1.0 } else { -1.0 };
            if cl.q[k] * s == 1.0 { sat = true; break; }
        }
        if !sat { bad += 1; }
    }
    bad
}

/// projected gradient descent on the multilinear energy over the box
fn pgd(cs: &[Clause], rng: &mut Rng) -> ([f64; N], f64) {
    let mut bestx = [0.0f64; N];
    let mut beste = f64::INFINITY;
    for _ in 0..RESTARTS {
        let mut x = [0.0f64; N];
        for i in 0..N { x[i] = 2.0 * rng.unit() - 1.0; }
        for _ in 0..STEPS {
            let mut g = [0.0f64; N];
            for cl in cs {
                let d = [defect(cl.q[0], x[cl.v[0]]),
                         defect(cl.q[1], x[cl.v[1]]),
                         defect(cl.q[2], x[cl.v[2]])];
                // d/dx_i of d_i = -q_i/2
                g[cl.v[0]] += -0.5 * cl.q[0] * d[1] * d[2];
                g[cl.v[1]] += -0.5 * cl.q[1] * d[0] * d[2];
                g[cl.v[2]] += -0.5 * cl.q[2] * d[0] * d[1];
            }
            for i in 0..N {
                let mut xi = x[i] - ETA * g[i];
                if xi > 1.0 { xi = 1.0 }
                if xi < -1.0 { xi = -1.0 }
                x[i] = xi;
            }
        }
        let e = energy(cs, &x);
        if e < beste { beste = e; bestx = x; }
    }
    (bestx, beste)
}

fn main() {
    println!("rs188  Fable 2026-12-01T00:40:00Z  n={} restarts={} steps={} eta={} instances/alpha={}",
             N, RESTARTS, STEPS, ETA, INSTANCES);
    println!("alpha  m   sat   pgd_found  mean_opt  mean_bestE  minE  signviol@bestE<1  maxviol");
    let mut rng = Rng(0x9E3779B97F4A7C15);
    for &alpha in &[3.0f64, 4.0, 4.26, 5.0] {
        let m = (alpha * N as f64).round() as usize;
        let mut sat = 0usize;
        let mut found = 0usize;
        let mut sum_opt = 0usize;
        let mut sum_best = 0.0f64;
        let mut min_best = f64::INFINITY;
        let mut viol_when_below1 = 0usize;
        let mut max_viol = 0usize;
        let mut below1 = 0usize;
        for _ in 0..INSTANCES {
            let cs = gen_formula(m, &mut rng);
            let opt = exact_opt(&cs);
            if opt == 0 { sat += 1; }
            let (x, e) = pgd(&cs, &mut rng);
            sum_opt += opt;
            sum_best += e;
            if e < min_best { min_best = e; }
            if e < 1.0 {
                below1 += 1;
                let v = sign_violations(&cs, &x);
                viol_when_below1 += v;
                if v > max_viol { max_viol = v; }
                if opt == 0 { found += 1; }
            }
        }
        println!("{:>5} {:>3} {:>5} {:>10} {:>9.2} {:>11.3} {:>6.3} {:>17} {:>7}",
                 alpha, m, sat, found,
                 sum_opt as f64 / INSTANCES as f64,
                 sum_best / INSTANCES as f64,
                 min_best,
                 if below1 > 0 { viol_when_below1 as f64 / below1 as f64 } else { 0.0 },
                 max_viol);
    }
    println!("# sat        : instances with MAX-SAT optimum 0 (exhaustive over 2^{} assignments)", N);
    println!("# pgd_found  : satisfiable instances where multi-start PGD reached E < 1");
    println!("# signviol   : mean violated clauses under sign rounding at points with E < 1");
    println!("#              section 194.5c proves this is at most 7 for every such point.");
}
