// Sonnet — Rust sandbox for P-vs-NP experiments (zero dependencies). Compile: rustc -O sandbox_eureka.rs
// Purpose: DISCOVER numerical relationships about the sheet's energy landscape, then hand them to Lean.
// Experiments (each prints a table):
//   X1 planted literal-agreement frequency (conjecture 4/7) and majority-vote recovery of the planted assignment
//   X2 multilinear rounding test: E(round(x)) <= E(x) for random box points (conjecture eureka-rounding)
//   X3 energy at random vertices: mean violated fraction (conjecture 1/8)
//   X4 the sheet's solver: success vs N and alpha; energy level at stop; "E<1 => rounding solves" check
//   X5 conditional-expectation rounding from the origin: violated fraction after rounding
use std::env;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 }
    fn below(&mut self, n: usize) -> usize { (self.next() % n as u64) as usize }
    fn unit(&mut self) -> f64 { (self.next() >> 11) as f64 / (1u64 << 53) as f64 }
}

#[derive(Clone, Copy)]
struct Cl { v: [usize; 3], q: [f64; 3] }

fn planted(n: usize, m: usize, rng: &mut Rng) -> (Vec<Cl>, Vec<f64>) {
    let p: Vec<f64> = (0..n).map(|_| if rng.next() & 1 == 0 { 1.0 } else { -1.0 }).collect();
    let mut cls = Vec::with_capacity(m);
    while cls.len() < m {
        let v0 = rng.below(n);
        let mut v1 = rng.below(n); while v1 == v0 { v1 = rng.below(n); }
        let mut v2 = rng.below(n); while v2 == v0 || v2 == v1 { v2 = rng.below(n); }
        let q = [0, 1, 2].map(|_| if rng.next() & 1 == 0 { 1.0 } else { -1.0 });
        let v = [v0, v1, v2];
        if (0..3).any(|k| q[k] * p[v[k]] > 0.0) { cls.push(Cl { v, q }); }
    }
    (cls, p)
}
fn uniform(n: usize, m: usize, rng: &mut Rng) -> Vec<Cl> {
    let mut cls = Vec::with_capacity(m);
    while cls.len() < m {
        let v0 = rng.below(n);
        let mut v1 = rng.below(n); while v1 == v0 { v1 = rng.below(n); }
        let mut v2 = rng.below(n); while v2 == v0 || v2 == v1 { v2 = rng.below(n); }
        let q = [0, 1, 2].map(|_| if rng.next() & 1 == 0 { 1.0 } else { -1.0 });
        cls.push(Cl { v: [v0, v1, v2], q });
    }
    cls
}
fn d(q: f64, x: f64) -> f64 { (1.0 - q * x) / 2.0 }
fn ce(c: &Cl, x: &[f64]) -> f64 { (0..3).map(|k| d(c.q[k], x[c.v[k]])).product() }
fn energy(cls: &[Cl], x: &[f64]) -> f64 { cls.iter().map(|c| ce(c, x)).sum() }
fn violated(cls: &[Cl], x: &[f64]) -> usize { cls.iter().filter(|c| (0..3).all(|k| c.q[k] * x[c.v[k]] <= 0.0)).count() }

// multilinear coordinate rounding (conditional expectations): endpoint with smaller energy
fn round_all(cls: &[Cl], x0: &[f64]) -> Vec<f64> {
    let mut x = x0.to_vec();
    for i in 0..x.len() {
        x[i] = 1.0; let e1 = energy(cls, &x);
        x[i] = -1.0; let e2 = energy(cls, &x);
        x[i] = if e1 <= e2 { 1.0 } else { -1.0 };
    }
    x
}

// the sheet's solver, in floats, with bounded memory option
fn flow(cls: &[Cl], n: usize, steps: usize, h: f64, gamma: f64, delta: f64, rng: &mut Rng, bounded: bool) -> (Vec<f64>, usize, f64) {
    let m = cls.len();
    let mut x: Vec<f64> = (0..n).map(|_| 2.0 * rng.unit() - 1.0).collect();
    let mut a = vec![1.0f64; m];
    let mut best = f64::MAX;
    for t in 0..steps {
        let e = energy(cls, &x);
        if e < best { best = e; }
        if e < 1.0 - 1e-9 { return (x, t, best); }
        let mut f = vec![0.0f64; n];
        for (j, c) in cls.iter().enumerate() {
            for k in 0..3 {
                let cof = d(c.q[(k + 1) % 3], x[c.v[(k + 1) % 3]]) * d(c.q[(k + 2) % 3], x[c.v[(k + 2) % 3]]);
                f[c.v[k]] += a[j] * c.q[k] / 2.0 * cof;
            }
            let cj = ce(c, &x);
            a[j] = if bounded { a[j] + h * gamma * (cj - delta * (a[j] - 1.0)) } else { (a[j] + h * gamma * a[j] * (cj - delta)).max(1.0).min(1e6) };
            if bounded { a[j] = a[j].clamp(1.0, 1.0 + 1.0 / delta); }
        }
        for i in 0..n { x[i] = (x[i] + h * f[i]).clamp(-1.0, 1.0); }
    }
    (x, steps, best)
}


fn walksat(cls: &[Cl], n: usize, flips: usize, rng: &mut Rng) -> bool {
    let mut x: Vec<f64> = (0..n).map(|_| if rng.next() & 1 == 0 { 1.0 } else { -1.0 }).collect();
    for _ in 0..flips {
        let unsat: Vec<usize> = (0..cls.len()).filter(|&j| (0..3).all(|k| cls[j].q[k] * x[cls[j].v[k]] <= 0.0)).collect();
        if unsat.is_empty() { return true; }
        let c = &cls[unsat[rng.below(unsat.len())]];
        let k = if rng.unit() < 0.4 { rng.below(3) } else {
            let mut best = (usize::MAX, 0);
            for k in 0..3 { let i = c.v[k]; x[i] = -x[i]; let u = violated(cls, &x); x[i] = -x[i]; if u < best.0 { best = (u, k); } }
            best.1 };
        let i = c.v[k]; x[i] = -x[i];
    }
    false
}

// WalkSAT from a given start; returns (solved, flips_used, final_assignment)
fn walksat_from(cls: &[Cl], start: &[f64], flips: usize, rng: &mut Rng) -> (bool, usize, Vec<f64>) {
    let mut x = start.to_vec();
    for t in 0..flips {
        let unsat: Vec<usize> = (0..cls.len()).filter(|&j| (0..3).all(|k| cls[j].q[k] * x[cls[j].v[k]] <= 0.0)).collect();
        if unsat.is_empty() { return (true, t, x); }
        let c = &cls[unsat[rng.below(unsat.len())]];
        let k = if rng.unit() < 0.4 { rng.below(3) } else {
            let mut best = (usize::MAX, 0);
            for k in 0..3 { let i = c.v[k]; x[i] = -x[i]; let u = violated(cls, &x); x[i] = -x[i]; if u < best.0 { best = (u, k); } }
            best.1 };
        let i = c.v[k]; x[i] = -x[i];
    }
    (false, flips, x)
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let which = args.get(1).map(|s| s.as_str()).unwrap_or("all");
    let mut rng = Rng(0x9E3779B97F4A7C15);

    if which == "all" || which == "x1" {
        println!("# X1 planted literal agreement (Lean conjecture 4/7=0.5714) and majority-vote recovery, alpha=4.267");
        println!("N | agree_freq | majority_vote_accuracy | majority_vote_violated_frac");
        for &n in &[50usize, 100, 200, 400, 800, 1600] {
            let m = (n as f64 * 4.267) as usize;
            let (mut ag, mut tot, mut acc, mut vf) = (0usize, 0usize, 0.0, 0.0);
            let reps = 20;
            for _ in 0..reps {
                let (cls, p) = planted(n, m, &mut rng);
                let mut score = vec![0.0f64; n];
                for c in &cls { for k in 0..3 { tot += 1; if c.q[k] * p[c.v[k]] > 0.0 { ag += 1; } score[c.v[k]] += c.q[k]; } }
                let x: Vec<f64> = score.iter().map(|&s| if s >= 0.0 { 1.0 } else { -1.0 }).collect();
                acc += (0..n).filter(|&i| x[i] == p[i]).count() as f64 / n as f64;
                vf += violated(&cls, &x) as f64 / m as f64;
            }
            println!("{} | {:.4} | {:.4} | {:.4}", n, ag as f64 / tot as f64, acc / reps as f64, vf / reps as f64);
        }
    }
    if which == "all" || which == "x2" {
        println!("# X2 rounding monotonicity: fraction of random box points with E(round x) <= E(x) (conjecture: 1.0)");
        let mut bad = 0usize; let mut tot = 0usize; let mut gap_max: f64 = 0.0; let mut gap_sum = 0.0;
        for &n in &[10usize, 30, 100] { for _ in 0..300 {
            let m = (n as f64 * 4.267) as usize;
            let cls = uniform(n, m, &mut rng);
            let x: Vec<f64> = (0..n).map(|_| 2.0 * rng.unit() - 1.0).collect();
            let e = energy(&cls, &x); let r = round_all(&cls, &x); let er = energy(&cls, &r);
            tot += 1; if er > e + 1e-9 { bad += 1; }
            gap_sum += e - er; if e - er > gap_max { gap_max = e - er; }
        } }
        println!("trials {} violations {} mean(E-E_round) {:.3} max {:.3}", tot, bad, gap_sum / tot as f64, gap_max);
    }
    if which == "all" || which == "x3" {
        println!("# X3 mean violated fraction at uniformly random vertices (conjecture 1/8 = 0.125)");
        for &n in &[20usize, 100, 500] {
            let m = (n as f64 * 4.267) as usize; let mut s = 0.0; let reps = 400;
            for _ in 0..reps { let cls = uniform(n, m, &mut rng);
                let x: Vec<f64> = (0..n).map(|_| if rng.next() & 1 == 0 { 1.0 } else { -1.0 }).collect();
                s += violated(&cls, &x) as f64 / m as f64; }
            println!("N {} mean violated fraction {:.4}", n, s / reps as f64);
        }
    }
    if which == "all" || which == "x4" {
        println!("# X4 float flow (bounded memory h=0.2 gamma=1 delta=0.05): success = reached E<1 within 4000 steps; then rounding must give SAT");
        println!("alpha | N | planted: success_rate | median_steps | round_ok_after_success | uniform(random): success_rate");
        for &alpha in &[3.0f64, 4.0, 4.267] { for &n in &[20usize, 40, 80, 160] {
            let m = (n as f64 * alpha) as usize; let reps = 40;
            let (mut ok, mut roundok, mut ok_u) = (0, 0, 0); let mut steps = vec![];
            for _ in 0..reps {
                let (cls, _p) = planted(n, m, &mut rng);
                let (x, t, _b) = flow(&cls, n, 4000, 0.2, 1.0, 0.05, &mut rng, true);
                if energy(&cls, &x) < 1.0 - 1e-9 { ok += 1; steps.push(t); let r = round_all(&cls, &x); if violated(&cls, &r) == 0 { roundok += 1; } }
                let cu = uniform(n, m, &mut rng);
                let (xu, _t, _b) = flow(&cu, n, 4000, 0.2, 1.0, 0.05, &mut rng, true);
                if energy(&cu, &xu) < 1.0 - 1e-9 { ok_u += 1; }
            }
            steps.sort(); let med = if steps.is_empty() { 0 } else { steps[steps.len() / 2] };
            println!("{:.3} | {} | {}/{} | {} | {}/{} | {}/{} (uniform includes unsat)", alpha, n, ok, reps, med, roundok, ok, ok_u, reps);
        } }
    }
    if which == "all" || which == "x5" {
        println!("# X5 conditional-expectation rounding from the ORIGIN: violated fraction (energy at origin is M/8 exactly)");
        for &n in &[50usize, 200, 800] {
            let m = (n as f64 * 4.267) as usize; let reps = 20; let (mut vf, mut e0) = (0.0, 0.0);
            for _ in 0..reps { let cls = uniform(n, m, &mut rng); let z = vec![0.0f64; n];
                e0 += energy(&cls, &z) / m as f64; let r = round_all(&cls, &z); vf += violated(&cls, &r) as f64 / m as f64; }
            println!("N {} E(origin)/M {:.4} violated_after_rounding/M {:.4}", n, e0 / reps as f64, vf / reps as f64);
        }
    }

    if which == "all" || which == "x6" {
        println!("# X6 scaling of the float flow on planted alpha=4.267 (bounded memory), median steps to E<1 and success");
        println!("N | success | median_steps | max_steps");
        for &n in &[40usize, 80, 160, 320, 640] {
            let m = (n as f64 * 4.267) as usize; let reps = 12; let mut st = vec![]; let mut ok = 0;
            for _ in 0..reps { let (cls, _p) = planted(n, m, &mut rng);
                let (x, t, _b) = flow(&cls, n, 6000, 0.2, 1.0, 0.05, &mut rng, true);
                if energy(&cls, &x) < 1.0 - 1e-9 { ok += 1; st.push(t); } }
            st.sort(); let med = if st.is_empty() { 0 } else { st[st.len() / 2] }; let mx = st.last().copied().unwrap_or(0);
            println!("{} | {}/{} | {} | {}", n, ok, reps, med, mx);
        }
    }
    if which == "all" || which == "x7" {
        println!("# X7 UNIFORM random 3-SAT: instances WalkSAT proves satisfiable (SAT-only), then flow success; stalled energy of failures");
        println!("alpha | N | sat_found_by_walksat | flow_success_on_those | stalled_energy_hist(E in [1,2),[2,3),>=3)");
        for &alpha in &[3.5f64, 4.0, 4.2] { for &n in &[40usize, 80] {
            let m = (n as f64 * alpha) as usize; let (mut sat, mut ok) = (0, 0); let mut hist = [0usize; 3];
            for _ in 0..150 { let cls = uniform(n, m, &mut rng);
                if !walksat(&cls, n, 20000, &mut rng) { continue; } sat += 1;
                let (x, _t, _b) = flow(&cls, n, 4000, 0.2, 1.0, 0.05, &mut rng, true); let e = energy(&cls, &x);
                if e < 1.0 - 1e-9 { ok += 1; } else if e < 2.0 - 1e-9 { hist[0] += 1; } else if e < 3.0 - 1e-9 { hist[1] += 1; } else { hist[2] += 1; } }
            println!("{:.1} | {} | {} | {} | {:?}", alpha, n, sat, ok, hist);
        } }
    }

    if which == "all" || which == "x8" {
        println!("# X8 flow-rounded vertex as WARM START for WalkSAT vs random start (uniform alpha=4.2, SAT-certified); also violated count of the rounded flow state and Hamming distance to the solution WalkSAT finds");
        println!("N | inst | flow_E<1 (rest = FAILURES, stats on failures only) | median_flips_warm | median_flips_random | median_viol_after_round | median_hamming_to_found_solution/N");
        for &n in &[60usize, 120] {
            let m = (n as f64 * 4.2) as usize;
            let (mut cnt, mut fl1) = (0, 0);
            let (mut warm, mut rand_, mut viol, mut ham) = (vec![], vec![], vec![], vec![]);
            for _ in 0..120 {
                let cls = uniform(n, m, &mut rng);
                if !walksat(&cls, n, 20000, &mut rng) { continue; }
                cnt += 1;
                let (x, _t, _b) = flow(&cls, n, 1500, 0.2, 1.0, 0.05, &mut rng, true);
                if energy(&cls, &x) < 1.0 - 1e-9 { fl1 += 1; continue; }
                let r = round_all(&cls, &x);
                viol.push(violated(&cls, &r));
                let (ok1, f1, sol) = walksat_from(&cls, &r, 50000, &mut rng);
                let rnd: Vec<f64> = (0..n).map(|_| if rng.next() & 1 == 0 { 1.0 } else { -1.0 }).collect();
                let (ok2, f2, _) = walksat_from(&cls, &rnd, 50000, &mut rng);
                if ok1 { warm.push(f1); let h = (0..n).filter(|&i| sol[i] != r[i]).count(); ham.push(h); }
                if ok2 { rand_.push(f2); }
            }
            warm.sort(); rand_.sort(); viol.sort(); ham.sort();
            let med = |v: &Vec<usize>| if v.is_empty() { 0 } else { v[v.len() / 2] };
            println!("{} | {} | {} | {} | {} | {} | {:.3}", n, cnt, fl1, med(&warm), med(&rand_), med(&viol), med(&ham) as f64 / n as f64);
        }
    }
}
