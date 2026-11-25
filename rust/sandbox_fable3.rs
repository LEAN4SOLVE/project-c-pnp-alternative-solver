// sandbox_fable3.rs — Fable · 2026-11-25T05:50Z (UTC)
// Target: the ONE open inequality left in Path PNP-1 after §66 of lean/ProjectC.lean.
//
// §66 proves:  if one epoch lowers the total energy by at least 1/P whenever E >= 1,
// then from the centroid (E = M/8) the energy is below 1 within M*ceil(P) epochs, and
// the §39 decoder then returns an exact satisfying assignment.  So the entire Keystone
// is now the LOCAL question: is the per-epoch drop an inverse POLYNOMIAL?
//
// G1 plain clipped gradient descent on the total energy E
// G2 clipped gradient descent on the soft-max potential V = log_b( sum_m b^{C_m} ), b = M^8
// G3 G2 plus bounded memory a_m (the DLM/SAPS law proved exact in §66)
// G6 signed mean over EXECUTED epochs and the conditional-expectation decoder (GPT Astra 0030)
// G4 stall census: epochs where the drop falls below 1e-12 while E >= 1  (a stall at E >= 1
//    REFUTES the per-epoch drop for that dynamic; it does not refute PNP-1 for every dynamic)
// G5 decoder check: whenever E < 1 is reached, round and verify every clause (checks §39)
//
// Logarithm convention (project rule): no bare log/ln anywhere.  lbc(b, c, X) = log_b(X) * log_c(b)
// with variable base b and constant base c; the factor log_c(b) is the corrective scaling term,
// and for c = e the value is the natural logarithm, so the fitted exponents are base-independent.
//
//   rustc -O rust/sandbox_fable3.rs -o /tmp/sf3 && /tmp/sf3

const C_CONST: f64 = std::f64::consts::E; // the constant base c
#[inline]
fn lbc(b: f64, c: f64, x: f64) -> f64 { x.log(b) * b.log(c) }

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13; x ^= x >> 7; x ^= x << 17; self.0 = x; x
    }
    fn below(&mut self, n: usize) -> usize { (self.next() % (n as u64)) as usize }
}

#[derive(Clone)]
struct Inst { n: usize, lits: Vec<[(usize, f64); 3]> }

/// planted satisfiable random 3-SAT: a hidden assignment, every clause satisfied by >= 1 literal
fn planted(n: usize, m: usize, rng: &mut Rng) -> (Inst, Vec<f64>) {
    let hidden: Vec<f64> = (0..n).map(|_| if rng.below(2) == 0 { 1.0 } else { -1.0 }).collect();
    let mut lits = Vec::with_capacity(m);
    while lits.len() < m {
        let mut v = [0usize; 3];
        v[0] = rng.below(n); v[1] = rng.below(n); v[2] = rng.below(n);
        if v[0] == v[1] || v[1] == v[2] || v[0] == v[2] { continue; }
        // q = +1 means the literal is satisfied by x_i = +1  (clause energy factor (1 - q x)/2)
        let mut q = [0.0f64; 3];
        for k in 0..3 { q[k] = if rng.below(2) == 0 { 1.0 } else { -1.0 }; }
        let sat = (0..3).any(|k| q[k] * hidden[v[k]] > 0.0);
        if !sat { let k = rng.below(3); q[k] = hidden[v[k]]; }
        lits.push([(v[0], q[0]), (v[1], q[1]), (v[2], q[2])]);
    }
    (Inst { n, lits }, hidden)
}

#[inline]
fn clause_energy(cl: &[(usize, f64); 3], x: &[f64]) -> f64 {
    let mut p = 1.0;
    for &(i, q) in cl.iter() { p *= (1.0 - q * x[i]) * 0.5; }
    p
}
fn total_energy(inst: &Inst, x: &[f64]) -> f64 {
    inst.lits.iter().map(|cl| clause_energy(cl, x)).sum()
}
/// gradient of sum_m w_m * C_m   (w_m = 1 for G1)
fn grad(inst: &Inst, x: &[f64], w: &[f64], g: &mut [f64]) {
    for v in g.iter_mut() { *v = 0.0; }
    for (m, cl) in inst.lits.iter().enumerate() {
        let wm = w[m];
        if wm == 0.0 { continue; }
        for k in 0..3 {
            let (i, q) = cl[k];
            let mut cof = 1.0;
            for l in 0..3 { if l != k { let (j, p) = cl[l]; cof *= (1.0 - p * x[j]) * 0.5; } }
            g[i] += wm * (-q * 0.5) * cof;
        }
    }
}
fn violated(inst: &Inst, s: &[f64]) -> usize {
    inst.lits.iter().filter(|cl| !cl.iter().any(|&(i, q)| q * s[i] > 0.0)).count()
}

struct Run { epochs: usize, min_drop: f64, mean_drop: f64, signed_mean: f64, reached: bool,
             stalled: bool, e_end: f64, decoded: bool, ce_decoded: bool }

/// method of conditional expectations (the decoder §39/§78 prove correct): fix coordinates one at a
/// time to the sign that does not raise the expected number of violated clauses.
fn ce_decode(inst: &Inst, x: &[f64]) -> Vec<f64> {
    let mut y = x.to_vec();
    for i in 0..inst.n {
        y[i] = 1.0;  let ep = total_energy(inst, &y);
        y[i] = -1.0; let em = total_energy(inst, &y);
        y[i] = if ep <= em { 1.0 } else { -1.0 };
    }
    y
}

/// mode 0 = G1 energy, 1 = G2 soft-max, 2 = G3 soft-max + bounded memory
fn run(inst: &Inst, mode: u8, h: f64, cap: usize) -> Run {
    let n = inst.n; let m = inst.lits.len();
    let mut x = vec![0.0f64; n];               // the centroid: E = M/8 exactly
    let mut g = vec![0.0f64; n];
    let mut w = vec![1.0f64; m];
    let mut a = vec![1.0f64; m];               // memory weights (G3)
    let b_soft = (m as f64).powi(8);           // soft-max base b = M^8 (variable base)
    let (gamma, delta) = (0.3f64, 0.1f64);     // bounded-memory law a <- (1-h g d) a + h g (C + d)
    let mut e = total_energy(inst, &x);
    let (mut min_drop, mut sum_drop, mut cnt) = (f64::INFINITY, 0.0f64, 0usize);
    let (mut sum_signed, mut n_exec) = (0.0f64, 0usize);
    let mut stalled = false;
    for t in 0..cap {
        if e < 1.0 {
            let s: Vec<f64> = x.iter().map(|&v| if v >= 0.0 { 1.0 } else { -1.0 }).collect();
            let ce = ce_decode(inst, &x);
            return Run { epochs: t, min_drop: if cnt == 0 { 0.0 } else { min_drop },
                         mean_drop: if cnt == 0 { 0.0 } else { sum_drop / cnt as f64 },
                         signed_mean: if n_exec == 0 { 0.0 } else { sum_signed / n_exec as f64 },
                         reached: true, stalled: false, e_end: e,
                         decoded: violated(inst, &s) == 0, ce_decoded: violated(inst, &ce) == 0 };
        }
        match mode {
            0 => { for v in w.iter_mut() { *v = 1.0; } }
            1 => { // soft-max weights w_m proportional to b^{C_m}, normalised (= grad of V)
                let cs: Vec<f64> = inst.lits.iter().map(|cl| clause_energy(cl, &x)).collect();
                let mx = cs.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
                let mut z = 0.0;
                for (k, &cm) in cs.iter().enumerate() { w[k] = b_soft.powf(cm - mx); z += w[k]; }
                for v in w.iter_mut() { *v /= z; }
            }
            _ => { // bounded memory, then normalise so the step size is comparable
                let cs: Vec<f64> = inst.lits.iter().map(|cl| clause_energy(cl, &x)).collect();
                let mut z = 0.0;
                for k in 0..m {
                    a[k] = (1.0 - h * gamma * delta) * a[k] + h * gamma * (cs[k] + delta);
                    if a[k] > (n as f64) * (n as f64) { a[k] = (n as f64) * (n as f64); } // clamp N^2
                    w[k] = a[k]; z += a[k];
                }
                for v in w.iter_mut() { *v *= m as f64 / z; }
            }
        }
        grad(inst, &x, &w, &mut g);
        for i in 0..n {
            let mut v = x[i] - h * g[i];
            if v > 1.0 { v = 1.0; } if v < -1.0 { v = -1.0; }
            x[i] = v;
        }
        let e_new = total_energy(inst, &x);
        let drop = e - e_new;
        sum_signed += drop; n_exec += 1;   // SIGNED mean over EXECUTED epochs (GPT Astra 0030: the
        // earlier mean counted positive drops only; §77's amortized keystone needs the signed drift)
        if drop > 0.0 { if drop < min_drop { min_drop = drop; } sum_drop += drop; cnt += 1; }
        if drop.abs() < 1e-12 { stalled = true; e = e_new; break; }
        e = e_new;
    }
    let s: Vec<f64> = x.iter().map(|&v| if v >= 0.0 { 1.0 } else { -1.0 }).collect();
    let ce = ce_decode(inst, &x);
    Run { epochs: cap, min_drop: if cnt == 0 { 0.0 } else { min_drop },
          mean_drop: if cnt == 0 { 0.0 } else { sum_drop / cnt as f64 },
          signed_mean: if n_exec == 0 { 0.0 } else { sum_signed / n_exec as f64 },
          reached: false, stalled, e_end: e, decoded: violated(inst, &s) == 0,
          ce_decoded: violated(inst, &ce) == 0 }
}

fn main() {
    println!("sandbox_fable3 — Fable 2026-11-25T05:50Z · per-epoch drop for Keystone PNP-1 (§66)");
    println!("log convention: lbc(b,c,X) = log_b(X)*log_c(b), variable base b, constant base c = e\n");
    let ratios = [3.0f64, 4.0, 4.26];
    let ns = [20usize, 40, 80, 160, 320];
    let seeds = 8;
    for mode in 0u8..3 {
        let name = match mode { 0 => "G1 energy", 1 => "G2 soft-max b=M^8", _ => "G3 soft-max+memory" };
        println!("=== {} ===", name);
        println!("   r     N     M   h      reach  stall  epochs(med)  minDrop(med)  signedMean(med)  sign-dec  CE-dec  E_end(med)");
        for &r in ratios.iter() {
            let mut prev: Option<(f64, f64)> = None;
            for &n in ns.iter() {
                let m = (r * n as f64).round() as usize;
                let h = 1.0 / (1.0 + (m as f64).sqrt());   // step size, scale-free in M
                let mut rng = Rng(0x9E3779B97F4A7C15u64 ^ ((n as u64) << 20) ^ ((r * 100.0) as u64));
                let (mut reach, mut stall, mut dec, mut ced) = (0usize, 0usize, 0usize, 0usize);
                let (mut eps, mut mins, mut means, mut ends) = (vec![], vec![], vec![], vec![]);
                for _ in 0..seeds {
                    let (inst, _hid) = planted(n, m, &mut rng);
                    let rr = run(&inst, mode, h, 4000);
                    if rr.reached { reach += 1; } if rr.stalled { stall += 1; }
                    if rr.reached && rr.decoded { dec += 1; }
                    if rr.reached && rr.ce_decoded { ced += 1; }
                    eps.push(rr.epochs as f64); mins.push(rr.min_drop); means.push(rr.signed_mean); ends.push(rr.e_end);
                }
                let med = |v: &mut Vec<f64>| { v.sort_by(|a, b| a.partial_cmp(b).unwrap()); v[v.len() / 2] };
                let (me, mmin, mmean, mend) = (med(&mut eps), med(&mut mins), med(&mut means), med(&mut ends));
                println!("{:5.2} {:5} {:5} {:6.4}  {:2}/{:2}  {:2}/{:2}  {:10.0}  {:12.3e}  {:13.3e}  {:2}/{:2}  {:2}/{:2}  {:9.3}",
                         r, n, m, h, reach, seeds, stall, seeds, me, mmin, mmean, dec, reach, ced, reach, mend);
                // fitted exponent of the median SIGNED mean drop against N, in dual-base form
                if let Some((n0, d0)) = prev {
                    if d0 > 0.0 && mmean > 0.0 {
                        let k = lbc(10.0, C_CONST, mmean / d0) / lbc(10.0, C_CONST, n as f64 / n0);
                        println!("        fit: signedMean ~ N^({:+.3})   [lbc ratio, b=10, c=e]", k);
                    }
                }
                prev = Some((n as f64, mmean));
            }
        }
        println!();
    }
}
