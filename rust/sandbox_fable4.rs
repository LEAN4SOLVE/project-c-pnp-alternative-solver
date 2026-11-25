// sandbox_fable4.rs — Fable · 2026-11-25T18:05Z (UTC)
// G7: does the ORDERED (Gauss-Seidel) soft-max sweep of §80 escape where the symmetric updates stall?
//
// GPT Astra's checker obstruction (comms 0030) rules out escape "for any clause-local force/memory rule
// that treats equal local energy and memory equally, including global normalization".  A sweep is NOT such
// a rule: it updates coordinate 0 first and so breaks the permutation symmetry by INDEX.  §80 proves the
// sweep lowers the soft-max potential by at least (sum of the squares of the slopes met)/(2 log_e b).
// This census asks whether that is enough in practice on the instances where G1/G2/G3 stalled.
//
// S1 symmetric soft-max + capped memory, one full gradient step per epoch (the G3 update of fable3)
// S2 ORDERED Gauss-Seidel sweep on the soft-max potential, step -g_i / log_e b, clamped to the box
// S3 the same sweep on the balanced double-block instance, where every symmetric rule is provably stuck
//
// Logs: lbc(b, c, X) = log_b(X) * log_c(b), variable base b, constant base c = e; no bare log.
//   rustc -O rust/sandbox_fable4.rs -o /tmp/sf4 && /tmp/sf4

const C_CONST: f64 = std::f64::consts::E;
#[inline]
fn lbc(b: f64, c: f64, x: f64) -> f64 { x.log(b) * b.log(c) }

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { let mut x = self.0; x ^= x << 13; x ^= x >> 7; x ^= x << 17; self.0 = x; x }
    fn below(&mut self, n: usize) -> usize { (self.next() % (n as u64)) as usize }
}

#[derive(Clone)]
struct Inst { n: usize, lits: Vec<[(usize, f64); 3]> }

fn planted(n: usize, m: usize, rng: &mut Rng) -> Inst {
    let hidden: Vec<f64> = (0..n).map(|_| if rng.below(2) == 0 { 1.0 } else { -1.0 }).collect();
    let mut lits = Vec::with_capacity(m);
    while lits.len() < m {
        let mut v = [0usize; 3];
        v[0] = rng.below(n); v[1] = rng.below(n); v[2] = rng.below(n);
        if v[0] == v[1] || v[1] == v[2] || v[0] == v[2] { continue; }
        let mut q = [0.0f64; 3];
        for k in 0..3 { q[k] = if rng.below(2) == 0 { 1.0 } else { -1.0 }; }
        if !(0..3).any(|k| q[k] * hidden[v[k]] > 0.0) { let k = rng.below(3); q[k] = hidden[v[k]]; }
        lits.push([(v[0], q[0]), (v[1], q[1]), (v[2], q[2])]);
    }
    Inst { n, lits }
}

/// two balanced blocks of three variables: every clause of one block is matched by its complement, so the
/// instance is satisfiable, the centroid is a rest point for every symmetric rule, and the energy there is
/// exactly 2 * (number of clauses per block) / 8.
fn balanced_blocks(blocks: usize) -> Inst {
    let mut lits = Vec::new();
    for b in 0..blocks {
        let (i, j, k) = (3 * b, 3 * b + 1, 3 * b + 2);
        for pat in 0..4usize {
            let s0 = if pat & 1 == 0 { 1.0 } else { -1.0 };
            let s1 = if pat & 2 == 0 { 1.0 } else { -1.0 };
            lits.push([(i, s0), (j, s1), (k, 1.0)]);
            lits.push([(i, -s0), (j, -s1), (k, -1.0)]);
        }
    }
    Inst { n: 3 * blocks, lits }
}

#[inline]
fn clause_energy(cl: &[(usize, f64); 3], x: &[f64]) -> f64 {
    let mut p = 1.0; for &(i, q) in cl.iter() { p *= (1.0 - q * x[i]) * 0.5; } p
}
fn total_energy(inst: &Inst, x: &[f64]) -> f64 { inst.lits.iter().map(|cl| clause_energy(cl, x)).sum() }
fn violated(inst: &Inst, s: &[f64]) -> usize {
    inst.lits.iter().filter(|cl| !cl.iter().any(|&(i, q)| q * s[i] > 0.0)).count()
}
fn ce_decode(inst: &Inst, x: &[f64]) -> Vec<f64> {
    let mut y = x.to_vec();
    for i in 0..inst.n {
        y[i] = 1.0; let ep = total_energy(inst, &y);
        y[i] = -1.0; let em = total_energy(inst, &y);
        y[i] = if ep <= em { 1.0 } else { -1.0 };
    }
    y
}

/// soft-max weights w_m proportional to b^{C_m}, computed with the max shift for stability
fn soft_weights(inst: &Inst, x: &[f64], b: f64, w: &mut Vec<f64>) {
    let cs: Vec<f64> = inst.lits.iter().map(|cl| clause_energy(cl, x)).collect();
    let mx = cs.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
    let mut z = 0.0;
    for (k, &c) in cs.iter().enumerate() { w[k] = b.powf(c - mx); z += w[k]; }
    for v in w.iter_mut() { *v /= z; }
}

/// exact axis slope of the soft-max potential at coordinate i: the w-weighted average of dC_m/dx_i
fn axis_slope(inst: &Inst, x: &[f64], w: &[f64], i: usize) -> f64 {
    let mut g = 0.0;
    for (m, cl) in inst.lits.iter().enumerate() {
        if w[m] == 0.0 { continue; }
        for k in 0..3 {
            let (vi, q) = cl[k];
            if vi != i { continue; }
            let mut cof = 1.0;
            for l in 0..3 { if l != k { let (j, p) = cl[l]; cof *= (1.0 - p * x[j]) * 0.5; } }
            g += w[m] * (-q * 0.5) * cof;
        }
    }
    g
}

struct Out { epochs: usize, reached: bool, e_end: f64, signed_mean: f64, ce_ok: bool }

/// mode 1 = symmetric soft-max + capped memory, whole-vector step; mode 2 = ordered Gauss-Seidel sweep
fn run(inst: &Inst, mode: u8, h: f64, cap: usize) -> Out {
    let n = inst.n; let m = inst.lits.len();
    let mut x = vec![0.0f64; n];
    let mut w = vec![1.0f64 / m as f64; m];
    let mut a = vec![1.0f64; m];
    let b_soft = (m as f64).powi(8);
    let lam = b_soft.ln();                 // log_e b = 8 log_e M, the §78 curvature constant
    let (gamma, delta) = (0.3f64, 0.1f64);
    let mut e = total_energy(inst, &x);
    let (mut sum_signed, mut n_exec) = (0.0f64, 0usize);
    while n_exec < cap && e >= 1.0 {
        if mode == 1 {
            let cs: Vec<f64> = inst.lits.iter().map(|cl| clause_energy(cl, &x)).collect();
            let mut z = 0.0;
            for k in 0..m {
                a[k] = (1.0 - h * gamma * delta) * a[k] + h * gamma * (cs[k] + delta);
                let cap_a = (n as f64) * (n as f64);
                if a[k] > cap_a { a[k] = cap_a; }
                z += a[k];
            }
            for k in 0..m { w[k] = a[k] * m as f64 / z; }
            let mut g = vec![0.0f64; n];
            for i in 0..n { g[i] = axis_slope(inst, &x, &w, i); }
            for i in 0..n {
                let mut v = x[i] - h * g[i];
                if v > 1.0 { v = 1.0; } if v < -1.0 { v = -1.0; }
                x[i] = v;
            }
        } else {
            // ORDERED sweep: recompute the soft-max weights and the slope at the current point for each i
            for i in 0..n {
                soft_weights(inst, &x, b_soft, &mut w);
                let g = axis_slope(inst, &x, &w, i);
                let mut v = x[i] - g / lam;
                if v > 1.0 { v = 1.0; } if v < -1.0 { v = -1.0; }
                x[i] = v;
            }
        }
        let e_new = total_energy(inst, &x);
        sum_signed += e - e_new; n_exec += 1;
        e = e_new;
    }
    Out { epochs: n_exec, reached: e < 1.0, e_end: e,
          signed_mean: if n_exec == 0 { 0.0 } else { sum_signed / n_exec as f64 },
          ce_ok: violated(inst, &ce_decode(inst, &x)) == 0 }
}

fn main() {
    println!("sandbox_fable4 — Fable 2026-11-25T18:05Z · does the ORDERED sweep of §80 escape?");
    println!("log convention: lbc(b,c,X) = log_b(X)*log_c(b), variable base b, constant base c = e\n");

    println!("=== S3  balanced double blocks (every SYMMETRIC rule is provably stuck at the centroid) ===");
    println!(" blocks    N     M   symmetric: E_end  reach    ordered sweep: E_end  reach  epochs  CE-dec");
    for &blocks in [2usize, 4, 8, 16].iter() {
        let inst = balanced_blocks(blocks);
        let m = inst.lits.len();
        let h = 1.0 / (1.0 + (m as f64).sqrt());
        let r1 = run(&inst, 1, h, 2000);
        let r2 = run(&inst, 2, h, 2000);
        println!("{:7} {:4} {:5}   {:16.4}  {:5}   {:20.4}  {:5}  {:6}  {:5}",
                 blocks, inst.n, m, r1.e_end, r1.reached, r2.e_end, r2.reached, r2.epochs, r2.ce_ok);
    }

    println!("\n=== S1 vs S2  planted satisfiable 3-SAT, the densities where fable3 stalled ===");
    println!("   r     N     M   symmetric reach  sweep reach  sweep epochs(med)  sweep signedMean(med)  CE-dec");
    let seeds = 8;
    for &r in [3.0f64, 4.0, 4.26].iter() {
        for &n in [20usize, 40, 80, 160].iter() {
            let m = (r * n as f64).round() as usize;
            let h = 1.0 / (1.0 + (m as f64).sqrt());
            let mut rng = Rng(0x243F6A8885A308D3u64 ^ ((n as u64) << 17) ^ ((r * 100.0) as u64));
            let (mut reach1, mut reach2, mut ce) = (0usize, 0usize, 0usize);
            let (mut eps, mut means) = (vec![], vec![]);
            for _ in 0..seeds {
                let inst = planted(n, m, &mut rng);
                let r1 = run(&inst, 1, h, 1500);
                let r2 = run(&inst, 2, h, 1500);
                if r1.reached { reach1 += 1; }
                if r2.reached { reach2 += 1; if r2.ce_ok { ce += 1; } }
                eps.push(r2.epochs as f64); means.push(r2.signed_mean);
            }
            let med = |v: &mut Vec<f64>| { v.sort_by(|a, b| a.partial_cmp(b).unwrap()); v[v.len() / 2] };
            println!("{:5.2} {:5} {:5}   {:13}/{:2}  {:9}/{:2}  {:17.0}  {:21.3e}  {:3}/{:2}",
                     r, n, m, reach1, seeds, reach2, seeds, med(&mut eps), med(&mut means), ce, reach2);
        }
        let n0 = 20usize; let n1 = 160usize;
        println!("        [scale check: epoch counts above are for N = {}..{}, fit with lbc(b=10,c=e)]", n0, n1);
    }
    let _ = lbc(10.0, C_CONST, 2.0);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn recognizes_an_endpoint_hit_for_both_updates() {
        let positive = [(0, 1.0), (1, 1.0), (2, 1.0)];
        for mode in [1, 2] {
            let hit = run(&Inst { n: 3, lits: vec![positive; 8] }, mode, 0.1, 1);
            assert!(hit.reached && hit.ce_ok);
            assert_eq!(hit.epochs, 1);
            let origin_hit = run(&Inst { n: 3, lits: vec![positive] }, mode, 0.1, 0);
            assert!(origin_hit.reached && origin_hit.ce_ok);
            assert_eq!(origin_hit.epochs, 0);
        }
    }
}
