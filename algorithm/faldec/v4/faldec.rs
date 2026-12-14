// faldec v4 - adds the REAL-NUMBER phase: pair-cover closed form + spectral lower bound,
// exploiting the gap law (pairForm = -m + 4*violated, so min is -m or >= -m+4; additive
// error < 4 in a certified lower bound decides UNSAT the moment the bound crosses -m).
include!("pcext.rs");
use std::io::{self, Read};

#[derive(Clone)]
struct Instance { n: usize, cl: Vec<Vec<(usize, u8)>> }

impl Instance {
    fn deg(&self) -> Vec<usize> { let mut d = vec![0; self.n]; for c in &self.cl { for &(v, _) in c { d[v] += 1 } } d }
    fn satisfied_by(&self, a: &[u8]) -> bool {
        self.cl.iter().all(|c| { let mut z = false; let mut o = false; for &(v, s) in c { if a[v] ^ s == 0 { z = true } else { o = true } } z && o })
    }
    fn peel_once(&self) -> Option<Instance> {
        let d = self.deg();
        for (i, c) in self.cl.iter().enumerate() {
            if c.iter().any(|&(v, _)| d[v] == 1) {
                let mut cl2 = self.cl.clone(); cl2.swap_remove(i);
                return Some(Instance { n: self.n, cl: cl2 });
            }
        }
        None
    }
    fn peel(mut self) -> Instance { while let Some(s) = self.peel_once() { self = s; } self }
    fn eliminate(&self, v: usize) -> Option<Instance> {
        let d = self.deg()[v]; if d < 2 || d > 3 { return None; }
        let (containing, rest): (Vec<_>, Vec<_>) = self.cl.iter().cloned().partition(|c| c.iter().any(|&(u, _)| u == v));
        let bodies: Vec<Vec<(usize, u8)>> = containing.iter().map(|c| {
            let s = c.iter().find(|&&(u, _)| u == v).unwrap().1;
            c.iter().filter(|&&(u, _)| u != v).map(|&(u, w)| (u, w ^ s)).collect()
        }).collect();
        let mut new_cl: Vec<Vec<(usize, u8)>> = rest;
        for i in 0..bodies.len() { for j in (i + 1)..bodies.len() {
            let mut cl: Vec<(usize, u8)> = bodies[i].iter().cloned().chain(bodies[j].iter().map(|&(u, w)| (u, w ^ 1))).collect();
            cl.sort(); cl.dedup();
            let mut skip = false; let mut k = 1;
            while k < cl.len() { if cl[k].0 == cl[k - 1].0 { skip = true; break; } k += 1; }
            if !skip { new_cl.push(cl); }
        }}
        Some(Instance { n: self.n, cl: new_cl })
    }
    fn pick_low_degree_var(&self) -> Option<usize> {
        let d = self.deg();
        (0..self.n).find(|&v| d[v] == 2).or_else(|| (0..self.n).find(|&v| d[v] == 3))
    }
    // ---- REAL PHASE (unsigned arity-3 clauses only; signs break the pairwise sign pattern) ----
    // pair matrix with signs: entry contribution sign = (-1)^(s_u ^ s_v)
    fn pair_matrix(&self) -> Option<Vec<Vec<i64>>> {
        if self.cl.iter().any(|c| c.len() != 3) { return None; }
        let mut a = vec![vec![0i64; self.n]; self.n];
        for c in &self.cl {
            for i in 0..3 { for j in (i + 1)..3 {
                let (u, su) = c[i]; let (v, sv) = c[j];
                let sgn = if su ^ sv == 1 { -1 } else { 1 };
                a[u][v] += sgn; a[v][u] += sgn;
            }}
        }
        Some(a)
    }
    // Exact pair-cover law: if A = lam*(J - I) (all off-diagonal equal lam > 0), then
    // min s^T A s = lam*((parity of n ? 1 : 0) - n). UNSAT iff that > -m, using the 4-gap.
    fn pair_cover_refutes(&self) -> bool {
        let a = match self.pair_matrix() { Some(a) => a, None => return false };
        let m = self.cl.len() as i64;
        let lam = a[0].get(1).copied().unwrap_or(0);
        if lam <= 0 { return false; }
        for u in 0..self.n { for v in 0..self.n {
            if u == v { if a[u][v] != 0 { return false; } }
            else if a[u][v] != lam { return false; }
        }}
        let min_sq: i64 = if self.n % 2 == 1 { 1 } else { 0 };
        // 2*pairForm = lam*((sum s)^2 - n), min = lam*(min_sq - n); UNSAT iff min > -2m
        lam * (min_sq - self.n as i64) > -2 * m
    }
    // Spectral bound: pairForm(s) = (1/2) s^T A s with A the signed pair matrix (zero diag)?
    // Careful: pairForm = sum over clause-pairs s_u s_v (with sign) = (1/2) s^T A s exactly.
    // Lower bound: (n/2)*lambda_min(A). UNSAT if that > -m + margin (gap law tolerates error < 4,
    // we demand clearance 0.5 after a conservative eigenvalue estimate).
    fn spectral_refutes(&self) -> bool {
        let a = match self.pair_matrix() { Some(a) => a, None => return false };
        let n = self.n; if n == 0 { return false; }
        let m = self.cl.len() as f64;
        // power iteration on (cI - A) to find lambda_min(A); c = max row sum bound
        let c: f64 = a.iter().map(|r| r.iter().map(|x| x.abs()).sum::<i64>() as f64).fold(0.0, f64::max) + 1.0;
        let mut v: Vec<f64> = (0..n).map(|i| ((i * 2654435761 + 12345) % 1000) as f64 / 1000.0 + 0.1).collect();
        let mut lam_est = 0.0;
        for _ in 0..600 {
            let mut w = vec![0.0; n];
            for i in 0..n { let mut s = c * v[i]; for j in 0..n { s -= a[i][j] as f64 * v[j]; } w[i] = s; }
            let norm = w.iter().map(|x| x * x).sum::<f64>().sqrt();
            if norm < 1e-12 { return false; }
            for i in 0..n { w[i] /= norm; }
            lam_est = (0..n).map(|i| { let mut s = c * w[i]; for j in 0..n { s -= a[i][j] as f64 * w[j]; } s * w[i] }).sum();
            v = w;
        }
        let lambda_min = c - lam_est - 1e-6 * c; // conservative
        let bound = 0.5 * (n as f64) * lambda_min;
        bound > -m + 0.5
    }
}

enum Verdict { Sat(Vec<u8>), Unsat(&'static str), Undecided(Instance) }

fn decide(mut inst: Instance, max_pc_deg: u32) -> Verdict {
    let mut elim_log: Vec<(usize, Vec<Vec<(usize, u8)>>)> = Vec::new();
    loop {
        inst = inst.peel();
        if inst.cl.is_empty() {
            let a = vec![0u8; inst.n];
            return Verdict::Sat(lift(a, elim_log));
        }
        if inst.pair_cover_refutes() { return Verdict::Unsat("pair-cover"); }
        if inst.spectral_refutes() { return Verdict::Unsat("spectral"); }
        if pc_refutes(inst.n, &inst.cl, max_pc_deg) { return Verdict::Unsat("pc"); }
        let v = match inst.pick_low_degree_var() { Some(v) => v, None => return Verdict::Undecided(inst) };
        let containing: Vec<Vec<(usize, u8)>> = inst.cl.iter().filter(|c| c.iter().any(|&(u, _)| u == v)).cloned().collect();
        let bodies: Vec<Vec<(usize, u8)>> = containing.iter().map(|c| {
            let s = c.iter().find(|&&(u, _)| u == v).unwrap().1;
            c.iter().filter(|&&(u, _)| u != v).map(|&(u, w)| (u, w ^ s)).collect()
        }).collect();
        elim_log.push((v, bodies));
        inst = match inst.eliminate(v) { Some(r) => r, None => return Verdict::Undecided(inst) };
    }
}

fn lift(mut a: Vec<u8>, elim_log: Vec<(usize, Vec<Vec<(usize, u8)>>)>) -> Vec<u8> {
    for (v, bodies) in elim_log.into_iter().rev() {
        for &b in &[0u8, 1u8] {
            let ok = bodies.iter().all(|body| {
                let mut z = b == 0; let mut o = b == 1;
                for &(u, s) in body { if a[u] ^ s == 0 { z = true } else { o = true } }
                z && o
            });
            if ok { a[v] = b; break; }
        }
    }
    a
}

fn parse(s: &str) -> Instance {
    let mut it = s.lines(); let first = it.next().unwrap(); let mut p = first.split_whitespace();
    let n: usize = p.next().unwrap().parse().unwrap(); let _m: usize = p.next().unwrap().parse().unwrap();
    let cl: Vec<Vec<(usize, u8)>> = it.map(|ln| ln.split_whitespace().map(|t| {
        let x: i64 = t.parse().unwrap(); (x.unsigned_abs() as usize - 1, if x < 0 { 1u8 } else { 0u8 })
    }).collect()).filter(|c: &Vec<_>| !c.is_empty()).collect();
    Instance { n, cl }
}

fn main() {
    let mut s = String::new(); io::stdin().read_to_string(&mut s).unwrap();
    let inst = parse(&s); let n = inst.n;
    match decide(inst.clone(), 4) {
        Verdict::Sat(a) => {
            assert!(inst.satisfied_by(&a), "lifted witness fails");
            print!("SAT");
            for v in 0..n { print!(" {}", if a[v] == 1 { (v as i64) + 1 } else { -((v as i64) + 1) }); }
            println!();
        }
        Verdict::Unsat(phase) => println!("UNSAT {}", phase),
        Verdict::Undecided(core) => println!("UNDECIDED {} variables {} clauses", core.n, core.cl.len()),
    }
}
