// faldec v1 - bounded-degree elimination decider for NAE-SAT.
// Rust 2021. No crates. Reads instance from stdin as "<n> <m>\n<v0> <v1> <v2> ...\n",
// one clause per line (arity >= 2). Writes verdict + witness or UNDECIDED-core to stdout.
use std::io::{self, BufRead, Write};

#[derive(Clone)]
struct Instance { n: usize, cl: Vec<Vec<(usize, u8)>> } // (var, sign); literal value = x[v] ^ s

impl Instance {
    fn deg(&self) -> Vec<usize> { let mut d = vec![0; self.n]; for c in &self.cl { for &(v, _) in c { d[v] += 1 } } d }
    fn satisfied_by(&self, a: &[u8]) -> bool {
        self.cl.iter().all(|c| {
            let mut zero = false; let mut one = false;
            for &(v, s) in c { if a[v] ^ s == 0 { zero = true } else { one = true } }
            zero && one
        })
    }
    fn peel_once(&self) -> Option<Instance> {
        let d = self.deg();
        // Any clause containing a variable of degree 1 is deletable (§P190).
        for (i, c) in self.cl.iter().enumerate() {
            if c.iter().any(|&(v, _)| d[v] == 1) {
                let mut cl2 = self.cl.clone(); cl2.swap_remove(i);
                return Some(Instance { n: self.n, cl: cl2 });
            }
        }
        None
    }
    fn peel(mut self) -> Instance { while let Some(s) = self.peel_once() { self = s; } self }
    // Eliminate variable v if its current degree is in {2, 3}.
    fn eliminate(&self, v: usize) -> Option<Instance> {
        let d = self.deg()[v]; if d < 2 || d > 3 { return None; }
        let (containing, rest): (Vec<_>, Vec<_>) = self.cl.iter().cloned().partition(|c| c.iter().any(|&(u, _)| u == v));
        // Normalize: x normalized to positive in each clause.
        let bodies: Vec<Vec<(usize, u8)>> = containing.iter().map(|c| {
            let s = c.iter().find(|&&(u, _)| u == v).unwrap().1;
            c.iter().filter(|&&(u, _)| u != v).map(|&(u, w)| (u, w ^ s)).collect()
        }).collect();
        let mut new_cl: Vec<Vec<(usize, u8)>> = rest;
        for i in 0..bodies.len() { for j in (i + 1)..bodies.len() {
            // new clause: body_i ++ negated(body_j)
            let mut cl: Vec<(usize, u8)> = bodies[i].iter().cloned().chain(bodies[j].iter().map(|&(u, w)| (u, w ^ 1))).collect();
            cl.sort(); cl.dedup();
            // drop tautologies (same var with both signs) - clause is trivially NAE.
            let mut skip = false; let mut k = 1;
            while k < cl.len() { if cl[k].0 == cl[k - 1].0 { skip = true; break; } k += 1; }
            if !skip { new_cl.push(cl); }
        }}
        Some(Instance { n: self.n, cl: new_cl })
    }
    fn pick_low_degree_var(&self) -> Option<usize> {
        let d = self.deg();
        // prefer degree 2, then degree 3
        (0..self.n).find(|&v| d[v] == 2).or_else(|| (0..self.n).find(|&v| d[v] == 3))
    }
    // Static linearization refutation check (§283 negative result means this CANNOT refute arity-3 instances,
    // but it CAN refute mixed-arity post-elimination cores by §285).
    // We use a conservative test: solve x+pair monomials = 1 mod 2 per clause, detect inconsistency.
    fn lin_refutes(&self) -> bool {
        // columns: x_v (n), pair (u,v) u<v (n*(n-1)/2), rhs (1 bit extra)
        let pair_idx = |u: usize, v: usize| { let (a, b) = if u < v { (u, v) } else { (v, u) }; self.n + a * self.n + b };
        let cols = self.n + self.n * self.n; let rhs_bit = cols;
        let words = (rhs_bit + 1 + 63) / 64;
        let mut rows: Vec<Vec<u64>> = Vec::new();
        for c in &self.cl {
            // skip arity < 2 (trivially SAT? arity 1 clause: always holds if interpretation requires both 0 and 1 - no, arity 1 NAE is a contradiction). Skip here.
            if c.len() < 2 { continue; }
            let mut r = vec![0u64; words];
            // NAE_k(y) = e_1 + e_2 + ... + e_{k-1}. For the arity-3 case: 1 + x_a + x_b + x_c + xa*xb + xb*xc + xa*xc = 0 mod 2
            // For arity 3 we handle exactly; for higher arities we also handle via expansion up to pair level
            // (pair-level linearization is a lower bound; higher-degree monomials become new fresh variables but we skip them).
            let k = c.len();
            // Only use linearization for small arities (<=4) to stay in the pair-monomial space.
            if k > 4 { continue; } // conservative: don't claim refutation if we truncate
            // RHS contribution: at x = 0 all monomials = 0 gives value 1 for odd k, 0 for even. We encode equation = 1.
            let flip = |i: usize, r: &mut Vec<u64>| { r[i / 64] ^= 1 << (i % 64); };
            // Linear terms: x_vi
            for &(v, s) in c { flip(v, &mut r); if s == 1 { flip(rhs_bit, &mut r); } }
            // Pair terms (deg-2 only)
            for i in 0..k { for j in (i + 1)..k {
                let (vi, si) = c[i]; let (vj, sj) = c[j];
                // (x_i + si)(x_j + sj) = x_i x_j + sj x_i + si x_j + si sj
                flip(pair_idx(vi, vj), &mut r);
                if sj == 1 { flip(vi, &mut r); }
                if si == 1 { flip(vj, &mut r); }
                if si == 1 && sj == 1 { flip(rhs_bit, &mut r); }
            }}
            // Triple terms only for arity 4
            if k == 4 {
                // We can't stay in pair-monomial space; skip refutation capacity on this clause.
                continue;
            }
            // The equation is = 1, so flip rhs_bit now
            flip(rhs_bit, &mut r);
            rows.push(r);
        }
        // Gaussian elimination
        let mut piv_col = 0;
        for col in 0..cols {
            if let Some(p) = (piv_col..rows.len()).find(|&i| (rows[i][col / 64] >> (col % 64)) & 1 == 1) {
                rows.swap(piv_col, p);
                let pr = rows[piv_col].clone();
                for i in 0..rows.len() { if i != piv_col && (rows[i][col / 64] >> (col % 64)) & 1 == 1 {
                    for w in 0..words { rows[i][w] ^= pr[w]; }
                }}
                piv_col += 1;
            }
        }
        rows.iter().any(|r| (0..cols).all(|c| (r[c / 64] >> (c % 64)) & 1 == 0) && (r[rhs_bit / 64] >> (rhs_bit % 64)) & 1 == 1)
    }
}

enum Verdict { Sat(Vec<u8>), Unsat, Undecided(Instance) }

fn decide(mut inst: Instance) -> Verdict {
    // Record elimination steps to lift the witness.
    let mut elim_log: Vec<(usize, Vec<Vec<(usize, u8)>>)> = Vec::new(); // (var, bodies containing it)
    loop {
        inst = inst.peel();
        if inst.cl.is_empty() {
            // satisfiable with any assignment; use all-false, then lift.
            let a = vec![0u8; inst.n];
            return Verdict::Sat(lift(a, elim_log, inst.n));
        }
        if inst.lin_refutes() { return Verdict::Unsat; }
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

fn lift(mut a: Vec<u8>, elim_log: Vec<(usize, Vec<Vec<(usize, u8)>>)>, _n: usize) -> Vec<u8> {
    // Re-insert each eliminated variable with a value that satisfies its clauses.
    for (v, bodies) in elim_log.into_iter().rev() {
        // Find a value b for x_v such that every body (x_v :: body) is NAE under current a.
        for &b in &[0u8, 1u8] {
            let ok = bodies.iter().all(|body| {
                // The clause is NAE on (b, body under a). For a non-empty body with at least one slot
                // differing from b, we're fine. Since x is literal-normalized to positive here, b = x_v.
                let mut zero = (b == 0); let mut one = (b == 1);
                for &(u, s) in body { let val = a[u] ^ s; if val == 0 { zero = true } else { one = true } }
                zero && one
            });
            if ok { a[v] = b; break; }
        }
    }
    a
}

fn parse(s: &str) -> Instance {
    let mut it = s.lines();
    let first = it.next().unwrap(); let mut p = first.split_whitespace();
    let n: usize = p.next().unwrap().parse().unwrap();
    let _m: usize = p.next().unwrap().parse().unwrap();
    let cl: Vec<Vec<(usize, u8)>> = it.map(|ln| ln.split_whitespace().map(|t| {
        let x: i64 = t.parse().unwrap(); (x.unsigned_abs() as usize - 1, if x < 0 { 1u8 } else { 0u8 })
    }).collect()).filter(|c: &Vec<_>| !c.is_empty()).collect();
    Instance { n, cl }
}

fn main() {
    let mut s = String::new(); io::stdin().read_to_string(&mut s).unwrap();
    let inst = parse(&s); let n = inst.n;
    match decide(inst.clone()) {
        Verdict::Sat(a) => {
            assert!(inst.satisfied_by(&a), "lifted witness does not satisfy original");
            print!("SAT");
            for v in 0..n { print!(" {}", if a[v] == 1 { (v as i64) + 1 } else { -((v as i64) + 1) }); }
            println!();
        }
        Verdict::Unsat => println!("UNSAT"),
        Verdict::Undecided(core) => {
            println!("UNDECIDED {} variables {} clauses", core.n, core.cl.len());
        }
    }
}

use std::io::Read;
