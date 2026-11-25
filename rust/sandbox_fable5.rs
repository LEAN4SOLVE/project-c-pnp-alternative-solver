// sandbox_fable5.rs — Fable · 2026-11-25T19:50Z (UTC)
// Tests the algorithm that §86 licenses: GREEDY {1,2,3}-SPARSE DESCENT on the total energy.
//
// §85/§86 prove: on a satisfiable system, at every point of positive energy at least one 1-, 2- or
// 3-sparse coefficient is non-zero, and each case yields an explicit strictly descending move.  The open
// inequality (the Keystone) is a LOWER BOUND on the best such drop.  This census measures that drop.
//
// Correction to sandbox_fable4 (S3): the "balanced double blocks" there were all eight sign patterns on
// three variables per block, i.e. the UNSATISFIABLE full cube, whose energy §77 proves is identically 1
// per block - so nothing could ever escape it and the run said nothing about satisfiable instances.
// Here family A is the SATISFIABLE XOR block (the four odd-parity clauses), where the first and pair
// coefficients vanish at the centroid and the triple coefficient is -1/2, exactly the case §86 covers.
//
// A1 k XOR blocks: 1-sparse sweep (stalls at the centroid, provably) vs {1,2,3}-sparse greedy
// A2 planted satisfiable 3-SAT at several densities: {1,2,3}-sparse greedy, epochs and drop scaling
//
// Logs: lbc(b, c, X) = log_b(X) * log_c(b), variable base b, constant base c = e; no bare log.
//   rustc -O rust/sandbox_fable5.rs -o /tmp/sf5 && /tmp/sf5

const C_CONST: f64 = std::f64::consts::E;
#[inline]
fn lbc(b: f64, c: f64, x: f64) -> f64 { x.log(b) * b.log(c) }

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { let mut x = self.0; x ^= x << 13; x ^= x >> 7; x ^= x << 17; self.0 = x; x }
    fn below(&mut self, n: usize) -> usize { (self.next() % (n as u64)) as usize }
}

#[derive(Clone)]
struct Inst { n: usize, lits: Vec<[(usize, f64); 3]>, occ: Vec<Vec<usize>> }

impl Inst {
    fn new(n: usize, lits: Vec<[(usize, f64); 3]>) -> Inst {
        let mut occ = vec![Vec::new(); n];
        for (m, cl) in lits.iter().enumerate() {
            for &(i, _) in cl.iter() { if !occ[i].contains(&m) { occ[i].push(m); } }
        }
        Inst { n, lits, occ }
    }
}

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
    Inst::new(n, lits)
}

/// k SATISFIABLE XOR blocks: the four odd-parity clauses on each triple (energy (1 - x0 x1 x2)/2 per
/// block, zero gradient and zero pair coefficients at the centroid, triple coefficient -1/2).
fn xor_blocks(blocks: usize) -> Inst {
    let mut lits = Vec::new();
    for b in 0..blocks {
        let (i, j, k) = (3 * b, 3 * b + 1, 3 * b + 2);
        // x ^ y ^ z = 1 : clauses (x|y|z), (x|!y|!z), (!x|y|!z), (!x|!y|z)
        lits.push([(i, 1.0), (j, 1.0), (k, 1.0)]);
        lits.push([(i, 1.0), (j, -1.0), (k, -1.0)]);
        lits.push([(i, -1.0), (j, 1.0), (k, -1.0)]);
        lits.push([(i, -1.0), (j, -1.0), (k, 1.0)]);
    }
    Inst::new(3 * blocks, lits)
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

/// energy of the clauses touched by a variable set, before and after a move (B-136: O(1) clauses)
fn local_delta(inst: &Inst, x: &mut Vec<f64>, vars: &[usize], vals: &[f64]) -> f64 {
    let mut touched: Vec<usize> = Vec::with_capacity(9);
    for &i in vars { for &m in inst.occ[i].iter() { if !touched.contains(&m) { touched.push(m); } } }
    let before: f64 = touched.iter().map(|&m| clause_energy(&inst.lits[m], x)).sum();
    let old: Vec<f64> = vars.iter().map(|&i| x[i]).collect();
    for (t, &i) in vars.iter().enumerate() { x[i] = vals[t]; }
    let after: f64 = touched.iter().map(|&m| clause_energy(&inst.lits[m], x)).sum();
    for (t, &i) in vars.iter().enumerate() { x[i] = old[t]; }
    after - before
}

struct Out { epochs: usize, reached: bool, e_end: f64, best_drop_min: f64, ce_ok: bool, used: [usize; 3], pinned: usize }

/// greedy {1,2,3}-sparse descent.  arity = 1 means coordinates only (the sweep), 3 means the full
/// candidate set of §86: N coordinates, the pairs sharing a clause, and the clause triples.
fn greedy(inst: &Inst, arity: usize, step: f64, cap: usize) -> Out {
    let n = inst.n;
    let mut x = vec![0.0f64; n];
    let mut e = total_energy(inst, &x);
    let mut best_drop_min = f64::INFINITY;
    let mut used = [0usize; 3];
    for t in 0..cap {
        if e < 1.0 {
            let pin = x.iter().filter(|v| v.abs() >= 1.0 - 1e-9).count();
            return Out { epochs: t, reached: true, e_end: e, best_drop_min,
                         ce_ok: violated(inst, &ce_decode(inst, &x)) == 0, used, pinned: pin };
        }
        let mut best = (0.0f64, Vec::<usize>::new(), Vec::<f64>::new(), 0usize);
        // 1-sparse: both endpoints of the box
        for i in 0..n {
            for &t1 in [step, -step].iter() {
                let v = (x[i] + t1).clamp(-1.0, 1.0);
                if v == x[i] { continue; }
                let d = local_delta(inst, &mut x, &[i], &[v]);
                if d < best.0 { best = (d, vec![i], vec![v], 0); }
            }
        }
        // 2-sparse: pairs sharing a clause, antipodal diagonals
        if arity >= 2 {
            for cl in inst.lits.iter() {
                for (p, &(i, _)) in cl.iter().enumerate() {
                    for &(j, _) in cl.iter().skip(p + 1) {
                        for &(s1, s2) in [(step, step), (step, -step), (-step, step), (-step, -step)].iter() {
                            let vi = (x[i] + s1).clamp(-1.0, 1.0);
                            let vj = (x[j] + s2).clamp(-1.0, 1.0);
                            if vi == x[i] && vj == x[j] { continue; }
                            let d = local_delta(inst, &mut x, &[i, j], &[vi, vj]);
                            if d < best.0 { best = (d, vec![i, j], vec![vi, vj], 1); }
                        }
                    }
                }
            }
        }
        // 3-sparse: the clause triples, all eight sign patterns
        if arity >= 3 {
            for cl in inst.lits.iter() {
                let (i, j, k) = (cl[0].0, cl[1].0, cl[2].0);
                for pat in 0..8usize {
                    let s1 = if pat & 1 == 0 { step } else { -step };
                    let s2 = if pat & 2 == 0 { step } else { -step };
                    let s3 = if pat & 4 == 0 { step } else { -step };
                    let vi = (x[i] + s1).clamp(-1.0, 1.0);
                    let vj = (x[j] + s2).clamp(-1.0, 1.0);
                    let vk = (x[k] + s3).clamp(-1.0, 1.0);
                    if vi == x[i] && vj == x[j] && vk == x[k] { continue; }
                    let d = local_delta(inst, &mut x, &[i, j, k], &[vi, vj, vk]);
                    if d < best.0 { best = (d, vec![i, j, k], vec![vi, vj, vk], 2); }
                }
            }
        }
        if best.0 >= -1e-12 {
            let pin = x.iter().filter(|v| v.abs() >= 1.0 - 1e-9).count();
            return Out { epochs: t, reached: false, e_end: e, best_drop_min,
                         ce_ok: violated(inst, &ce_decode(inst, &x)) == 0, used, pinned: pin };
        }
        used[best.3] += 1;
        if -best.0 < best_drop_min { best_drop_min = -best.0; }
        for (t2, &i) in best.1.iter().enumerate() { x[i] = best.2[t2]; }
        e = total_energy(inst, &x);
    }
    let pin = x.iter().filter(|v| v.abs() >= 1.0 - 1e-9).count();
    Out { epochs: cap, reached: false, e_end: e, best_drop_min,
          ce_ok: violated(inst, &ce_decode(inst, &x)) == 0, used, pinned: pin }
}

fn main() {
    println!("sandbox_fable5 — Fable 2026-11-25T19:50Z · greedy {{1,2,3}}-sparse descent (§85/§86)");
    println!("log convention: lbc(b,c,X) = log_b(X)*log_c(b), variable base b, constant base c = e\n");

    println!("=== A1  k SATISFIABLE XOR blocks (first and pair coefficients vanish at the centroid) ===");
    println!(" blocks    N     M   1-sparse: reach  E_end   {{1,2,3}}-sparse: reach  epochs  E_end  CE-dec  1/2/3 moves");
    for &blocks in [1usize, 2, 4, 8, 16, 32].iter() {
        let inst = xor_blocks(blocks);
        let r1 = greedy(&inst, 1, 1.0, 4000);
        let r3 = greedy(&inst, 3, 1.0, 4000);
        println!("{:7} {:4} {:5}   {:14} {:6.3}   {:19} {:7} {:6.3}  {:6}  {}/{}/{}",
                 blocks, inst.n, inst.lits.len(), r1.reached, r1.e_end, r3.reached, r3.epochs,
                 r3.e_end, r3.ce_ok, r3.used[0], r3.used[1], r3.used[2]);
    }

    println!("\n=== A2  planted satisfiable 3-SAT, greedy {{1,2,3}}-sparse from the centroid ===");
    println!("   r     N     M   reach  epochs(med)  minBestDrop(med)  E_end(med)  CE-dec  1/2/3 moves (med run)");
    let seeds = 8;
    for &r in [3.0f64, 4.0, 4.26].iter() {
        let mut prev: Option<(f64, f64)> = None;
        for &n in [20usize, 40, 80, 160, 320].iter() {
            let m = (r * n as f64).round() as usize;
            let mut rng = Rng(0xB5026F5AA96619E9u64 ^ ((n as u64) << 19) ^ ((r * 100.0) as u64));
            let (mut reach, mut ce) = (0usize, 0usize);
            let (mut eps, mut drops, mut ends) = (vec![], vec![], vec![]);
            let mut u = [0usize; 3];
            for _ in 0..seeds {
                let inst = planted(n, m, &mut rng);
                let o = greedy(&inst, 3, 1.0, 3000);
                if o.reached { reach += 1; if o.ce_ok { ce += 1; } }
                eps.push(o.epochs as f64);
                drops.push(if o.best_drop_min.is_finite() { o.best_drop_min } else { 0.0 });
                ends.push(o.e_end);
                u = o.used;
            }
            let med = |v: &mut Vec<f64>| { v.sort_by(|a, b| a.partial_cmp(b).unwrap()); v[v.len() / 2] };
            let (me, md, mend) = (med(&mut eps), med(&mut drops), med(&mut ends));
            println!("{:5.2} {:5} {:5}   {:2}/{:2}  {:11.0}  {:16.4}  {:10.3}  {:3}/{:2}  {}/{}/{}",
                     r, n, m, reach, seeds, me, md, mend, ce, reach, u[0], u[1], u[2]);
            if let Some((n0, e0)) = prev {
                if e0 > 0.0 && me > 0.0 {
                    let k = lbc(10.0, C_CONST, me / e0) / lbc(10.0, C_CONST, n as f64 / n0);
                    println!("        fit: epochs ~ N^({:+.3})   [lbc ratio, b=10, c=e]", k);
                }
            }
            prev = Some((n as f64, me));
        }
    }

    println!("\n=== A3  does a SMALLER step keep the walk interior and rescue the descent? (r = 4.26) ===");
    println!("    N     M   step   reach  epochs(med)  E_end(med)  CE-dec  pinned/N at exit (med)");
    for &n in [80usize, 160].iter() {
        let m = (4.26 * n as f64).round() as usize;
        for &step in [1.0f64, 0.5, 0.25, 0.125].iter() {
            let mut rng = Rng(0x9E3779B97F4A7C15u64 ^ ((n as u64) << 23));
            let (mut reach, mut ce) = (0usize, 0usize);
            let (mut eps, mut ends, mut pins) = (vec![], vec![], vec![]);
            for _ in 0..8 {
                let inst = planted(n, m, &mut rng);
                let o = greedy(&inst, 3, step, 4000);
                if o.reached { reach += 1; if o.ce_ok { ce += 1; } }
                eps.push(o.epochs as f64); ends.push(o.e_end);
                pins.push(o.pinned as f64 / n as f64);
            }
            let med = |v: &mut Vec<f64>| { v.sort_by(|a, b| a.partial_cmp(b).unwrap()); v[v.len() / 2] };
            println!("{:5} {:5} {:6.3}   {:2}/ 8  {:11.0}  {:10.3}  {:3}/{:2}  {:20.3}",
                     n, m, step, reach, med(&mut eps), med(&mut ends), ce, reach, med(&mut pins));
        }
    }
}
