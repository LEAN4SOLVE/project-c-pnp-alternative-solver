// Independent exact-integer check of Sheet 009 PNP-9 read literally:
// Psi_0 = 1, Psi_m = trunc_{deg<=3}( Psi_{m-1} * S_m ) in R[x]/<x_i^2-1>, decide SAT iff const term > 0.
// NOTE: i128 arithmetic; valid only while 8^m * 14 < 2^127, i.e. m <= 40. (n=10, m=60 overflows: ignore.)
use std::collections::HashMap;
type Clause = [(usize, i32); 3];
struct Rng(u64);
impl Rng { fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 }
  fn below(&mut self, k: usize) -> usize { (self.next() % k as u64) as usize } }
fn mul8s(p: &HashMap<u32, i128>, c: &Clause, trunc: Option<u32>) -> HashMap<u32, i128> {
    // 8*S = 7 + sum q x - sum qq xx + qqq xxx
    let mut terms: Vec<(u32, i128)> = vec![(0, 7)];
    for k in 0..3 { terms.push((1 << c[k].0, c[k].1 as i128)); }
    for (a, b) in [(0, 1), (0, 2), (1, 2)] { terms.push(((1 << c[a].0) | (1 << c[b].0), -(c[a].1 * c[b].1) as i128)); }
    terms.push(((1 << c[0].0) | (1 << c[1].0) | (1 << c[2].0), (c[0].1 * c[1].1 * c[2].1) as i128));
    let mut out: HashMap<u32, i128> = HashMap::new();
    for (m, v) in p { for (tm, tv) in &terms {
        let nm = m ^ tm;
        if let Some(d) = trunc { if nm.count_ones() > d { continue; } }
        *out.entry(nm).or_insert(0) += v * tv;
    } }
    out.retain(|_, v| *v != 0);
    out
}
fn const_term(cl: &[Clause], trunc: Option<u32>) -> i128 {
    let mut p: HashMap<u32, i128> = HashMap::new(); p.insert(0, 1);
    for c in cl { p = mul8s(&p, c, trunc); }
    *p.get(&0).unwrap_or(&0)
}
fn count_sol(cl: &[Clause], n: usize) -> u64 {
    (0..(1u32 << n)).filter(|a| cl.iter().all(|c| c.iter().any(|&(v, q)| ((((a >> v) & 1) as i32) * 2 - 1) * q == 1))).count() as u64
}
fn main() {
    let args: Vec<String> = std::env::args().collect();
    let n: usize = args[1].parse().unwrap(); let m: usize = args[2].parse().unwrap(); let trials: usize = args[3].parse().unwrap();
    let mut rng = Rng(88172645463325252);
    let (mut unsat, mut fp, mut sat, mut fneg, mut exact_bad) = (0, 0, 0, 0, 0);
    let mut shown = false; let mut shown_fn = false;
    for _ in 0..trials {
        let mut cl: Vec<Clause> = vec![];
        for _ in 0..m {
            let mut vs = vec![]; while vs.len() < 3 { let v = rng.below(n); if !vs.contains(&v) { vs.push(v); } }
            vs.sort();
            cl.push([(vs[0], if rng.below(2)==0 {1} else {-1}), (vs[1], if rng.below(2)==0 {1} else {-1}), (vs[2], if rng.below(2)==0 {1} else {-1})]);
        }
        let sols = count_sol(&cl, n);
        let ex = const_term(&cl, None);
        let lhs = ex * (1i128 << n); let rhs = (sols as i128) * 8i128.pow(m as u32);
        if lhs != rhs { exact_bad += 1; }
        let t = const_term(&cl, Some(3));
        if sols == 0 { unsat += 1; if t > 0 { fp += 1; if !shown { shown = true;
            println!("false positive: n={} m={} truncated const term (x 8^m) = {}  [8^m = {}], true #sol = 0", n, m, t, 8i128.pow(m as u32));
            println!("clauses (var,sign): {:?}", cl); } } }
        else { sat += 1; if t <= 0 { fneg += 1; if sols <= 2 && !shown_fn && m <= 24 { shown_fn = true; let d = dense_const(&cl, n, true); println!("FALSE NEGATIVE: n={} m={} #sol={} sparse={} dense={} (x8^m; 8^m={})\nclauses {:?}", n, m, sols, t, d, 8i128.pow(m as u32), cl); } } }
    }
    println!("n={} m={} trials={} unsat={} false_positive={} sat={} false_negative={} exact_identity_violations={}", n, m, trials, unsat, fp, sat, fneg, exact_bad);
}

// second, dense implementation (different data structure) used to cross-check
#[allow(dead_code)]
pub fn dense_const(cl: &[Clause], n: usize, trunc: bool) -> i128 {
    let size = 1usize << n;
    let mut p = vec![0i128; size]; p[0] = 1;
    for c in cl {
        let mut q = vec![0i128; size];
        let mut terms = vec![(0usize, 7i128)];
        for k in 0..3 { terms.push((1 << c[k].0, c[k].1 as i128)); }
        for (a, b) in [(0, 1), (0, 2), (1, 2)] { terms.push(((1 << c[a].0) | (1 << c[b].0), -((c[a].1 * c[b].1) as i128))); }
        terms.push(((1 << c[0].0) | (1 << c[1].0) | (1 << c[2].0), (c[0].1 * c[1].1 * c[2].1) as i128));
        for m in 0..size { if p[m] == 0 { continue; } for &(tm, tv) in &terms {
            let nm = m ^ tm; if trunc && (nm.count_ones() as u32) > 3 { continue; } q[nm] += p[m] * tv; } }
        p = q;
    }
    p[0]
}
