// Independent numerical check of "§P2": on cFiveNAE (all 10 triples of 5 variables, NAE),
// for every y in [-1,1]^5, the best achievable minimum pair residual r_ij = p_ij - y_i y_j over
// zero-energy degree-3 points (each triple's local table supported on the 6 NAE corners, pair/single
// moments shared) is <= -1/3.  For fixed y the inner problem is an LP; we search y.
use minilp::{ComparisonOp, OptimizationDirection, Problem};
fn triples() -> Vec<[usize; 3]> {
    let mut v = vec![];
    for a in 0..5 { for b in a+1..5 { for c in b+1..5 { v.push([a, b, c]); } } }
    v
}
fn corners() -> Vec<[f64; 3]> { // NAE corners as spins
    let mut v = vec![];
    for m in 0..8u8 { if m != 0 && m != 7 { v.push([0, 1, 2].map(|i| if (m >> i) & 1 == 1 { 1.0 } else { -1.0 })); } }
    v
}
/// returns Some(best min residual) or None if infeasible
fn inner(y: &[f64; 5]) -> Option<f64> {
    let ts = triples(); let cs = corners();
    let mut p = Problem::new(OptimizationDirection::Maximize);
    let u = p.add_var(1.0, (-10.0, 10.0));
    let q: Vec<Vec<_>> = ts.iter().map(|_| cs.iter().map(|_| p.add_var(0.0, (0.0, 1.0))).collect()).collect();
    // pair moment variables
    let mut pm = std::collections::HashMap::new();
    for a in 0..5 { for b in a+1..5 { pm.insert((a, b), p.add_var(0.0, (-1.0, 1.0))); } }
    for (ti, t) in ts.iter().enumerate() {
        p.add_constraint(q[ti].iter().map(|&v| (v, 1.0)).collect::<Vec<_>>(), ComparisonOp::Eq, 1.0);
        for k in 0..3 { // singleton moments
            p.add_constraint(q[ti].iter().zip(&cs).map(|(&v, c)| (v, c[k])).collect::<Vec<_>>(), ComparisonOp::Eq, y[t[k]]);
        }
        for (k, l) in [(0, 1), (0, 2), (1, 2)] {
            let mut row: Vec<_> = q[ti].iter().zip(&cs).map(|(&v, c)| (v, c[k] * c[l])).collect();
            row.push((pm[&(t[k], t[l])], -1.0));
            p.add_constraint(row, ComparisonOp::Eq, 0.0);
        }
    }
    for a in 0..5 { for b in a+1..5 {
        // u <= p_ab - y_a y_b
        p.add_constraint(vec![(u, 1.0), (pm[&(a, b)], -1.0)], ComparisonOp::Le, -y[a] * y[b]);
    } }
    match p.solve() { Ok(s) => Some(s.objective()), Err(_) => None }
}
fn main() {
    let mut seed = 0x1234_5678_9abc_def1u64;
    let mut rnd = || { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; (seed >> 11) as f64 / (1u64 << 53) as f64 };
    let z = inner(&[0.0; 5]).unwrap();
    println!("y = 0: best min residual = {z:.6}  (expected -1/3 = {:.6})", -1.0 / 3.0);
    let (mut best, mut feas, mut tot) = (f64::NEG_INFINITY, 0u64, 0u64);
    let mut by = [0.0; 5];
    for _ in 0..40000 {
        let scale = rnd();
        let mut y = [0.0; 5];
        for i in 0..5 { y[i] = (2.0 * rnd() - 1.0) * scale; }
        if rnd() < 0.3 { let k = (rnd() * 5.0) as usize % 5; y[k] = 0.0; }
        tot += 1;
        if let Some(v) = inner(&y) { feas += 1; if v > best { best = v; by = y; } }
    }
    println!("random y: {feas}/{tot} feasible; max over sampled y of best min residual = {best:.6} at y = {by:?}");
    // local refinement around the best point
    let mut cur = by; let mut cv = best; let mut step = 0.2;
    for _ in 0..3000 {
        let mut y = cur;
        for i in 0..5 { y[i] = (y[i] + step * (2.0 * rnd() - 1.0)).clamp(-1.0, 1.0); }
        if let Some(v) = inner(&y) { if v > cv { cv = v; cur = y; } }
        step *= 0.999;
    }
    println!("after local search: {cv:.6} at y = {cur:?}   (claim: <= -1/3 everywhere)");
    assert!(cv <= -1.0 / 3.0 + 1e-6 && best <= -1.0 / 3.0 + 1e-6);
    println!("OK: no zero-energy point found with all pair residuals above -1/3");
}
