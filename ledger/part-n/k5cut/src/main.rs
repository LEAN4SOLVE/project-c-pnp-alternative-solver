// Test: signed NAE-3SAT, degree-3 LP restricted to pair moments (complement-symmetric: all singletons 0).
// Variables: p_ij for all pairs, per clause a distribution over its 6 NAE corners.
// Constraints: local tables consistent with p; all triangle inequalities of K_n on p.
// Question tested empirically: if the pair graph has treewidth<=3 (hence no K5 minor), is LP feasible <=> satisfiable?
// (Barahona-Mahjoub-style cut-polytope exactness is the expected mechanism; this is an empirical check, not a proof.)
use minilp::{ComparisonOp, OptimizationDirection, Problem};
type Clause = [(usize, i32); 3]; // (var, sign)

fn sat(n: usize, cl: &[Clause]) -> bool {
    (0..(1u32 << n)).any(|m| cl.iter().all(|c| {
        let v: Vec<i32> = c.iter().map(|&(x, s)| s * if (m >> x) & 1 == 1 { 1 } else { -1 }).collect();
        !(v[0] == v[1] && v[1] == v[2])
    }))
}
fn lp_feasible(n: usize, cl: &[Clause], triangles: bool) -> bool {
    let mut p = Problem::new(OptimizationDirection::Maximize);
    let mut pm = std::collections::HashMap::new();
    for a in 0..n { for b in a+1..n { pm.insert((a, b), p.add_var(0.0, (-1.0, 1.0))); } }
    for c in cl {
        // corners of x in {+-1}^3 with literal values not all equal
        let mut qs = vec![]; let mut corners = vec![];
        for m in 0..8u32 {
            let x: Vec<i32> = (0..3).map(|k| if (m >> k) & 1 == 1 { 1 } else { -1 }).collect();
            let lit: Vec<i32> = (0..3).map(|k| c[k].1 * x[k]).collect();
            if lit[0] == lit[1] && lit[1] == lit[2] { continue; }
            qs.push(p.add_var(0.0, (0.0, 1.0))); corners.push(x);
        }
        p.add_constraint(qs.iter().map(|&v| (v, 1.0)).collect::<Vec<_>>(), ComparisonOp::Eq, 1.0);
        for k in 0..3 { // symmetric: singleton moments 0
            p.add_constraint(qs.iter().zip(&corners).map(|(&v, x)| (v, x[k] as f64)).collect::<Vec<_>>(), ComparisonOp::Eq, 0.0);
        }
        for (k, l) in [(0, 1), (0, 2), (1, 2)] {
            let (a, b) = (c[k].0.min(c[l].0), c[k].0.max(c[l].0));
            let mut row: Vec<_> = qs.iter().zip(&corners).map(|(&v, x)| (v, (x[k] * x[l]) as f64)).collect();
            row.push((pm[&(a, b)], -1.0));
            p.add_constraint(row, ComparisonOp::Eq, 0.0);
        }
    }
    if triangles {
        for a in 0..n { for b in a+1..n { for c in b+1..n {
            let (x, y, z) = (pm[&(a, b)], pm[&(a, c)], pm[&(b, c)]);
            p.add_constraint(vec![(x, 1.0), (y, 1.0), (z, 1.0)], ComparisonOp::Ge, -1.0);
            p.add_constraint(vec![(x, 1.0), (y, -1.0), (z, -1.0)], ComparisonOp::Ge, -1.0);
            p.add_constraint(vec![(x, -1.0), (y, 1.0), (z, -1.0)], ComparisonOp::Ge, -1.0);
            p.add_constraint(vec![(x, -1.0), (y, -1.0), (z, 1.0)], ComparisonOp::Ge, -1.0);
        } } }
    }
    p.solve().is_ok()
}
/// min-degree elimination: upper bound on treewidth of the pair graph
fn tw_upper(n: usize, cl: &[Clause]) -> usize {
    let mut adj = vec![vec![false; n]; n];
    for c in cl { for k in 0..3 { for l in 0..3 { if k != l { adj[c[k].0][c[l].0] = true; } } } }
    let mut alive = vec![true; n]; let mut w = 0;
    for _ in 0..n {
        let v = (0..n).filter(|&v| alive[v]).min_by_key(|&v| (0..n).filter(|&u| alive[u] && adj[v][u]).count()).unwrap();
        let nb: Vec<usize> = (0..n).filter(|&u| alive[u] && adj[v][u]).collect();
        w = w.max(nb.len());
        for &a in &nb { for &b in &nb { if a != b { adj[a][b] = true; } } }
        alive[v] = false;
    }
    w
}
fn main() {
    let mut seed = 0xDEADBEEF12345u64;
    let mut rnd = || { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; seed };
    let (mut lowtw, mut lowtw_unsat, mut lowtw_mismatch) = (0, 0, 0);
    let (mut hightw, mut hightw_unsat, mut hightw_mismatch) = (0, 0, 0);
    let mut nontri_mismatch_low = 0;
    for _ in 0..4000 {
        let n = 5 + (rnd() % 3) as usize;                      // 5..7 variables
        let m = 3 + (rnd() % 14) as usize;
        let cl: Vec<Clause> = (0..m).map(|_| {
            let mut vs = vec![]; while vs.len() < 3 { let v = (rnd() % n as u64) as usize; if !vs.contains(&v) { vs.push(v); } }
            [(vs[0], if rnd() & 1 == 0 { 1 } else { -1 }), (vs[1], if rnd() & 1 == 0 { 1 } else { -1 }), (vs[2], if rnd() & 1 == 0 { 1 } else { -1 })]
        }).collect();
        let s = sat(n, &cl); let f = lp_feasible(n, &cl, true);
        assert!(!s || f, "LP must be feasible when satisfiable");
        if tw_upper(n, &cl) <= 3 {
            lowtw += 1; if !s { lowtw_unsat += 1; if f { lowtw_mismatch += 1; } }
            if !s && lp_feasible(n, &cl, false) { nontri_mismatch_low += 1; }
        } else {
            hightw += 1; if !s { hightw_unsat += 1; if f { hightw_mismatch += 1; } }
        }
    }
    println!("treewidth<=3 pair graphs: {lowtw} instances, {lowtw_unsat} unsat, LP feasible despite unsat: {lowtw_mismatch}  (without triangle cuts: {nontri_mismatch_low})");
    println!("treewidth>=4 (upper bound) : {hightw} instances, {hightw_unsat} unsat, LP feasible despite unsat: {hightw_mismatch}");
    // the K5 obstruction: all ten triples (NAE is complement invariant)
    let mut k5 = vec![]; for a in 0..5 { for b in a+1..5 { for c in b+1..5 { k5.push([(a, 1), (b, 1), (c, 1)]); } } }
    println!("cFiveNAE: sat={} LP(with triangles) feasible={}", sat(5, &k5), lp_feasible(5, &k5, true));
}
