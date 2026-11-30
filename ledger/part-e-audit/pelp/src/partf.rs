// Part F additions: product triangles, XOR+clause families, circulant chain.
use super::*;
use std::collections::BTreeSet;
pub fn live(clauses: &[Clause]) -> BTreeSet<Vec<usize>> {
    let mut out = BTreeSet::new();
    for c in clauses {
        let mut vs: Vec<usize> = c.iter().map(|l| l.0).collect();
        vs.sort();
        for m in 1..8usize {
            out.insert((0..3).filter(|k| m >> k & 1 == 1).map(|k| vs[k]).collect::<Vec<_>>());
        }
    }
    out
}
pub fn symdiff(a: &[usize], b: &[usize]) -> Vec<usize> {
    let mut v: Vec<usize> = a.iter().filter(|x| !b.contains(x)).cloned().collect();
    v.extend(b.iter().filter(|x| !a.contains(x)).cloned());
    v.sort();
    v
}
// product triangles: for coordinates A<B<C with C = A xor B (all in the given set, sizes <=3):
// (1-e1 a)(1-e2 b) >= 0 with c = ab:  1 - e1 Y_A - e2 Y_B + e1 e2 Y_C >= 0
pub fn product_cuts(lv: &BTreeSet<Vec<usize>>) -> Vec<Cut> {
    let v: Vec<&Vec<usize>> = lv.iter().collect();
    let mut out = vec![];
    for i in 0..v.len() {
        for j in i + 1..v.len() {
            let w = symdiff(v[i], v[j]);
            if w.is_empty() || w.len() > 3 { continue; }
            if let Some(w) = lv.get(&w) {
                if w <= v[j] { continue; } // enforce A<B<C once per unordered triple
                for (e1, e2) in [(1.0, 1.0), (1.0, -1.0), (-1.0, 1.0), (-1.0, -1.0)] {
                    out.push(Cut { terms: vec![(v[i].clone(), -e1), (v[j].clone(), -e2), (w.clone(), e1 * e2)], rhs: -1.0 });
                }
            }
        }
    }
    out
}
pub fn int_min(cl: &[Clause], n: usize) -> usize {
    let mut best = usize::MAX;
    for a in 0..(1u32 << n) {
        let viol = cl.iter().filter(|c| !c.iter().any(|l| (((a >> l.0) & 1) as i32 * 2 - 1) == l.1)).count();
        best = best.min(viol);
    }
    best
}
pub fn levels(name: &str, cl: &[Clause], n: usize) {
    let lv = live(cl);
    let pc = product_cuts(&lv);
    let b = solve(cl, &[]);
    let t = solve(cl, &triangle_cuts(n));
    let p = solve(cl, &pc);
    let mut both = triangle_cuts(n);
    both.extend(product_cuts(&lv));
    let tp = solve(cl, &both);
    println!("{:<34} int={} base={:.4} +tri={:.4} +prod={:.4} +tri+prod={:.4}  (product cuts: {})", name, int_min(cl, n), b, t, p, tp, pc.len());
}
pub fn gpt4() {
    let mut cl: Vec<Clause> = vec![];
    for t in [[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]] { cl.extend(xor_block(t, 1)); }
    cl.extend(pat_clauses([0, 1, 2], &[[1, 1, 1]]));
    levels("GPT 4-var (4 XOR3 + 1 clause)", &cl, 4);
}
pub fn chain() {
    for n in 5..=9usize {
        let mut cl: Vec<Clause> = vec![];
        for i in 2..n { cl.extend(xor_block([0, 1, i], 1)); }
        cl.extend(xor_block([2, 3, 4], 1));
        cl.extend(xor_block([0, 2, 3], 1));
        cl.extend(pat_clauses([0, 1, 2], &[[1, 1, 1]]));
        levels(&format!("chain n={}", n), &cl, n);
    }
}
pub fn xor_exp(n: usize, r: usize, k: usize, trials: usize, seed: u64) {
    let mut rng = Rng(seed | 1);
    let (mut unsat, mut cb, mut ct, mut cp, mut ctp) = (0, 0, 0, 0, 0);
    let (mut sb, mut st, mut sp, mut stp, mut sint) = (0.0, 0.0, 0.0, 0.0, 0.0);
    for _ in 0..trials {
        let planted: Vec<i32> = (0..n).map(|_| if rng.below(2) == 0 { 1 } else { -1 }).collect();
        let mut cl: Vec<Clause> = vec![];
        for _ in 0..r {
            let mut vs = vec![];
            while vs.len() < 3 { let v = rng.below(n); if !vs.contains(&v) { vs.push(v); } }
            let s = planted[vs[0]] * planted[vs[1]] * planted[vs[2]];
            cl.extend(xor_block([vs[0], vs[1], vs[2]], s));
        }
        for _ in 0..k {
            let mut vs = vec![];
            while vs.len() < 3 { let v = rng.below(n); if !vs.contains(&v) { vs.push(v); } }
            cl.push([(vs[0], if rng.below(2)==0 {1} else {-1}), (vs[1], if rng.below(2)==0 {1} else {-1}), (vs[2], if rng.below(2)==0 {1} else {-1})]);
        }
        let im = int_min(&cl, n);
        if im == 0 { continue; }
        unsat += 1;
        let lv = live(&cl);
        let b = solve(&cl, &[]);
        let t = solve(&cl, &triangle_cuts(n));
        let p = solve(&cl, &product_cuts(&lv));
        let mut both = triangle_cuts(n); both.extend(product_cuts(&lv));
        let tp = solve(&cl, &both);
        sb += b; st += t; sp += p; stp += tp; sint += im as f64;
        let c = |x: f64| x >= 0.25 - 1e-9;
        if c(b) { cb += 1; } if c(t) { ct += 1; } if c(p) { cp += 1; } if c(tp) { ctp += 1; }
    }
    let u = unsat as f64;
    println!("xor n={} r={} k={} trials={} unsat={}", n, r, k, trials, unsat);
    if unsat > 0 {
        println!("  mean int-min={:.3} base={:.3} +tri={:.3} +prod={:.3} +tri+prod={:.3}", sint/u, sb/u, st/u, sp/u, stp/u);
        println!("  certified(>=1/4): base {}  +tri {}  +prod {}  +tri+prod {}  of {}", cb, ct, cp, ctp, unsat);
    }
}
pub fn random_prod(n: usize, m: usize, trials: usize, seed: u64) {
    let mut rng = Rng(seed | 1);
    let (mut unsat, mut cb, mut ct, mut cp, mut ctp, mut sat_bad) = (0, 0, 0, 0, 0, 0);
    let (mut sb, mut st, mut sp, mut stp) = (0.0, 0.0, 0.0, 0.0);
    for _ in 0..trials {
        let mut cl: Vec<Clause> = vec![];
        for _ in 0..m {
            let mut vs = vec![];
            while vs.len() < 3 { let v = rng.below(n); if !vs.contains(&v) { vs.push(v); } }
            cl.push([(vs[0], if rng.below(2)==0 {1} else {-1}), (vs[1], if rng.below(2)==0 {1} else {-1}), (vs[2], if rng.below(2)==0 {1} else {-1})]);
        }
        let sat = int_min(&cl, n) == 0;
        let lv = live(&cl);
        let b = solve(&cl, &[]);
        let t = solve(&cl, &triangle_cuts(n));
        let pcs = product_cuts(&lv);
        let p = solve(&cl, &pcs);
        let mut both = triangle_cuts(n); both.extend(product_cuts(&lv));
        let tp = solve(&cl, &both);
        if sat { if tp > 1e-6 { sat_bad += 1; } continue; }
        unsat += 1; sb += b; st += t; sp += p; stp += tp;
        let c = |x: f64| x >= 0.25 - 1e-9;
        if c(b) { cb += 1; } if c(t) { ct += 1; } if c(p) { cp += 1; } if c(tp) { ctp += 1; }
    }
    let u = unsat as f64;
    println!("randp n={} m={} trials={} unsat={} soundness_violations_on_SAT={}", n, m, trials, unsat, sat_bad);
    if unsat > 0 {
        println!("  mean min-energy base={:.4} +tri={:.4} +prod={:.4} +tri+prod={:.4}", sb/u, st/u, sp/u, stp/u);
        println!("  certified(>=1/4): base {} +tri {} +prod {} +tri+prod {} of {}", cb, ct, cp, ctp, unsat);
    }
}

pub fn structured() {
    let mut nae: Vec<Clause> = vec![];
    for a in 0..5 { for b in a + 1..5 { for c in b + 1..5 { nae.extend(pat_clauses([a, b, c], &[[1, 1, 1], [-1, -1, -1]])); } } }
    levels("NAE-5", &nae, 5);
    let edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];
    let s = [-1, 1, 1, 1];
    let mut ts: Vec<Clause> = vec![];
    for v in 0..4 {
        let es: Vec<usize> = (0..6).filter(|&e| edges[e].0 == v || edges[e].1 == v).collect();
        ts.extend(xor_block([es[0], es[1], es[2]], s[v]));
    }
    levels("Tseitin K4 odd", &ts, 6);
    let pe = [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)];
    let mut tp: Vec<Clause> = vec![];
    for v in 0..6usize {
        let es: Vec<usize> = (0..9).filter(|&e| pe[e].0 == v || pe[e].1 == v).collect();
        tp.extend(xor_block([es[0], es[1], es[2]], if v == 0 { -1 } else { 1 }));
    }
    levels("Tseitin prism odd", &tp, 9);
    let mut fq6: Vec<Clause> = vec![];
    fq6.extend(pat_clauses([0, 1, 2], &[[-1, 1, 1], [-1, 1, -1], [-1, -1, 1], [-1, -1, -1]]));
    fq6.extend(pat_clauses([0, 1, 3], &[[1, -1, 1], [1, -1, -1]]));
    fq6.extend(pat_clauses([0, 2, 3], &[[1, -1, 1], [1, -1, -1]]));
    fq6.extend(pat_clauses([1, 2, 3], &[[1, 1, 1], [1, 1, -1]]));
    levels("FQ6 printed", &fq6, 4);
    let mut sp: Vec<Clause> = vec![];
    sp.extend(pat_clauses([0, 6, 7], &[[-1, 1, 1], [-1, 1, -1], [-1, -1, 1], [-1, -1, -1]]));
    sp.extend(pat_clauses([0, 1, 3], &[[1, -1, 1], [1, -1, -1]]));
    sp.extend(pat_clauses([0, 2, 4], &[[1, -1, 1], [1, -1, -1]]));
    sp.extend(pat_clauses([1, 2, 5], &[[1, 1, 1], [1, 1, -1]]));
    levels("FQ6 spread", &sp, 8);
}

pub fn all_coords(n: usize) -> BTreeSet<Vec<usize>> {
    let mut out = BTreeSet::new();
    for a in 0..n { out.insert(vec![a]); for b in a + 1..n { out.insert(vec![a, b]); for c in b + 1..n { out.insert(vec![a, b, c]); } } }
    out
}
pub fn circ() {
    // circulant 3-XOR: blocks (i,i+1,i+2) mod n, all RHS +1; solutions: all-plus iff 3 does not divide n.
    // clause forbids x0=x1=x2=+ : unsat when 3 does not divide n.
    for n in [4usize, 5, 7, 8, 10, 11] {
        let mut cl: Vec<Clause> = vec![];
        for i in 0..n { cl.extend(xor_block([i, (i + 1) % n, (i + 2) % n], 1)); }
        cl.extend(pat_clauses([0, 1, 2], &[[1, 1, 1]]));
        let allp = product_cuts(&all_coords(n));
        let lv = live(&cl);
        let b = solve(&cl, &[]);
        let pl = solve(&cl, &product_cuts(&lv));
        let pa = solve(&cl, &allp);
        println!("circulant n={:<2} int={} base={:.4} +prod(live)={:.4} +prod(all coords, {} cuts)={:.4}", n, int_min(&cl, n), b, pl, allp.len(), pa);
    }
}

pub fn lev_all(name: &str, cl: &[Clause], n: usize, tri: bool) {
    let mut cuts = product_cuts(&all_coords(n));
    if tri { cuts.extend(triangle_cuts(n)); }
    println!("{:<30} int={} base={:.4} +prod(all coords)={:.4} ({} cuts)", name, int_min(cl, n), solve(cl, &[]), solve(cl, &cuts), cuts.len());
}
pub fn structall() {
    let mut nae: Vec<Clause> = vec![];
    for a in 0..5 { for b in a + 1..5 { for c in b + 1..5 { nae.extend(pat_clauses([a, b, c], &[[1, 1, 1], [-1, -1, -1]])); } } }
    lev_all("NAE-5", &nae, 5, false);
    let edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];
    let s = [-1, 1, 1, 1];
    let mut ts: Vec<Clause> = vec![];
    for v in 0..4 { let es: Vec<usize> = (0..6).filter(|&e| edges[e].0 == v || edges[e].1 == v).collect(); ts.extend(xor_block([es[0], es[1], es[2]], s[v])); }
    lev_all("Tseitin K4 odd", &ts, 6, false);
    let pe = [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)];
    let mut tp: Vec<Clause> = vec![];
    for v in 0..6usize { let es: Vec<usize> = (0..9).filter(|&e| pe[e].0 == v || pe[e].1 == v).collect(); tp.extend(xor_block([es[0], es[1], es[2]], if v == 0 { -1 } else { 1 })); }
    lev_all("Tseitin prism odd", &tp, 9, false);
}
pub fn randall(n: usize, m: usize, trials: usize, seed: u64) {
    let mut rng = Rng(seed | 1);
    let (mut unsat, mut cb, mut ca, mut sat_bad, mut nsat) = (0, 0, 0, 0, 0);
    let (mut sb, mut sa) = (0.0, 0.0);
    let cuts = product_cuts(&all_coords(n));
    for _ in 0..trials {
        let mut cl: Vec<Clause> = vec![];
        for _ in 0..m {
            let mut vs = vec![];
            while vs.len() < 3 { let v = rng.below(n); if !vs.contains(&v) { vs.push(v); } }
            cl.push([(vs[0], if rng.below(2)==0 {1} else {-1}), (vs[1], if rng.below(2)==0 {1} else {-1}), (vs[2], if rng.below(2)==0 {1} else {-1})]);
        }
        let sat = int_min(&cl, n) == 0;
        let a = solve(&cl, &cuts);
        if sat { nsat += 1; if a > 1e-6 { sat_bad += 1; } continue; }
        let b = solve(&cl, &[]);
        unsat += 1; sb += b; sa += a;
        if b >= 0.25 - 1e-9 { cb += 1; } if a >= 0.25 - 1e-9 { ca += 1; }
    }
    let u = unsat as f64;
    println!("randall n={} m={} trials={} unsat={} sat={} soundness_violations={} ({} product cuts)", n, m, trials, unsat, nsat, sat_bad, cuts.len());
    if unsat > 0 { println!("  mean min-energy base={:.4} +prod(all)={:.4}; certified(>=1/4): base {} +prod {} of {}", sb/u, sa/u, cb, ca, unsat); }
}

pub fn tseitin_graph(name: &str, ne: usize, edges: &[(usize, usize)], nv: usize) {
    let mut cl: Vec<Clause> = vec![];
    for v in 0..nv {
        let es: Vec<usize> = (0..ne).filter(|&e| edges[e].0 == v || edges[e].1 == v).collect();
        assert!(es.len() == 3);
        cl.extend(xor_block([es[0], es[1], es[2]], if v == 0 { -1 } else { 1 }));
    }
    let mut both = product_cuts(&all_coords(ne));
    both.extend(triangle_cuts(ne));
    let t0 = std::time::Instant::now();
    let b = solve(&cl, &[]);
    let p = solve(&cl, &both);
    println!("{:<18} vars={} blocks={} base={:.4} +tri+prod(all coords, {} cuts)={:.4}  int-min>=1 (odd charge)  [{:.1}s]", name, ne, nv, b, both.len(), p, t0.elapsed().as_secs_f64());
}
pub fn tseitin_all() {
    let mut k33 = vec![]; for a in 0..3 { for b in 3..6 { k33.push((a, b)); } }
    tseitin_graph("K3,3", 9, &k33, 6);
    let mut cube = vec![]; for v in 0..8usize { for b in 0..3 { let w = v ^ (1 << b); if v < w { cube.push((v, w)); } } }
    tseitin_graph("cube Q3", 12, &cube, 8);
    let mut pet = vec![]; for i in 0..5 { pet.push((i, (i + 1) % 5)); pet.push((i, i + 5)); pet.push((5 + i, 5 + (i + 2) % 5)); }
    tseitin_graph("Petersen", 15, &pet, 10);
}
