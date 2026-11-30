// Sonnet Part-E audit: moment-body LP (clause-local simplices + shared moments) and cut families.
// Minimises total clause energy. Literal (v,q): true iff x_v == q (q = +1 / -1).
// Run: `cargo run --release` (instances A-D), or `cargo run --release -- n m trials seed` (random 3-CNF).
mod partf;
use minilp::*;
use std::collections::BTreeMap;

type Lit = (usize, i32);
type Clause = [Lit; 3];
struct Cut {
    terms: Vec<(Vec<usize>, f64)>,
    rhs: f64,
} // sum coef*Y_mono >= rhs

fn solve(clauses: &[Clause], cuts: &[Cut]) -> f64 {
    let mut tri: BTreeMap<Vec<usize>, [f64; 8]> = BTreeMap::new();
    for c in clauses {
        let mut vs: Vec<usize> = c.iter().map(|l| l.0).collect();
        vs.sort();
        assert!(vs[0] != vs[1] && vs[1] != vs[2]);
        let mut pat = 0usize;
        for (k, v) in vs.iter().enumerate() {
            let q = c.iter().find(|l| l.0 == *v).unwrap().1;
            if -q == 1 {
                pat |= 1 << k;
            }
        }
        tri.entry(vs).or_insert([0.0; 8])[pat] += 1.0;
    }
    let mut pb = Problem::new(OptimizationDirection::Minimize);
    let mut ymap: BTreeMap<Vec<usize>, Variable> = BTreeMap::new();
    let mut keys: Vec<Vec<usize>> = vec![];
    for (t, _) in &tri {
        for m in 1..8usize {
            let key: Vec<usize> = (0..3).filter(|k| m >> k & 1 == 1).map(|k| t[k]).collect();
            keys.push(key);
        }
    }
    for c in cuts {
        for (m, _) in &c.terms {
            keys.push(m.clone());
        }
    }
    for k in keys {
        ymap.entry(k).or_insert_with(|| pb.add_var(0.0, (-1.0, 1.0)));
    }
    for (t, en) in &tri {
        let p: Vec<Variable> = (0..8).map(|s| pb.add_var(en[s], (0.0, 1.0))).collect();
        let all: Vec<(Variable, f64)> = p.iter().map(|v| (*v, 1.0)).collect();
        pb.add_constraint(&all, ComparisonOp::Eq, 1.0);
        for m in 1..8usize {
            let key: Vec<usize> = (0..3).filter(|k| m >> k & 1 == 1).map(|k| t[k]).collect();
            let mut row: Vec<(Variable, f64)> = vec![];
            for s in 0..8usize {
                let mut sgn = 1.0;
                for k in 0..3 {
                    if m >> k & 1 == 1 && (s >> k & 1) == 0 {
                        sgn = -sgn;
                    }
                }
                row.push((p[s], sgn));
            }
            row.push((ymap[&key], -1.0));
            pb.add_constraint(&row, ComparisonOp::Eq, 0.0);
        }
    }
    for c in cuts {
        let row: Vec<(Variable, f64)> = c.terms.iter().map(|(m, a)| (ymap[m], *a)).collect();
        pb.add_constraint(&row, ComparisonOp::Ge, c.rhs);
    }
    match pb.solve() {
        Ok(s) => s.objective(),
        Err(e) => {
            println!("LP error {:?}", e);
            f64::NAN
        }
    }
}

// forbidden spin patterns -> clauses (literal true iff x = -pattern)
fn pat_clauses(t: [usize; 3], bad: &[[i32; 3]]) -> Vec<Clause> {
    bad.iter()
        .map(|s| [(t[0], -s[0]), (t[1], -s[1]), (t[2], -s[2])])
        .collect()
}
fn xor_block(t: [usize; 3], s: i32) -> Vec<Clause> {
    let mut bad = vec![];
    for m in 0..8 {
        let sg = [(m & 1) as i32 * 2 - 1, (m >> 1 & 1) as i32 * 2 - 1, (m >> 2 & 1) as i32 * 2 - 1];
        if sg[0] * sg[1] * sg[2] == -s {
            bad.push(sg);
        }
    }
    pat_clauses(t, &bad)
}
fn pair(a: usize, b: usize) -> Vec<usize> {
    let mut v = vec![a, b];
    v.sort();
    v
}
fn trip(a: usize, b: usize, c: usize) -> Vec<usize> {
    let mut v = vec![a, b, c];
    v.sort();
    v
}
fn triangle_cuts(n: usize) -> Vec<Cut> {
    let mut out = vec![];
    for i in 0..n {
        for j in i + 1..n {
            for k in j + 1..n {
                for (a, b, c) in [(1.0, 1.0, 1.0), (1.0, -1.0, -1.0), (-1.0, 1.0, -1.0), (-1.0, -1.0, 1.0)] {
                    out.push(Cut {
                        terms: vec![(pair(i, j), a), (pair(i, k), b), (pair(j, k), c)],
                        rhs: -1.0,
                    });
                }
            }
        }
    }
    out
}
fn parity_cut(blocks: &[([usize; 3], i32)]) -> Cut {
    let r = blocks.len() as f64;
    Cut {
        terms: blocks.iter().map(|(t, s)| (trip(t[0], t[1], t[2]), -(*s as f64))).collect(),
        rhs: -(r - 2.0),
    }
}
fn hyper_cut(b: &[i32]) -> Cut {
    let n = b.len();
    let diag: i32 = b.iter().map(|x| x * x).sum();
    let mut terms = vec![];
    for i in 0..n {
        for j in i + 1..n {
            if b[i] * b[j] != 0 {
                terms.push((pair(i, j), 2.0 * (b[i] * b[j]) as f64));
            }
        }
    }
    Cut { terms, rhs: 1.0 - diag as f64 }
}
fn show(name: &str, v: f64) {
    println!("{:<62} {:>9.6}", name, v);
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() > 1 {
        match args[1].as_str() {
            "gpt4" => partf::gpt4(),
            "chain" => partf::chain(),
            "circ" => partf::circ(),
            "struct" => partf::structured(),
            "structall" => partf::structall(),
            "tseitin" => partf::tseitin_all(),
            "xor" => partf::xor_exp(args[2].parse().unwrap(), args[3].parse().unwrap(), args[4].parse().unwrap(), args[5].parse().unwrap(), args[6].parse().unwrap()),
            "randp" => partf::random_prod(args[2].parse().unwrap(), args[3].parse().unwrap(), args[4].parse().unwrap(), args[5].parse().unwrap()),
            "randall" => partf::randall(args[2].parse().unwrap(), args[3].parse().unwrap(), args[4].parse().unwrap(), args[5].parse().unwrap()),
            _ => random_experiment(args[1].parse().unwrap(), args[2].parse().unwrap(), args[3].parse().unwrap(), args[4].parse().unwrap()),
        }
        return;
    }
    // A. Phi_FQ6 exactly as printed (x1..x4 -> 0..3)
    let mut fq6: Vec<Clause> = vec![];
    fq6.extend(pat_clauses([0, 1, 2], &[[-1, 1, 1], [-1, 1, -1], [-1, -1, 1], [-1, -1, -1]]));
    fq6.extend(pat_clauses([0, 1, 3], &[[1, -1, 1], [1, -1, -1]]));
    fq6.extend(pat_clauses([0, 2, 3], &[[1, -1, 1], [1, -1, -1]]));
    fq6.extend(pat_clauses([1, 2, 3], &[[1, 1, 1], [1, 1, -1]]));
    println!("== A. Phi_FQ6 as printed (10 clauses, 4 vars)");
    show("base body (clause-local simplices only)", solve(&fq6, &[]));
    show("base + all triangle cuts", solve(&fq6, &triangle_cuts(4)));

    // A'. spread FQ6: no clause triple contains {x1,x2,x3}
    let mut sp: Vec<Clause> = vec![];
    sp.extend(pat_clauses([0, 6, 7], &[[-1, 1, 1], [-1, 1, -1], [-1, -1, 1], [-1, -1, -1]]));
    sp.extend(pat_clauses([0, 1, 3], &[[1, -1, 1], [1, -1, -1]]));
    sp.extend(pat_clauses([0, 2, 4], &[[1, -1, 1], [1, -1, -1]]));
    sp.extend(pat_clauses([1, 2, 5], &[[1, 1, 1], [1, 1, -1]]));
    println!("== A'. FQ6-spread (no clause triple contains {{x1,x2,x3}}), 8 vars");
    show("base body", solve(&sp, &[]));
    show("base + all triangle cuts", solve(&sp, &triangle_cuts(8)));

    // B. NAE-5
    let mut nae: Vec<Clause> = vec![];
    for a in 0..5 {
        for b in a + 1..5 {
            for c in b + 1..5 {
                nae.extend(pat_clauses([a, b, c], &[[1, 1, 1], [-1, -1, -1]]));
            }
        }
    }
    println!("== B. NAE-5 (20 clauses)");
    show("base body", solve(&nae, &[]));
    show("base + triangle cuts", solve(&nae, &triangle_cuts(5)));
    show("base + hypermetric b=(1,1,1,1,1)", solve(&nae, &[hyper_cut(&[1, 1, 1, 1, 1])]));

    // C. Tseitin on K4, odd total charge
    let edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];
    let s = [-1, 1, 1, 1];
    let mut blocks: Vec<([usize; 3], i32)> = vec![];
    for v in 0..4 {
        let es: Vec<usize> = (0..6).filter(|&e| edges[e].0 == v || edges[e].1 == v).collect();
        blocks.push(([es[0], es[1], es[2]], s[v]));
    }
    let mut ts: Vec<Clause> = vec![];
    for (t, sg) in &blocks {
        ts.extend(xor_block(*t, *sg));
    }
    println!("== C. Tseitin K4, odd charge (16 clauses, 6 vars)");
    show("base body", solve(&ts, &[]));
    show("base + parity cut", solve(&ts, &[parity_cut(&blocks)]));
    show("base + triangle cuts only", solve(&ts, &triangle_cuts(6)));
    show("base + hypermetric b=(1,1,1,0,0,0)", solve(&ts, &[hyper_cut(&[1, 1, 1, 0, 0, 0])]));

    // D. TF2 with e kept: e_i = u_i AND v_i via the 4-clause AND gate on (e,u,v)
    let mut tf2 = ts.clone();
    for e in 0..6 {
        let (u, v) = (6 + 2 * e, 7 + 2 * e);
        tf2.extend(pat_clauses([e, u, v], &[[1, 1, -1], [1, -1, 1], [1, -1, -1], [-1, 1, 1]]));
    }
    println!("== D. TF2 (edge variable e kept, AND gadget), 18 vars");
    show("base body", solve(&tf2, &[]));
    show("base + parity cut on the 4 vertex blocks", solve(&tf2, &[parity_cut(&blocks)]));
    show("base + all triangle cuts", solve(&tf2, &triangle_cuts(18)));
    let mut and_cuts = vec![];
    for e in 0..6 {
        let (u, v) = (6 + 2 * e, 7 + 2 * e);
        let eq = vec![(vec![e], 1.0), (vec![u], -0.5), (vec![v], -0.5), (pair(u, v), -0.5)];
        and_cuts.push(Cut { terms: eq.clone(), rhs: -0.5 });
        and_cuts.push(Cut { terms: eq.iter().map(|(m, a)| (m.clone(), -a)).collect(), rhs: 0.5 });
    }
    show("base + AND bilinear equalities only", solve(&tf2, &and_cuts));
    let mut both = and_cuts;
    both.extend(triangle_cuts(18));
    show("base + AND equalities + all triangle cuts", solve(&tf2, &both));
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 }
    fn below(&mut self, k: usize) -> usize { (self.next() % k as u64) as usize }
}
fn hyper_family(n: usize) -> Vec<Cut> {
    let mut out = vec![];
    for size in [3usize, 5] {
        fn rec(n: usize, size: usize, start: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
            if cur.len() == size { out.push(cur.clone()); return; }
            for i in start..n { cur.push(i); rec(n, size, i + 1, cur, out); cur.pop(); }
        }
        let mut sup = vec![];
        let mut cur = vec![];
        rec(n, size, 0, &mut cur, &mut sup);
        for s in sup {
            for sg in 0..(1usize << (size - 1)) {
                let mut b = vec![0i32; n];
                for (k, v) in s.iter().enumerate() {
                    let sign = if k == 0 || (sg >> (k - 1)) & 1 == 0 { 1 } else { -1 };
                    b[*v] = sign;
                }
                out.push(hyper_cut(&b));
            }
        }
    }
    out
}
fn random_experiment(n: usize, m: usize, trials: usize, seed: u64) {
    let mut rng = Rng(seed | 1);
    let (mut unsat, mut c_base, mut c_tri, mut c_all, mut sat_bad) = (0, 0, 0, 0, 0);
    let mut sumb = 0.0; let mut sumt = 0.0; let mut suma = 0.0;
    for _ in 0..trials {
        let mut cl: Vec<Clause> = vec![];
        for _ in 0..m {
            let mut vs = vec![];
            while vs.len() < 3 { let v = rng.below(n); if !vs.contains(&v) { vs.push(v); } }
            cl.push([(vs[0], if rng.below(2)==0 {1} else {-1}), (vs[1], if rng.below(2)==0 {1} else {-1}), (vs[2], if rng.below(2)==0 {1} else {-1})]);
        }
        let mut sat = false;
        for a in 0..(1u32 << n) {
            if cl.iter().all(|c| c.iter().any(|l| (((a >> l.0) & 1) as i32 * 2 - 1) == l.1)) { sat = true; break; }
        }
        let b = solve(&cl, &[]);
        let t = solve(&cl, &triangle_cuts(n));
        let mut allc = triangle_cuts(n); allc.extend(hyper_family(n));
        let a = solve(&cl, &allc);
        if sat { if t > 1e-6 || a > 1e-6 { sat_bad += 1; } continue; }
        unsat += 1; sumb += b; sumt += t; suma += a;
        if b >= 0.25 - 1e-9 { c_base += 1; } if t >= 0.25 - 1e-9 { c_tri += 1; } if a >= 0.25 - 1e-9 { c_all += 1; }
    }
    println!("n={} m={} trials={} unsat={} soundness_violations_on_SAT={}", n, m, trials, unsat, sat_bad);
    if unsat > 0 {
        let u = unsat as f64;
        println!("  mean min-energy  base={:.4} +triangle={:.4} +triangle+hyper(3,5)={:.4}", sumb/u, sumt/u, suma/u);
        println!("  certified (min>=1/4)  base={}/{}  +tri={}/{}  +tri+hyper={}/{}", c_base, unsat, c_tri, unsat, c_all, unsat);
    }
}
