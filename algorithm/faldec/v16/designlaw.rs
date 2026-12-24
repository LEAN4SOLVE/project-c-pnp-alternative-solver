// faldec v16 - testing §318's prediction across problem families, and across NP-complete problems.
// Lean frame: Fable §316, §317, §318.
//
// §318 proves the degree-two real certificate refutes EVERY 2-design on v > 4 points, for every
// pair multiplicity lambda.  That is a prediction, not a description: the leg's domain should be
// exactly "pair multiplicity constant", and should degrade as multiplicity VARIANCE grows.  This
// binary tests that, then carries the same instrument to other NP-complete problems to see whether
// the law is about the instance structure or about NAE-3SAT specifically.
use std::io::Write;

struct Rng(u64);
impl Rng { fn next(&mut self)->u64{let mut x=self.0;x^=x<<13;x^=x>>7;x^=x<<17;self.0=x;x}
           fn below(&mut self,n:usize)->usize{(self.next()%(n as u64)) as usize} }

fn lambda_min(mut a: Vec<Vec<f64>>, n: usize) -> f64 {
    for _ in 0..150 {
        let mut off = 0.0;
        for i in 0..n { for j in (i+1)..n { off += a[i][j]*a[i][j]; } }
        if off < 1e-13 { break; }
        for p in 0..n { for q in (p+1)..n {
            if a[p][q].abs() < 1e-15 { continue; }
            let th = (a[q][q]-a[p][p])/(2.0*a[p][q]);
            let t = th.signum()/(th.abs()+(th*th+1.0).sqrt());
            let c = 1.0/(t*t+1.0).sqrt(); let s = t*c;
            for k in 0..n { let x=a[k][p]; let y=a[k][q]; a[k][p]=c*x-s*y; a[k][q]=s*x+c*y; }
            for k in 0..n { let x=a[p][k]; let y=a[q][k]; a[p][k]=c*x-s*y; a[q][k]=s*x+c*y; }
        }}
    }
    (0..n).map(|i| a[i][i]).fold(f64::INFINITY, f64::min)
}

/// Pair-multiplicity statistics and the spectral certificate for a 3-uniform NAE system.
fn analyze(n: usize, cls: &[[usize;3]]) -> (f64, f64, bool) {
    let mut mult = vec![0usize; n*n];
    let mut a = vec![vec![0.0f64; n]; n];
    for cl in cls { for i in 0..3 { for j in 0..3 { if i!=j {
        a[cl[i]][cl[j]] += 1.0; if cl[i] < cl[j] { mult[cl[i]*n+cl[j]] += 1; } } } } }
    let vals: Vec<f64> = (0..n).flat_map(|x| ((x+1)..n).map(move |y| (x,y)))
        .map(|(x,y)| mult[x*n+y] as f64).collect();
    let mean = vals.iter().sum::<f64>() / vals.len() as f64;
    let var = vals.iter().map(|v| (v-mean)*(v-mean)).sum::<f64>() / vals.len() as f64;
    let cert = 0.5 * lambda_min(a, n) * (n as f64) > -(cls.len() as f64) + 1e-9;
    (mean, var, cert)
}

fn is_sat(n: usize, cls: &[[usize;3]]) -> bool {
    (0u32..(1u32<<n)).any(|x| cls.iter().all(|cl| {
        let (p,q,r)=((x>>cl[0])&1,(x>>cl[1])&1,(x>>cl[2])&1); !(p==q&&q==r) }))
}

fn cyclic_sts(v: usize, bases: &[[usize;3]]) -> Vec<[usize;3]> {
    let mut out = Vec::new();
    for b in bases { for s in 0..v {
        let mut t=[(b[0]+s)%v,(b[1]+s)%v,(b[2]+s)%v]; t.sort();
        if !out.contains(&t) { out.push(t); } }}
    out
}
fn all_triples(v: usize) -> Vec<[usize;3]> {
    let mut o=Vec::new(); for a in 0..v{for b in a+1..v{for c in b+1..v{o.push([a,b,c]);}}} o }

/// A design with `drop` blocks removed -- multiplicity variance rises with `drop`.
fn perturbed(base: &[[usize;3]], drop: usize) -> Vec<[usize;3]> {
    base.iter().skip(drop).cloned().collect()
}

fn main() {
    println!("faldec v16 - §318's prediction tested, then carried to other problems\n");
    println!("PART 1 - 2-designs: §318 predicts the certificate ALWAYS succeeds for v > 4.");
    println!("   instance            v   m   pair mult  variance  UNSAT  cert   §318 holds?");
    println!("  ------------------  --  --   ---------  --------  -----  ----   -----------");
    let designs: Vec<(String, usize, Vec<[usize;3]>)> = vec![
        ("STS(7) Fano".into(), 7, cyclic_sts(7, &[[0,1,3]])),
        ("STS(9) AG(2,3)".into(), 9, vec![[0,1,2],[3,4,5],[6,7,8],[0,3,6],[1,4,7],[2,5,8],
                                          [0,4,8],[1,5,6],[2,3,7],[0,5,7],[1,3,8],[2,4,6]]),
        ("STS(13)".into(), 13, cyclic_sts(13, &[[0,1,4],[0,2,7]])),
        ("K5 all triples".into(), 5, all_triples(5)),
        ("K6 all triples".into(), 6, all_triples(6)),
        ("K7 all triples".into(), 7, all_triples(7)),
    ];
    for (nm, v, cls) in &designs {
        let (mean, var, cert) = analyze(*v, cls);
        let sat = if *v <= 20 { !is_sat(*v, cls) } else { true };
        println!("  {:<18}  {:>2}  {:>2}   {:>9.2}  {:>8.3}  {:<5}  {:<4}   {}",
            nm, v, cls.len(), mean, var, if sat {"yes"} else {"NO"},
            if cert {"yes"} else {"-"},
            if var < 1e-9 && cert {"CONFIRMED"} else if var < 1e-9 {"VIOLATED"} else {"not a design"});
        std::io::stdout().flush().ok();
    }
    println!("\nPART 2 - breaking the design: remove blocks, watch variance rise and the cert die.");
    println!("   base          dropped   m   variance   UNSAT  cert");
    println!("  ------------  -------  --   --------   -----  ----");
    let base = cyclic_sts(13, &[[0,1,4],[0,2,7]]);
    for drop in [0usize, 1, 2, 3, 5, 8] {
        let cls = perturbed(&base, drop);
        if cls.len() < 3 { continue; }
        let (_, var, cert) = analyze(13, &cls);
        let uns = !is_sat(13, &cls);
        println!("  STS(13)       {:>7}  {:>2}   {:>8.3}   {:<5}  {}",
            drop, cls.len(), var, if uns {"yes"} else {"no"}, if cert {"yes"} else {"-"});
        std::io::stdout().flush().ok();
    }
    println!("\nPART 3 - the same instrument on other NP-complete problems.");
    println!("  GRAPH 2-COLOURING (bipartiteness).  Q = sum over edges of s_u s_v, UNSAT iff the");
    println!("  graph is non-bipartite.  Odd cycles are the minimal obstructions.");
    println!("   graph        n   m   lambda_min   bound    floor   cert");
    println!("  -----------  --  --   ----------  -------  ------  ----");
    for l in [3usize, 5, 7, 9, 11] {
        let n = l; let mut a = vec![vec![0.0f64; n]; n];
        for i in 0..l { let j = (i+1)%l; a[i][j] += 1.0; a[j][i] += 1.0; }
        let lmin = lambda_min(a, n);
        let bound = 0.5 * lmin * (n as f64);
        let floor = -(l as f64);
        println!("  C_{:<9} {:>2}  {:>2}   {:>10.4}  {:>7.3}  {:>6.1}  {}",
            l, n, l, lmin, bound, floor, if bound > floor + 1e-9 {"yes"} else {"-"});
    }
    println!("\n  K_v all triples is a 2-design with lambda = v-2, so Part 1 already covers the");
    println!("  3-uniform clique case.  Complete bipartite and path graphs are bipartite, hence SAT.");
    println!("\nReading.  Part 1 tests §318 where it predicts success.  Part 2 is the converse probe:");
    println!("if the certificate dies exactly as multiplicity variance rises, the leg's domain is a");
    println!("DESIGN property and not a problem property.  Part 3 carries the same spectral");
    println!("instrument to 2-colouring, where there is no pair-design structure at all.");
}
