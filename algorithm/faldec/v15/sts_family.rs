// faldec v15 - THE GROWING MINIMALLY-UNSATISFIABLE FAMILY: Steiner triple systems.
// Lean frame: Fable §310 (minimality is required), §314 (three legs), §315 (exponent dichotomy).
//
// §310 proved that no glue-based tower built from an UNSAT gadget can probe degree growth, because
// each copy is independently refutable.  A real test needs a MINIMALLY unsatisfiable expanding
// family.  Steiner triple systems are exactly that: every pair of points lies in exactly one
// block, so deleting any block leaves pairs uncovered and the residue is satisfiable.  STS(v)
// exists for v = 1, 3 mod 6, giving an infinite family: STS(7) = Fano, STS(9) = AG(2,3), STS(13),
// STS(19), ...  Degree is (v-1)/2, so only v <= 9 is strictly DEG4 -- the larger ones leave the
// promise class but ARE the growing minimal family, which is what §310 asked for.
//
// The question: does the THREE-LEG minimum degree stay bounded as v grows?  Bounded degree on a
// growing minimal family is direct positive evidence that the hardness H of §315's proto-law is
// polynomially bounded on this structure.  Unbounded is the refutation.
use std::collections::HashMap;
use std::io::Write;

fn monomials(n: usize, d: usize) -> (Vec<u32>, HashMap<u32, usize>) {
    let mut v: Vec<u32> = (0u32..(1u32<<n)).filter(|m| (m.count_ones() as usize) <= d).collect();
    v.sort_by_key(|m| (m.count_ones(), *m));
    let idx = v.iter().enumerate().map(|(i,m)| (*m,i)).collect();
    (v, idx)
}

fn pc_refutes(n: usize, cls: &[[usize;3]], d: usize, p: u16) -> bool {
    let (mons, idx) = monomials(n, d);
    let ncols = mons.len(); let m1 = p - 1;
    let inv: Vec<u16> = (0..p).map(|a| if a==0 {0} else {(1..p).find(|b| (a * *b) % p == 1).unwrap()}).collect();
    let mut pivots: Vec<Option<usize>> = vec![None; ncols];
    let mut basis: Vec<Vec<u16>> = Vec::new();
    for cl in cls {
        let (a,b,c) = (1u32<<cl[0], 1u32<<cl[1], 1u32<<cl[2]);
        let terms: [(u32,u16);7] = [(0,1),(a,m1),(b,m1),(c,m1),(a|b,1),(a|c,1),(b|c,1)];
        for &m in mons.iter() {
            if (m.count_ones() as usize) + 2 > d { continue; }
            let mut row = vec![0u16; ncols];
            for &(t,co) in terms.iter() {
                let pr = m | t;
                if (pr.count_ones() as usize) <= d { let j = idx[&pr]; row[j] = (row[j]+co) % p; }
            }
            if row.iter().all(|&x| x == 0) { continue; }
            // insert
            let mut r = row;
            let mut placed = false;
            for cc in 0..ncols {
                if r[cc] == 0 { continue; }
                if let Some(bi) = pivots[cc] {
                    let f = r[cc];
                    for j in cc..ncols { r[j] = (r[j] + (p-1)*f % p * basis[bi][j]) % p; }
                } else {
                    let f = inv[r[cc] as usize];
                    for j in cc..ncols { r[j] = r[j]*f % p; }
                    pivots[cc] = Some(basis.len()); basis.push(r); placed = true; break;
                }
            }
            let _ = placed;
        }
    }
    let mut t = vec![0u16; ncols]; t[idx[&0u32]] = 1;
    for c in 0..ncols {
        if t[c] == 0 { continue; }
        match pivots[c] {
            Some(bi) => { let f = t[c];
                for j in c..ncols { t[j] = (t[j] + (p-1)*f % p * basis[bi][j]) % p; } }
            None => return false,
        }
    }
    t.iter().all(|&x| x == 0)
}

fn lambda_min(mut a: Vec<Vec<f64>>, n: usize) -> f64 {
    for _ in 0..120 {
        let mut off = 0.0;
        for i in 0..n { for j in (i+1)..n { off += a[i][j]*a[i][j]; } }
        if off < 1e-13 { break; }
        for p_ in 0..n { for q in (p_+1)..n {
            if a[p_][q].abs() < 1e-15 { continue; }
            let th = (a[q][q] - a[p_][p_]) / (2.0 * a[p_][q]);
            let t = th.signum() / (th.abs() + (th*th + 1.0).sqrt());
            let c = 1.0/(t*t+1.0).sqrt(); let s = t*c;
            for k in 0..n { let x=a[k][p_]; let y=a[k][q]; a[k][p_]=c*x-s*y; a[k][q]=s*x+c*y; }
            for k in 0..n { let x=a[p_][k]; let y=a[q][k]; a[p_][k]=c*x-s*y; a[q][k]=s*x+c*y; }
        }}
    }
    (0..n).map(|i| a[i][i]).fold(f64::INFINITY, f64::min)
}

fn real_refutes(n: usize, cls: &[[usize;3]]) -> bool {
    let mut a = vec![vec![0.0f64; n]; n];
    for cl in cls { for i in 0..3 { for j in 0..3 { if i!=j { a[cl[i]][cl[j]] += 1.0; } } } }
    0.5 * lambda_min(a, n) * (n as f64) > -(cls.len() as f64) + 1e-9
}

/// Cyclic STS(v) from base blocks developed mod v.
fn cyclic_sts(v: usize, bases: &[[usize;3]]) -> Vec<[usize;3]> {
    let mut out = Vec::new();
    for b in bases { for s in 0..v {
        let mut t = [(b[0]+s)%v, (b[1]+s)%v, (b[2]+s)%v]; t.sort();
        if !out.contains(&t) { out.push(t); }
    }}
    out
}

/// Verify: every pair covered exactly once, and report degree.
fn verify_sts(v: usize, cls: &[[usize;3]]) -> (bool, usize) {
    let mut cnt = vec![0usize; v*v];
    let mut deg = vec![0usize; v];
    for cl in cls {
        for i in 0..3 { deg[cl[i]] += 1;
            for j in (i+1)..3 { cnt[cl[i]*v + cl[j]] += 1; } }
    }
    let ok = (0..v).all(|a| ((a+1)..v).all(|b| cnt[a*v+b] == 1));
    (ok, *deg.iter().max().unwrap())
}

fn main() {
    println!("faldec v15 - STEINER TRIPLE SYSTEMS: the growing MINIMALLY-UNSAT family (§310, §314)\n");
    println!("  Every pair lies in exactly one block, so deleting any block uncovers pairs and the");
    println!("  residue is satisfiable: STS is minimally unsatisfiable, which §310 proved is what a");
    println!("  degree-growth test requires.  Glue-based towers cannot do this.\n");
    let fams: Vec<(usize, Vec<[usize;3]>, usize)> = vec![
        (7,  vec![[0,1,3]],                        4),
        (9,  vec![[0,1,2]],                        4),   // placeholder, replaced below
        (13, vec![[0,1,4],[0,2,7]],                4),
        (19, vec![[0,1,4],[0,2,9],[0,5,11]],       4),
    ];
    // STS(9) is not cyclic over Z9 with one base block; use AG(2,3) explicitly.
    let ag23: Vec<[usize;3]> = vec![[0,1,2],[3,4,5],[6,7,8],[0,3,6],[1,4,7],[2,5,8],
                                    [0,4,8],[1,5,6],[2,3,7],[0,5,7],[1,3,8],[2,4,6]];
    println!("   STS(v)   n   m  maxdeg  valid   GF(2)<=4  GF(3)<=4  real   PORTFOLIO min deg");
    println!("  -------  --  --  ------  -----   --------  --------  ----   ----------------");
    for (v, bases, dmax) in fams {
        let cls = if v == 9 { ag23.clone() } else { cyclic_sts(v, &bases) };
        let (ok, md) = verify_sts(v, &cls);
        print!("  STS({:<2})  {:>2}  {:>2}  {:>6}  {:<5}   ", v, v, cls.len(), md,
               if ok {"yes"} else {"NO"});
        std::io::stdout().flush().ok();
        if !ok { println!("skipped (not a valid STS)"); continue; }
        // minimum degree per leg, capped
        let mut best = None;
        let mut g2s = String::from("-"); let mut g3s = String::from("-");
        for d in 2..=dmax {
            if pc_refutes(v, &cls, d, 2) { g2s = format!("d={}", d); if best.is_none() || best.unwrap() > d { best = Some(d); } break; }
        }
        for d in 2..=dmax {
            if pc_refutes(v, &cls, d, 3) { g3s = format!("d={}", d); if best.is_none() || best.unwrap() > d { best = Some(d); } break; }
        }
        let re = real_refutes(v, &cls);
        if re && (best.is_none() || best.unwrap() > 2) { best = Some(2); }
        print!("{:<8}  {:<8}  {:<4}   ", g2s, g3s, if re {"yes"} else {"-"});
        match best { Some(b) => println!("{}", b), None => println!("none at d<={}", dmax) }
        std::io::stdout().flush().ok();
    }
    println!("\nReading.  If the PORTFOLIO min degree stays BOUNDED as v grows across this family,");
    println!("that is direct positive evidence that §315's hardness H is polynomially bounded on a");
    println!("genuinely minimal structure -- the first such evidence in the project.  If it climbs");
    println!("with v, constant-degree completeness is refuted on the family and §309's target dies.");
}
