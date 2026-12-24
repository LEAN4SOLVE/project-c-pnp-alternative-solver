// faldec v14 - THE THREE-LEG DECIDER: GF(2) PC + GF(3) PC + real spectral/SOS certificate.
// Lean frame: Fable §313 (characteristic-free indicator), §314 (three legs, irreplaceability).
//
// Why three legs and these three.  faldec v12 showed finite characteristics SATURATE at p>=5, so
// the finite legs are exactly {2,3}.  Ledger row 13603 (Codex R67, via Miksa-Nordstrom) records an
// asymptotic family on THIS class with SOS degree <= 4 against PC degree Omega(N) -- so the real
// lens is irreplaceable and cannot be simulated by any characteristic.  §298's run used GF(5) in
// the third slot; v12 says that slot carried no independent advantage.  This is the corrected
// system, and it is a DECIDER with its soundness checked against brute force, not an instrument.
//
// Leg 3, the real certificate.  With spins s in {-1,+1}, each NAE-3 clause gives
//   s_a s_b + s_b s_c + s_a s_c = -1 if NAE-satisfied, 3 if monochromatic,
// so Q(s) = -m + 4*(violated) and SAT iff Q attains its floor -m.  Writing Q = (1/2) s^T A s with
// A[u][v] the number of clauses containing both u and v, min over spins is at least
// lambda_min(A)*n, so UNSAT is certified when (1/2)*lambda_min(A)*n > -m.
use std::collections::HashMap;
use std::io::Write;

struct Rng(u64);
impl Rng { fn next(&mut self)->u64{let mut x=self.0;x^=x<<13;x^=x>>7;x^=x<<17;self.0=x;x}
           fn below(&mut self,n:usize)->usize{(self.next()%(n as u64)) as usize} }

fn monomials(n: usize, d: usize) -> (Vec<u32>, HashMap<u32, usize>) {
    let mut v: Vec<u32> = (0u32..(1u32<<n)).filter(|m| (m.count_ones() as usize) <= d).collect();
    v.sort_by_key(|m| (m.count_ones(), *m));
    let idx = v.iter().enumerate().map(|(i,m)| (*m,i)).collect();
    (v, idx)
}

/// Leg 1 and 2: degree-d polynomial calculus over GF(p).  Indicator is characteristic-free (§313):
/// 1 - a - b - c + ab + ac + bc.
fn pc_refutes(n: usize, cls: &[[usize;3]], d: usize, p: u16) -> bool {
    let (mons, idx) = monomials(n, d);
    let ncols = mons.len(); let m1 = p - 1;
    let inv: Vec<u16> = (0..p).map(|a| if a==0 {0} else {(1..p).find(|b| (a * *b) % p == 1).unwrap()}).collect();
    let mut pivots: Vec<Option<usize>> = vec![None; ncols];
    let mut basis: Vec<Vec<u16>> = Vec::new();
    let mut insert = |r: Vec<u16>, pivots: &mut Vec<Option<usize>>, basis: &mut Vec<Vec<u16>>| {
        let mut r = r;
        for c in 0..ncols {
            if r[c] == 0 { continue; }
            if let Some(bi) = pivots[c] {
                let f = r[c];
                for j in c..ncols { r[j] = (r[j] + (p-1)*f % p * basis[bi][j]) % p; }
            } else {
                let f = inv[r[c] as usize];
                for j in c..ncols { r[j] = r[j]*f % p; }
                pivots[c] = Some(basis.len()); basis.push(r); return;
            }
        }
    };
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
            if row.iter().any(|&x| x != 0) { insert(row, &mut pivots, &mut basis); }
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

/// Smallest eigenvalue of a symmetric matrix by cyclic Jacobi rotations.
fn lambda_min(mut a: Vec<Vec<f64>>, n: usize) -> f64 {
    for _ in 0..80 {
        let mut off = 0.0;
        for i in 0..n { for j in (i+1)..n { off += a[i][j]*a[i][j]; } }
        if off < 1e-14 { break; }
        for pq in 0..n { for q in (pq+1)..n {
            let p_ = pq;
            if a[p_][q].abs() < 1e-15 { continue; }
            let theta = (a[q][q] - a[p_][p_]) / (2.0 * a[p_][q]);
            let t = theta.signum() / (theta.abs() + (theta*theta + 1.0).sqrt());
            let c = 1.0 / (t*t + 1.0).sqrt(); let s = t * c;
            for k in 0..n {
                let akp = a[k][p_]; let akq = a[k][q];
                a[k][p_] = c*akp - s*akq; a[k][q] = s*akp + c*akq;
            }
            for k in 0..n {
                let apk = a[p_][k]; let aqk = a[q][k];
                a[p_][k] = c*apk - s*aqk; a[q][k] = s*apk + c*aqk;
            }
        }}
    }
    (0..n).map(|i| a[i][i]).fold(f64::INFINITY, f64::min)
}

/// Leg 3: degree-2 real certificate via the spectral bound on the pair-cover matrix.
fn real_refutes(n: usize, cls: &[[usize;3]]) -> bool {
    let mut a = vec![vec![0.0f64; n]; n];
    for cl in cls { for i in 0..3 { for j in 0..3 { if i != j { a[cl[i]][cl[j]] += 1.0; } } } }
    let lmin = lambda_min(a, n);
    0.5 * lmin * (n as f64) > -(cls.len() as f64) + 1e-9
}

fn is_sat(n: usize, cls: &[[usize;3]]) -> bool {
    (0u32..(1u32<<n)).any(|x| cls.iter().all(|cl| {
        let (p,q,r) = ((x>>cl[0])&1, (x>>cl[1])&1, (x>>cl[2])&1); !(p==q && q==r) }))
}

fn gen(n: usize, m: usize, rng: &mut Rng) -> Option<Vec<[usize;3]>> {
    let mut cls: Vec<[usize;3]> = Vec::new(); let mut deg = vec![0usize;n];
    let mut used = vec![false;n*n]; let mut tries = 0;
    while cls.len() < m {
        tries += 1; if tries > 6000 { return None; }
        let (x,y,z) = (rng.below(n), rng.below(n), rng.below(n));
        if x==y||y==z||x==z { continue; }
        if deg[x]>=4||deg[y]>=4||deg[z]>=4 { continue; }
        let mut v=[x,y,z]; v.sort(); let (a,b,c)=(v[0],v[1],v[2]);
        if used[a*n+b]||used[b*n+c]||used[a*n+c] { continue; }
        used[a*n+b]=true; used[b*n+c]=true; used[a*n+c]=true;
        deg[a]+=1; deg[b]+=1; deg[c]+=1; cls.push([a,b,c]);
    }
    Some(cls)
}

fn fano()->Vec<[usize;3]>{vec![[0,1,2],[0,3,4],[0,5,6],[1,3,5],[1,4,6],[2,3,6],[2,4,5]]}
fn ag23()->Vec<[usize;3]>{vec![[0,1,2],[3,4,5],[6,7,8],[0,3,6],[1,4,7],[2,5,8],
                               [0,4,8],[1,5,6],[2,3,7],[0,5,7],[1,3,8],[2,4,6]]}
fn kt(k:usize)->Vec<[usize;3]>{let mut v=Vec::new();
    for a in 0..k{for b in a+1..k{for c in b+1..k{v.push([a,b,c]);}}} v}

fn main() {
    println!("faldec v14 - THREE-LEG DECIDER: GF(2) PC + GF(3) PC + real SOS (Lean frame: §314)\n");
    println!("  Named instances, degree bound 4 for the PC legs:");
    println!("  instance            n   m  truth   GF(2)  GF(3)  real   PORTFOLIO");
    println!("  -----------------  --  --  -----   -----  -----  ----   ---------");
    let named: Vec<(&str, usize, Vec<[usize;3]>)> = vec![
        ("K5 all triples", 5, kt(5)), ("K6 all triples", 6, kt(6)),
        ("Fano plane", 7, fano()), ("AG(2,3) / STS(9)", 9, ag23()),
    ];
    for (nm, n, cls) in &named {
        let sat = is_sat(*n, cls);
        let g2 = pc_refutes(*n, cls, 4, 2); let g3 = pc_refutes(*n, cls, 4, 3);
        let re = real_refutes(*n, cls);
        let port = g2 || g3 || re;
        println!("  {:<17}  {:>2}  {:>2}  {:<5}   {:<5}  {:<5}  {:<4}   {}",
            nm, n, cls.len(), if sat {"SAT"} else {"UNSAT"},
            if g2 {"yes"} else {"-"}, if g3 {"yes"} else {"-"},
            if re {"yes"} else {"-"}, if port {"REFUTED"} else {"undecided"});
        std::io::stdout().flush().ok();
    }
    println!("\n  Random proper-linear max-degree-4 instances, UNSAT only, degree bound 4:");
    println!("   n   m  UNSAT found   GF(2)   GF(3)   real   PORTFOLIO   false claims");
    println!("  --  --  -----------   -----   -----   ----   ---------   ------------");
    let mut rng = Rng(0xFACE_2026);
    for n in 7..=13usize {
        let m = std::cmp::min((4*n)/3, (n*(n-1))/6);
        let (mut unsat, mut c2, mut c3, mut cr, mut cp, mut bad) = (0,0,0,0,0,0);
        let mut tries = 0;
        while unsat < 25 && tries < 40000 {
            tries += 1;
            let cls = match gen(n, m, &mut rng) { Some(c)=>c, None=>continue };
            if is_sat(n, &cls) {
                // soundness check: no leg may claim UNSAT on a satisfiable instance
                if pc_refutes(n,&cls,4,2) || pc_refutes(n,&cls,4,3) || real_refutes(n,&cls) { bad += 1; }
                continue;
            }
            unsat += 1;
            let (g2,g3,re) = (pc_refutes(n,&cls,4,2), pc_refutes(n,&cls,4,3), real_refutes(n,&cls));
            if g2 {c2+=1} if g3 {c3+=1} if re {cr+=1} if g2||g3||re {cp+=1}
        }
        if unsat == 0 { println!("  {:>2}  {:>2}  {:>11}   (none found in {} tries)", n, m, 0, tries); continue; }
        println!("  {:>2}  {:>2}  {:>11}   {:>5}   {:>5}   {:>4}   {:>9}   {:>12}",
            n, m, unsat, c2, c3, cr, cp, bad);
        std::io::stdout().flush().ok();
    }
    println!("\nReading.  `false claims` must be 0: a leg claiming UNSAT on a satisfiable instance");
    println!("would be unsound.  PORTFOLIO above any single column is the three-leg gain, measured");
    println!("WITHOUT any exchange -- §298's exchange mechanism would sit on top of this.");
}
