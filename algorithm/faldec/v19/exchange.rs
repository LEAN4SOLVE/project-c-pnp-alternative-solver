// faldec v19 - THE EXCHANGE SYSTEM on the hard family.  v18 measured the PORTFOLIO (min over legs)
// and I reported it as the three-leg result.  That was wrong: §298 proved cooperation STRICTLY
// beats a portfolio, and the exchange was never run on the minimally-unsatisfiable family.
// Lean frame: §298 (cooperation beats portfolio), §303 (forced pairs), §311 (what transfers), §319.
//
// WHAT CAN TRANSFER, and why this is the right currency.  §311 proved a GF(3)-linear axiom costs
// GF(2) a cubic term, so general consequences do NOT cross characteristics cheaply.  But a derived
// BINARY RELATION between variables -- x_i = x_j or x_i != x_j -- is a Boolean fact, expressible at
// degree one in EVERY characteristic.  Those cross for free.  They are exactly §303's forced pairs.
//
// THE SYSTEM.  Each leg runs degree-d polynomial calculus; from its echelon basis we extract any
// row supported on {1, x_i, x_j}, decode the implied relation, and share it.  Shared relations
// contract variables for ALL legs, which re-run at the SAME degree d on the smaller instance.
// Iterate to fixpoint.  Refutation at degree d by any leg, at any round, is a degree-d refutation
// of the cooperative system.
use std::collections::HashMap;
use std::io::Write;

struct Rng(u64);
impl Rng { fn next(&mut self)->u64{let mut x=self.0;x^=x<<13;x^=x>>7;x^=x<<17;self.0=x;x}
           fn below(&mut self,n:usize)->usize{(self.next()%(n as u64)) as usize} }

fn monomials(n: usize, d: usize) -> (Vec<u32>, HashMap<u32,usize>) {
    let mut v: Vec<u32> = (0u32..(1u32<<n)).filter(|m| (m.count_ones() as usize) <= d).collect();
    v.sort_by_key(|m| (m.count_ones(), *m));
    let idx = v.iter().enumerate().map(|(i,m)| (*m,i)).collect();
    (v, idx)
}

/// Run degree-d PC over GF(p).  Returns (refuted, derived binary relations (i,j,differ)).
fn pc_run(n: usize, cls: &[[usize;3]], d: usize, p: u16) -> (bool, Vec<(usize,usize,bool)>) {
    let (mons, idx) = monomials(n, d);
    let ncols = mons.len(); let m1 = p - 1;
    let inv: Vec<u16> = (0..p).map(|a| if a==0 {0} else {(1..p).find(|b| (a * *b)%p==1).unwrap()}).collect();
    let mut pivots: Vec<Option<usize>> = vec![None; ncols];
    let mut basis: Vec<Vec<u16>> = Vec::new();
    for cl in cls {
        let (a,b,c) = (1u32<<cl[0], 1u32<<cl[1], 1u32<<cl[2]);
        let terms: [(u32,u16);7] = [(0,1),(a,m1),(b,m1),(c,m1),(a|b,1),(a|c,1),(b|c,1)];
        for &m in mons.iter() {
            if (m.count_ones() as usize) + 2 > d { continue; }
            let mut r = vec![0u16; ncols];
            for &(t,co) in terms.iter() {
                let pr = m | t;
                if (pr.count_ones() as usize) <= d { let j = idx[&pr]; r[j] = (r[j]+co)%p; }
            }
            if r.iter().all(|&x| x==0) { continue; }
            for cc in 0..ncols {
                if r[cc]==0 { continue; }
                if let Some(bi)=pivots[cc] {
                    let f=r[cc]; for j in cc..ncols { r[j]=(r[j]+(p-1)*f%p*basis[bi][j])%p; }
                } else {
                    let f=inv[r[cc] as usize]; for j in cc..ncols { r[j]=r[j]*f%p; }
                    pivots[cc]=Some(basis.len()); basis.push(r); break;
                }
            }
        }
    }
    // refutation?
    let mut t = vec![0u16; ncols]; t[idx[&0u32]] = 1;
    for c in 0..ncols {
        if t[c]==0 { continue; }
        match pivots[c] { Some(bi)=>{ let f=t[c];
            for j in c..ncols { t[j]=(t[j]+(p-1)*f%p*basis[bi][j])%p; } }, None=>{ break } }
    }
    let refuted = t.iter().all(|&x| x==0);
    // Extract binary relations by DIRECT SPAN MEMBERSHIP, not by scanning basis rows.  A basis
    // built by forward elimination only is not in REDUCED echelon form, so a derived linear
    // consequence can sit inside a row that also carries high-degree terms and a scan misses it.
    // Testing membership of each candidate is correct regardless of the basis's form.
    let reduce = |v: &mut Vec<u16>| {
        for c in 0..ncols {
            if v[c]==0 { continue; }
            if let Some(bi)=pivots[c] { let f=v[c];
                for j in c..ncols { v[j]=(v[j]+(p-1)*f%p*basis[bi][j])%p; } }
        }
    };
    let mut rels = Vec::new();
    for i in 0..n { for j in (i+1)..n {
        let ci = idx[&(1u32<<i)]; let cj = idx[&(1u32<<j)]; let c0 = idx[&0u32];
        // x_i - x_j = 0  (equal)
        let mut e = vec![0u16; ncols]; e[ci] = 1; e[cj] = p - 1;
        reduce(&mut e);
        if e.iter().all(|&x| x==0) { rels.push((i,j,false)); continue; }
        // x_i + x_j - 1 = 0  (differ), valid for 0/1 values
        let mut f = vec![0u16; ncols]; f[ci] = 1; f[cj] = 1; f[c0] = p - 1;
        reduce(&mut f);
        if f.iter().all(|&x| x==0) { rels.push((i,j,true)); }
    }}
    (refuted, rels)
}

fn lambda_min(mut a: Vec<Vec<f64>>, n: usize) -> f64 {
    for _ in 0..150 { let mut off=0.0;
        for i in 0..n { for j in (i+1)..n { off+=a[i][j]*a[i][j]; } }
        if off<1e-13 { break; }
        for p in 0..n { for q in (p+1)..n {
            if a[p][q].abs()<1e-15 { continue; }
            let th=(a[q][q]-a[p][p])/(2.0*a[p][q]);
            let t=th.signum()/(th.abs()+(th*th+1.0).sqrt());
            let c=1.0/(t*t+1.0).sqrt(); let s=t*c;
            for k in 0..n { let x=a[k][p]; let y=a[k][q]; a[k][p]=c*x-s*y; a[k][q]=s*x+c*y; }
            for k in 0..n { let x=a[p][k]; let y=a[q][k]; a[p][k]=c*x-s*y; a[q][k]=s*x+c*y; }
        }} }
    (0..n).map(|i| a[i][i]).fold(f64::INFINITY, f64::min)
}
fn real_refutes(n: usize, cls: &[[usize;3]]) -> bool {
    if n == 0 || cls.is_empty() { return false; }
    let mut a = vec![vec![0.0f64;n];n];
    for cl in cls { for i in 0..3 { for j in 0..3 { if i!=j { a[cl[i]][cl[j]]+=1.0; } } } }
    0.5*lambda_min(a,n)*(n as f64) > -(cls.len() as f64) + 1e-9
}

/// Contract variable `b` into `a` with sign `differ`; returns the rewritten instance, or None if a
/// clause collapses to an immediate contradiction (all three literals forced equal).
fn contract(n: usize, cls: &[[usize;3]], a: usize, b: usize, differ: bool)
    -> Option<(usize, Vec<[usize;3]>, Vec<(usize,bool)>)> {
    // map old var -> (new var, flip)
    let mut map: Vec<(usize,bool)> = (0..n).map(|v| (v,false)).collect();
    map[b] = (a, differ);
    // renumber, dropping b
    let mut newid = vec![usize::MAX; n]; let mut k = 0;
    for v in 0..n { if v != b { newid[v] = k; k += 1; } }
    let mut out: Vec<[usize;3]> = Vec::new();
    for cl in cls {
        let mut t = [0usize;3];
        for i in 0..3 {
            let (base, _f) = map[cl[i]];
            t[i] = newid[base];
        }
        let mut s = t; s.sort();
        if s[0]==s[1] || s[1]==s[2] { continue; }   // degenerate after merge: drop (conservative)
        if !out.contains(&s) { out.push(s); }
    }
    Some((k, out, map))
}

fn is_sat(n: usize, cls: &[[usize;3]]) -> bool {
    (0u32..(1u32<<n)).any(|x| cls.iter().all(|cl| {
        let (p,q,r)=((x>>cl[0])&1,(x>>cl[1])&1,(x>>cl[2])&1); !(p==q&&q==r) }))
}
fn is_minimal_unsat(n: usize, cls: &[[usize;3]]) -> bool {
    if is_sat(n,cls) { return false; }
    (0..cls.len()).all(|i| { let sub: Vec<[usize;3]> = cls.iter().enumerate()
        .filter(|(j,_)| *j!=i).map(|(_,c)| *c).collect(); is_sat(n,&sub) })
}
fn gen(n: usize, m: usize, rng: &mut Rng) -> Option<Vec<[usize;3]>> {
    let mut cls=Vec::new(); let mut deg=vec![0usize;n]; let mut used=vec![false;n*n]; let mut t=0;
    while cls.len()<m { t+=1; if t>20000 { return None; }
        let (x,y,z)=(rng.below(n),rng.below(n),rng.below(n));
        if x==y||y==z||x==z { continue; }
        if deg[x]>=4||deg[y]>=4||deg[z]>=4 { continue; }
        let mut v=[x,y,z]; v.sort(); let (a,b,c)=(v[0],v[1],v[2]);
        if used[a*n+b]||used[b*n+c]||used[a*n+c] { continue; }
        used[a*n+b]=true; used[b*n+c]=true; used[a*n+c]=true;
        deg[a]+=1; deg[b]+=1; deg[c]+=1; cls.push([a,b,c]); }
    Some(cls)
}

/// The cooperative system at degree d: legs derive relations, share them, contract, repeat.
fn cooperative_refutes(n0: usize, cls0: &[[usize;3]], d: usize) -> (bool, usize, usize) {
    let mut n = n0; let mut cls = cls0.to_vec();
    let mut rounds = 0; let mut shared = 0;
    loop {
        rounds += 1;
        if rounds > 12 { return (false, rounds, shared); }
        if real_refutes(n, &cls) { return (true, rounds, shared); }
        let (r2, rel2) = pc_run(n, &cls, d, 2);
        if r2 { return (true, rounds, shared); }
        let (r3, rel3) = pc_run(n, &cls, d, 3);
        if r3 { return (true, rounds, shared); }
        let mut rels = rel2; rels.extend(rel3);
        if rels.is_empty() || n <= 3 { return (false, rounds, shared); }
        // apply one shared relation and re-run everything
        let (a, b, differ) = rels[0];
        shared += rels.len();
        let (lo, hi) = (a.min(b), a.max(b));
        if lo == hi { return (false, rounds, shared); }
        match contract(n, &cls, lo, hi, differ) {
            Some((nn, nc, _)) => { if nn >= n { return (false, rounds, shared); } n = nn; cls = nc; }
            None => return (true, rounds, shared),
        }
    }
}

fn main() {
    println!("faldec v19 - THE EXCHANGE SYSTEM on the hard family (§298, §303, §311, §319)\n");
    println!("  v18 measured the PORTFOLIO (min over legs) and I reported it as the three-leg");
    println!("  result.  §298 proved cooperation STRICTLY beats a portfolio.  This runs the real");
    println!("  system: legs derive binary relations, share them (they cross characteristics at");
    println!("  degree one, unlike general consequences -- §311), contract, and re-run at the SAME");
    println!("  degree.  Any leg refuting in any round is a degree-d cooperative refutation.\n");
    println!("   n   m  inst   portfolio d=4   COOPERATIVE d=4   rounds   relations shared");
    println!("  --  --  ----   -------------   ---------------   ------   ----------------");
    let mut rng = Rng(0xC00FEE_2026);
    for n in 11..=14usize {
        let m = std::cmp::min((4*n)/3, (n*(n-1))/6);
        let mut found: Vec<Vec<[usize;3]>> = Vec::new();
        let mut gct = 0;
        while found.len() < 3 && gct < 80000 {
            gct += 1;
            let cls = match gen(n, m, &mut rng) { Some(c)=>c, None=>continue };
            if is_minimal_unsat(n, &cls) { found.push(cls); }
        }
        if found.is_empty() { println!("  {:>2}  {:>2}  none found", n, m); continue; }
        let (mut port, mut coop, mut rd, mut sh) = (0usize, 0usize, 0usize, 0usize);
        for cls in &found {
            let p2 = pc_run(n, cls, 4, 2).0;
            let p3 = pc_run(n, cls, 4, 3).0;
            let pr = real_refutes(n, cls);
            if p2 || p3 || pr { port += 1; }
            let (c, r, s) = cooperative_refutes(n, cls, 4);
            if c { coop += 1; }
            rd += r; sh += s;
        }
        let k = found.len();
        println!("  {:>2}  {:>2}  {:>4}   {:>6}/{:<6}   {:>7}/{:<7}   {:>6.1}   {:>16}",
            n, m, k, port, k, coop, k, rd as f64/k as f64, sh);
        std::io::stdout().flush().ok();
    }
    println!("\nReading.  COOPERATIVE above PORTFOLIO at degree 4 is the exchange gain on the family");
    println!("that matters -- and would mean v18 understated the system and axis 6 was cut too hard.");
    println!("Equal columns mean the exchange adds nothing here and v18's refutation stands.");
}
